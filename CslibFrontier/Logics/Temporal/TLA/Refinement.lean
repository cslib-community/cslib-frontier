/-
Copyright (c) 2027 Evelyn Mitchell, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Semantics.LTS.TransitionSpec
public import CslibFrontier.Logics.Temporal.TLA.Stuttering
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-!
# TLA refinement, `TransitionSpec` bridge, and checked clients

Connects TLA safety and refinement specifications to `Cslib.LTS.TransitionSpec` (`Refines`,
`RefinesUnder`, `IsInvariant`) and `Cslib.LTS.OmegaExecution`, and verifies two classical
Lamport (1994) concurrent counter clients exercising `INV1`, `INV2`, `TLA2`, `WF1`, `SF1`, `SF2`,
`LATTICE`, and stuttering refinement:

1. **`Program1`** (Lamport 1994, Figs. 1–3, §6.2): two-variable counter `(x, y)` with weak fairness
   `WF(incX) ∧ WF(incY)`, proving `x = n ⇝ x = n + 1` via `wf1` and unbounded growth `◇(n < x)`
   via `leadsTo_lattice`.
2. **`Program2`** (Lamport 1994, Figs. 6–7, §7.2): two-process semaphore-synchronized counter with
   strong fairness `SF(N₁) ∧ SF(N₂)`, proving full refinement `Program2.spec w → Program1.spec
   (w.map Program2.toCounter)` via `inv1`, `inv2`, `tla2`, `sf1`, and `sf2`, together with a
   concrete starvation counterexample showing that weak fairness alone does not suffice (§7.1.2).

## Main definitions

* `Cslib.Logic.TLA.tlaSafety`: TLA safety formula `S.init ∧ □[S.lts.UnlabelledTr]_id` associated
  with a `Cslib.LTS.TransitionSpec`.
* `Cslib.Logic.TLA.Program1.State`, `Cslib.Logic.TLA.Program1.spec`: Lamport's Program 1
  two-variable counter specification (Lamport 1994, Fig. 3).
* `Cslib.Logic.TLA.Program2.PC`, `Cslib.Logic.TLA.Program2.State`, `Cslib.Logic.TLA.Program2.spec`:
  Lamport's Program 2 semaphore-synchronized two-process counter specification (Lamport 1994,
  Fig. 7).

## Main results

* `Cslib.Logic.TLA.tlaSafety_map_of_refines`, `Cslib.Logic.TLA.tlaSafety_map_of_refinesUnder`:
  `LTS.Refines` and `LTS.RefinesUnder` yield TLA safety implication along `w.map f`.
* `Cslib.Logic.TLA.refinesUnder_reachable_iff_tlaSafety_imp`: exact equivalence between
  `LTS.RefinesUnder C A C.Reachable f` and the TLA safety implication
  `∀ w, tlaSafety C w → tlaSafety A (w.map f)`.
* `Cslib.Logic.TLA.Program1.incX_leadsTo`, `Cslib.Logic.TLA.Program1.x_unbounded`: `WF1` and
  `LATTICE` liveness proofs for Program 1 (Lamport 1994, §6.2 eqs. (31)–(32)).
* `Cslib.Logic.TLA.Program2.refines_program1`: full safety-and-fairness refinement `Ψ ⇒ Φ` from
  Program 2 to Program 1 using `INV1`, `INV2`, `TLA2`, `SF1`, and `SF2` (Lamport 1994, §7.2).
* `Cslib.Logic.TLA.Program2.exists_wf_starving_behavior`: concrete behavior satisfying Program 2's
  safety and weak fairness `WF(N₁) ∧ WF(N₂)` while starving process 1 (Lamport 1994, §7.1.2).

## References

* L. Lamport, *The Temporal Logic of Actions*, ACM TOPLAS 16(3):872–923, 1994 (`Lamport1994`).
-/

public section

namespace Cslib.Logic.TLA

universe u v

/-! ### Bridge to `Cslib.LTS.TransitionSpec` and `Cslib.LTS.OmegaExecution` -/

/-- The TLA safety formula `S.init ∧ □[S.lts.UnlabelledTr]_id` of a `TransitionSpec`. -/
@[expose] def tlaSafety {σ : Type u} {Act : Type v} (S : LTS.TransitionSpec σ Act) :
    TempFormula σ :=
  fun w => ofPred S.init w ∧ alwaysStep S.lts.UnlabelledTr id w

/-- `tlaSafety S` is a Simple TLA formula. -/
theorem isSimpleTLA_tlaSafety {σ : Type u} {Act : Type v} (S : LTS.TransitionSpec σ Act) :
    IsSimpleTLA (tlaSafety S) :=
  .and (.pred S.init) (.alwaysStep S.lts.UnlabelledTr id)

/-- `tlaSafety S` is stuttering invariant. -/
theorem stutterInvariant_tlaSafety {σ : Type u} {Act : Type v} (S : LTS.TransitionSpec σ Act) :
    StutterInvariant (tlaSafety S) :=
  (isSimpleTLA_tlaSafety S).stutterInvariant

/-- Every `OmegaExecution` starting from an initial state satisfies `tlaSafety S`. -/
theorem tlaSafety_of_omegaExecution {σ : Type u} {Act : Type v} {S : LTS.TransitionSpec σ Act}
    {ss : ωSequence σ} {μs : ωSequence Act}
    (hinit : S.init (ss 0)) (hexec : S.lts.OmegaExecution ss μs) :
    tlaSafety S ss :=
  ⟨hinit, (alwaysStep_iff _ _ _).mpr fun n => Or.inl ⟨μs n, hexec n⟩⟩

/-- Every inductive invariant of `S` holds always on every `tlaSafety S` behavior. -/
theorem always_of_isInvariant {σ : Type u} {Act : Type v} {S : LTS.TransitionSpec σ Act}
    {I : StatePred σ} (hI : S.IsInvariant I) {w : ωSequence σ} (hw : tlaSafety S w) :
    always (ofPred I) w :=
  inv1 (f := id)
    (fun s t hs hst => hst.elim (fun ⟨a, ha⟩ => hI.step s a t ha hs)
      (fun heq => (show t = s from heq) ▸ hs))
    (hI.init (w 0) hw.1) hw.2

/-- Pullback of `tlaSafety A` along a state mapping `f` equals `A.init ∘ f ∧ □[A_f]_f`. -/
theorem tlaSafety_map_iff {σC σA ActA : Type*}
    {A : LTS.TransitionSpec σA ActA} {f : σC → σA} {w : ωSequence σC} :
    tlaSafety A (w.map f) ↔
      ofPred (fun s => A.init (f s)) w ∧
      alwaysStep (fun s t => A.lts.UnlabelledTr (f s) (f t)) f w := by
  simp only [tlaSafety, ofPred, alwaysStep_iff, ωSequence.get_map, id_eq]

private theorem reflGen_elim {α : Type*} {r : α → α → Prop} {x y : α}
    (h : Relation.ReflGen r x y) : r x y ∨ y = x := by
  cases h with
  | refl => exact Or.inr rfl
  | single hr => exact Or.inl hr

/-- An invariant-guarded `LTS.RefinesUnder` refinement implies TLA safety refinement `C ⇒ A ∘ f`. -/
theorem tlaSafety_map_of_refinesUnder {σC ActC σA ActA : Type*}
    {C : LTS.TransitionSpec σC ActC} {A : LTS.TransitionSpec σA ActA}
    {I : StatePred σC} {f : σC → σA} (hR : LTS.RefinesUnder C A I f)
    {w : ωSequence σC} (hw : tlaSafety C w) :
    tlaSafety A (w.map f) := by
  rw [tlaSafety_map_iff]
  have hI : always (ofPred I) w := always_of_isInvariant hR.inv hw
  refine ⟨hR.init (w 0) hw.1,
    (tla2 (P := I) (Q := I) (f := @id σC) (g := f)
      (B := fun s t => A.lts.UnlabelledTr (f s) (f t)) ?_ hI hw.2).2⟩
  intro s t hs hst
  refine ⟨hs, ?_⟩
  rcases hst with ⟨a, ha⟩ | heq
  · exact reflGen_elim (hR.step s a t hs ha)
  · exact Or.inr (congrArg f heq)

/-- An unconditional `LTS.Refines` refinement implies TLA safety refinement `C ⇒ A ∘ f`. -/
theorem tlaSafety_map_of_refines {σC ActC σA ActA : Type*}
    {C : LTS.TransitionSpec σC ActC} {A : LTS.TransitionSpec σA ActA}
    {f : σC → σA} (hR : LTS.Refines C A f) {w : ωSequence σC} (hw : tlaSafety C w) :
    tlaSafety A (w.map f) :=
  tlaSafety_map_of_refinesUnder hR.toUnder hw

private theorem exists_tlaSafety_prefix {σ : Type u} {Act : Type v}
    {lts : LTS σ Act} {s₀ s s' : σ} {μs : List Act}
    (hm : lts.MTr s₀ μs s) {a : Act} (htr : lts.Tr s a s') :
    ∃ w : ωSequence σ, w 0 = s₀ ∧ w μs.length = s ∧ w (μs.length + 1) = s' ∧
      alwaysStep lts.UnlabelledTr id w := by
  induction hm with
  | @refl s₁ =>
    refine ⟨⟨fun n => if n = 0 then s₁ else s'⟩, rfl, rfl, rfl, ?_⟩
    rw [alwaysStep_iff]
    intro n
    cases n with
    | zero => exact Or.inl ⟨a, htr⟩
    | succ n => exact Or.inr rfl
  | @stepL s₁ μ s₂ μs' s₃ hstep hrest ih =>
    obtain ⟨w', hw0, hwl, hwl1, hsafe⟩ := ih htr
    refine ⟨⟨fun n => match n with | 0 => s₁ | k + 1 => w' k⟩, rfl, ?_, ?_, ?_⟩
    · exact hwl
    · exact hwl1
    · rw [alwaysStep_iff] at hsafe ⊢
      intro n
      cases n with
      | zero => exact Or.inl ⟨μ, by change lts.Tr s₁ μ (w' 0); rw [hw0]; exact hstep⟩
      | succ k => exact hsafe k

/-- Exact correspondence between reachable-state `LTS.RefinesUnder` and TLA safety implication. -/
theorem refinesUnder_reachable_iff_tlaSafety_imp {σC ActC σA ActA : Type*}
    {C : LTS.TransitionSpec σC ActC} {A : LTS.TransitionSpec σA ActA} {f : σC → σA} :
    LTS.RefinesUnder C A C.Reachable f ↔ ∀ w, tlaSafety C w → tlaSafety A (w.map f) := by
  constructor
  · intro hR w hw
    exact tlaSafety_map_of_refinesUnder hR hw
  · intro himp
    refine ⟨⟨fun s hs => ⟨s, hs, LTS.CanReach.refl C.lts s⟩,
      fun _ a _ htr ⟨s₀, h0, μs, hm⟩ => ⟨s₀, h0, μs ++ [a], hm.stepR C.lts htr⟩⟩, ?_, ?_⟩
    · intro s hs
      have hw : tlaSafety C (ωSequence.const s) :=
        ⟨hs, (alwaysStep_iff _ _ _).mpr fun _ => Or.inr rfl⟩
      exact (himp (ωSequence.const s) hw).1
    · intro s a s' ⟨s₀, h0, μs, hm⟩ htr
      obtain ⟨w, hw0, hwl, hwl1, hsafe⟩ := exists_tlaSafety_prefix hm htr
      have hinit : ofPred C.init w := show C.init (w 0) from hw0.symm ▸ h0
      have hA := (alwaysStep_iff _ _ _).mp (himp w ⟨hinit, hsafe⟩).2 μs.length
      simp only [ωSequence.get_map, hwl, hwl1, id_eq] at hA
      rcases hA with hu | heq
      · exact .single hu
      · exact heq ▸ .refl

/-! ### Checked Client 1: Lamport's Program 1 (two-variable counter, Figs. 1–3, §6.2) -/

namespace Program1

/-- State of Program 1: two natural-number counters `x` and `y` (Lamport 1994, Fig. 1). -/
@[ext]
structure State where
  /-- Counter `x`. -/
  x : ℕ
  /-- Counter `y`. -/
  y : ℕ
  deriving DecidableEq

/-- Initial predicate `Init_Φ ≜ (x = 0) ∧ (y = 0)` (Lamport 1994, Fig. 3). -/
@[expose] def init : StatePred State := fun s => s.x = 0 ∧ s.y = 0

/-- Action `M₁ ≜ (x' = x + 1) ∧ (y' = y)` (Lamport 1994, Fig. 3). -/
@[expose] def incX : Action State := fun s t => t.x = s.x + 1 ∧ t.y = s.y

/-- Action `M₂ ≜ (y' = y + 1) ∧ (x' = x)` (Lamport 1994, Fig. 3). -/
@[expose] def incY : Action State := fun s t => t.y = s.y + 1 ∧ t.x = s.x

/-- Next-state action `M ≜ M₁ ∨ M₂` (Lamport 1994, Fig. 3). -/
@[expose] def next : Action State := fun s t => incX s t ∨ incY s t

/-- Complete TLA specification `Φ ≜ Init_Φ ∧ □[M]_⟨x,y⟩ ∧ WF_⟨x,y⟩(M₁) ∧ WF_⟨x,y⟩(M₂)`
(Lamport 1994, Fig. 3). -/
@[expose] def spec : TempFormula State :=
  fun w => ofPred init w ∧ alwaysStep next id w ∧ weakFair id incX w ∧ weakFair id incY w

/-- `⟨incX⟩_id` is always enabled on every state (Lamport 1994, §5.4). -/
theorem enabled_angle_incX (s : State) : enabled (angleAct incX id) s :=
  ⟨⟨s.x + 1, s.y⟩, ⟨rfl, rfl⟩, fun h => by
    have : s.x + 1 = s.x := congrArg State.x h; omega⟩

/-- `⟨incY⟩_id` is always enabled on every state (Lamport 1994, §5.4). -/
theorem enabled_angle_incY (s : State) : enabled (angleAct incY id) s :=
  ⟨⟨s.x, s.y + 1⟩, ⟨rfl, rfl⟩, fun h => by
    have : s.y + 1 = s.y := congrArg State.y h; omega⟩

/-- Single-increment leads-to `(x = n) ⇝ (x = n + 1)` via `WF1` (Lamport 1994, §6.2 eq. (32)). -/
theorem incX_leadsTo {w : ωSequence State} (h : spec w) (n : ℕ) :
    leadsTo (ofPred (·.x = n)) (ofPred (·.x = n + 1)) w := by
  refine wf1 (N := next) (A := incX) (f := id) ?_ ?_ ?_ h.2.1 h.2.2.1
  · intro s t hs _ hst
    rcases hst with (⟨hx, _⟩ | ⟨_, hx⟩) | heq
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by rw [show t = s from heq]; exact hs)
  · intro s t hs _ _ ⟨⟨hx, _⟩, _⟩
    omega
  · intro s _ _
    exact enabled_angle_incX s

/-- Unbounded growth `Φ ⇒ ◇(n < x)` via `LATTICE` and `incX_leadsTo`
(Lamport 1994, §6.2 eq. (31)). -/
theorem x_unbounded {w : ωSequence State} (h : spec w) (n : ℕ) :
    eventually (ofPred fun s => n < s.x) w := by
  have hlt : leadsTo (fun w' => ∃ k : ℕ, ofPred (fun s => s.x + k = n + 1) w')
      (ofPred fun s => n < s.x) w := by
    refine leadsTo_lattice Nat.lt_wfRel.wf fun k => ?_
    cases k with
    | zero =>
      exact leadsTo_of_imp (fun w' hw' => Or.inl (by
        change (w' 0).x + 0 = n + 1 at hw'; change n < (w' 0).x; omega)) w
    | succ k =>
      have hstep := incX_leadsTo h (n - k)
      intro m hm
      change (w.drop m 0).x + (k + 1) = n + 1 at hm
      have hxm : (w.drop m 0).x = n - k := by omega
      obtain ⟨j, hj⟩ := hstep m hxm
      exact ⟨j, Or.inr ⟨k, Nat.lt_succ_self k, by
        change ((w.drop m).drop j 0).x = n - k + 1 at hj
        change ((w.drop m).drop j 0).x + k = n + 1
        omega⟩⟩
  exact hlt 0 ⟨n + 1, by change (w 0).x + (n + 1) = n + 1; rw [h.1.1]; omega⟩

/-- Non-vacuity witness: alternating increments of `x` and `y` satisfy `Program1.spec`. -/
theorem satisfiable : ∃ w, spec w := by
  let w : ωSequence State := ⟨fun n => ⟨(n + 1) / 2, n / 2⟩⟩
  have hw : ∀ n, w n = ⟨(n + 1) / 2, n / 2⟩ := fun _ => rfl
  refine ⟨w, ⟨rfl, rfl⟩, (alwaysStep_iff _ _ _).mpr fun n => ?_, Or.inl fun n => ?_,
    Or.inl fun n => ?_⟩
  · by_cases heven : n % 2 = 0
    · exact Or.inl (Or.inl ⟨by simp only [hw]; omega, by simp only [hw]; omega⟩)
    · exact Or.inl (Or.inr ⟨by simp only [hw]; omega, by simp only [hw]; omega⟩)
  · refine ⟨n % 2, ?_⟩
    rw [ωSequence.drop_drop, ofAction_drop]
    refine ⟨⟨by simp only [hw]; omega, by simp only [hw]; omega⟩, fun h => ?_⟩
    have := congrArg State.x (show w _ = w _ from h)
    simp only [hw] at this
    omega
  · refine ⟨(n + 1) % 2, ?_⟩
    rw [ωSequence.drop_drop, ofAction_drop]
    refine ⟨⟨by simp only [hw]; omega, by simp only [hw]; omega⟩, fun h => ?_⟩
    have := congrArg State.y (show w _ = w _ from h)
    simp only [hw] at this
    omega

end Program1

/-! ### Checked Client 2: Lamport's Program 2 refining Program 1 (Figs. 6–7, §7) -/

namespace Program2

/-- Control location of each process in Program 2 (`α`, `β`, `γ`; Lamport 1994, Fig. 6–7). -/
inductive PC where
  /-- Waiting to acquire the semaphore (`P(sem)`). -/
  | a
  /-- Inside the critical section (incrementing `x` or `y`). -/
  | b
  /-- Releasing the semaphore (`V(sem)`). -/
  | g
  deriving DecidableEq

/-- State of Program 2 (Lamport 1994, Fig. 7). -/
@[ext]
structure State where
  /-- Counter `x`. -/
  x : ℕ
  /-- Counter `y`. -/
  y : ℕ
  /-- Binary semaphore value. -/
  sem : ℕ
  /-- Program counter of process 1. -/
  pc₁ : PC
  /-- Program counter of process 2. -/
  pc₂ : PC
  deriving DecidableEq

/-- Refinement mapping projecting Program 2 states onto Program 1 counter states. -/
@[expose] def toCounter (s : State) : Program1.State := ⟨s.x, s.y⟩

/-- Initial predicate `Init_Ψ` (Lamport 1994, Fig. 7). -/
@[expose] def init : StatePred State :=
  fun s => s.pc₁ = .a ∧ s.pc₂ = .a ∧ s.x = 0 ∧ s.y = 0 ∧ s.sem = 1

/-- Action `α₁`: process 1 acquires `sem` (Lamport 1994, Fig. 7). -/
@[expose] def alpha1 : Action State :=
  fun s t => s.pc₁ = .a ∧ 0 < s.sem ∧ t.pc₁ = .b ∧ t.sem = s.sem - 1 ∧
    t.x = s.x ∧ t.y = s.y ∧ t.pc₂ = s.pc₂

/-- Action `β₁`: process 1 increments `x` (Lamport 1994, Fig. 7). -/
@[expose] def beta1 : Action State :=
  fun s t => s.pc₁ = .b ∧ t.pc₁ = .g ∧ t.x = s.x + 1 ∧
    t.y = s.y ∧ t.sem = s.sem ∧ t.pc₂ = s.pc₂

/-- Action `γ₁`: process 1 releases `sem` (Lamport 1994, Fig. 7). -/
@[expose] def gamma1 : Action State :=
  fun s t => s.pc₁ = .g ∧ t.pc₁ = .a ∧ t.sem = s.sem + 1 ∧
    t.x = s.x ∧ t.y = s.y ∧ t.pc₂ = s.pc₂

/-- Action `α₂`: process 2 acquires `sem` (Lamport 1994, Fig. 7). -/
@[expose] def alpha2 : Action State :=
  fun s t => s.pc₂ = .a ∧ 0 < s.sem ∧ t.pc₂ = .b ∧ t.sem = s.sem - 1 ∧
    t.x = s.x ∧ t.y = s.y ∧ t.pc₁ = s.pc₁

/-- Action `β₂`: process 2 increments `y` (Lamport 1994, Fig. 7). -/
@[expose] def beta2 : Action State :=
  fun s t => s.pc₂ = .b ∧ t.pc₂ = .g ∧ t.y = s.y + 1 ∧
    t.x = s.x ∧ t.sem = s.sem ∧ t.pc₁ = s.pc₁

/-- Action `γ₂`: process 2 releases `sem` (Lamport 1994, Fig. 7). -/
@[expose] def gamma2 : Action State :=
  fun s t => s.pc₂ = .g ∧ t.pc₂ = .a ∧ t.sem = s.sem + 1 ∧
    t.x = s.x ∧ t.y = s.y ∧ t.pc₁ = s.pc₁

/-- Process 1 next-state action `N₁ ≜ α₁ ∨ β₁ ∨ γ₁` (Lamport 1994, Fig. 7). -/
@[expose] def next1 : Action State := fun s t => alpha1 s t ∨ beta1 s t ∨ gamma1 s t

/-- Process 2 next-state action `N₂ ≜ α₂ ∨ β₂ ∨ γ₂` (Lamport 1994, Fig. 7). -/
@[expose] def next2 : Action State := fun s t => alpha2 s t ∨ beta2 s t ∨ gamma2 s t

/-- Program 2 next-state action `N ≜ N₁ ∨ N₂` (Lamport 1994, Fig. 7). -/
@[expose] def next : Action State := fun s t => next1 s t ∨ next2 s t

/-- Complete TLA specification `Ψ ≜ Init_Ψ ∧ □[N]_w ∧ SF_w(N₁) ∧ SF_w(N₂)`
(Lamport 1994, Fig. 7). -/
@[expose] def spec : TempFormula State :=
  fun w => ofPred init w ∧ alwaysStep next id w ∧ strongFair id next1 w ∧ strongFair id next2 w

/-- Inductive mutex/semaphore invariant `I` of Program 2 (Lamport 1994, §7.2.2, p. 28). -/
@[expose] def inv : StatePred State := fun s =>
  (s.sem = 1 ∧ s.pc₁ = .a ∧ s.pc₂ = .a) ∨
  (s.sem = 0 ∧ s.pc₁ = .a ∧ (s.pc₂ = .b ∨ s.pc₂ = .g)) ∨
  (s.sem = 0 ∧ s.pc₂ = .a ∧ (s.pc₁ = .b ∨ s.pc₁ = .g))

/-- Program 2 preserves `inv` on every step, hence `Ψ ⇒ □inv` by `INV1`. -/
theorem invariant {w : ωSequence State} (h : spec w) : always (ofPred inv) w := by
  refine inv1 ?_ (Or.inl ⟨h.1.2.2.2.2, h.1.1, h.1.2.1⟩) h.2.1
  intro s t hs hst
  grind [stutterAct, next, next1, next2, alpha1, beta1, gamma1, alpha2, beta2, gamma2, inv]

private theorem enabled_next1_of_pc₁ {s : State} (h : (s.pc₁ = .a ∧ 0 < s.sem) ∨ s.pc₁ = .b ∨
    s.pc₁ = .g) : enabled (angleAct next1 id) s := by
  rcases h with ⟨hp, hsem⟩ | hp | hp
  · refine ⟨⟨s.x, s.y, s.sem - 1, .b, s.pc₂⟩,
      Or.inl ⟨hp, hsem, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    grind
  · refine ⟨⟨s.x + 1, s.y, s.sem, .g, s.pc₂⟩,
      Or.inr (Or.inl ⟨hp, rfl, rfl, rfl, rfl, rfl⟩), ?_⟩
    grind
  · refine ⟨⟨s.x, s.y, s.sem + 1, .a, s.pc₂⟩,
      Or.inr (Or.inr ⟨hp, rfl, rfl, rfl, rfl, rfl⟩), ?_⟩
    grind

private theorem enabled_next2_of_pc₂ {s : State} (h : (s.pc₂ = .a ∧ 0 < s.sem) ∨ s.pc₂ = .b ∨
    s.pc₂ = .g) : enabled (angleAct next2 id) s := by
  rcases h with ⟨hp, hsem⟩ | hp | hp
  · refine ⟨⟨s.x, s.y, s.sem - 1, s.pc₁, .b⟩,
      Or.inl ⟨hp, hsem, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    grind
  · refine ⟨⟨s.x, s.y + 1, s.sem, s.pc₁, .g⟩,
      Or.inr (Or.inl ⟨hp, rfl, rfl, rfl, rfl, rfl⟩), ?_⟩
    grind
  · refine ⟨⟨s.x, s.y, s.sem + 1, s.pc₁, .a⟩,
      Or.inr (Or.inr ⟨hp, rfl, rfl, rfl, rfl, rfl⟩), ?_⟩
    grind

private theorem pc2_to_a {w : ωSequence State}
    (hN : alwaysStep (fun s t => next s t ∧ inv s ∧ inv t) id w)
    (hSF2 : strongFair id next2 w) :
    leadsTo (ofPred fun s => s.pc₂ = .b ∨ s.pc₂ = .g) (ofPred fun s => s.pc₂ = .a) w := by
  have hstep : ∀ (p q : PC), (p = .b ∧ q = .g) ∨ (p = .g ∧ q = .a) →
      leadsTo (ofPred (·.pc₂ = p)) (ofPred (·.pc₂ = q)) w := fun p q hpq => by
    refine sf1 (F := fun _ => True) ?_ ?_ ?_ hN hSF2 (fun _ => trivial)
    · intro s t hs _ hst
      grind [stutterAct, next, next1, next2, alpha1, beta1, gamma1, alpha2, beta2, gamma2]
    · intro s t hs _ _ ⟨h2, _⟩
      grind [next2, alpha2, beta2, gamma2]
    · intro w' hP _ _
      have h0 : (w' 0).pc₂ = p := (hP 0).1
      refine ⟨0, enabled_next2_of_pc₂ ?_⟩
      rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h0)
  exact leadsTo_or_left (leadsTo_trans (hstep .b .g (Or.inl ⟨rfl, rfl⟩))
    (hstep .g .a (Or.inr ⟨rfl, rfl⟩))) (hstep .g .a (Or.inr ⟨rfl, rfl⟩))

private theorem pc1_to_b_of_no_beta1 {w : ωSequence State}
    (hNoB : alwaysStep (fun s t => (next s t ∧ inv s ∧ inv t) ∧ ¬ beta1 s t) id w)
    (hSF1 : strongFair id next1 w) (hSF2 : strongFair id next2 w) (hI : always (ofPred inv) w) :
    eventually (always (ofPred fun s => s.pc₁ = .b ∧ inv s)) w := by
  have hga : leadsTo (ofPred fun s => s.pc₁ = .g ∧ inv s)
      (ofPred fun s => s.pc₁ = .a ∧ inv s) w := by
    refine sf1 (F := fun _ => True) ?_ ?_ ?_ hNoB hSF1 (fun _ => trivial)
    · intro s t hs _ hst
      grind [stutterAct, next, next1, next2, alpha1, beta1, gamma1, alpha2, beta2, gamma2]
    · intro s t hs _ hstep ⟨h1, _⟩
      grind [next1, alpha1, beta1, gamma1]
    · intro w' hP _ _
      exact ⟨0, enabled_next1_of_pc₁ (Or.inr (Or.inr (hP 0).1.1))⟩
  have hab : leadsTo (ofPred fun s => s.pc₁ = .a ∧ inv s)
      (ofPred fun s => s.pc₁ = .b ∧ inv s) w := by
    refine sf1 (F := strongFair id next2) ?_ ?_ ?_ hNoB hSF1 (always_strongFair_iff.mpr hSF2)
    · intro s t hs _ hst
      grind [stutterAct, next, next1, next2, alpha1, beta1, gamma1, alpha2, beta2, gamma2]
    · intro s t hs _ hstep ⟨h1, _⟩
      grind [next1, alpha1, beta1, gamma1]
    · intro w' hP hNoB' hSF2'
      have hN' : alwaysStep (fun s t => next s t ∧ inv s ∧ inv t) id w' :=
        (alwaysStep_iff _ _ _).mpr fun n =>
          ((alwaysStep_iff _ _ _).mp hNoB' n).imp_left fun h => h.1
      have hpc2a : eventually (ofPred fun s => s.pc₂ = .a) w' := by
        rcases (hP 0).1.2 with ⟨_, _, hp2⟩ | ⟨_, _, hbg⟩ | ⟨_, hp2, _⟩
        · exact ⟨0, hp2⟩
        · exact pc2_to_a hN' (stl2 hSF2') 0 hbg
        · exact ⟨0, hp2⟩
      obtain ⟨m, hm⟩ := hpc2a
      refine ⟨m, ?_⟩
      rw [ofPred_drop] at hm ⊢
      have hPm := (always_ofPred_iff _ w').mp hP m
      rcases hPm.1.2 with ⟨hsem, _, _⟩ | ⟨_, _, hbg⟩ | ⟨_, _, hbg⟩
      · exact enabled_next1_of_pc₁ (Or.inl ⟨hPm.1.1, by omega⟩)
      · rcases hbg with h | h <;> rw [hm] at h <;> cases h
      · rcases hbg with h | h <;> rw [hPm.1.1] at h <;> cases h
  have hreach : eventually (ofPred fun s => s.pc₁ = .b ∧ inv s) w := by
    cases hpc : (w 0).pc₁ with
    | a => exact hab 0 ⟨hpc, hI 0⟩
    | b => exact ⟨0, ⟨hpc, hI 0⟩⟩
    | g => exact leadsTo_trans hga hab 0 ⟨hpc, hI 0⟩
  obtain ⟨k, hk⟩ := hreach
  refine ⟨k, inv1 ?_ hk (stl3.mpr hNoB k)⟩
  intro s t hs hst
  grind [stutterAct, next, next1, next2, alpha1, beta1, gamma1, alpha2, beta2, gamma2]

private theorem strongFair_incX {w : ωSequence State} (h : spec w) :
    strongFair toCounter (fun s t => Program1.incX (toCounter s) (toCounter t)) w := by
  have hI : always (ofPred inv) w := invariant h
  have hNI : alwaysStep (fun s t => next s t ∧ inv s ∧ inv t) id w := (inv2 hI).mp h.2.1
  have hF : always (fun w' => strongFair id next2 w' ∧ inv (w' 0)) w :=
    stl5.mpr ⟨always_strongFair_iff.mpr h.2.2.2, hI⟩
  refine sf2 (P := fun s => s.pc₁ = .b ∧ inv s) (B := beta1)
    (F := fun w' => strongFair id next2 w' ∧ inv (w' 0)) ?_ ?_ ?_ ?_ hNI h.2.2.1 hF
  · intro s t _ ⟨hβ, _⟩
    refine ⟨⟨hβ.2.2.1, hβ.2.2.2.1⟩, fun heq => ?_⟩
    have := congrArg Program1.State.x heq
    grind [toCounter, beta1]
  · intro s _ hs _ _ ⟨h1, _⟩
    grind [next1, alpha1, beta1, gamma1]
  · intro s hs _
    exact enabled_next1_of_pc₁ (Or.inr (Or.inl hs.1))
  · intro w' hNoB' hSF1' hF' _
    have hF'' := stl5.mp hF'
    exact pc1_to_b_of_no_beta1 hNoB' hSF1' (stl2 hF''.1) hF''.2

/-- Swap processes 1 and 2 in a Program 2 state to reuse the `incX` fairness proof by symmetry. -/
private def swap (s : State) : State := ⟨s.y, s.x, s.sem, s.pc₂, s.pc₁⟩

private theorem swap_swap (s : State) : swap (swap s) = s := rfl

private theorem next1_swap_iff (s t : State) : next1 (swap s) (swap t) ↔ next2 s t := by
  grind [next1, next2, alpha1, alpha2, beta1, beta2, gamma1, gamma2, swap]

private theorem next2_swap_iff (s t : State) : next2 (swap s) (swap t) ↔ next1 s t := by
  simpa only [swap_swap] using (next1_swap_iff (swap s) (swap t)).symm

private theorem strongFair_map_swap {A B : Action State} {w : ωSequence State}
    (hAB : ∀ s t, A s t ↔ B (swap s) (swap t)) (hSF : strongFair id A w) :
    strongFair id B (w.map swap) := by
  have hact : ∀ s t, angleAct A id s t ↔ angleAct B id (swap s) (swap t) := fun s t =>
    ⟨fun ⟨hA, hne⟩ => ⟨(hAB s t).mp hA, fun heq => hne (by
        simpa only [id_eq, swap_swap] using congrArg swap heq)⟩,
      fun ⟨hB, hne⟩ => ⟨(hAB s t).mpr hB, fun heq => hne (congrArg swap heq)⟩⟩
  have hen : ∀ s, enabled (angleAct A id) s ↔ enabled (angleAct B id) (swap s) := fun s =>
    ⟨fun ⟨t, ht⟩ => ⟨swap t, (hact s t).mp ht⟩,
      fun ⟨t, ht⟩ => ⟨swap t, (hact s (swap t)).mpr (by rwa [swap_swap])⟩⟩
  exact hSF.imp
    (fun h1 n => let ⟨m, hm⟩ := h1 n; ⟨m, by
      simp only [ωSequence.drop_drop, ofAction_drop] at hm
      simpa only [ωSequence.drop_drop, ofAction_drop, ωSequence.get_map] using (hact _ _).mp hm⟩)
    (fun ⟨k, hk⟩ => ⟨k, fun m => by
      have hkm := hk m
      simp only [ωSequence.drop_drop, ofPred_drop, ωSequence.get_map] at hkm ⊢
      exact fun he => hkm ((hen _).mpr he)⟩)

private theorem spec_swap {w : ωSequence State} (h : spec w) : spec (w.map swap) := by
  refine ⟨⟨h.1.2.1, h.1.1, h.1.2.2.2.1, h.1.2.2.1, h.1.2.2.2.2⟩, ?_,
    strongFair_map_swap (fun s t => (next1_swap_iff s t).symm) h.2.2.2,
    strongFair_map_swap (fun s t => (next2_swap_iff s t).symm) h.2.2.1⟩
  rw [alwaysStep_iff]
  intro n
  rcases (alwaysStep_iff _ _ _).mp h.2.1 n with (h1 | h2) | heq
  · exact Or.inl (Or.inr ((next2_swap_iff _ _).mpr h1))
  · exact Or.inl (Or.inl ((next1_swap_iff _ _).mpr h2))
  · exact Or.inr (congrArg swap heq)

/-- Program 2 implements Program 1: `Ψ ⇒ Φ` (Lamport 1994, §7.2). -/
theorem refines_program1 {w : ωSequence State} (h : spec w) :
    Program1.spec (w.map toCounter) := by
  refine ⟨⟨h.1.2.2.1, h.1.2.2.2.1⟩, ?_, ?_, ?_⟩
  · have hstep := (tla2 (P := fun _ => True) (Q := fun _ => True) (f := id) (g := toCounter)
      (B := fun s t => Program1.next (toCounter s) (toCounter t)) ?_ (fun _ => trivial) h.2.1).2
    · rw [alwaysStep_iff] at hstep ⊢
      intro n
      simpa only [ωSequence.get_map, id_eq] using hstep n
    · intro s t _ hst
      refine ⟨trivial, ?_⟩
      rcases hst with ((hα | hβ | hγ) | (hα | hβ | hγ)) | heq
      · exact Or.inr (Program1.State.ext hα.2.2.2.2.1 hα.2.2.2.2.2.1)
      · exact Or.inl (Or.inl ⟨hβ.2.2.1, hβ.2.2.2.1⟩)
      · exact Or.inr (Program1.State.ext hγ.2.2.2.1 hγ.2.2.2.2.1)
      · exact Or.inr (Program1.State.ext hα.2.2.2.2.1 hα.2.2.2.2.2.1)
      · exact Or.inl (Or.inr ⟨hβ.2.2.1, hβ.2.2.2.1⟩)
      · exact Or.inr (Program1.State.ext hγ.2.2.2.1 hγ.2.2.2.2.1)
      · exact Or.inr (congrArg toCounter heq)
  · have hSF := strongFair_incX h
    have hInf : always (eventually (ofAction (angleAct
        (fun s t => Program1.incX (toCounter s) (toCounter t)) toCounter))) w := by
      refine (strongFair_iff_always_eventually_enabled.mp hSF) fun n => ⟨0, ?_⟩
      rw [ωSequence.drop_drop, Nat.add_zero, ofPred_drop]
      refine ⟨⟨(w n).x + 1, (w n).y, (w n).sem, (w n).pc₁, (w n).pc₂⟩, ⟨rfl, rfl⟩, fun heq => ?_⟩
      have := congrArg Program1.State.x heq
      simp only [toCounter] at this; omega
    exact Or.inl fun n => let ⟨m, hm⟩ := hInf n; ⟨m, by
      simpa only [ωSequence.drop_drop, ofAction_drop, ωSequence.get_map, angleAct, id_eq] using hm⟩
  · have hSF := strongFair_incX (spec_swap h)
    have hInf : always (eventually (ofAction (angleAct
        (fun s t => Program1.incX (toCounter s) (toCounter t)) toCounter))) (w.map swap) := by
      refine (strongFair_iff_always_eventually_enabled.mp hSF) fun n => ⟨0, ?_⟩
      rw [ωSequence.drop_drop, Nat.add_zero, ofPred_drop]
      refine ⟨⟨((w.map swap) n).x + 1, ((w.map swap) n).y, ((w.map swap) n).sem,
        ((w.map swap) n).pc₁, ((w.map swap) n).pc₂⟩, ⟨rfl, rfl⟩, fun heq => ?_⟩
      have := congrArg Program1.State.x heq
      simp only [toCounter] at this; omega
    exact Or.inl fun n => let ⟨m, hm⟩ := hInf n; ⟨m, by
      simp only [ωSequence.drop_drop, ofAction_drop, ωSequence.get_map, angleAct, id_eq,
        toCounter, swap, Program1.incX, Program1.incY] at hm ⊢
      refine ⟨hm.1, fun heq => hm.2 (Program1.State.ext ?_ ?_)⟩
      · exact congrArg Program1.State.y heq
      · exact congrArg Program1.State.x heq⟩

/-- Liveness transfer by refinement: `Program2.spec w` implies `◇(n < x)` directly from
`refines_program1` and `Program1.x_unbounded`. -/
theorem x_unbounded {w : ωSequence State} (h : spec w) (n : ℕ) :
    eventually (ofPred fun s => n < s.x) w := by
  obtain ⟨m, hm⟩ := Program1.x_unbounded (refines_program1 h) n
  exact ⟨m, by simpa only [ofPred_drop, ωSequence.get_map, toCounter] using hm⟩

/-- Necessity of strong fairness in Program 2 (Lamport 1994, §7.1.2, pp. 25–26): there is a
behavior satisfying `Init_Ψ ∧ □[N]_w ∧ WF_w(N₁) ∧ WF_w(N₂)` in which process 2 loops forever and
process 1 never executes (`x = 0` always), violating `SF_w(N₁)` and `Program1.spec`. -/
theorem exists_wf_starving_behavior :
    ∃ w : ωSequence State,
      ofPred init w ∧ alwaysStep next id w ∧ weakFair id next1 w ∧ weakFair id next2 w ∧
      ¬ strongFair id next1 w ∧ (∀ n, (w n).x = 0) := by
  let wf : ℕ → State := fun n =>
    match n % 3 with
    | 0 => ⟨0, n / 3, 1, .a, .a⟩
    | 1 => ⟨0, n / 3, 0, .a, .b⟩
    | _ => ⟨0, n / 3 + 1, 0, .a, .g⟩
  let w : ωSequence State := ⟨wf⟩
  have hw : ∀ n, w n = wf n := fun _ => rfl
  have hmod : ∀ n, n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := fun n => by omega
  refine ⟨w, ⟨rfl, rfl, rfl, rfl, rfl⟩, (alwaysStep_iff _ _ _).mpr fun n => ?_, ?_, ?_, ?_, ?_⟩
  · rcases hmod n with h | h | h <;>
      grind [next, next1, next2, alpha2, beta2, gamma2]
  · refine Or.inr fun n => ⟨(4 - n % 3) % 3, ?_⟩
    rw [ωSequence.drop_drop, ofPred_drop]
    have hm1 : (n + (4 - n % 3) % 3) % 3 = 1 := by omega
    rintro ⟨t, h1, _⟩
    grind [next1, alpha1, beta1, gamma1]
  · refine Or.inl fun n => ⟨(3 - n % 3) % 3, ?_⟩
    rw [ωSequence.drop_drop, ofAction_drop]
    have hm0 : (n + (3 - n % 3) % 3) % 3 = 0 := by omega
    have hm1 : (n + (3 - n % 3) % 3 + 1) % 3 = 1 := by omega
    have hd : (n + (3 - n % 3) % 3 + 1) / 3 = (n + (3 - n % 3) % 3) / 3 := by omega
    grind [angleAct, next2, alpha2]
  · rintro (hInf | ⟨k, hk⟩)
    · obtain ⟨m, hm⟩ := hInf 0
      rw [ωSequence.drop_drop, ofAction_drop] at hm
      have hpc : ∀ j, (w j).pc₁ = .a := fun j => by
        rcases hmod j with h | h | h <;> simp only [hw, wf, h]
      grind [angleAct, next1, alpha1, beta1, gamma1]
    · have h := hk ((3 - k % 3) % 3)
      rw [ωSequence.drop_drop, ofPred_drop] at h
      have hm0 : (k + (3 - k % 3) % 3) % 3 = 0 := by omega
      exact h (enabled_next1_of_pc₁
        (Or.inl ⟨by simp only [hw, wf, hm0], by simp only [hw, wf, hm0]; omega⟩))
  · intro n
    rcases hmod n with h | h | h <;> simp only [hw, wf, h]

/-- Non-vacuity witness: alternating full 3-step cycles of process 1 and process 2 satisfy
`Program2.spec`. -/
theorem satisfiable : ∃ w, spec w := by
  let wf : ℕ → State := fun n =>
    match n % 6 with
    | 0 => ⟨n / 6, n / 6, 1, .a, .a⟩
    | 1 => ⟨n / 6, n / 6, 0, .b, .a⟩
    | 2 => ⟨n / 6 + 1, n / 6, 0, .g, .a⟩
    | 3 => ⟨n / 6 + 1, n / 6, 1, .a, .a⟩
    | 4 => ⟨n / 6 + 1, n / 6, 0, .a, .b⟩
    | _ => ⟨n / 6 + 1, n / 6 + 1, 0, .a, .g⟩
  let w : ωSequence State := ⟨wf⟩
  have hw : ∀ n, w n = wf n := fun _ => rfl
  have hmod : ∀ n, n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 :=
    fun n => by omega
  refine ⟨w, ⟨rfl, rfl, rfl, rfl, rfl⟩, (alwaysStep_iff _ _ _).mpr fun n => ?_, ?_, ?_⟩
  · rcases hmod n with h | h | h | h | h | h <;>
      grind [next, next1, next2, alpha1, beta1, gamma1, alpha2, beta2, gamma2]
  · refine Or.inl fun n => ⟨(6 - n % 6) % 6, ?_⟩
    rw [ωSequence.drop_drop, ofAction_drop]
    have hm0 : (n + (6 - n % 6) % 6) % 6 = 0 := by omega
    have hm1 : (n + (6 - n % 6) % 6 + 1) % 6 = 1 := by omega
    have hd : (n + (6 - n % 6) % 6 + 1) / 6 = (n + (6 - n % 6) % 6) / 6 := by omega
    grind [angleAct, next1, alpha1]
  · refine Or.inl fun n => ⟨(9 - n % 6) % 6, ?_⟩
    rw [ωSequence.drop_drop, ofAction_drop]
    have hm3 : (n + (9 - n % 6) % 6) % 6 = 3 := by omega
    have hm4 : (n + (9 - n % 6) % 6 + 1) % 6 = 4 := by omega
    have hd : (n + (9 - n % 6) % 6 + 1) / 6 = (n + (9 - n % 6) % 6) / 6 := by omega
    grind [angleAct, next2, alpha2]

end Program2

end Cslib.Logic.TLA
