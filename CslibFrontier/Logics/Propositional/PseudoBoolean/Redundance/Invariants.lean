/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance.RuleSoundness

/-!
# Step invariants for the VeriPB kernel checker

This module proves the per-step invariants of `Cslib.Logic.PL.VeriPB.stepTop` and
`Cslib.Logic.PL.VeriPB.runTop`:

* `Cslib.Logic.PL.VeriPB.Inv`: the core invariant (`sub`, `imp`, `chk`, `wit`, `ids`).
* `Cslib.Logic.PL.VeriPB.Mono`: monotonicity of numbering, bounds, `chk`, and logged projections.
* `Cslib.Logic.PL.VeriPB.OrdInv`: the order invariant (`orders`, `loaded`, `SatObjPo`).
* `Cslib.Logic.PL.VeriPB.stepTop_fwd` and `Cslib.Logic.PL.VeriPB.stepTop_back`: forward and
  backward transport of solutions across top-level steps.
* `Cslib.Logic.PL.VeriPB.logCount_runTop` and `Cslib.Logic.PL.VeriPB.runTop_induct`: log-count
  accounting and run-level induction.
-/

public section

namespace Cslib.Logic.PL

open PBConstr

namespace VeriPB

/-! ### The core invariant -/

/-- Every constraint of `F` holds under `assignOf ρ` when `ρ` solves `F.map normalize`. -/
theorem holds_of_solves_normalize {ρ : List (Literal ℕ)} {F : List PBConstr}
    (h : solves ρ (F.map normalize) = true) : ∀ c ∈ F, c.Holds (assignOf ρ) := fun c hc =>
  (holds_normalize _ c).1 (holds_of_solves h (List.mem_map_of_mem hc))

private theorem allHold_filter {σ : ℕ → Bool} {db : List (ℕ × PBConstr)}
    (h : AllHold σ db) (p : ℕ × PBConstr → Bool) : AllHold σ (db.filter p) := fun e he =>
  h e (List.mem_filter.1 he).1

/-- Satisfaction of a database transfers to any sublist/subset of entries. -/
theorem allHold_mono {σ : ℕ → Bool} {db db' : List (ℕ × PBConstr)}
    (hsub : ∀ e ∈ db', e ∈ db) (h : AllHold σ db) : AllHold σ db' := fun e he => h e (hsub e he)

theorem holds_of_allHold_initDb {σ : ℕ → Bool} {F : List PBConstr}
    (h : AllHold σ (initDb F)) : ∀ c ∈ F, c.Holds σ := by
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
  have hmem : (j + 1, F[j].normalize) ∈ initDb F :=
    List.mem_map.2 ⟨(F[j], j), List.mem_iff_getElem.2 ⟨j, by simpa using hj, by
      rw [List.getElem_zipIdx]
      simp⟩, rfl⟩
  exact (holds_normalize σ _).1 (h _ hmem)

/-- A step keeps every constraint of the database that it does not delete. -/
private theorem runStep_mem {db db' : List (ℕ × PBConstr)} {n n' : ℕ} {st : Step}
    (h : runStep db n st = some (db', n')) {e : ℕ × PBConstr} (he : e ∈ db)
    (hd : st.delIds.contains e.1 = false) : e ∈ db' :=
  (runStep_effect _ _ _ _ _ h).mem he fun _ hst => by simpa [hst, Step.delIds] using hd

/-- **The core invariant** of a state for the formula `F` and the input objective `obj`: CakePB's
`valid_conf`, the `chk` part of `check_csteps_correct`, and its `id_ok`. -/
structure Inv (F : List PBConstr) (obj : Option Objective) (s : State) : Prop where
  /-- The core set is part of the database. -/
  sub : ∀ e ∈ s.core, e ∈ s.db
  /-- In strengthening-to-core mode, the core set implies the database (§5.6). -/
  imp : s.tcb = true → ∀ τ, AllHold τ s.core → AllHold τ s.db
  /-- While no unchecked deletion has happened, every solution of the core set gives a solution
  of `F` whose input objective value is at most its current objective value: CakePB's backward
  `bimp_obj`. The projections are in the counting injections
  (`Cslib.Logic.PL.VeriPB.InjInv.bwd`). -/
  chk : s.chk = true → ∀ τ, AllHold τ s.core →
    ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ objValue obj σ ≤ objValue s.obj τ
  /-- The bound `bound` is at least the input objective value of a solution of `F`. -/
  wit : ∀ v ∈ s.bound, ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ objValue obj σ ≤ v
  /-- The numbers of the database, and so of the core set, are distinct and below `next`
  (CakePB's `id_ok`). -/
  ids : IdOk s.db s.next

theorem inv_init (F : List PBConstr) (obj : Option Objective) (pres : Option (List ℕ)) :
    Inv F obj (State.init F obj pres) where
  sub _ he := he
  imp h := by simp [State.init] at h
  chk _ τ hτ := ⟨τ, holds_of_allHold_initDb hτ, le_rfl⟩
  wit v hv := by simp [State.init] at hv
  ids := idOk_initDb F

/-- Every constraint of the core set with the number of `lookup s.core i` is that constraint,
given `s.core ⊆ s.db` and `IdOk s.db s.next`. -/
private theorem core_all_of_sub_ids {s : State} {i : ℕ} {c : PBConstr}
    (hsub : ∀ e ∈ s.core, e ∈ s.db) (hids : IdOk s.db s.next) (hc : lookup s.core i = some c) :
    s.core.all (fun e => e.1 != i || e.2 == c) = true := by
  unfold lookup at hc
  obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 hc
  have hi : e₀.1 = i := by simpa using List.find?_some he₀
  refine List.all_eq_true.2 fun e he => ?_
  by_cases hei : e.1 = i
  · have h₀ := hsub _ (List.mem_of_find?_eq_some he₀)
    rw [← hi] at hei
    rw [← Prod.mk.eta (p := e), hei] at he ⊢
    rw [← Prod.mk.eta (p := e₀)] at h₀
    simp [hids.eq_of_mem (hsub _ he) h₀]
  · simp [hei]

private theorem mem_lowerTo {d : Option ℤ} {u v : ℤ} (h : v ∈ lowerTo d u) : v = u ∨ v ∈ d := by
  cases d with
  | none =>
    simp only [lowerTo, Option.elim, Option.mem_def, Option.some.injEq] at h
    exact .inl h.symm
  | some e =>
    simp only [lowerTo, Option.elim, Option.mem_def, Option.some.injEq] at h
    rcases min_choice e u with hm | hm <;> rw [hm] at h
    · exact .inr (by simp [h])
    · exact .inl h.symm

/-- Logging a solution of the database keeps the invariant of `bound`. -/
private theorem wit_log {F : List PBConstr} {obj : Option Objective} {s : State}
    {ρ : List (Literal ℕ)} (hs : Inv F obj s) (hρ : solves ρ (s.db.map (·.2)) = true) :
    ∀ v ∈ (s.log F obj ρ).bound, ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ objValue obj σ ≤ v := by
  intro v hv
  simp only [State.log] at hv
  split at hv
  · rename_i hc
    rcases mem_lowerTo hv with rfl | h
    · obtain ⟨σ, hσ, hle⟩ := hs.chk hc _ fun e he =>
        holds_of_solves hρ (List.mem_map_of_mem (f := (·.2)) (hs.sub e he))
      exact ⟨σ, hσ, hle⟩
    · exact hs.wit v h
  · split at hv
    · rename_i _ hF
      rcases mem_lowerTo hv with rfl | h
      · exact ⟨_, holds_of_solves_normalize hF, le_rfl⟩
      · exact hs.wit v h
    · exact hs.wit v hv

/-- Logging a solution of the database keeps the core invariant. -/
private theorem inv_log {F : List PBConstr} {obj : Option Objective} {s : State}
    {ρ : List (Literal ℕ)} (hs : Inv F obj s) (hρ : solves ρ (s.db.map (·.2)) = true) :
    Inv F obj (s.log F obj ρ) :=
  ⟨hs.sub, hs.imp, hs.chk, wit_log hs hρ, hs.ids⟩

/-- Asserting an objective value keeps the core invariant: the improving constraint joins both the
core set and the database, and `bound` is unchanged. -/
private theorem inv_addCore {F : List PBConstr} {obj : Option Objective} {s : State}
    {c : PBConstr} (hs : Inv F obj s) : Inv F obj (s.addCore c) where
  sub e he := (List.mem_cons.1 he).elim (· ▸ List.mem_cons_self)
    fun he => List.mem_cons_of_mem _ (hs.sub e he)
  imp ht τ hτ := AllHold.cons hτ.head (hs.imp ht τ hτ.tail)
  chk hc τ hτ := hs.chk hc τ hτ.tail
  wit := hs.wit
  ids := hs.ids.cons le_rfl c

/-- Asserting an objective value keeps the core invariant. -/
private theorem inv_improve {F : List PBConstr} {obj : Option Objective} {s : State}
    {f : Objective} {v : ℤ} (hs : Inv F obj s) : Inv F obj (s.improve f v) :=
  have h := inv_addCore (c := (f.improving v).normalize) hs
  ⟨h.sub, h.imp, h.chk, h.wit, h.ids⟩

/-- The core set after a checked deletion of `i` gives back the whole core set once the deleted
constraint `c` holds. -/
private theorem allHold_core_of_filter {τ : ℕ → Bool} {core : List (ℕ × PBConstr)} {i : ℕ}
    {c : PBConstr} (hall : core.all (fun e => e.1 != i || e.2 == c) = true)
    (hr : AllHold τ (core.filter (·.1 != i))) (hc : c.Holds τ) : AllHold τ core := by
  intro e he
  by_cases hi : e.1 = i
  · have := List.all_eq_true.1 hall e he
    simp only [hi, bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
    exact this ▸ hc
  · exact hr e (List.mem_filter.2 ⟨he, by simpa using hi⟩)

private theorem allHold_filter_of_all_contains {τ : ℕ → Bool} {db core : List (ℕ × PBConstr)}
    {p : ℕ × PBConstr → Bool} (hd : db.all (core.contains ·) = true)
    (hτ : AllHold τ (core.filter p)) : AllHold τ (db.filter p) := fun e he => by
  rw [List.mem_filter] at he
  exact hτ e (List.mem_filter.2 ⟨List.contains_iff_mem.1 (List.all_eq_true.1 hd e he.1), he.2⟩)

private theorem allHold_addStrengthened_core {s : State} {m : ℕ} {c : PBConstr} {τ : ℕ → Bool}
    (h : AllHold τ (s.addStrengthened m c).core) : AllHold τ s.core := by
  simp only [State.addStrengthened] at h
  split at h
  · exact h.tail
  · exact h

/-- A checked deletion repairs a solution of the remaining core set into a solution of the full
core set, preserving the objective, loaded order and preserved projection. -/
private theorem delcChecked_repair_of_sub_ids {s : State}
    {i : ℕ} {ω : Witness} {items : List RedItem} {q : Option ℕ} {c : PBConstr} {n' : ℕ}
    (hsub : ∀ e ∈ s.core, e ∈ s.db) (hids : IdOk s.db s.next) (hord : ∀ L ∈ s.order, L.Good)
    (hc : lookup s.core i = some c)
    (hred : redCheckP s.pres s.obj s.order (s.core.filter (·.1 != i))
      (s.core.filter (·.1 != i)) s.next c ω items q = some n')
    {τ : ℕ → Bool} (hτ : AllHold τ (s.core.filter (·.1 != i))) :
    ∃ τ', (τ' = τ ∨ τ' = Witness.apply τ ω) ∧ AllHold τ' s.core ∧
      objValue s.obj τ' ≤ objValue s.obj τ ∧ (∀ L ∈ s.order, L.Le τ' τ) ∧
      ∀ P ∈ s.pres, proj P τ' = proj P τ := by
  obtain ⟨τ', hτ', hc', hall, hobj, hle, hp⟩ := redCheckP_sound hord hτ hτ hred
  exact ⟨τ', hτ', allHold_core_of_filter (core_all_of_sub_ids hsub hids hc) hall hc',
    hobj, hle, hp⟩

/-- Adding a constraint derived by `red` or `dom` keeps the core invariant: the core set stays in
the database, grows only with it, and so keeps fewer solutions. -/
private theorem inv_addStrengthened {F : List PBConstr} {obj : Option Objective} {s : State}
    (hs : Inv F obj s) {m : ℕ} (hm : s.next ≤ m) (c : PBConstr) :
    Inv F obj (s.addStrengthened m c) where
  sub e he := by
    simp only [State.addStrengthened] at he ⊢
    split at he
    · exact (List.mem_cons.1 he).elim (· ▸ List.mem_cons_self)
        fun he => List.mem_cons_of_mem _ (hs.sub e he)
    · exact List.mem_cons_of_mem _ (hs.sub e he)
  imp ht τ hτ := by
    have ht' : s.tcb = true := ht
    simp only [State.addStrengthened, ht', ↓reduceIte] at hτ ⊢
    exact AllHold.cons hτ.head (hs.imp ht' τ hτ.tail)
  chk hc τ hτ := hs.chk hc τ (allHold_addStrengthened_core hτ)
  wit := hs.wit
  ids := hs.ids.cons hm _

/-- Prove a property of a successful top-level step from the checks and state update
of each branch. -/
private theorem stepTop_cases {F : List PBConstr} {obj : Option Objective} {s s' : State}
    {t : TopStep} {P : TopStep → State → Prop} (h : stepTop F obj s t = some s')
    (step : ∀ st db' n', runStep s.db s.next st = some (db', n') →
      ¬((s.tcb || s.order.isSome) && s.core.any (fun e => st.delIds.contains e.1)) = true →
      P (.step st) { s with
        db := db', next := n',
        core := s.core.filter (fun e => !st.delIds.contains e.1),
        chk := s.chk && !s.core.any (fun e => st.delIds.contains e.1) })
    (red : ∀ c ω (sub : Option (List RedItem)) q n',
      redCheckP s.pres s.obj s.order s.db (if s.tcb then s.core else s.db) s.next c ω
        (sub.getD []) q = some n' →
      P (.red c ω sub q) (s.addStrengthened (if sub.isSome then n' else s.next) c))
    (sol : ∀ ρ, solves ρ (s.db.map (·.2)) = true → P (.sol ρ) (s.log F obj ρ))
    (soli : ∀ ρ f, s.obj = some f → (solves ρ (s.db.map (·.2)) && assigns ρ f) = true →
      P (.soli ρ) ((s.log F obj ρ).improve f (f.eval (assignOf ρ))))
    (deld : ∀ (ids : List ℕ), (decide ids.Nodup && ids.all (fun i => (lookup s.db i).isSome) &&
        !s.core.any (fun e => ids.contains e.1)) = true →
      P (.deld ids) { s with db := s.db.filter fun e => !ids.contains e.1 })
    (delc : ∀ (ids : List ℕ), (decide ids.Nodup && ids.all (fun i => s.core.any (·.1 == i)) &&
        (!s.tcb && s.order.isNone || s.db.all (s.core.contains ·))) = true →
      P (.delc ids) { s with
        db := s.db.filter (fun e => !ids.contains e.1),
        core := s.core.filter (fun e => !ids.contains e.1), chk := false })
    (delcChecked : ∀ i (ω : Witness) (sub : Option (List RedItem)) q c n',
      lookup s.core i = some c → (!s.tcb || ω.isEmpty && q.isSome) = true →
      redCheckP s.pres s.obj s.order (s.core.filter (·.1 != i))
        (s.core.filter (·.1 != i)) s.next c ω (sub.getD []) q = some n' →
      P (.delcChecked i ω sub q) { s with
        db := s.db.filter (·.1 != i),
        core := s.core.filter (·.1 != i), next := if sub.isSome then n' else s.next })
    (core : ∀ (ids : List ℕ), (!ids.isEmpty && ids.all (fun i => (lookup s.db i).isSome)) = true →
      P (.core ids) { s with
        core := s.db.filter (fun e => ids.contains e.1 && !s.core.contains e) ++ s.core })
    (strengthenToCoreOff : P (.strengthenToCore false) { s with tcb := false })
    (strengthenToCoreOn : P (.strengthenToCore true) { s with core := s.db, tcb := true })
    (obji : ∀ v f, s.obj = some f → P (.obji v) (s.improve f v))
    (obju : ∀ diff g (sub : Option (List RedItem)) f n', s.obj = some f →
      objuCheck s.core s.next f (if diff then f.add g else g) (sub.getD []) = some n' →
      P (.obju diff g sub) { s with obj := some (if diff then f.add g else g), next := n' })
    (solx : ∀ ρ S vars, s.pres = some vars → s.obj = none →
      (s.chk && !s.presChanged && shrunkOk ρ vars S && solves ρ (s.db.map (·.2)) &&
        assignsAll ρ (unshrunk vars S)) = true →
      P (.solx ρ S) { (s.log F obj ρ).addCore (exclusion (unshrunk vars S) ρ) with
        logged := cube vars S ρ :: s.logged })
    (defOrder : ∀ name (O : Order) sp w tp rp, O.defCheck sp w tp rp = true →
      P (.defOrder name O sp w tp rp) { s with orders := (name, O) :: s.orders })
    (loadOrder : ∀ name (z : List (Literal ℕ)) O, s.orders.lookup name = some O →
      (z.length == O.left.length && z.all (fun l => !O.aux.contains l.1)) = true →
      P (.loadOrder name z) { s with core := s.db, order := some ⟨O, z⟩, orderName := some name })
    (unloadOrder : P .unloadOrder { s with order := none, orderName := none })
    (presChange : ∀ add x c (sub : Option (List RedItem)) vars n', s.pres = some vars →
      presChangeCheck s.core s.next vars x c (sub.getD []) = some n' →
      P (.presChange add x c sub) { s with
        pres := some (if add then vars.insert x else vars.filter (· != x)), presChanged := true,
        next := n' })
    (dom : ∀ c ω (sub : Option (List RedItem)) q L n', s.order = some L →
      domCheck s.pres s.obj L s.db s.core s.next c ω (sub.getD []) q = some n' →
      P (.dom c ω sub q) (s.addStrengthened (if sub.isSome then n' else s.next) c))
    (unchanged : ∀ t, P t s) : P t s' := by
  revert h
  induction t using stepTop.fun_cases_unfolding F obj s <;> intro h <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst s'
  case case2 st db' n' hrun htouch => exact step st db' n' hrun htouch
  case case4 c ω sub q n' hred => exact red c ω sub q n' hred
  case case6 ρ hρ => exact sol ρ hρ
  case case8 ρ f hf hρ => exact soli ρ f hf hρ
  case case11 ids hok => exact deld ids hok
  case case13 ids hok => exact delc ids hok
  case case15 i ω sub q c hc hok n' hred => exact delcChecked i ω sub q c n' hc hok hred
  case case19 ids hok => exact core ids hok
  case case21 b =>
    cases b
    · exact strengthenToCoreOff
    · exact strengthenToCoreOn
  case case22 v f hf => exact obji v f hf
  case case24 diff g sub f hf n' hobj => exact obju diff g sub f n' hf hobj
  case case27 ρ S vars hobj hvars hok => exact solx ρ S vars hvars hobj hok
  case case30 name O sp w tp rp hchk => exact defOrder name O sp w tp rp hchk
  case case32 name z O hO hz => exact loadOrder name z O hO hz
  case case35 => exact unloadOrder
  case case40 add x c sub vars hvars n' hchk => exact presChange add x c sub vars n' hvars hchk
  case case47 c ω sub q L hL n' hdom => exact dom c ω sub q L n' hL hdom
  all_goals exact unchanged _

private theorem core_filter_delIds_eq_self {s : State} {st : Step}
    (h : (s.core.any fun e => st.delIds.contains e.1) = false) :
    s.core.filter (fun e => !st.delIds.contains e.1) = s.core :=
  List.filter_eq_self.2 fun e he => by
    simpa using List.any_eq_false.1 h e he

/-- Backward transport of solutions of the core set across a top-level step, requiring only
`s.core ⊆ s.db` and `IdOk s.db s.next` so both `stepTop_inv` and `stepTop_back` share it. -/
private theorem stepTop_back_of_sub_ids {F : List PBConstr} {obj : Option Objective}
    {s s' : State} {t : TopStep} (hsub : ∀ e ∈ s.core, e ∈ s.db) (hids : IdOk s.db s.next)
    (hord : ∀ L ∈ s.order, L.Good) (h : stepTop F obj s t = some s')
    (hc : s'.chk = true) {τ : ℕ → Bool} (hτ : AllHold τ s'.core) :
    s.chk = true ∧ ∃ τ₀, AllHold τ₀ s.core ∧ objValue s.obj τ₀ ≤ objValue s'.obj τ ∧
      ∀ P ∈ s.pres, proj P τ₀ = proj P τ := by
  revert hc hτ
  apply stepTop_cases h
  case step =>
    intro _ _ _ _ _ hc hτ
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact ⟨hc.1, τ, core_filter_delIds_eq_self hc.2 ▸ hτ, le_rfl, fun _ _ => rfl⟩
  case red | dom =>
    intros
    rename_i hc hτ
    exact ⟨hc, τ, allHold_addStrengthened_core hτ, le_rfl, fun _ _ => rfl⟩
  case soli | obji | solx =>
    intros
    rename_i hc hτ
    exact ⟨hc, τ, hτ.tail, le_rfl, fun _ _ => rfl⟩
  case delc =>
    intro _ _ hc _
    cases hc
  case delcChecked =>
    intro _ _ _ _ _ _ hc' _ hred hc hτ
    obtain ⟨τ', -, hall, hle, -, hp⟩ := delcChecked_repair_of_sub_ids hsub hids hord hc' hred hτ
    exact ⟨hc, τ', hall, hle, hp⟩
  case core =>
    intro _ _ hc hτ
    exact ⟨hc, τ, fun e he => hτ e (List.mem_append_right _ he), le_rfl, fun _ _ => rfl⟩
  case strengthenToCoreOn | loadOrder =>
    intros
    rename_i hc hτ
    exact ⟨hc, τ, allHold_mono hsub hτ, le_rfl, fun _ _ => rfl⟩
  case obju =>
    intro _ _ _ _ _ hf hobj hc hτ
    refine ⟨hc, τ, hτ, ?_, fun _ _ => rfl⟩
    simp only [hf, objValue]
    rw [objuCheck_sound hτ hobj]
  case sol | deld | defOrder | unloadOrder | presChange | strengthenToCoreOff | unchanged =>
    intros
    rename_i hc hτ
    exact ⟨hc, τ, hτ, le_rfl, fun _ _ => rfl⟩

/-- **A step gives back each solution of the core set**, the backward half of CakePB's
`check_cstep_correct`: while no unchecked deletion has happened, a solution of the core set after
the step comes from one before it, of no larger objective value and with the same projection to
the preserved set. A checked deletion repairs it with a witness that leaves the preserved set
alone. -/
theorem stepTop_back {F : List PBConstr} {obj : Option Objective} {s s' : State} {t : TopStep}
    (hinv : Inv F obj s) (hord : ∀ L ∈ s.order, L.Good) (h : stepTop F obj s t = some s')
    (hc : s'.chk = true) {τ : ℕ → Bool} (hτ : AllHold τ s'.core) :
    s.chk = true ∧ ∃ τ₀, AllHold τ₀ s.core ∧ objValue s.obj τ₀ ≤ objValue s'.obj τ ∧
      ∀ P ∈ s.pres, proj P τ₀ = proj P τ :=
  stepTop_back_of_sub_ids hinv.sub hinv.ids hord h hc hτ

/-- **Each step keeps the core invariant**, if the loaded order, if any, is good
(`Cslib.Logic.PL.VeriPB.OrdInv`): a `red` step or a checked deletion proved in `scope leq` relies on
its specification. -/
private theorem le_ite_of_le {b : Bool} {n n' : ℕ} (h : n ≤ n') : n ≤ if b then n' else n := by
  cases b <;> simp [h]

theorem stepTop_inv {F : List PBConstr} {obj : Option Objective} {s s' : State} {t : TopStep}
    (hs : Inv F obj s) (hord : ∀ L ∈ s.order, L.Good) (h : stepTop F obj s t = some s') :
    Inv F obj s' := by
  suffices hmain : (s'.chk = true → ∀ τ, AllHold τ s'.core →
      ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ objValue obj σ ≤ objValue s'.obj τ) → Inv F obj s' from
    hmain fun hc τ hτ =>
      let ⟨hc₀, τ₀, hτ₀, hle, _⟩ := stepTop_back_of_sub_ids hs.sub hs.ids hord h hc hτ
      let ⟨σ, hσ, hle'⟩ := hs.chk hc₀ τ₀ hτ₀
      ⟨σ, hσ, hle'.trans hle⟩
  apply stepTop_cases h
  case step =>
    intro st _ _ hrun htouch hchk
    refine ⟨fun e he => ?_, fun ht τ hτ => ?_, hchk, hs.wit, hs.ids.runStep hrun⟩
    · rw [List.mem_filter] at he
      exact runStep_mem hrun (hs.sub e he.1) (by simpa using he.2)
    · have ht' : s.tcb = true := ht
      have hnt : (s.core.any fun e => st.delIds.contains e.1) = false := by
        simpa [ht'] using htouch
      exact runStep_sound _ _ _ _ _ (hs.imp ht τ (core_filter_delIds_eq_self hnt ▸ hτ)) hrun
  case red =>
    intro c _ sub _ _ hred hchk
    exact { inv_addStrengthened hs (le_ite_of_le (b := sub.isSome) (redCheckP_le hred)) c with
      chk := hchk }
  case sol =>
    intro _ hρ hchk
    exact { inv_log hs hρ with chk := hchk }
  case soli =>
    intro ρ f _ hρ hchk
    exact { inv_improve (f := f) (v := f.eval (assignOf ρ))
      (inv_log hs (Bool.and_eq_true _ _ ▸ hρ).1) with chk := hchk }
  case deld =>
    intro _ hok hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    exact ⟨fun e he => List.mem_filter.2 ⟨hs.sub e he, by simpa using hok.2 e he⟩,
      fun ht τ hτ => allHold_filter (hs.imp ht τ hτ) _, hchk, hs.wit, hs.ids.filter _⟩
  case delc =>
    intro _ hok hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    exact ⟨fun e he => List.mem_filter.2 ⟨hs.sub e (List.mem_filter.1 he).1,
        (List.mem_filter.1 he).2⟩,
      fun ht τ hτ => hok.2.elim (fun hf => by simp [hf] at ht)
        fun hd => allHold_filter_of_all_contains hd hτ,
      hchk, hs.wit, hs.ids.filter _⟩
  case delcChecked =>
    intro i ω _ _ _ _ hc hok hred hchk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    refine ⟨fun e he => List.mem_filter.2 ⟨hs.sub e (List.mem_filter.1 he).1,
        (List.mem_filter.1 he).2⟩, fun ht τ hτ => ?_, hchk, hs.wit,
      (hs.ids.filter _).mono (le_ite_of_le (redCheckP_le hred))⟩
    have hω : ω = [] := hok.elim (fun hf => by simp [hf] at ht) fun hω => List.isEmpty_iff.1 hω.1
    obtain ⟨τ', hτ', hall, -⟩ := delcChecked_repair_of_sub_ids hs.sub hs.ids hord hc hred hτ
    have : τ' = τ := by rcases hτ' with rfl | rfl <;> simp [hω, Witness.apply_nil]
    exact allHold_filter (hs.imp ht τ (this ▸ hall)) _
  case core =>
    intro _ _ hchk
    exact ⟨fun e he => (List.mem_append.1 he).elim (fun h => (List.mem_filter.1 h).1) (hs.sub e),
      fun ht τ hτ => hs.imp ht τ fun e he => hτ e (List.mem_append_right _ he),
      hchk, hs.wit, hs.ids⟩
  case strengthenToCoreOff =>
    intro hchk
    exact ⟨hs.sub, (fun h => by cases h), hchk, hs.wit, hs.ids⟩
  case strengthenToCoreOn | loadOrder =>
    intros
    rename_i hchk
    exact ⟨fun _ he => he, fun _ _ hτ => hτ, hchk, hs.wit, hs.ids⟩
  case obji =>
    intro v f _ hchk
    exact { inv_improve (f := f) (v := v) hs with chk := hchk }
  case obju =>
    intro _ _ _ _ _ _ hobj hchk
    exact ⟨hs.sub, hs.imp, hchk, hs.wit, hs.ids.mono (objuCheck_le hobj)⟩
  case solx =>
    intro ρ S P _ _ hok hchk
    simp only [Bool.and_eq_true] at hok
    exact { inv_addCore (c := exclusion (unshrunk P S) ρ) (inv_log hs hok.1.2) with chk := hchk }
  case presChange =>
    intro _ _ _ _ _ _ _ hchk' hchk
    exact ⟨hs.sub, hs.imp, hchk, hs.wit, hs.ids.mono (presChangeCheck_le hchk')⟩
  case dom =>
    intro c _ sub _ _ _ _ hdom hchk
    exact { inv_addStrengthened hs (le_ite_of_le (b := sub.isSome) (domCheck_le hdom)) c with
      chk := hchk }
  case defOrder | unloadOrder | unchanged =>
    intros
    rename_i hchk
    exact ⟨hs.sub, hs.imp, hchk, hs.wit, hs.ids⟩

/-! ### Monotonicity -/

/-- **The monotonicity facts** from the state `s` to the state `s'`, for the input formula `F` and
the input objective `obj`, as in CakePB's `check_csteps_correct`: the numbering only advances,
the bounds `dbound` and `bound` only decrease, `chk` is never restored, and the logged projections
only grow; without `chk`, they are frozen, and `bound` takes only its old values and input
objective values of solutions of `F`. CakePB freezes `bound` without `chk`; this checker still
lowers it for a logged solution that solves `F` (`Cslib.Logic.PL.VeriPB.State.log`). -/
structure Mono (F : List PBConstr) (obj : Option Objective) (s s' : State) : Prop where
  /-- The numbering only advances. -/
  next : s.next ≤ s'.next
  /-- The bound `dbound` only decreases. -/
  dbound : ∀ v ∈ s.dbound, ∃ v' ∈ s'.dbound, v' ≤ v
  /-- The bound `bound` only decreases. -/
  bound : ∀ v ∈ s.bound, ∃ v' ∈ s'.bound, v' ≤ v
  /-- `chk` is never restored. -/
  chk : s'.chk = true → s.chk = true
  /-- The logged projections only grow. -/
  logged : s.logged <:+ s'.logged
  /-- Without `chk`, the logged projections are frozen. -/
  logged_eq : s.chk = false → s'.logged = s.logged
  /-- Without `chk`, `bound` takes only its old values and input objective values of solutions of
  `F`. -/
  bound_input : s.chk = false → ∀ v ∈ s'.bound,
    v ∈ s.bound ∨ ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ objValue obj σ = v

namespace Mono

variable {F : List PBConstr} {obj : Option Objective}

/-- No step at all. -/
theorem refl (s : State) : Mono F obj s s :=
  ⟨le_rfl, fun v hv => ⟨v, hv, le_rfl⟩, fun v hv => ⟨v, hv, le_rfl⟩, id, List.suffix_refl _,
    fun _ => rfl, fun _ _ hv => .inl hv⟩

/-- Steps in turn. -/
theorem trans {s₁ s₂ s₃ : State} (h₁ : Mono F obj s₁ s₂) (h₂ : Mono F obj s₂ s₃) :
    Mono F obj s₁ s₃ := by
  have hc : s₁.chk = false → s₂.chk = false := fun hc => Bool.eq_false_iff.2 fun h => by
    simpa [hc] using h₁.chk h
  refine ⟨h₁.next.trans h₂.next, fun v hv => ?_, fun v hv => ?_, h₁.chk ∘ h₂.chk,
    h₁.logged.trans h₂.logged, fun h => (h₂.logged_eq (hc h)).trans (h₁.logged_eq h),
    fun h v hv => (h₂.bound_input (hc h) v hv).elim (h₁.bound_input h v) .inr⟩
  · obtain ⟨v₂, hv₂, hle₂⟩ := h₁.dbound v hv
    obtain ⟨v₃, hv₃, hle₃⟩ := h₂.dbound v₂ hv₂
    exact ⟨v₃, hv₃, hle₃.trans hle₂⟩
  · obtain ⟨v₂, hv₂, hle₂⟩ := h₁.bound v hv
    obtain ⟨v₃, hv₃, hle₃⟩ := h₂.bound v₂ hv₂
    exact ⟨v₃, hv₃, hle₃.trans hle₂⟩

/-- A step that keeps the bounds and the logged projections, does not restore `chk`, and does not
go back in the numbering. -/
private theorem of_le {s s' : State} (hn : s.next ≤ s'.next) (hd : s'.dbound = s.dbound)
    (hb : s'.bound = s.bound) (hc : s'.chk = true → s.chk = true) (hl : s'.logged = s.logged) :
    Mono F obj s s' :=
  ⟨hn, fun v hv => ⟨v, hd ▸ hv, le_rfl⟩, fun v hv => ⟨v, hb ▸ hv, le_rfl⟩, hc,
    hl ▸ List.suffix_refl _, fun _ => hl, fun _ _ hv => .inl (hb ▸ hv)⟩

end Mono

/-- Lowering an optional bound keeps an existing upper bound on `w`. -/
theorem exists_mem_lowerTo {d : Option ℤ} {w : ℤ} (u : ℤ) (h : ∃ v ∈ d, v ≤ w) :
    ∃ v ∈ lowerTo d u, v ≤ w := by
  obtain ⟨v, hv, hw⟩ := h
  simp only [Option.mem_def] at hv
  subst hv
  exact ⟨_, rfl, (min_le_left _ _).trans hw⟩

/-- Logging a solution only lowers the bounds, and without `chk` lowers `bound` only to the input
objective value of a solution of `F`. -/
private theorem Mono.log {F : List PBConstr} {obj : Option Objective} {s : State}
    {ρ : List (Literal ℕ)} : Mono F obj s (s.log F obj ρ) := by
  refine ⟨le_rfl, fun v hv => exists_mem_lowerTo _ ⟨v, hv, le_rfl⟩, fun v hv => ?_, id,
    List.suffix_refl _, fun _ => rfl, fun hc v hv => ?_⟩
  · simp only [State.log]
    split
    · exact exists_mem_lowerTo _ ⟨v, hv, le_rfl⟩
    · split
      · exact exists_mem_lowerTo _ ⟨v, hv, le_rfl⟩
      · exact ⟨v, hv, le_rfl⟩
  · simp only [State.log, hc, Bool.false_eq_true, ↓reduceIte] at hv
    split at hv
    · rename_i hF
      rcases mem_lowerTo hv with rfl | hv
      · exact .inr ⟨_, holds_of_solves_normalize hF, rfl⟩
      · exact .inl hv
    · exact .inl hv

/-- Asserting an objective value only lowers `dbound`. -/
private theorem Mono.improve {F : List PBConstr} {obj : Option Objective} {s : State}
    {f : Objective} {v : ℤ} : Mono F obj s (s.improve f v) :=
  ⟨Nat.le_succ _, fun u hu => exists_mem_lowerTo _ ⟨u, hu, le_rfl⟩, fun u hu => ⟨u, hu, le_rfl⟩, id,
    List.suffix_refl _, fun _ => rfl, fun _ _ hu => .inl hu⟩

/-- **The monotonicity facts of a step** (`Cslib.Logic.PL.VeriPB.Mono`). -/
theorem stepTop_mono {F : List PBConstr} {obj : Option Objective} {s s' : State} {t : TopStep}
    (h : stepTop F obj s t = some s') : Mono F obj s s' := by
  apply stepTop_cases h
  case step =>
    intro _ _ _ hrun _
    exact .of_le (runStep_le _ _ _ _ _ hrun) rfl rfl (fun h => (Bool.and_eq_true _ _ ▸ h).1) rfl
  case red =>
    intro _ _ _ _ _ hred
    exact .of_le ((le_ite_of_le (redCheckP_le hred)).trans (Nat.le_succ _)) rfl rfl id rfl
  case sol =>
    intros
    exact .log
  case soli =>
    intros
    exact Mono.log.trans .improve
  case delc =>
    intros
    exact .of_le le_rfl rfl rfl (fun h => by cases h) rfl
  case delcChecked =>
    intro _ _ _ _ _ _ _ _ hred
    exact .of_le (le_ite_of_le (redCheckP_le hred)) rfl rfl id rfl
  case obji =>
    intros
    exact .improve
  case obju =>
    intro _ _ _ _ _ _ hobj
    exact .of_le (objuCheck_le hobj) rfl rfl id rfl
  case solx =>
    intro ρ S P _ _ hok
    simp only [Bool.and_eq_true] at hok
    have h₁ : Mono F obj s ((s.log F obj ρ).addCore (exclusion (unshrunk P S) ρ)) :=
      Mono.log.trans (.of_le (Nat.le_succ _) rfl rfl id rfl)
    exact { h₁ with
      logged := List.suffix_cons _ _
      logged_eq := fun hc => by simp [hc] at hok }
  case presChange =>
    intro _ _ _ _ _ _ _ hchk
    exact .of_le (presChangeCheck_le hchk) rfl rfl id rfl
  case dom =>
    intro _ _ _ _ _ _ _ hdom
    exact .of_le ((le_ite_of_le (domCheck_le hdom)).trans (Nat.le_succ _)) rfl rfl id rfl
  case deld | core | strengthenToCoreOff | strengthenToCoreOn | defOrder | loadOrder |
      unloadOrder | unchanged =>
    intros
    exact .of_le le_rfl rfl rfl id rfl

/-- **The monotonicity facts of a run** (`Cslib.Logic.PL.VeriPB.Mono`), as CakePB's
`check_csteps_correct` states them. -/
theorem runTop_mono {F : List PBConstr} {obj : Option Objective} :
    ∀ {s : State} {ts : List TopStep} {s' : State}, runTop F obj s ts = some s' → Mono F obj s s'
  | s, [], s', h => by
    simp only [runTop, Option.some.injEq] at h
    exact h ▸ .refl s
  | _, _ :: _, _, h => by
    rw [runTop_cons, Option.bind_eq_some_iff] at h
    obtain ⟨_, h₁, h⟩ := h
    exact (stepTop_mono h₁).trans (runTop_mono h)

/-! ### The order invariant -/

/-- **The order invariant** of a state: every defined order is good, and so is the loaded order,
if any, under which every solution of the core set gives a solution of the database below it in
the order, of no larger objective value, and with the same projection to the preserved set
(`Cslib.Logic.PL.VeriPB.SatObjPo`). This is the second conjunct of CakePB's `valid_conf`, which
CakePB asserts while no unchecked deletion has happened or an order is loaded. Here it is
asserted only while an order is loaded: without one, the forward step
(`Cslib.Logic.PL.VeriPB.stepTop_fwd`) needs no order, and the backward direction is in
`Cslib.Logic.PL.VeriPB.Inv.chk` and the counting injections. It justifies the goals of `dom`,
which cover only the core set. -/
structure OrdInv (s : State) : Prop where
  /-- Every defined order is good. -/
  orders : ∀ e ∈ s.orders, e.2.Good
  /-- The loaded order is good. -/
  loaded : ∀ L ∈ s.order, L.Good
  /-- CakePB's `sat_obj_po` from the core set to the database, under the loaded order. -/
  ord : ∀ L ∈ s.order, SatObjPo s.pres L s.obj s.core s.db

theorem ordInv_init (F : List PBConstr) (obj : Option Objective) (pres : Option (List ℕ)) :
    OrdInv (State.init F obj pres) where
  orders _ h := by simp [State.init] at h
  loaded _ h := by simp [State.init] at h
  ord _ h := by simp [State.init] at h

/-- A step that keeps the orders and transports `sat_obj_po` keeps the order invariant. -/
private theorem OrdInv.of_ord {s s' : State} (ho : OrdInv s) (horders : s'.orders = s.orders)
    (horder : s'.order = s.order)
    (hord : ∀ L ∈ s.order, L.Good → SatObjPo s.pres L s.obj s.core s.db →
      SatObjPo s'.pres L s'.obj s'.core s'.db) : OrdInv s' where
  orders e he := ho.orders e (horders ▸ he)
  loaded L hL := ho.loaded L (horder ▸ hL)
  ord L hL := hord L (horder ▸ hL) (ho.loaded L (horder ▸ hL)) (ho.ord L (horder ▸ hL))

private theorem SatObjPo.trans {pres : Option (List ℕ)} {L : LoadedOrder} {obj : Option Objective}
    {C D E : List (ℕ × PBConstr)} (hL : L.Good) (h₁ : SatObjPo pres L obj C D)
    (h₂ : SatObjPo pres L obj D E) : SatObjPo pres L obj C E := satObjPo_iff.2 fun τ hτ => by
  obtain ⟨τ₁, hτ₁, hle₁, hobj₁, hp₁⟩ := satObjPo_iff.1 h₁ τ hτ
  obtain ⟨τ₂, hτ₂, hle₂, hobj₂, hp₂⟩ := satObjPo_iff.1 h₂ τ₁ hτ₁
  exact ⟨τ₂, hτ₂, hL.le_trans hle₂ hle₁, hobj₂.trans hobj₁,
    fun P hP => (hp₂ P hP).trans (hp₁ P hP)⟩

/-- Adding a constraint to both the core set and the database keeps the order invariant whenever
the constraint transfers along `sat_obj_po`. Shared by `ordInv_improve` and `solx`. -/
private theorem OrdInv.of_addCore {s : State} {c : PBConstr} (ho : OrdInv s)
    (hc : ∀ τ τ', c.Holds τ → objValue s.obj τ' ≤ objValue s.obj τ →
      (∀ P ∈ s.pres, proj P τ' = proj P τ) → c.Holds τ') : OrdInv (s.addCore c) :=
  ho.of_ord rfl rfl fun _ _ _ hsat => satObjPo_iff.2 fun τ hτ => by
    obtain ⟨τ₁, h₁, hle₁, hobj₁, hp₁⟩ := satObjPo_iff.1 hsat τ hτ.tail
    exact ⟨τ₁, AllHold.cons (hc τ τ₁ hτ.head hobj₁ hp₁) h₁, hle₁, hobj₁, hp₁⟩

/-- Asserting a value of the objective keeps the order invariant: a solution of the database
below a solution of the core set has no larger value, so it satisfies the improving constraint
too. Shared by `soli` and `obji`. -/
private theorem ordInv_improve {s : State} {f : Objective} {v : ℤ} (ho : OrdInv s)
    (hf : s.obj = some f) : OrdInv (s.improve f v) :=
  have h := ho.of_addCore (c := (f.improving v).normalize) fun _ _ hi hobj _ => by
    simp only [holds_normalize, Objective.holds_improving] at hi ⊢
    simp only [hf, objValue] at hobj
    omega
  ⟨h.orders, h.loaded, h.ord⟩

/-- **The repair of `dom`**: under the order invariant, every solution of the core set gives a
solution of the database and the new constraint below it (`Cslib.Logic.PL.VeriPB.SatObjPo.dom`),
shared by the order invariant and the forward step. -/
private theorem dom_repair {F : List PBConstr} {obj : Option Objective} {s : State}
    {L : LoadedOrder} {c : PBConstr} {ω : Witness} {items : List RedItem} {q : Option ℕ}
    {n' : ℕ} (m : ℕ) (hinv : Inv F obj s) (hord : OrdInv s) (hL : s.order = some L)
    (hdom : domCheck s.pres s.obj L s.db s.core s.next c ω items q = some n') :
    SatObjPo s.pres L s.obj s.core ((m, c.normalize) :: s.db) :=
  SatObjPo.dom m (hord.loaded L hL) (hord.ord L hL) (presFree_of_domCheck hdom) fun _ hσ hc =>
    domCheck_sound (hord.loaded L hL) hσ (allHold_mono hinv.sub hσ) hc hdom

/-- A solution of the database survives a checked `red` step: the repaired valuation satisfies
the new constraint and the whole database, in strengthening-to-core mode by the core invariant,
below `τ` in the loaded order, without a larger objective value, and with the same projection to
the preserved set. Shared by `stepTop_ordInv` and `stepTop_fwd`. -/
private theorem red_repair {F : List PBConstr} {obj : Option Objective} {s : State}
    {c : PBConstr} {ω : Witness} {items : List RedItem} {q : Option ℕ} {n₁ : ℕ} (m : ℕ)
    {τ : ℕ → Bool} (hinv : Inv F obj s) (hord : ∀ L ∈ s.order, L.Good) (hτ : AllHold τ s.db)
    (h₁ : redCheckP s.pres s.obj s.order s.db (if s.tcb then s.core else s.db) s.next c ω items q =
      some n₁) :
    ∃ τ', AllHold τ' ((m, c.normalize) :: s.db) ∧ (∀ L ∈ s.order, L.Le τ' τ) ∧
      objValue s.obj τ' ≤ objValue s.obj τ ∧ ∀ P ∈ s.pres, proj P τ' = proj P τ := by
  have hgs : AllHold τ (if s.tcb then s.core else s.db) := by
    split
    · exact allHold_mono hinv.sub hτ
    · exact hτ
  obtain ⟨τ', -, hc', hτ', hobj, hle, hp⟩ := redCheckP_sound hord hτ hgs h₁
  refine ⟨τ', AllHold.cons ((holds_normalize _ _).2 hc') ?_, hle, hobj, hp⟩
  split at hτ'
  · rename_i ht
    exact hinv.imp ht τ' hτ'
  · exact hτ'

private theorem ordInv_loadOrder {s : State} {name : String} {z : List (Literal ℕ)} {O : Order}
    (ho : OrdInv s) (hO : s.orders.lookup name = some O)
    (hz : (z.length == O.left.length && z.all (fun l => !O.aux.contains l.1)) = true) :
    OrdInv { s with core := s.db, order := some ⟨O, z⟩, orderName := some name } := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hz
  have hL : LoadedOrder.Good ⟨O, z⟩ :=
    ⟨ho.orders (name, O) (by
        obtain ⟨_, _, he, -⟩ := List.lookup_eq_some_iff.1 hO
        simp [he]),
      hz.1, fun l hl => by simpa using hz.2 l hl⟩
  refine ⟨ho.orders, fun L hL' => ?_, fun L hL' => ?_⟩ <;>
    simp only [Option.mem_def, Option.some.injEq] at hL' <;> subst hL'
  · exact hL
  · exact SatObjPo.refl hL fun _ hτ => hτ

private theorem ordInv_presChange {F : List PBConstr} {obj : Option Objective} {s : State}
    {add : Bool} {x : ℕ} {c : PBConstr} {items : List RedItem} {P : List ℕ} {n' : ℕ}
    (hinv : Inv F obj s) (ho : OrdInv s) (hP : s.pres = some P)
    (hchk : presChangeCheck s.core s.next P x c items = some n') :
    OrdInv { s with
      pres := some (if add then P.insert x else P.filter (· != x)),
      presChanged := true, next := n' } := by
  refine ho.of_ord rfl rfl fun _ _ _ hsat => satObjPo_iff.2 fun τ hτ => ?_
  obtain ⟨τ', h₁, hle, hobj, hp⟩ := satObjPo_iff.1 hsat τ hτ
  refine ⟨τ', h₁, hle, hobj, fun P' hP' => ?_⟩
  rw [Option.mem_def, Option.some.injEq] at hP'
  subst hP'
  exact (proj_eq_iff_of_presChangeCheck hchk add (allHold_mono hinv.sub h₁) hτ).1
    (hp P (by simp [hP]))

/-- **Each step keeps the order invariant.** -/
theorem stepTop_ordInv {F : List PBConstr} {obj : Option Objective} {s s' : State} {t : TopStep}
    (hinv : Inv F obj s) (ho : OrdInv s) (h : stepTop F obj s t = some s') : OrdInv s' := by
  apply stepTop_cases h
  case step =>
    intro st _ _ hrun htouch
    refine ho.of_ord rfl rfl fun L hL hLg hsat => satObjPo_iff.2 fun τ hτ => ?_
    have hnt : (s.core.any fun e => st.delIds.contains e.1) = false := by
      simpa [Option.mem_def.1 hL] using htouch
    dsimp only at hτ ⊢
    rw [core_filter_delIds_eq_self hnt] at hτ
    exact satObjPo_iff.1
      (hsat.trans hLg (SatObjPo.refl hLg fun _ h₁ => runStep_sound _ _ _ _ _ h₁ hrun)) τ hτ
  case red =>
    intro c _ items _ n' hred
    refine ho.of_ord rfl rfl fun L hL hLg hsat => ?_
    simp only [State.addStrengthened]
    cases ht : s.tcb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hsat.trans hLg (satObjPo_iff.2 fun τ hτ => by
        obtain ⟨τ', h', hle, hobj, hp⟩ := red_repair _ hinv ho.loaded hτ hred
        exact ⟨τ', h', hle L hL, hobj, hp⟩)
    · simp only [↓reduceIte]
      exact SatObjPo.refl hLg fun τ hτ => AllHold.cons hτ.head (hinv.imp ht τ hτ.tail)
  case soli =>
    intro _ _ hf _
    exact ordInv_improve ⟨ho.orders, ho.loaded, ho.ord⟩ hf
  case deld =>
    intros
    exact ho.of_ord rfl rfl fun _ _ hLg hsat =>
      hsat.trans hLg (SatObjPo.refl hLg fun _ hτ => allHold_filter hτ _)
  case delc =>
    intro _ hok
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
    refine ho.of_ord rfl rfl fun L hL hLg _ => SatObjPo.refl hLg fun τ hτ =>
      hok.2.elim (fun hf => by
        rw [Option.mem_def.1 hL] at hf
        simp at hf) fun hd => allHold_filter_of_all_contains hd hτ
  case delcChecked =>
    intro _ _ _ _ _ _ hc _ hred
    refine ho.of_ord rfl rfl fun L hL hLg hsat =>
      (SatObjPo.trans hLg (satObjPo_iff.2 fun τ hτ => ?_) hsat).trans hLg
        (SatObjPo.refl hLg fun _ hτ => allHold_filter hτ _)
    obtain ⟨τ', -, hall, hobj, hle, hp⟩ :=
      delcChecked_repair_of_sub_ids hinv.sub hinv.ids ho.loaded hc hred hτ
    exact ⟨τ', hall, hle L hL, hobj, hp⟩
  case core =>
    intros
    exact ho.of_ord rfl rfl fun _ _ _ hsat => satObjPo_iff.2 fun τ hτ =>
      satObjPo_iff.1 hsat τ fun e he => hτ e (List.mem_append_right _ he)
  case strengthenToCoreOn =>
    exact ho.of_ord rfl rfl fun _ _ hLg _ => SatObjPo.refl hLg fun _ hτ => hτ
  case obji =>
    intro _ _ hf
    exact ordInv_improve ho hf
  case obju =>
    intro _ _ _ _ _ hf hobj
    refine ho.of_ord rfl rfl fun _ _ _ hsat => satObjPo_iff.2 fun τ hτ => ?_
    obtain ⟨τ₁, h₁, hle₁, hobj₁, hp₁⟩ := satObjPo_iff.1 hsat τ hτ
    refine ⟨τ₁, h₁, hle₁, ?_, hp₁⟩
    simp only [hf, objValue] at hobj₁ ⊢
    rwa [objuCheck_sound hτ hobj, objuCheck_sound (allHold_mono hinv.sub h₁) hobj]
  case solx =>
    intro ρ S P hP _ _
    have h := OrdInv.of_addCore (s := s.log F obj ρ) (c := exclusion (unshrunk P S) ρ)
      ⟨ho.orders, ho.loaded, ho.ord⟩ fun _ _ hex _ hp => by
      have hpu := proj_unshrunk_eq S (hp P (by simp [State.log, hP]))
      simp only [holds_exclusion] at hex ⊢
      rwa [hpu]
    exact ⟨h.orders, h.loaded, h.ord⟩
  case defOrder =>
    intro _ _ _ _ _ _ hchk
    exact ⟨fun e he => (List.mem_cons.1 he).elim (· ▸ Order.good_of_defCheck hchk) (ho.orders e),
      ho.loaded, ho.ord⟩
  case loadOrder =>
    intro _ _ _ hO hz
    exact ordInv_loadOrder ho hO hz
  case unloadOrder => exact ⟨ho.orders, fun _ h => by simp at h, fun _ h => by simp at h⟩
  case presChange =>
    intro _ _ _ _ _ _ hP hchk
    exact ordInv_presChange hinv ho hP hchk
  case dom =>
    intro _ _ _ _ _ _ hL hdom
    refine ho.of_ord rfl rfl fun L' hL' _ _ => satObjPo_iff.2 fun τ hτ => ?_
    rw [hL, Option.mem_def, Option.some.injEq] at hL'
    subst hL'
    exact satObjPo_iff.1 (dom_repair _ hinv ho hL hdom) τ (allHold_addStrengthened_core hτ)
  case sol | strengthenToCoreOff | unchanged =>
    intros
    exact ⟨ho.orders, ho.loaded, ho.ord⟩

/-- **The lower-bound invariant** for a value `w`: some solution of the database has objective at
most `w`, or the bound `dbound` is at most `w`. It is CakePB's `bimp_obj`, the existence half of
the forward counting injection (`Cslib.Logic.PL.VeriPB.InjInv.reaches`). -/
def Reaches (w : ℤ) (s : State) : Prop :=
  (∃ τ, AllHold τ s.db ∧ objValue s.obj τ ≤ w) ∨ ∃ d ∈ s.dbound, d ≤ w

theorem reaches_iff {w : ℤ} {s : State} :
    Reaches w s ↔ (∃ τ, AllHold τ s.db ∧ objValue s.obj τ ≤ w) ∨ ∃ d ∈ s.dbound, d ≤ w := by rfl

/-- Lowering `d` to `u` yields a bound at most `u`. -/
theorem lowerTo_le (d : Option ℤ) (u : ℤ) : ∃ v ∈ lowerTo d u, v ≤ u := by
  cases d
  · exact ⟨u, rfl, le_rfl⟩
  · exact ⟨_, rfl, min_le_right _ _⟩

/-- Asserting the value `u` of the current objective `f` keeps a solution of the database below
`u`, with the improving constraint, and otherwise `u`, the new bound `dbound`, is at most its
value. Shared by `soli` and `obji`. -/
private theorem fwd_improve {f : Objective} {u : ℤ} {s : State} (hf : s.obj = some f)
    {τ : ℕ → Bool} (hτ : AllHold τ s.db) :
    (∃ τ', AllHold τ' (s.improve f u).db ∧ objValue s.obj τ' ≤ objValue s.obj τ ∧
      ∀ P ∈ s.pres, proj P τ' = proj P τ) ∨ ∃ d ∈ (s.improve f u).dbound, d ≤ objValue s.obj τ := by
  by_cases hlt : f.eval τ < u
  · exact .inl ⟨τ, AllHold.cons ((holds_normalize _ _).2 ((Objective.holds_improving _ _ _).2 hlt))
      hτ, le_rfl, fun _ _ => rfl⟩
  · obtain ⟨v, hv, hle⟩ := lowerTo_le s.dbound u
    refine .inr ⟨v, hv, ?_⟩
    simp only [hf, objValue]
    omega

/-- **A step keeps or cuts off each solution of the database**, the forward half of CakePB's
`check_cstep_correct`: a solution `τ` of the database before the step gives one after it, of no
larger objective value and with the same projection to the preserved set; or the new bound
`dbound` is at most the value of `τ`, and then, without an objective, the step has logged a
subcube. The order invariant is needed for `dom`, whose repaired solution agrees with `τ` only on
the preserved set. -/
theorem stepTop_fwd {F : List PBConstr} {obj : Option Objective} {s s' : State} {t : TopStep}
    (hinv : Inv F obj s) (hord : OrdInv s) (h : stepTop F obj s t = some s') {τ : ℕ → Bool}
    (hτ : AllHold τ s.db) :
    (∃ τ', AllHold τ' s'.db ∧ objValue s'.obj τ' ≤ objValue s.obj τ ∧
      ∀ P ∈ s.pres, proj P τ' = proj P τ) ∨
    (∃ d ∈ s'.dbound, d ≤ objValue s.obj τ) ∧
      (s.obj = none → ∃ c, s'.logged = c :: s.logged) := by
  apply stepTop_cases h
  case step =>
    intro _ _ _ h₁ _
    exact .inl ⟨τ, runStep_sound _ _ _ _ _ hτ h₁, le_rfl, fun _ _ => rfl⟩
  case red =>
    intro _ _ _ _ _ h₁
    obtain ⟨τ', hτ', -, hle, hp⟩ := red_repair _ hinv hord.loaded hτ h₁
    exact .inl ⟨τ', hτ', hle, hp⟩
  case soli =>
    intro ρ f hf _
    exact (fwd_improve (s := s.log F obj ρ) (u := f.eval (assignOf ρ)) hf hτ).imp_right
      fun h' => ⟨h', fun h0 => by simp [hf] at h0⟩
  case obji =>
    intro u _ hf
    exact (fwd_improve (u := u) hf hτ).imp_right fun h' => ⟨h', fun h0 => by simp [hf] at h0⟩
  case obju =>
    intro _ _ _ _ _ hf hobj
    refine .inl ⟨τ, hτ, ?_, fun _ _ => rfl⟩
    simp only [hf, objValue]
    rw [objuCheck_sound (allHold_mono hinv.sub hτ) hobj]
  case solx =>
    intro ρ S Q _ hobj _
    by_cases hex : (exclusion (unshrunk Q S) ρ).Holds τ
    · exact .inl ⟨τ, AllHold.cons hex hτ, le_rfl, fun _ _ => rfl⟩
    · obtain ⟨v, hv, hle⟩ := lowerTo_le s.dbound (objValue s.obj (assignOf ρ))
      refine .inr ⟨⟨v, hv, ?_⟩, fun _ => ⟨_, rfl⟩⟩
      simpa only [hobj, objValue] using hle
  case dom =>
    intro _ _ _ _ _ _ hL hdom
    obtain ⟨τ', h', -, hle, hp'⟩ :=
      satObjPo_iff.1 (dom_repair _ hinv hord hL hdom) τ (allHold_mono hinv.sub hτ)
    exact .inl ⟨τ', h', hle, hp'⟩
  case deld | delc | delcChecked =>
    intros
    exact .inl ⟨τ, allHold_filter hτ _, le_rfl, fun _ _ => rfl⟩
  case sol | core | strengthenToCoreOff | strengthenToCoreOn | defOrder | loadOrder |
      unloadOrder | presChange | unchanged =>
    intros
    exact .inl ⟨τ, hτ, le_rfl, fun _ _ => rfl⟩

/-- What a step leaves alone, beyond the monotonicity facts (`Cslib.Logic.PL.VeriPB.Mono`): a
missing objective stays missing, only `solx` logs, and only `preserved_add` and `preserved_rm`
change the preserved set. -/
theorem stepTop_frame {F : List PBConstr} {obj : Option Objective} {s s' : State}
    {t : TopStep} (h : stepTop F obj s t = some s') :
    (s.obj = none → s'.obj = none) ∧ ((∃ ρ S, t = .solx ρ S) ∨ s'.logged = s.logged) ∧
      ((∃ add x c sub, t = .presChange add x c sub) ∨
        s'.pres = s.pres ∧ s'.presChanged = s.presChanged) := by
  apply stepTop_cases h
  case solx =>
    intro ρ S _ _ _ _
    exact ⟨id, .inl ⟨ρ, S, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  case presChange =>
    intro add x c sub _ _ _ _
    exact ⟨id, .inr rfl, .inl ⟨add, x, c, sub, rfl⟩⟩
  case obju =>
    intro _ _ _ _ _ hf _
    exact ⟨fun h0 => by simp [hf] at h0, .inr rfl, .inr ⟨rfl, rfl⟩⟩
  all_goals
    intros
    exact ⟨id, .inr rfl, .inr ⟨rfl, rfl⟩⟩

/-- **The count of a step**: `2 ^ k` for a `solx` with `k` distinct shrunk variables (so `1`
without shrunk variables), and `0` for every other step. -/
@[expose] def TopStep.count : TopStep → ℕ
  | .solx _ S => 2 ^ S.dedup.length
  | _ => 0

/-- **Each step adds its count** to the count of the log. -/
private theorem logCount_stepTop {F : List PBConstr} {obj : Option Objective} {s s' : State}
    {t : TopStep} (h : stepTop F obj s t = some s') :
    logCount s'.logged = logCount s.logged + t.count := by
  cases t
  case solx ρ S =>
    simp only [stepTop] at h
    split at h
    swap
    · cases h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨-, hsh⟩, -⟩, -⟩, rfl⟩ := h
    simp only [logCount, List.map_cons, List.sum_cons, cubeSize_cube hsh, TopStep.count,
      Nat.add_comm]
  all_goals
    rw [(stepTop_frame h).2.1.resolve_left (by rintro ⟨_, _, ⟨⟩⟩)]
    rfl

/-- **The count of a run** is the count of the log it starts from plus the counts of its steps:
`2 ^ k` for each `solx` with `k` distinct shrunk variables, and so, without shrunk variables, the
number of `solx` steps (`Cslib.Logic.PL.VeriPB.TopStep.count`). -/
theorem logCount_runTop {F : List PBConstr} {obj : Option Objective} :
    ∀ {s : State} {ss : List TopStep} {s' : State}, runTop F obj s ss = some s' →
      logCount s'.logged = logCount s.logged + (ss.map TopStep.count).sum
  | _, [], _, h => by
    simp only [runTop, Option.some.injEq] at h
    simp [h]
  | _, _ :: _, _, h => by
    rw [runTop_cons, Option.bind_eq_some_iff] at h
    obtain ⟨_, h₁, h⟩ := h
    rw [logCount_runTop h, logCount_stepTop h₁, List.map_cons, List.sum_cons]
    omega

/-- A property kept by every step is kept by the checker. -/
theorem runTop_induct {F : List PBConstr} {obj : Option Objective} {P : State → Prop}
    (hstep : ∀ s t s', P s → stepTop F obj s t = some s' → P s') :
    ∀ (s : State) (ss : List TopStep) (s' : State), P s → runTop F obj s ss = some s' → P s'
  | _, [], _, hs, h => by
    simp only [runTop, Option.some.injEq] at h
    exact h ▸ hs
  | s, t :: ss, s', hs, h => by
    rw [runTop_cons, Option.bind_eq_some_iff] at h
    obtain ⟨s₁, h₁, h⟩ := h
    exact runTop_induct hstep s₁ ss s' (hstep s t s₁ hs h₁) h

end VeriPB

end Cslib.Logic.PL

end
