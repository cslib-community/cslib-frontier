/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance.Invariants
import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Counting injections for the VeriPB kernel checker

This module establishes the forward and backward counting injections
(`Cslib.Logic.PL.VeriPB.InjInv`) preserved across every top-level step of the VeriPB kernel
checker, covering preserved-set changes (`preserved_add`/`preserved_rm`) and subcube logging
(`solx` with optional shrunk variables).

## Main results

* `Cslib.Logic.PL.VeriPB.InjInv`, `Cslib.Logic.PL.VeriPB.injInv_init`: the counting-injection
  invariant and its base case.
* `Cslib.Logic.PL.VeriPB.stepTop_injInv`: preservation of `InjInv` across every top-level step.
* `Cslib.Logic.PL.VeriPB.invariants_of_runTop`: combined run-level invariant (`Inv ∧ InjInv`).
* `Cslib.Logic.PL.VeriPB.InjInv.reaches`, `Cslib.Logic.PL.VeriPB.InjInv.exists_of_core`: lower-
  and upper-bound existence corollaries used by conclusion soundness.
-/

public section

namespace Cslib.Logic.PL

open PBConstr

namespace VeriPB

/-! ### The counting injections -/

/-- The solutions of the formula `F` of value at most `v` under the objective `obj`. -/
def solsLE (F : List PBConstr) (obj : Option Objective) (v : ℤ) : Set (ℕ → Bool) :=
  {σ | (∀ c ∈ F, c.Holds σ) ∧ objValue obj σ ≤ v}

theorem solsLE_def (F : List PBConstr) (obj : Option Objective) (v : ℤ) :
    solsLE F obj v = {σ | (∀ c ∈ F, c.Holds σ) ∧ objValue obj σ ≤ v} := by rfl

/-- **The forward target** of the state `s` for the bound `v`: the projections to the preserved
set of the solutions of the database of value at most `v`, and the indices of the logged
projections, below the count of the log (`Cslib.Logic.PL.VeriPB.logCount`), once `dbound` is at
most `v`. -/
def State.fwdTarget (s : State) (v : ℤ) : Set (List Bool ⊕ ℕ) :=
  Sum.inl '' (proj (s.pres.getD []) '' {τ | AllHold τ s.db ∧ objValue s.obj τ ≤ v}) ∪
    Sum.inr '' {k | k < logCount s.logged ∧ ∃ d ∈ s.dbound, d ≤ v}

theorem State.fwdTarget_def (s : State) (v : ℤ) :
    s.fwdTarget v =
      Sum.inl '' (proj (s.pres.getD []) '' {τ | AllHold τ s.db ∧ objValue s.obj τ ≤ v}) ∪
        Sum.inr '' {k | k < logCount s.logged ∧ ∃ d ∈ s.dbound, d ≤ v} := by rfl

/-- **The backward source** of the state `s` for the bound `v`: while no unchecked deletion has
happened, the projections to the preserved set of the solutions of the core set of value at most
`v`; and the indices of the logged projections, below the count of the log, of value `0` (they
are logged without an objective), if `0 ≤ v`. -/
def State.bwdSource (s : State) (v : ℤ) : Set (List Bool ⊕ ℕ) :=
  Sum.inl '' (proj (s.pres.getD []) ''
      {τ | s.chk = true ∧ AllHold τ s.core ∧ objValue s.obj τ ≤ v}) ∪
    Sum.inr '' {k | k < logCount s.logged ∧ 0 ≤ v}

theorem State.bwdSource_def (s : State) (v : ℤ) :
    s.bwdSource v =
      Sum.inl '' (proj (s.pres.getD []) ''
          {τ | s.chk = true ∧ AllHold τ s.core ∧ objValue s.obj τ ≤ v}) ∪
        Sum.inr '' {k | k < logCount s.logged ∧ 0 ≤ v} := by rfl

/-- **The counting injections** of a state for the formula `F`, the input objective `obj` and the
preserved set `pres`: CakePB's `bimp_pres_obj`, with the logged projections of its `bimp_pres`
(`check_cstep_correct`, `npbc_checkScript.sml`, CakeML commit `14856fcf`). For each bound `v`:
* forward, below `dbound` or without an objective, an injection from the projections to `pres` of
  the solutions of `F` of value at most `v` into the forward target
  (`Cslib.Logic.PL.VeriPB.State.fwdTarget`): the projections to the current preserved set of the
  solutions of the database of value at most `v`, and the logged projections;
* backward, an injection from the backward source (`Cslib.Logic.PL.VeriPB.State.bwdSource`), the
  projections of the solutions of the core set while no unchecked deletion has happened, and the
  logged projections, into the projections of the solutions of `F` of value at most `v`.

While the preserved set is unchanged, it is `pres`, and both injections are the identity on the
projections of solutions. A change of the preserved set maps projections to the old set to
projections to the new one, as `x ⇔ C` on the core set, with `C` over the variables kept. The
logged projections are counted by their indices, so that the counts are the count of the log: a
`solx` step with `k` distinct shrunk variables takes the next `2 ^ k` indices, one per projection
of its subcube.

The backward injection holds for every `v`, not only below `bound` as in CakePB, and without
`chk` it still bounds the number of logged projections. -/
structure InjInv (F : List PBConstr) (obj : Option Objective) (pres : Option (List ℕ))
    (s : State) : Prop where
  /-- While unchanged, the preserved set is `pres`. -/
  pres_eq : s.presChanged = false → s.pres = pres
  /-- There is a preserved set exactly when `pres` is one. -/
  pres_some : s.pres.isSome = pres.isSome
  /-- Without an input objective there is no current one. -/
  obj_none : obj = none → s.obj = none
  /-- The forward injection. -/
  fwd : ∀ v, ((∀ d ∈ s.dbound, v < d) ∨ obj = none) →
    ∃ f : List Bool → List Bool ⊕ ℕ, Set.InjOn f (proj (pres.getD []) '' solsLE F obj v) ∧
      Set.MapsTo f (proj (pres.getD []) '' solsLE F obj v) (s.fwdTarget v) ∧
      (s.presChanged = false →
        ∀ l ∈ proj (pres.getD []) '' solsLE F obj v, ∀ m, f l = .inl m → m = l)
  /-- The backward injection. -/
  bwd : ∀ v, ∃ g : List Bool ⊕ ℕ → List Bool, Set.InjOn g (s.bwdSource v) ∧
    Set.MapsTo g (s.bwdSource v) (proj (pres.getD []) '' solsLE F obj v) ∧
    (s.presChanged = false → ∀ m, .inl m ∈ s.bwdSource v → g (.inl m) = m)

private theorem injOn_sum_union {α β γ : Type*} {f : α ⊕ β → γ} {A : Set α} {B : Set β}
    (hAA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, f (.inl a₁) = f (.inl a₂) → a₁ = a₂)
    (hBB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, f (.inr b₁) = f (.inr b₂) → b₁ = b₂)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, f (.inl a) ≠ f (.inr b)) :
    Set.InjOn f (Sum.inl '' A ∪ Sum.inr '' B) := by
  rintro _ (⟨a₁, ha₁, rfl⟩ | ⟨b₁, hb₁, rfl⟩) _ (⟨a₂, ha₂, rfl⟩ | ⟨b₂, hb₂, rfl⟩) hab
  · exact congrArg _ (hAA a₁ ha₁ a₂ ha₂ hab)
  · exact absurd hab (hAB a₁ ha₁ b₂ hb₂)
  · exact absurd hab.symm (hAB a₂ ha₂ b₁ hb₁)
  · exact congrArg _ (hBB b₁ hb₁ b₂ hb₂ hab)

private theorem mapsTo_sum_union {α β γ : Type*} {f : α ⊕ β → γ} {A : Set α} {B : Set β}
    {T : Set γ} (hA : ∀ a ∈ A, f (.inl a) ∈ T) (hB : ∀ b ∈ B, f (.inr b) ∈ T) :
    Set.MapsTo f (Sum.inl '' A ∪ Sum.inr '' B) T := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
  · exact hA a ha
  · exact hB b hb

private theorem injOn_sumMap_id {α β γ : Type*} {φ : α → β} {A : Set α} {B : Set γ}
    (hφ : Set.InjOn φ A) : Set.InjOn (Sum.map φ id) (Sum.inl '' A ∪ Sum.inr '' B) :=
  injOn_sum_union (fun _ ha _ hb h => hφ ha hb (Sum.inl.inj h))
    (fun _ _ _ _ h => Sum.inr.inj h) (fun _ _ _ _ h => by cases h)

private theorem mapsTo_sumMap_id {α β γ : Type*} {φ : α → β} {A : Set α} {A' : Set β}
    {B : Set γ} (hφ : Set.MapsTo φ A A') :
    Set.MapsTo (Sum.map φ id) (Sum.inl '' A ∪ Sum.inr '' B) (Sum.inl '' A' ∪ Sum.inr '' B) :=
  mapsTo_sum_union (fun _ ha => .inl ⟨_, hφ ha, rfl⟩) (fun _ hb => .inr ⟨_, hb, rfl⟩)

private theorem dbound_lt_of_mono {d d' : Option ℤ} {obj : Option Objective} {v : ℤ}
    (hdb : ∀ x ∈ d, ∃ y ∈ d', y ≤ x) (hv : (∀ y ∈ d', v < y) ∨ obj = none) :
    (∀ x ∈ d, v < x) ∨ obj = none :=
  hv.imp_left fun hv x hx => by
    obtain ⟨y, hy, hle⟩ := hdb x hx
    exact (hv y hy).trans_le hle

theorem injInv_init (F : List PBConstr) (obj : Option Objective) (pres : Option (List ℕ)) :
    InjInv F obj pres (State.init F obj pres) where
  pres_eq _ := rfl
  pres_some := rfl
  obj_none h := h
  fwd v _ :=
    ⟨Sum.inl, Sum.inl_injective.injOn,
      fun _ ⟨σ, ⟨hσ, hv⟩, h⟩ => h ▸ .inl ⟨_, ⟨σ, ⟨allHold_initDb hσ, hv⟩, rfl⟩, rfl⟩,
      fun _ _ _ _ h => (Sum.inl_injective h).symm⟩
  bwd v :=
    ⟨Sum.elim id fun _ => [],
      injOn_sum_union (fun _ _ _ _ h => h)
        (fun _ ⟨hk, _⟩ => by simp [State.init, logCount] at hk)
        (fun _ _ _ ⟨hk, _⟩ => by simp [State.init, logCount] at hk),
      mapsTo_sum_union (fun _ ⟨τ, ⟨_, hτ, hv⟩, h⟩ => h ▸ ⟨τ, ⟨holds_of_allHold_initDb hτ, hv⟩, rfl⟩)
        (fun _ ⟨hk, _⟩ => by simp [State.init, logCount] at hk),
      fun _ _ _ => rfl⟩

/-- The projection to the preserved set of a state, as a list: the preserved set if there is one,
and no variable otherwise. -/
private theorem proj_getD {pres : Option (List ℕ)} {σ τ : ℕ → Bool}
    (h : ∀ P ∈ pres, proj P σ = proj P τ) : proj (pres.getD []) σ = proj (pres.getD []) τ := by
  cases pres with
  | none => simp [proj]
  | some P => exact h P rfl

/-- If the projections to `P` determine those to `Q` on `A`, some map on lists carries the one to
the other. -/
private theorem exists_proj_map {A : Set (ℕ → Bool)} {P Q : List ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ A, proj P a = proj P b → proj Q a = proj Q b) :
    ∃ φ : List Bool → List Bool, ∀ a ∈ A, φ (proj P a) = proj Q a := by
  classical
  refine ⟨fun l => if hl : ∃ a ∈ A, proj P a = l then proj Q hl.choose else l, fun a ha => ?_⟩
  dsimp only
  split
  · rename_i hl
    exact h _ hl.choose_spec.1 a ha hl.choose_spec.2
  · rename_i hl
    exact absurd ⟨a, ha, rfl⟩ hl

/-- **Projections that determine each other** are in bijection: if, on `A`, the projections to
`P` and to `Q` determine each other, some map carries the projections to `P` of `A` injectively
onto those to `Q`. -/
theorem exists_proj_injOn {A : Set (ℕ → Bool)} {P Q : List ℕ}
    (h : ∀ a ∈ A, ∀ b ∈ A, proj P a = proj P b ↔ proj Q a = proj Q b) :
    ∃ φ : List Bool → List Bool, Set.InjOn φ (proj P '' A) ∧
      Set.MapsTo φ (proj P '' A) (proj Q '' A) ∧ ∀ a ∈ A, φ (proj P a) = proj Q a := by
  obtain ⟨φ, hφ⟩ := exists_proj_map fun a ha b hb => (h a ha b hb).1
  refine ⟨φ, ?_, ?_, hφ⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hφ a ha, hφ b hb] at hab
    exact (h a ha b hb).2 hab
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, (hφ a ha).symm⟩

/-- A step that changes neither the log nor the preserved set keeps the counting injections:
the forward target only grows and the backward source only shrinks. -/
private theorem injInv_of_frame {F : List PBConstr} {obj : Option Objective}
    {pres : Option (List ℕ)} {s s' : State} (he : InjInv F obj pres s)
    (hdb : ∀ d ∈ s.dbound, ∃ d' ∈ s'.dbound, d' ≤ d) (hobj : s.obj = none → s'.obj = none)
    (hpres : s'.pres = s.pres) (hpc : s'.presChanged = s.presChanged)
    (hfwd : ∀ v, ((∀ d ∈ s'.dbound, v < d) ∨ obj = none) → s.fwdTarget v ⊆ s'.fwdTarget v)
    (hbwd : ∀ v, s'.bwdSource v ⊆ s.bwdSource v) : InjInv F obj pres s' where
  pres_eq h := hpres.trans (he.pres_eq (hpc ▸ h))
  pres_some := hpres ▸ he.pres_some
  obj_none h := hobj (he.obj_none h)
  fwd v hv := by
    obtain ⟨f, hinj, hmaps, hid⟩ := he.fwd v (dbound_lt_of_mono hdb hv)
    exact ⟨f, hinj, hmaps.mono_right (hfwd v hv), fun h => hid (hpc ▸ h)⟩
  bwd v := by
    obtain ⟨g, hinj, hmaps, hid⟩ := he.bwd v
    exact ⟨g, hinj.mono (hbwd v), hmaps.mono_left (hbwd v),
      fun h m hm => hid (hpc ▸ h) m (hbwd v hm)⟩

/-- The value of the variable `x` in a projection `l` to `P`. -/
private def valAt (P : List ℕ) (l : List Bool) (x : ℕ) : Bool := l.getD (P.idxOf x) false

private theorem valAt_proj {P : List ℕ} {x : ℕ} (hx : x ∈ P) (τ : ℕ → Bool) :
    valAt P (proj P τ) x = τ x := by
  rw [valAt, proj, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hx), List.getElem_idxOf]
  rfl

/-- **The projections of a subcube are numbered**: on the assignments that agree off the distinct
variables `H ⊆ P`, the projections to `P` are coded injectively below `2 ^ H.length`, and every
code below it is the projection of an assignment that agrees with `base` off `H`. -/
private theorem exists_cube_code (P H : List ℕ) (hH : H.Nodup) (hHP : ∀ x ∈ H, x ∈ P)
    (base : ℕ → Bool) :
    ∃ (enc : List Bool → ℕ) (dec : ℕ → ℕ → Bool),
      (∀ l, enc l < 2 ^ H.length) ∧
      (∀ a b : ℕ → Bool, (∀ x ∈ P, x ∉ H → a x = b x) →
        enc (proj P a) = enc (proj P b) → proj P a = proj P b) ∧
      (∀ i x, x ∉ H → dec i x = base x) ∧
      (∀ i < 2 ^ H.length, enc (proj P (dec i)) = i) := by
  classical
  -- The word of the values on `H`, numbered by `Cslib.BitString.equivFin`.
  let e := BitString.equivFin H.length
  let dec : ℕ → ℕ → Bool := fun i x =>
    if hx : x ∈ H then
      if hi : i < 2 ^ H.length then e.symm ⟨i, hi⟩ ⟨H.idxOf x, List.idxOf_lt_length_of_mem hx⟩
      else false
    else base x
  refine ⟨fun l => e fun j : Fin H.length => valAt P l H[j], dec, fun l => (e _).isLt, ?_,
    fun i x hx => by simp [dec, hx], ?_⟩
  · intro a b hab he
    have hw := e.injective (Fin.ext he)
    refine proj_eq_iff.2 fun x hx => ?_
    by_cases hxH : x ∈ H
    · simpa only [Fin.getElem_fin, List.getElem_idxOf, valAt_proj hx] using
        congrFun hw ⟨H.idxOf x, List.idxOf_lt_length_of_mem hxH⟩
    · exact hab x hx hxH
  · intro i hi
    have hw : (fun j : Fin H.length => valAt P (proj P (dec i)) H[j]) = e.symm ⟨i, hi⟩ :=
      funext fun j => by
        simp [dec, valAt_proj (hHP _ (List.getElem_mem j.isLt)), hi, hH.idxOf_getElem]
    simp only [hw, Equiv.apply_symm_apply]

/-- A change of the preserved set (`preserved_add`/`preserved_rm`) preserves the counting
injections by composing with the bijection between old and new projections. -/
private theorem injInv_presChange {F : List PBConstr} {obj : Option Objective}
    {pres : Option (List ℕ)} {s s' : State} {add : Bool} {x : ℕ} {c : PBConstr}
    {sub : Option (List RedItem)} (hinv : Inv F obj s) (he : InjInv F obj pres s)
    (h : stepTop F obj s (.presChange add x c sub) = some s') : InjInv F obj pres s' := by
  simp only [stepTop] at h
  split at h
  swap
  · cases h
  rename_i P hP
  split at h
  swap
  · cases h
  rename_i n' hchk
  simp only [Option.some.injEq] at h
  subst h
  have hiff := fun a ha b hb => proj_eq_iff_of_presChangeCheck hchk add (a := a) (b := b) ha hb
  have hP' : s.pres.getD [] = P := by
    rw [hP]
    rfl
  let s₁ := { s with
    pres := some (if add then P.insert x else P.filter (· != x)),
    presChanged := true, next := n' }
  refine ⟨fun h => by simp at h, by simpa [hP] using he.pres_some, he.obj_none,
    fun v hv => ?_, fun v => ?_⟩
  · obtain ⟨f, hinj, hmaps, -⟩ := he.fwd v hv
    obtain ⟨φ, hφi, hφm, -⟩ := exists_proj_injOn (A := {τ | AllHold τ s.db ∧
      objValue s.obj τ ≤ v}) fun a ha b hb =>
      hiff a (allHold_mono hinv.sub ha.1) b (allHold_mono hinv.sub hb.1)
    refine ⟨Sum.map φ id ∘ f, Set.InjOn.comp ?_ hinj hmaps, Set.MapsTo.comp ?_ hmaps,
      fun h => by simp at h⟩
    · rw [State.fwdTarget, hP']
      exact injOn_sumMap_id hφi
    · rw [State.fwdTarget, State.fwdTarget, hP']
      exact mapsTo_sumMap_id hφm
  · obtain ⟨g, hinj, hmaps, -⟩ := he.bwd v
    obtain ⟨ψ, hψi, hψm, -⟩ := exists_proj_injOn (A := {τ | s.chk = true ∧
      AllHold τ s.core ∧ objValue s.obj τ ≤ v}) fun a ha b hb =>
      (hiff a ha.2.1 b hb.2.1).symm
    have hsub : Set.MapsTo (Sum.map ψ id) (s₁.bwdSource v) (s.bwdSource v) := by
      rw [State.bwdSource, State.bwdSource, hP']
      exact mapsTo_sumMap_id hψm
    exact ⟨g ∘ Sum.map ψ id, hinj.comp (injOn_sumMap_id hψi) hsub, hmaps.comp hsub,
      fun h => by simp at h⟩

/-- Bijective numbering of the projections of a `solx` subcube `C` over `Q` with shrunk variables
`S` and base solution `ρ`. -/
private structure SubcubeCoding (Q S : List ℕ) (ρ : List (Literal ℕ)) where
  enc : List Bool → ℕ
  dec : ℕ → ℕ → Bool
  lt : ∀ l, enc l < 2 ^ S.dedup.length
  injC : ∀ a ∈ proj Q '' {τ | proj (unshrunk Q S) τ = proj (unshrunk Q S) (assignOf ρ)},
    ∀ b ∈ proj Q '' {τ | proj (unshrunk Q S) τ = proj (unshrunk Q S) (assignOf ρ)},
    enc a = enc b → a = b
  dec_mem : ∀ i, proj Q (dec i) ∈
    proj Q '' {τ | proj (unshrunk Q S) τ = proj (unshrunk Q S) (assignOf ρ)}
  dec_eval : ∀ i, ∀ l ∈ ρ, Literal.eval (dec i) l = true
  enc_dec : ∀ i < 2 ^ S.dedup.length, enc (proj Q (dec i)) = i

private theorem exists_subcube_coding {Q S : List ℕ} {ρ : List (Literal ℕ)} {cs : List PBConstr}
    (hsh : shrunkOk ρ Q S = true) (hsol : solves ρ cs = true) :
    Nonempty (SubcubeCoding Q S ρ) := by
  let H := S.dedup
  let U := unshrunk Q S
  have hHQ : ∀ x ∈ H, x ∈ Q := fun x hx => (shrunkOk_mem hsh (List.mem_dedup.1 hx)).1
  have hUH : ∀ x ∈ Q, x ∉ H → x ∈ U := fun x hx hxH =>
    List.mem_filter.2 ⟨hx, by simpa [H] using hxH⟩
  have hHU : ∀ x ∈ U, x ∉ H := fun x hx => by simpa [H] using (List.mem_filter.1 hx).2
  obtain ⟨enc, dec, henc, hinjc, hdec, hencdec⟩ :=
    exists_cube_code Q H (List.nodup_dedup S) hHQ (assignOf ρ)
  refine ⟨⟨enc, dec, henc, ?_, fun i => ⟨dec i, proj_eq_iff.2 fun x hx => hdec i x (hHU x hx), rfl⟩,
    fun i l hl => ?_, hencdec⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact hinjc a b (fun x hx hxH => (proj_eq_iff.1 ha x (hUH x hx hxH)).trans
      (proj_eq_iff.1 hb x (hUH x hx hxH)).symm) hab
  · have hlS : l.1 ∉ H := fun hlH => by
      obtain ⟨-, ht, hf⟩ := shrunkOk_mem hsh (List.mem_dedup.1 hlH)
      rcases l with ⟨v, _ | _⟩
      · exact hf hl
      · exact ht hl
    have := eval_assignOf_of_solves hsol l hl
    rw [Literal.eval] at this ⊢
    rwa [hdec i _ hlS]

/-- Logging a shrunk cube adds `2 ^ S.dedup.length` to the logged-solution count. -/
private theorem logCount_cons_cube {Q S : List ℕ} {ρ : List (Literal ℕ)}
    {L : List (List (Option Bool))} (hsh : shrunkOk ρ Q S = true) :
    logCount (cube Q S ρ :: L) = 2 ^ S.dedup.length + logCount L := by
  simp only [logCount, List.map_cons, List.sum_cons, cubeSize_cube hsh]

/-- Forward injection step for `solx`: projections in the newly logged subcube move into the next
`2 ^ k` log indices. -/
private theorem injInv_solx_fwd {F : List PBConstr} {obj : Option Objective}
    {pres : Option (List ℕ)} {s : State} {Q S : List ℕ} {ρ : List (Literal ℕ)}
    (he : InjInv F obj pres s) (hQ : s.pres = some Q) (hobj0 : s.obj = none)
    (hsh : shrunkOk ρ Q S = true) (code : SubcubeCoding Q S ρ)
    (v : ℤ)
    (hv : (∀ d ∈ ({ (s.log F obj ρ).addCore (exclusion (unshrunk Q S) ρ) with
        logged := cube Q S ρ :: s.logged }).dbound, v < d) ∨ obj = none) :
    let s₁ := { (s.log F obj ρ).addCore (exclusion (unshrunk Q S) ρ) with
      logged := cube Q S ρ :: s.logged }
    ∃ f : List Bool → List Bool ⊕ ℕ, Set.InjOn f (proj (pres.getD []) '' solsLE F obj v) ∧
      Set.MapsTo f (proj (pres.getD []) '' solsLE F obj v) (s₁.fwdTarget v) ∧
      (s₁.presChanged = false →
        ∀ l ∈ proj (pres.getD []) '' solsLE F obj v, ∀ m, f l = .inl m → m = l) := by
  classical
  let U := unshrunk Q S
  let s₁ := { (s.log F obj ρ).addCore (exclusion U ρ) with logged := cube Q S ρ :: s.logged }
  let C : Set (List Bool) := proj Q '' {τ | proj U τ = proj U (assignOf ρ)}
  have hP : s.pres.getD [] = Q := hQ ▸ rfl
  have hcount : logCount s₁.logged = 2 ^ S.dedup.length + logCount s.logged :=
    logCount_cons_cube hsh
  have hdb : ∀ d ∈ s.dbound, ∃ d' ∈ s₁.dbound, d' ≤ d := fun d hd =>
    exists_mem_lowerTo (objValue s.obj (assignOf ρ)) ⟨d, hd, le_rfl⟩
  obtain ⟨f, hinj, hmaps, hid⟩ := he.fwd v (dbound_lt_of_mono hdb hv)
  let g : List Bool ⊕ ℕ → List Bool ⊕ ℕ
    | .inl l => if l ∈ C then .inr (logCount s.logged + code.enc l) else .inl l
    | .inr k => .inr k
  have hgm : Set.MapsTo g (s.fwdTarget v) (s₁.fwdTarget v) :=
    mapsTo_sum_union
      (fun _ ⟨τ, ⟨hτ, hτv⟩, hl'⟩ => by
        subst hl'
        rw [hP]
        by_cases hl : proj Q τ ∈ C
        · simp only [g, hl, ↓reduceIte]
          obtain ⟨d', hd', hle⟩ := lowerTo_le s.dbound (objValue s.obj (assignOf ρ))
          exact .inr ⟨_, ⟨hcount.symm ▸ Nat.add_comm _ _ ▸ Nat.add_lt_add_right (code.lt _) _,
            d', hd', (by simpa [hobj0, objValue] using hle : d' ≤ 0).trans
              (by simpa [hobj0, objValue] using hτv)⟩, rfl⟩
        · simp only [g, hl, ↓reduceIte]
          exact .inl ⟨_, ⟨τ, ⟨AllHold.cons
            ((holds_exclusion _ _ _).2 fun he' => hl ⟨τ, he', rfl⟩) hτ, hτv⟩,
            congrArg (proj · τ) hP⟩, rfl⟩)
      (fun k ⟨hk, d, hd, hdv⟩ =>
        let ⟨d', hd', hle⟩ := hdb d hd
        .inr ⟨k, ⟨hcount.symm ▸ Nat.lt_add_left _ hk, d', hd', hle.trans hdv⟩, rfl⟩)
  have hgi : Set.InjOn g (s.fwdTarget v) :=
    injOn_sum_union
      (fun a _ b _ hab => by
        by_cases hla : a ∈ C <;> by_cases hlb : b ∈ C <;>
          simp only [g, hla, hlb, ↓reduceIte, Sum.inr.injEq, Sum.inl.injEq,
            reduceCtorEq, Nat.add_left_cancel_iff] at hab
        · exact code.injC a hla b hlb hab
        · exact hab)
      (fun _ _ _ _ hab => Sum.inr.inj hab)
      (fun a _ k ⟨hk, _⟩ hab => by
        by_cases hla : a ∈ C <;>
          simp only [g, hla, ↓reduceIte, Sum.inr.injEq, reduceCtorEq] at hab
        omega)
  refine ⟨g ∘ f, hgi.comp hinj hmaps, hgm.comp hmaps, fun hpc l hl m hm => ?_⟩
  rcases hfl : f l with a | k
  · rw [Function.comp_apply, hfl] at hm
    by_cases hla : a ∈ C <;> simp only [g, hla, ↓reduceIte, reduceCtorEq, Sum.inl.injEq] at hm
    exact hm ▸ hid hpc l hl a hfl
  · simp [Function.comp_apply, hfl, g] at hm

/-- Backward injection step for `solx`: the new `2 ^ k` log indices decode back into distinct
core-set solutions in the excluded subcube. -/
private theorem injInv_solx_bwd {F : List PBConstr} {obj : Option Objective}
    {pres : Option (List ℕ)} {s : State} {Q S : List ℕ} {ρ : List (Literal ℕ)}
    (hinv : Inv F obj s) (he : InjInv F obj pres s) (hQ : s.pres = some Q) (hobj0 : s.obj = none)
    (hchk : s.chk = true) (hpc0 : s.presChanged = false) (hsh : shrunkOk ρ Q S = true)
    (hsol : solves ρ (s.db.map (·.2)) = true) (code : SubcubeCoding Q S ρ) (v : ℤ) :
    let s₁ := { (s.log F obj ρ).addCore (exclusion (unshrunk Q S) ρ) with
      logged := cube Q S ρ :: s.logged }
    ∃ g : List Bool ⊕ ℕ → List Bool, Set.InjOn g (s₁.bwdSource v) ∧
      Set.MapsTo g (s₁.bwdSource v) (proj (pres.getD []) '' solsLE F obj v) ∧
      (s₁.presChanged = false → ∀ m, .inl m ∈ s₁.bwdSource v → g (.inl m) = m) := by
  dsimp only
  let U := unshrunk Q S
  let s₁ := { (s.log F obj ρ).addCore (exclusion U ρ) with logged := cube Q S ρ :: s.logged }
  have hP : s.pres.getD [] = Q := hQ ▸ rfl
  have hcount : logCount s₁.logged = 2 ^ S.dedup.length + logCount s.logged :=
    logCount_cons_cube hsh
  have hnotC : ∀ τ, (exclusion U ρ).Holds τ →
      proj Q τ ∉ (proj Q '' {τ' | proj U τ' = proj U (assignOf ρ)}) := fun τ hτ ⟨_, hτ', he⟩ =>
    (holds_exclusion _ _ _).1 hτ ((proj_unshrunk_eq S he.symm).trans hτ')
  obtain ⟨g, hinj, hmaps, hid⟩ := he.bwd v
  let h' : List Bool ⊕ ℕ → List Bool ⊕ ℕ
    | .inl m => .inl m
    | .inr k => if logCount s.logged ≤ k then .inl (proj Q (code.dec (k - logCount s.logged)))
      else .inr k
  have hm' : Set.MapsTo h' (s₁.bwdSource v) (s.bwdSource v) :=
    mapsTo_sum_union
      (fun _ ⟨τ, ⟨hc, hτ, hτv⟩, hl'⟩ => hl' ▸ .inl ⟨_, ⟨τ, ⟨hc, hτ.tail, hτv⟩, rfl⟩, rfl⟩)
      (fun k ⟨hk, h0⟩ => by
        by_cases hkl : logCount s.logged ≤ k
        · simp only [h', hkl, ↓reduceIte]
          exact .inl ⟨_, ⟨code.dec (k - logCount s.logged), ⟨hchk, fun e he =>
            holds_of_solves_of_eval hsol (code.dec_eval _)
              (List.mem_map_of_mem (f := (·.2)) (hinv.sub e he)),
            by simpa only [hobj0, objValue] using h0⟩, by rw [hP]⟩, rfl⟩
        · simp only [h', hkl, ↓reduceIte]
          exact .inr ⟨k, ⟨by omega, h0⟩, rfl⟩)
  have hi' : Set.InjOn h' (s₁.bwdSource v) :=
    injOn_sum_union
      (fun _ _ _ _ hab => Sum.inl.inj hab)
      (fun a ⟨ha, _⟩ b ⟨hb, _⟩ hab => by
        rw [hcount, Nat.add_comm] at ha hb
        by_cases ha' : logCount s.logged ≤ a <;> by_cases hb' : logCount s.logged ≤ b <;>
          simp only [h', ha', hb', ↓reduceIte, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hab
        · have := congrArg code.enc hab
          rw [code.enc_dec _ (Nat.sub_lt_left_of_lt_add ha' ha),
            code.enc_dec _ (Nat.sub_lt_left_of_lt_add hb' hb)] at this
          omega
        · exact hab)
      (fun _ ⟨τ, ⟨_, hτ, _⟩, hl'⟩ k _ hab => by
        subst hl'
        by_cases hk' : logCount s.logged ≤ k <;>
          simp only [h', hk', ↓reduceIte, Sum.inl.injEq, reduceCtorEq] at hab
        have hmem := code.dec_mem (k - logCount s.logged)
        change proj (s.pres.getD []) τ = _ at hab
        rw [hP] at hab
        exact hnotC τ hτ.head (hab ▸ hmem))
  exact ⟨g ∘ h', hinj.comp hi' hm', hmaps.comp hm', fun _ m hm => hid hpc0 m (hm' hm)⟩

/-- A `solx` step preserves the counting injections by moving the logged subcube from the
database solutions to the log indices. -/
private theorem injInv_solx {F : List PBConstr} {obj : Option Objective}
    {pres : Option (List ℕ)} {s s' : State} {ρ : List (Literal ℕ)} {S : List ℕ}
    (hinv : Inv F obj s) (he : InjInv F obj pres s)
    (h : stepTop F obj s (.solx ρ S) = some s') : InjInv F obj pres s' := by
  simp only [stepTop] at h
  split at h
  swap
  · cases h
  rename_i Q hQ hobj0
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hchk, hpc0⟩, hsh⟩, hsol⟩, -⟩, rfl⟩ := h
  obtain ⟨code⟩ := exists_subcube_coding hsh hsol
  exact ⟨he.pres_eq, he.pres_some, he.obj_none,
    injInv_solx_fwd he hQ hobj0 hsh code,
    injInv_solx_bwd hinv he hQ hobj0 hchk hpc0 hsh hsol code⟩

/-- **Each step keeps the counting injections**, CakePB's `bimp_pres_obj` part of
`check_csteps_correct`. A step other than `solx` and the changes of the preserved set keeps or
cuts off each solution of the database (`Cslib.Logic.PL.VeriPB.stepTop_fwd`) and gives back each
solution of the core set (`Cslib.Logic.PL.VeriPB.stepTop_back`), with the same projection; a cut
needs `dbound` at most the value, hence above the bound or an objective, and `dbound` only
decreases (`Cslib.Logic.PL.VeriPB.stepTop_mono`). `solx` cuts off exactly
the projections of the subcube it logs, which take the next `2 ^ k` indices for its `k` holes: a
later solution of the database differs from the subcube outside the holes, and every value of the
holes extends `ρ` to a solution of the core set. A change of the preserved set composes the
injections with the bijection between the old and the new projections
(`Cslib.Logic.PL.VeriPB.proj_eq_iff_of_presChangeCheck`). -/
theorem stepTop_injInv {F : List PBConstr} {obj : Option Objective} {pres : Option (List ℕ)}
    {s s' : State} {t : TopStep} (hinv : Inv F obj s) (hord : OrdInv s)
    (he : InjInv F obj pres s) (h : stepTop F obj s t = some s') : InjInv F obj pres s' := by
  have hdb := (stepTop_mono h).dbound
  obtain ⟨hobj, hlog, hpres⟩ := stepTop_frame h
  rcases hpres with ⟨add, x, c, sub, rfl⟩ | ⟨hpres, hpc⟩
  · exact injInv_presChange hinv he h
  rcases hlog with ⟨ρ, S, rfl⟩ | hlog
  · exact injInv_solx hinv he h
  refine injInv_of_frame he hdb hobj hpres hpc (fun v hv => ?_) fun v => ?_
  · rintro _ (⟨_, ⟨τ, ⟨hτ, hτv⟩, rfl⟩, rfl⟩ | ⟨k, ⟨hk, d, hd, hdv⟩, rfl⟩)
    · rcases stepTop_fwd hinv hord h hτ with ⟨τ', hτ', hle, hp⟩ | ⟨⟨d', hd', hle⟩, hcut⟩
      · exact .inl ⟨_, ⟨τ', ⟨hτ', hle.trans hτv⟩, hpres.symm ▸ proj_getD hp⟩, rfl⟩
      · rcases hv with hv | hv
        · exact absurd (hv d' hd') (not_lt.2 (hle.trans hτv))
        · obtain ⟨_, hP⟩ := hcut (he.obj_none hv)
          exact absurd (hlog ▸ hP) (List.cons_ne_self _ _).symm
    · obtain ⟨d', hd', hle⟩ := hdb d hd
      exact .inr ⟨k, ⟨hlog ▸ hk, d', hd', hle.trans hdv⟩, rfl⟩
  · rintro _ (⟨_, ⟨τ, ⟨hc, hτ, hτv⟩, rfl⟩, rfl⟩ | ⟨k, hk, rfl⟩)
    · obtain ⟨hc₀, τ₀, hτ₀, hle, hp⟩ := stepTop_back hinv hord.loaded h hc hτ
      exact .inl ⟨_, ⟨τ₀, ⟨hc₀, hτ₀, hle.trans hτv⟩, hpres.symm ▸ proj_getD hp⟩, rfl⟩
    · exact .inr ⟨k, hlog ▸ hk, rfl⟩

/-- **The invariants of a run.** The state after running the steps from the formula `F`, the
objective `obj` and the preserved set `pres` meets the core invariant and the counting
injections. -/
theorem invariants_of_runTop {F : List PBConstr} {obj : Option Objective}
    {pres : Option (List ℕ)} {ss : List TopStep} {s : State}
    (h : runTop F obj (State.init F obj pres) ss = some s) :
    Inv F obj s ∧ InjInv F obj pres s :=
  have hie := runTop_induct (P := fun s => Inv F obj s ∧ OrdInv s ∧ InjInv F obj pres s)
    (fun _ _ _ hs ht => ⟨stepTop_inv hs.1 hs.2.1.loaded ht, stepTop_ordInv hs.1 hs.2.1 ht,
      stepTop_injInv hs.1 hs.2.1 hs.2.2 ht⟩) _ _ s
    ⟨inv_init F obj pres, ordInv_init F obj pres, injInv_init F obj pres⟩ h
  ⟨hie.1, hie.2.2⟩

/-- A run without `preserved_add` and `preserved_rm` steps leaves the preserved set unchanged. -/
theorem presChanged_of_runTop {F : List PBConstr} {obj : Option Objective} :
    ∀ {s : State} {ss : List TopStep} {s' : State},
      (∀ t ∈ ss, ∀ add x c sub, t ≠ .presChange add x c sub) → s.presChanged = false →
      runTop F obj s ss = some s' → s'.presChanged = false
  | _, [], _, _, hs, h => by
    simp only [runTop, Option.some.injEq] at h
    exact h ▸ hs
  | _, _ :: _, _, hss, hs, h => by
    rw [runTop_cons, Option.bind_eq_some_iff] at h
    obtain ⟨_, h₁, h⟩ := h
    refine presChanged_of_runTop (fun t' ht' => hss t' (List.mem_cons_of_mem _ ht')) ?_ h
    rcases (stepTop_frame h₁).2.2 with ⟨add, x, c, sub, rfl⟩ | ⟨-, hpc⟩
    · exact absurd rfl (hss _ List.mem_cons_self add x c sub)
    · exact hpc ▸ hs

/-- **The lower-bound invariant from the forward injection**: for a solution `σ` of the formula,
some solution of the database has value at most that of `σ`, or `dbound` is at most it. -/
theorem InjInv.reaches {F : List PBConstr} {obj : Option Objective} {pres : Option (List ℕ)}
    {s : State} (he : InjInv F obj pres s) {σ : ℕ → Bool} (hσ : ∀ c ∈ F, c.Holds σ) :
    Reaches (objValue obj σ) s := by
  by_cases hd : ∃ d ∈ s.dbound, d ≤ objValue obj σ
  · exact reaches_iff.2 (.inr hd)
  push Not at hd
  obtain ⟨f, -, hmaps, -⟩ := he.fwd _ (.inl hd)
  rcases hmaps ⟨σ, ⟨hσ, le_rfl⟩, rfl⟩ with ⟨_, ⟨τ, hτ, -⟩, -⟩ | ⟨k, ⟨-, d, hd', hle⟩, -⟩
  · exact reaches_iff.2 (.inl ⟨τ, hτ⟩)
  · exact absurd (hd d hd') (not_lt.2 hle)

/-- **The backward existence from the backward injection**: while no unchecked deletion has
happened, every solution of the core set gives a solution of the formula of no larger value. -/
theorem InjInv.exists_of_core {F : List PBConstr} {obj : Option Objective}
    {pres : Option (List ℕ)} {s : State} (he : InjInv F obj pres s) (hc : s.chk = true)
    {τ : ℕ → Bool} (hτ : AllHold τ s.core) :
    ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ objValue obj σ ≤ objValue s.obj τ := by
  obtain ⟨g, -, hmaps, -⟩ := he.bwd (objValue s.obj τ)
  obtain ⟨σ, hσ, -⟩ := hmaps (.inl ⟨_, ⟨τ, ⟨hc, hτ, le_rfl⟩, rfl⟩, rfl⟩)
  exact ⟨σ, hσ⟩

end VeriPB

end Cslib.Logic.PL

end
