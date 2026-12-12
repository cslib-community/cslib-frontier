/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Propagate
import CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Invariant
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Propagation
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.AddCons
import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Sound.Backtrack

/-!
# Soundness of the propagation engine of the VeriPB elaborator

The elaborator (`Cslib.Logic.PL.VeriPB.Elab`) turns the hintless `rup C;` of the augmented format
into a hinted kernel step, with the hints its propagation engine finds
(`Cslib.Logic.PL.VeriPB.Elab.Engine.rupHints`). The kernel checks those hints when the step
reaches the kernel proof, but trimming drops the steps that nothing uses, and for those the
engine's verdict is all there is. This file proves the verdict sound: when the engine reports a
conflict for the negation of `C`, then `C` follows from the engine's constraints by reverse unit
propagation in the kernel's sense (`Cslib.Logic.PL.VeriPB.rup`), along some list of hints.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built e D`: the engine `e` is built from
  `Cslib.Logic.PL.VeriPB.Elab.Engine.new` by the engine's operations (`add`, `kill`, `rupHints`,
  `extend`), and `D` gives the kernel hint and the constraint of each engine index added and not
  deleted since.

## Main results

* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built.rupHints_sound`: if `rupHints neg` returns hints, then
  some list of hints takes the kernel's propagation (`Cslib.Logic.PL.VeriPB.rupHints`) from `neg`
  and a database holding the constraints of `D` under their hints to a conflict.
* `Cslib.Logic.PL.VeriPB.Elab.Engine.Built.rup_of_rupHints`: the same for `neg` the kernel's
  negation of `C`: `Cslib.Logic.PL.VeriPB.rup db C hs = true` for some `hs`.

The list of hints of these theorems is the reasons of the entries of the engine's trail, in trail
order, then the conflicting constraint (`Cslib.Logic.PL.VeriPB.rupHints_of_forces`). It need not be
the list `rupHints` returns, which keeps only the reasons the conflict needs; that the returned
list replays as well is not proved here.
-/

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr Sound

/-! ### Replaying a chain and adding constraints -/

/-- A chain of forced trail entries ending in a conflict gives hints that the kernel's
propagation replays to a conflict: the reasons of the entries in trail order, then the
conflicting constraint. -/
private theorem rup_of_chain {vars : Array ℕ} {G : ℕ → Option PBConstr} {a : Asg}
    {cons : Array CRec} {db : List (ℕ × PBConstr)} {neg : PBConstr}
    (hch : ChainFrom vars G 0 a)
    (hres : ∀ c pc, G c = some pc → resolve db neg cons[c]!.hint = some pc)
    {k : ℕ} {pc : PBConstr} (hk : G k = some pc)
    (hsl : VeriPB.slack (tlits vars a.trail a.trail.size) pc < 0) :
    ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  let xs : List (Hint × Literal ℕ) :=
    a.trail.toList.map fun ℓ => (cons[a.reason[ℓ / 2]!]!.hint, dec vars ℓ)
  refine ⟨xs.map (·.1) ++ [cons[k]!.hint], rupHints_of_forces xs [] [] (by simp) ?_ ?_⟩
  · intro j hj
    have hj' : j < a.trail.size := by simpa [xs] using hj
    obtain ⟨pc', hG', hF⟩ := chainFrom_iff.1 hch j hj' (Nat.zero_le _)
    refine ⟨pc', ?_, ?_⟩
    · simpa [xs] using hres _ _ hG'
    · have : (xs.take j).map (·.2) = tlits vars a.trail j := by
        simp [xs, tlits, List.map_take, Function.comp_def]
      simpa [this, xs] using hF
  · refine ⟨pc, hres _ _ hk, ?_⟩
    have : xs.map (·.2) = tlits vars a.trail a.trail.size := by
      simp [xs, tlits, Function.comp_def, List.take_of_length_le]
    simpa [this] using hsl

private theorem foldl_fst_add (l : List (ℕ × ℕ)) :
    ∀ n, l.foldl (fun t x => t + x.1) n = n + (l.map (·.1)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro n
    simp [ih]
    omega

/-- The total of the coefficients computed by `add`. -/
private theorem foldl_fst_eq {vars : Array ℕ} {ts : Array (ℕ × ℕ)} {c : PBConstr}
    (h : (ts.toList.map fun p => (p.1, dec vars p.2)).Perm (posTerms c)) :
    ts.foldl (fun t x => t + x.1) 0 = coeffSum c.terms := by
  have hp : (ts.toList.map (·.1)).Perm ((posTerms c).map (·.1)) := by
    simpa [List.map_map, Function.comp_def] using h.map (·.1)
  rw [← coeffSum_posTerms, ← Array.foldl_toList, foldl_fst_add, Nat.zero_add, coeffSum, hp.sum_nat]

private theorem getD_zero_le_foldl (ts : Array (ℕ × ℕ)) :
    ((ts[0]?.map (·.1)).getD 0) ≤ ts.foldl (fun t x => t + x.1) 0 := by
  rw [← Array.foldl_toList]
  cases ts with
  | mk l =>
    cases l with
    | nil => simp
    | cons x l => simp [foldl_fst_add]

/-- A state with a root level to be rebuilt or in conflict, marked so, keeps the invariant. -/
private theorem markDirty_spec {s : EState} {G : ℕ → Option PBConstr} (hs : SlackOk s G)
    (h : InvCore s G) (hd : (s.dirty || s.rootConflict.isSome) = true) :
    Inv s.markDirty G ∧ s.markDirty.cons = s.cons := by
  unfold EState.markDirty
  split
  · exact ⟨Inv.of_dirty { h with }
      (slackOk_iff.2 fun c pc hc hreg => slackOk_iff.1 hs c pc hc hreg) rfl, rfl⟩
  · rename_i hrc
    exact ⟨Inv.of_dirty h hs (by simpa [hrc] using hd), rfl⟩

/-- `addTail` preserves the invariant after `codes`, `pushCons`, and optional root insertion. -/
private theorem addTail_spec {s s₂ : EState} {G : ℕ → Option PBConstr} {ts : Array (ℕ × ℕ)}
    {c : PBConstr} {cl : Bool} {hh : Hint} {R : Array ℕ}
    (h : Inv s G) (hGi : G s.cons.size = none)
    (hcp : AddedCons s s₂ G ts c cl hh s.cons.size)
    (hRok : ∀ j ∈ R, j < s₂.cons.size ∧ (s₂.cons[j]!.clause = true ∨ 0 < s₂.cons[j]!.degree)) :
    let X : EState := { s₂ with roots := R }
    (X.addTail cl s.cons.size).2 = s.cons.size ∧
    Inv (X.addTail cl s.cons.size).1 (Function.update G s.cons.size (some c)) ∧
    (X.addTail cl s.cons.size).1.cons =
      s.cons.push (X.addTail cl s.cons.size).1.cons[s.cons.size]! ∧
    (X.addTail cl s.cons.size).1.cons[s.cons.size]!.hint = hh := by
  intro X
  unfold EState.addTail
  have hI₃ : InvCore X (Function.update G s.cons.size (some c)) := { hcp.core with roots := hRok }
  have hS₃ : SlackOkBut X (Function.update G s.cons.size (some c)) s.cons.size :=
    slackOkBut_iff.2 fun c pc hc hreg hne => slackOkBut_iff.1 hcp.slack_but c pc hc hreg hne
  have hGi' : Function.update G s.cons.size (some c) s.cons.size = some c := by simp
  have hrep := hcp.core.rep _ _ hGi'
  have fin : ∀ Z : EState, Inv Z (Function.update G s.cons.size (some c)) → Z.cons = s₂.cons →
      Inv Z (Function.update G s.cons.size (some c)) ∧
        Z.cons = s.cons.push Z.cons[s.cons.size]! ∧ Z.cons[s.cons.size]!.hint = hh :=
    fun Z hZ hc => ⟨hZ, hc ▸ hcp.cons_push, hc ▸ hcp.rec_fields.2.2⟩
  split
  · rename_i hdc
    cases cl <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    · rw [freshSlack_eq hI₃ (r := s₂.cons[s.cons.size]!) hcp.stored_perm hrep.lt hrep.degree]
      obtain ⟨h1, h2⟩ := markDirty_spec
        (hS₃.set hGi' (by
          rw [hcp.core.slack_size, hcp.cons_push]
          simp))
        { hI₃ with slack_size := (Array.size_set! _ _ _).trans hcp.core.slack_size } hdc
      exact fin _ h1 h2
    · have hcl' : s₂.cons[s.cons.size]!.clause = true := hcp.rec_fields.2.1
      obtain ⟨h1, h2⟩ := markDirty_spec (s := { X with watches := _ })
        (slackOk_iff.2 fun c pc hc hreg =>
          slackOk_iff.1 (hcp.slack_but.of_not_reg (reg_of_clause hcl')) c pc hc hreg)
        (hI₃.watch_new hGi' hcl' hcp.not_watched) hdc
      exact fin _ h1 h2
  · rename_i hdc
    have hd2 : s₂.dirty = false ∧ s₂.rootConflict = none := by simpa [X] using hdc
    have hds : s.dirty = false := hcp.static.2.1.symm.trans hd2.1
    have hp5 := propagateFresh_spec (s := X) hI₃ hS₃ hGi' hcp.stored_perm hcp.not_watched
    rcases hpf : X.propagateFresh s.cons.size with ⟨s₅, cf⟩
    rw [hpf] at hp5
    dsimp only at hp5 ⊢
    obtain ⟨hv5, hc5, -, -, hr5, -, hrc5⟩ := hp5.static_eq
    have hes : AsgExt s.asg s₅.asg := hcp.asg_ext.trans hp5.ext
    have hn₀ : s₂.asg.trail.size = s.asg.trail.size := congrArg Array.size hcp.trail_eq
    have hch := ChainFrom.extend_added h hds hGi (hv5 ▸ hcp.vars_pre) hes
      (by
        rw [← hn₀, hv5]
        exact hp5.chain)
    have hrr : ∀ k (hk : k < s₅.asg.trail.size), k < s₂.asg.trail.size →
        s₅.rootReason.get! s₅.asg.reason[s₅.asg.trail[k] / 2]! ≠ 0 := fun k hk hkn => by
      rw [hn₀] at hkn
      have htk : s₅.asg.trail[k] = s.asg.trail[k] := ext_getElem hes hkn
      obtain ⟨pc, hpc, -⟩ := chainFrom_iff.1 (h.chain hds) k hkn (Nat.zero_le _)
      have hlt' := (h.live_pos hpc).2
      rw [htk, (asgExt_iff.1 hes).2 _ (by simp), hr5, hcp.rr_old _ (by omega)]
      exact h.rr hds k hkn
    obtain ⟨⟨rr, hm⟩, -⟩ := markRootReasons_spec s₅ s₂.asg.trail.size
    refine ⟨rfl, fin _ (Inv.of_mark hp5.core hp5.slack hch hrr (fun k hk => ?_) _)
      (hm ▸ hc5)⟩
    split at hk
    · rw [hv5]
      exact conflOk_iff.1 hp5.confl k hk
    · rw [hm, hrc5, hd2.2] at hk
      cases hk

/-- **Adding a constraint** keeps the invariant, the constraint taking the next engine index. -/
private theorem add_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G) (c : PBConstr)
    (hh : Hint) :
    (s.add c hh).2 = s.cons.size ∧ Inv (s.add c hh).1 (Function.update G s.cons.size (some c)) ∧
    (s.add c hh).1.cons = s.cons.push (s.add c hh).1.cons[s.cons.size]! ∧
    (s.add c hh).1.cons[s.cons.size]!.hint = hh := by
  have hGi := h.toInvCore.none_of_size
  have hcp := codes_pushCons_spec h.toInvCore h.slack c
    (fun ts => ((ts.foldl (fun t x => t + x.1) 0 : ℕ) : ℤ) - c.degree)
    (fun ts => 2 ≤ ts.size && 0 < c.degree && ts.all (c.degree ≤ ·.1)) hh
    fun hperm hc => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.2, hc.1.1, by rw [foldl_fst_eq hperm]⟩
  unfold EState.add
  dsimp only
  rcases hcd : s.codes c with ⟨s₁, ts⟩
  rw [hcd] at hcp
  dsimp only at hcp
  rcases hpc : s₁.pushCons ts c.degree _ _ hh with ⟨s₂, i⟩
  rw [hpc] at hcp
  dsimp only at hcp
  have hi := hcp.idx
  subst hi
  generalize hX : (if _ = true then ({ s₂ with roots := s₂.roots.push s.cons.size } : EState)
    else s₂) = X
  obtain ⟨R, rfl, hRok⟩ : ∃ R, X = { s₂ with roots := R } ∧ ∀ j ∈ R, j < s₂.cons.size ∧
      (s₂.cons[j]!.clause = true ∨ 0 < s₂.cons[j]!.degree) := by
    subst hX
    split
    · rename_i hcond
      refine ⟨_, rfl, fun j hj => ?_⟩
      rcases Array.mem_push.1 hj with hj | rfl
      · exact hcp.core.roots j hj
      · refine ⟨by
          rw [hcp.cons_push]
          simp, ?_⟩
        rw [hcp.rec_fields.1]
        by_cases hd : 0 < c.degree
        · exact Or.inr hd
        · have := getD_zero_le_foldl ts
          rcases (by simpa using hcond : _ ∨ _) with h' | h' <;> omega
    · exact ⟨s₂.roots, rfl, hcp.core.roots⟩
  exact addTail_spec h hGi hcp hRok

/-! ### `rupHints`, `extend`, and initial engine state -/

/-- **The hints of `rup`** keep the invariant, and a reported conflict is a real one. -/
private theorem rupHints_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G)
    (neg : PBConstr) :
    Inv (s.rupHints neg).1 G ∧ (s.rupHints neg).1.cons = s.cons ∧
    ∀ {db : List (ℕ × PBConstr)},
      (∀ c pc, G c = some pc → resolve db neg s.cons[c]!.hint = some pc) →
      (s.rupHints neg).2.isSome = true → ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  have h1 := rebuilt_spec h
  unfold EState.rupHints
  simp only [Id.run]
  generalize (if s.dirty = true then s.rebuild else s) = s₁ at h1 ⊢
  obtain ⟨h₁, hc₁, hd₁⟩ := h1
  rw [← hc₁]
  split
  · rename_i k hk
    obtain ⟨seen, hseen⟩ := s₁.analyze_fst k
    refine ⟨hseen.symm ▸ { h₁ with
        slack := slackOk_iff.2 fun c pc hc hreg => slackOk_iff.1 h₁.slack c pc hc hreg },
      congrArg (·.cons) hseen, fun hres _ => ?_⟩
    obtain ⟨pc, hpc, hsl⟩ := conflOk_iff.1 (h₁.conflict hd₁) k hk
    exact rup_of_chain (h₁.chain hd₁) hres hpc hsl
  · rename_i hk
    have hGi := h₁.toInvCore.none_of_size
    have hcp := codes_pushCons_spec h₁.toInvCore h₁.slack neg (fun _ => 0) (fun _ => false) .neg
      (by simp)
    rcases hcd : s₁.codes neg with ⟨s₂, ts⟩
    rcases hpc : s₂.pushCons ts neg.degree 0 false .neg with ⟨s₃, i⟩
    simp only [hcd, hpc] at hcp
    have hi := hcp.idx
    subst hi
    obtain ⟨ho3, -, hrl3, hrc3⟩ := hcp.static
    have hGi' : Function.update G s₁.cons.size (some neg) s₁.cons.size = some neg := by simp
    have hp5 := propagateFresh_spec hcp.core hcp.slack_but hGi' hcp.stored_perm hcp.not_watched
    rcases hpf : s₃.propagateFresh s₁.cons.size with ⟨s₅, cf⟩
    simp only [hpf] at hp5 ⊢
    obtain ⟨hv5, hc5, -, ho5, hr5, hrl5, hrc5⟩ := hp5.static_eq
    have hrem : ∀ (seen' : ByteArray) (res : Option (Array Hint)),
        Inv (({ s₅ with seen := seen' }.backtrack s₁.rootLen).removeTail ts neg.degree
            s₁.cons.size s₃.cons[s₁.cons.size]!.start res).1 G ∧
          (({ s₅ with seen := seen' }.backtrack s₁.rootLen).removeTail ts neg.degree
            s₁.cons.size s₃.cons[s₁.cons.size]!.start res).1.cons = s₁.cons := fun seen' res =>
      removal_spec (neg := neg) (res := res) (start := s₃.cons[s₁.cons.size]!.start) h₁ hd₁ hGi
        { hp5.core with } (slackOk_iff.2 fun c pc hc hreg => slackOk_iff.1 hp5.slack c pc hc hreg)
        (hcp.asg_ext.trans hp5.ext) (hv5 ▸ hcp.vars_pre) (hc5 ▸ hcp.cons_push)
        (hc5 ▸ hcp.rec_fields.2.1) (congrArg (fun a => a[s₁.cons.size]!.start) hc5)
        (fun j hj => (congrArg (·.get! j) hr5).trans (hcp.rr_old j hj))
        (hrl5.trans hrl3) (hrc5.trans hrc3) (ho5.trans ho3) (hcp.occ_split rfl hp5.occ)
        (fun p hp => (hp5.core.occ_size.trans (congrArg (fun a => 2 * a.size) hv5)).symm ▸
          hcp.terms_lt p hp)
    cases cf with
    | some k =>
      obtain ⟨seen, hseen⟩ := s₅.analyze_fst k
      simp only [hseen]
      refine ⟨(hrem seen _).1, (hrem seen _).2, fun hres _ => ?_⟩
      obtain ⟨pc, hpc, hsl⟩ := conflOk_iff.1 hp5.confl k rfl
      have hch := ChainFrom.extend_added h₁ hd₁ hGi (hv5 ▸ hcp.vars_pre)
        (hcp.asg_ext.trans hp5.ext) (congrArg Array.size hcp.trail_eq ▸ hv5 ▸ hp5.chain)
      refine rup_of_chain (cons := s₅.cons) hch (fun c pc' hc => ?_) hpc (hv5 ▸ hsl)
      rw [hc5]
      by_cases hci : c = s₁.cons.size
      · subst hci
        simp only [hGi', Option.some.injEq] at hc
        exact hcp.rec_fields.2.2.symm ▸ hc ▸ rfl
      · have hG : G c = some pc' := by simpa [Function.update, hci] using hc
        have hlt := (h₁.live_pos hG).2
        rw [hcp.cons_push,
          getElem!_pos _ c (by simpa [Array.size_push] using Nat.lt_succ_of_lt hlt),
          Array.getElem_push_lt hlt, ← getElem!_pos _ c hlt]
        exact hres c pc' hG
    | none =>
      exact ⟨(hrem s₅.seen none).1, (hrem s₅.seen none).2,
        fun _ hs => by simp [pure, removeTail_snd] at hs⟩

/-- **Extending an assignment** keeps the invariant. -/
private theorem extend_spec {s : EState} {G : ℕ → Option PBConstr} (h : Inv s G)
    (ls : List (Literal ℕ)) :
    Inv (s.extend ls).1 G ∧ (s.extend ls).1.cons = s.cons := by
  have h1 := rebuilt_spec h
  unfold EState.extend
  simp only [Id.run]
  generalize (if s.dirty = true then s.rebuild else s) = s₁ at h1 ⊢
  obtain ⟨h₁, hc₁, hd₁⟩ := h1
  rw [← hc₁]
  split
  · exact ⟨h₁, rfl⟩
  let P (Y : EState) : Prop :=
    InvCore Y G ∧ SlackOk Y G ∧ AsgExt s₁.asg Y.asg ∧ s₁.vars.toList <+: Y.vars.toList ∧
    Y.cons = s₁.cons ∧ Y.rootReason = s₁.rootReason ∧ Y.rootLen = s₁.rootLen ∧
    Y.rootConflict = s₁.rootConflict
  have fin : ∀ Y : EState, P Y →
      Inv (Y.backtrack s₁.rootLen) G ∧ (Y.backtrack s₁.rootLen).cons = s₁.cons :=
    fun Y ⟨hY, hYS, he, hv, e1, e2, e4, e5⟩ => by
      obtain ⟨⟨sl, as, hb⟩, hI, hS, ht, hre⟩ := backtrack_spec hY hYS (h₁.rootLen hd₁ ▸ he.size_le)
      exact ⟨Inv.of_root h₁ hd₁ hI hS (hb ▸ e4) (hb ▸ e5) (ht.trans (h₁.rootLen hd₁ ▸ he.take_eq))
        (fun ℓ hℓ => hre ▸ (asgExt_iff.1 he).2 ℓ hℓ) (hb ▸ hv)
        (fun j _ => congrArg (·.get! j) ((congrArg EState.rootReason hb).trans e2)), hb ▸ e1⟩
  have hloop (xs : List (Literal ℕ)) : ∀ (st : EState) (ok : Bool), P st →
      P (forIn (m := Id) xs (st, ok) fun l r =>
        if (litVal (r.1.litCode l).1.asg.value (r.1.litCode l).2 == 0) = true then
          pure (.yield ((r.1.litCode l).1.assign (r.1.litCode l).2 0, r.2))
        else if (litVal (r.1.litCode l).1.asg.value (r.1.litCode l).2 == 2) = true then
          pure (.yield ((r.1.litCode l).1, false))
        else pure (.yield ((r.1.litCode l).1, r.2))).run.1 := by
    induction xs with
    | nil => exact fun _ _ hP => hP
    | cons l ls ih =>
      rintro st ok ⟨hI, hS, he, hv, e1, e2, e4, e5⟩
      rw [List.forIn_cons]
      obtain ⟨hv', hlt, -⟩ := litCode_spec hI hS l
      obtain ⟨ec, -, er, el, ef, -, -⟩ := hv'.static_eq
      have hP' : P (st.litCode l).1 :=
        ⟨hv'.core, hv'.slack, he.trans hv'.asg_ext, hv.trans hv'.vars_pre,
          ec.trans e1, er.trans e2, el.trans e4, ef.trans e5⟩
      dsimp only
      split
      · rename_i h0
        obtain ⟨ha, hea, -, -⟩ := hv'.core.asg.assign (r := 0) hlt (by simpa [litVal] using h0)
        obtain ⟨hI'', hS''⟩ := InvCore.asg_ext hv'.core hv'.slack ha hea
        exact ih _ _ ⟨hI'', hS'', (he.trans hv'.asg_ext).trans hea, hv.trans hv'.vars_pre,
          ec.trans e1, er.trans e2, el.trans e4, ef.trans e5⟩
      · split <;> exact ih _ _ hP'
  have hP := hloop ls s₁ true
    ⟨h₁.toInvCore, h₁.slack, AsgExt.refl _, List.prefix_refl _, rfl, rfl, rfl, rfl⟩
  dsimp only [Id.run, Bind.bind] at hP ⊢
  generalize (forIn (m := Id) ls (s₁, true) _) = r at hP ⊢
  obtain ⟨st, ok⟩ := r
  split
  · obtain ⟨hI, hS, he, hv, e1, e2, e4, e5⟩ := hP
    have hp := propagate_spec hI hS
    obtain ⟨ev, ec, -, -, er, el, ef⟩ := hp.static_eq
    exact fin st.propagate.1 ⟨hp.core, hp.slack, he.trans hp.ext, ev.symm ▸ hv,
      ec.trans e1, er.trans e2, el.trans e4, ef.trans e5⟩
  · exact fin st hP

private theorem empty_getElem! (ℓ : ℕ) : (#[] : Array (Array ℕ))[ℓ]! = #[] := by
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_empty,
    Option.getD_none]
  rfl

/-- The empty engine satisfies the invariant. -/
private theorem inv_new : Inv ({} : EState) fun _ => none where
  nodup := by simp
  idx_some := by simp
  idx_mem := by simp
  asg := ⟨rfl, rfl, rfl, by simp, by simp, by simp, by simp⟩
  watches_size := rfl
  occ_size := rfl
  qhead_le := le_rfl
  cons_pos := le_rfl
  cpos_size := rfl
  slack_size := rfl
  alive_size := le_rfl
  rr_size := le_rfl
  coeffs_size := rfl
  layout := fun _ _ h2 => by
    simp at h2
    omega
  alive0 := rfl
  live := fun c => by
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro hc
    have : c = 0 := by simpa using hc
    subst this
    decide
  rep := by simp
  occ_even := fun ℓ => by
    change (#[] : Array (Array ℕ))[ℓ]!.size % 2 = 0
    rw [empty_getElem!]
    rfl
  occ_name := fun ℓ p hp => by
    change p ∈ pairsL (#[] : Array (Array ℕ))[ℓ]!.toList at hp
    rw [empty_getElem!] at hp
    simp [pairsL] at hp
  occ_exact := by simp
  watch_name := fun ℓ c hc => by
    change c ∈ (#[] : Array (Array ℕ))[ℓ]! at hc
    rw [empty_getElem!] at hc
    simp at hc
  watch_count := by simp
  roots := by simp
  slack := slackOk_iff.2 fun _ _ hc => by simp at hc
  rootLen := fun _ => rfl
  rr := by simp
  chain := fun _ => chainFrom_iff.2 fun _ hk => by simp at hk
  conflict := fun _ => ConflOk.none

end Cslib.Logic.PL.VeriPB.Elab

public section

namespace Cslib.Logic.PL.VeriPB.Elab.Engine

open Sound

/-- `e` is built from `Cslib.Logic.PL.VeriPB.Elab.Engine.new` by the engine's operations, and `D`
gives the kernel hint and the constraint of each engine index added and not deleted since. -/
inductive Built : Engine → (ℕ → Option (Hint × PBConstr)) → Prop
  /-- The empty engine holds no constraint. -/
  | new : Built Engine.new fun _ => none
  /-- Adding a constraint gives it the returned index. -/
  | add {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (c : PBConstr) (h : Hint) :
      Built e D → Built (e.add c h).1 (Function.update D (e.add c h).2 (some (h, c)))
  /-- Deleting the constraint of an index. -/
  | kill {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (i : ℕ) :
      Built e D → Built (e.kill i) (Function.update D i none)
  /-- The search for the hints of a `rup` step keeps the constraints. -/
  | rupHints {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (neg : PBConstr) :
      Built e D → Built (e.rupHints neg).1 D
  /-- Extending an assignment keeps the constraints. -/
  | extend {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (ls : List (Literal ℕ)) :
      Built e D → Built (e.extend ls).1 D

private theorem add_eq' (e : Engine) (c : PBConstr) (h : Hint) :
    e.add c h = (⟨(e.st.add c h).1⟩, (e.st.add c h).2) := by
  unfold Engine.add
  rcases e.st.add c h with ⟨s, i⟩
  rfl

private theorem rupHints_eq' (e : Engine) (neg : PBConstr) :
    e.rupHints neg = (⟨(e.st.rupHints neg).1⟩, (e.st.rupHints neg).2) := by
  unfold Engine.rupHints
  rcases e.st.rupHints neg with ⟨s, i⟩
  rfl

private theorem extend_eq' (e : Engine) (ls : List (Literal ℕ)) :
    e.extend ls = (⟨(e.st.extend ls).1⟩, (e.st.extend ls).2) := by
  unfold Engine.extend
  rcases e.st.extend ls with ⟨s, i⟩
  rfl

/-- The invariant of a built engine, and its constraints. -/
private theorem Built.inv {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D) :
    ∃ G, Inv e.st G ∧ ∀ c, D c = (G c).map fun pc => (e.st.cons[c]!.hint, pc) := by
  induction hB with
  | new => exact ⟨fun _ => none, inv_new, fun _ => rfl⟩
  | @add e D c h _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hi, hI', hcons, hhint⟩ := add_spec hI c h
    refine ⟨Function.update G e.st.cons.size (some c), by
        rw [add_eq']
        exact hI',
      fun c' => ?_⟩
    rw [add_eq']
    dsimp only
    rw [hi]
    by_cases hc : c' = e.st.cons.size
    · subst hc
      simp [hhint]
    · simp only [Function.update, hc, dite_false]
      rw [hD c']
      cases hg : G c' with
      | none => rfl
      | some pc =>
        have hlt := (hI.live_pos hg).2
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        rw [hcons, getElem!_pos (e.st.cons.push _) c'
            (by simpa [Array.size_push] using Nat.lt_succ_of_lt hlt),
          Array.getElem_push_lt hlt, ← getElem!_pos _ c' hlt]
  | @kill e D i _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hI', hcons⟩ := kill_spec hI i
    refine ⟨Function.update G i none, hI', fun c => ?_⟩
    by_cases hc : c = i
    · subst hc
      simp
    · simp only [Function.update, hc, dite_false, Engine.kill]
      rw [hD c, hcons]
  | @rupHints e D neg _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hI', hcons, -⟩ := rupHints_spec hI neg
    exact ⟨G, by
        rw [rupHints_eq']
        exact hI',
      fun c => by
      rw [rupHints_eq']
      dsimp only
      rw [hcons]
      exact hD c⟩
  | @extend e D ls _ ih =>
    obtain ⟨G, hI, hD⟩ := ih
    obtain ⟨hI', hcons⟩ := extend_spec hI ls
    exact ⟨G, by
        rw [extend_eq']
        exact hI',
      fun c => by
      rw [extend_eq']
      dsimp only
      rw [hcons]
      exact hD c⟩

/-- **Soundness of the propagation engine.** If the engine `e`, built by its operations with
the constraints `D`, reports a conflict for the negation `neg` (`Engine.rupHints` returns hints),
then some list of hints takes the kernel's propagation (`Cslib.Logic.PL.VeriPB.rupHints`) from
`neg` and the database `db` to a conflict, provided `db` holds each constraint of `D` under its
hint. -/
theorem Built.rupHints_sound {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D)
    {db : List (ℕ × PBConstr)} {neg : PBConstr}
    (hdb : ∀ i h c, D i = some (h, c) → resolve db neg h = some c)
    (hr : (e.rupHints neg).2.isSome = true) : ∃ hs, VeriPB.rupHints db neg hs [] = true := by
  obtain ⟨G, hI, hD⟩ := hB.inv
  rw [rupHints_eq'] at hr
  refine (rupHints_spec hI neg).2.2 (fun c pc hc => hdb c _ _ ?_) hr
  rw [hD c, hc]
  rfl

/-- **A conflict of the engine is a RUP proof**: if the engine reports a conflict for the
negation of `C`, then `C` follows from the database by reverse unit propagation
(`Cslib.Logic.PL.VeriPB.rup`) along some list of hints. -/
theorem Built.rup_of_rupHints {e : Engine} {D : ℕ → Option (Hint × PBConstr)} (hB : Built e D)
    {db : List (ℕ × PBConstr)} {C : PBConstr}
    (hdb : ∀ i h c, D i = some (h, c) → resolve db C.negate h = some c)
    (hr : (e.rupHints C.negate).2.isSome = true) : ∃ hs, rup db C hs = true :=
  hB.rupHints_sound hdb hr

end Cslib.Logic.PL.VeriPB.Elab.Engine

end
