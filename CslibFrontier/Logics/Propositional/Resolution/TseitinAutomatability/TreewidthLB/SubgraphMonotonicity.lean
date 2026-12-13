/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Multigraph.BridgeCycleRank
public import CslibFrontier.Logics.Propositional.Resolution.Regular
public import CslibFrontier.Logics.Propositional.Tseitin
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Connected-subgraph monotonicity for general and regular Resolution

Subgraph monotonicity for Tseitin Resolution refutations on connected finite multigraphs:
restricting any general or regular Resolution refutation of `CNF.tseitinFormula ends χ` onto a
nonempty vertex subset `S` and internal edge subset `ES` (contracting `S` in the complement to
construct an external parity assignment `αOut`) yields a refutation of no larger size for an odd
induced charge `χS` on `S`.

## Main results

* `Cslib.Logic.PL.Tseitin.refutableInSize_of_subgraph`: connected-subgraph monotonicity for
  general Resolution size.
* `Cslib.Logic.PL.Tseitin.regularRefutableInSize_of_subgraph`: connected-subgraph monotonicity for
  regular Resolution size (via read-once `DecisionDAG` restriction).

## References

* [D. Itsykson, P. Smirnov, *Resolution Is Automatable on Tseitin Formulas*,
  ECCC TR26-332][ItsyksonSmirnov2026]
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Multigraph

section SubgraphMonotonicity

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Helper: if every clause of `φ₁` contains a clause of `φ₂` as a subset of literals, then any
general Resolution refutation of `φ₁` yields one of `φ₂` of at most the same size. -/
private theorem refutableInSize_of_subsumed {W : Type*} [DecidableEq W]
    {φ₁ φ₂ : CNF W} {s : ℕ} (hsub : ∀ c ∈ φ₁, ∃ d ∈ φ₂, ∀ l ∈ d, l ∈ c)
    (h : φ₁.RefutableInSize s) : φ₂.RefutableInSize s := by
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  have htr : ∀ {ls : List (Clause W)}, φ₁.IsProof ls →
      ∃ ls' : List (Clause W), φ₂.IsProof ls' ∧ ls'.length ≤ ls.length ∧
        ∀ c ∈ ls, ∃ c' ∈ ls', ∀ l ∈ c', l ∈ c := by
    intro ls hpf
    induction hpf with
    | nil => exact ⟨[], .nil, le_rfl, by simp⟩
    | @mem rest c _ hc ih =>
      obtain ⟨ls', hp', hlen', hmap⟩ := ih
      obtain ⟨d, hd, hdc⟩ := hsub c hc
      exact ⟨d :: ls', hp'.mem hd, Nat.succ_le_succ hlen', fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact ⟨d, List.mem_cons_self, hdc⟩
        · obtain ⟨c', hc', hsub'⟩ := hmap x hx'
          exact ⟨c', List.mem_cons_of_mem d hc', hsub'⟩⟩
    | @resolvent rest c₁ c₂ v _ h₁ h₂ _ _ ih =>
      obtain ⟨ls', hp', hlen', hmap⟩ := ih
      obtain ⟨d₁, hd₁, hsub₁⟩ := hmap c₁ h₁
      obtain ⟨d₂, hd₂, hsub₂⟩ := hmap c₂ h₂
      by_cases hv₁ : (v, true) ∈ d₁
      · by_cases hv₂ : (v, false) ∈ d₂
        · refine ⟨d₁.resolvent d₂ v :: ls', hp'.resolvent v hd₁ hd₂ hv₁ hv₂,
            Nat.succ_le_succ hlen', fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨_, List.mem_cons_self, Clause.resolvent_subset_resolvent hsub₁ hsub₂⟩
          · obtain ⟨c', hc', hsub'⟩ := hmap x hx'
            exact ⟨c', List.mem_cons_of_mem _ hc', hsub'⟩
        · refine ⟨ls', hp', hlen'.trans (Nat.le_succ _), fun x hx => ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨d₂, hd₂, Clause.subset_resolvent_right hsub₂ hv₂⟩
          · exact hmap x hx'
      · refine ⟨ls', hp', hlen'.trans (Nat.le_succ _), fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx'
        · exact ⟨d₁, hd₁, Clause.subset_resolvent_left hsub₁ hv₁⟩
        · exact hmap x hx'
  obtain ⟨ls', hp', hlen', hmap⟩ := htr hpf
  obtain ⟨c', hc', hsub'⟩ := hmap [] hnil
  have hc'_nil : c' = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hsub' l hl)
  exact ⟨ls', hp', hc'_nil ▸ hc', hlen'.trans hlen⟩

private theorem parityOn_univ_eq_true_of_refutableInSize {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) {χ : V → Bool} {s : ℕ}
    (h : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    Cslib.parityOn Finset.univ χ = true :=
  Bool.eq_true_of_not_eq_false fun hfalse =>
    (CNF.exists_refutableInSize_iff_not_satisfiable.1 ⟨_, h⟩)
      ((CNF.satisfiable_tseitinFormula_iff hG).2 hfalse)

private theorem extend_some_eq_some_iff {E E' : Type*} {emb : E' → E} (hemb : emb.Injective)
    {e : E} {e' : E'} :
    Function.extend emb some (fun _ => none) e = some e' ↔ emb e' = e := by
  constructor
  · intro h
    by_cases hex : ∃ x : E', emb x = e
    · obtain ⟨x, rfl⟩ := hex
      rw [hemb.extend_apply] at h
      exact congrArg emb (Option.some.inj h).symm
    · rw [Function.extend_apply' _ _ _ hex] at h
      cases h
  · rintro rfl
    exact hemb.extend_apply _ _ _

open scoped Classical in
/-- Restrict a Read-Once `DecisionDAG` along an injective embedding `emb : E' → E`, fixing all
variables outside `Set.range emb` according to `fixVal : E → Bool` and remapping leaf outputs via
`mapLeaf`. -/
private noncomputable def restrictDecisionTarget {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    (i : Fin D.size) : DecisionStep E' β i.val × { t : Fin D.size // t.val ≤ i.val } :=
  match D.step i with
  | .leaf a => (.leaf (mapLeaf a), ⟨i, le_rfl⟩)
  | .branch e zero one =>
    let tz := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2
    let to_ := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2
    match Function.extend emb some (fun _ => none) e with
    | some e' =>
      (.branch e'
        ⟨tz.val.val, Nat.lt_of_le_of_lt tz.property zero.isLt⟩
        ⟨to_.val.val, Nat.lt_of_le_of_lt to_.property one.isLt⟩,
       ⟨i, le_rfl⟩)
    | none =>
      if fixVal e then
        (.leaf b₀, ⟨to_.val, Nat.le_trans to_.property (Nat.le_of_lt one.isLt)⟩)
      else
        (.leaf b₀, ⟨tz.val, Nat.le_trans tz.property (Nat.le_of_lt zero.isLt)⟩)
termination_by i.val

/-- Restricted `DecisionDAG` on `E'` of the exact same size `D.size`. -/
private noncomputable def restrictDecisionDAG {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β) :
    DecisionDAG E' β where
  size := D.size
  step i := (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).1
  start := (restrictDecisionTarget D emb fixVal mapLeaf b₀ D.start).2.val

private theorem restrictDecisionTarget_leaf {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    {i : Fin D.size} {a : α} (hst : D.step i = .leaf a) :
    restrictDecisionTarget D emb fixVal mapLeaf b₀ i = (.leaf (mapLeaf a), ⟨i, le_rfl⟩) := by
  rw [restrictDecisionTarget, hst]

private theorem restrictDecisionTarget_branch_some {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    {i : Fin D.size} {e : E} {zero one : Fin i.val} (hst : D.step i = .branch e zero one)
    {e' : E'} (hpre : Function.extend emb some (fun _ => none) e = some e') :
    let tz := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2
    let to_ := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2
    restrictDecisionTarget D emb fixVal mapLeaf b₀ i =
      (.branch e'
        ⟨tz.val.val, Nat.lt_of_le_of_lt tz.property zero.isLt⟩
        ⟨to_.val.val, Nat.lt_of_le_of_lt to_.property one.isLt⟩,
       ⟨i, le_rfl⟩) := by
  intro tz to_
  conv_lhs => rw [restrictDecisionTarget]
  rw [hst]
  simp only [hpre]
  rfl

private theorem restrictDecisionTarget_branch_none {E E' α β : Type*}
    (D : DecisionDAG E α) (emb : E' → E) (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β)
    {i : Fin D.size} {e : E} {zero one : Fin i.val} (hst : D.step i = .branch e zero one)
    (hpre : Function.extend emb some (fun _ => none) e = none) :
    let tz := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩).2
    let to_ := (restrictDecisionTarget D emb fixVal mapLeaf b₀
      ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩).2
    restrictDecisionTarget D emb fixVal mapLeaf b₀ i =
      if fixVal e then
        (.leaf b₀, ⟨to_.val, Nat.le_trans to_.property (Nat.le_of_lt one.isLt)⟩)
      else
        (.leaf b₀, ⟨tz.val, Nat.le_trans tz.property (Nat.le_of_lt zero.isLt)⟩) := by
  intro tz to_
  conv_lhs => rw [restrictDecisionTarget]
  rw [hst]
  simp only [hpre]
  rfl

private theorem restrictDecisionDAG_eval {E E' α β : Type*}
    (D : DecisionDAG E α) {emb : E' → E} (hemb : emb.Injective)
    (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β) (σ' : E' → Bool) (σ : E → Bool)
    (hagree : ∀ e' : E', σ (emb e') = σ' e')
    (hfix : ∀ e : E, (∀ e' : E', emb e' ≠ e) → σ e = fixVal e) :
    ∀ i : Fin D.size,
      (restrictDecisionDAG D emb fixVal mapLeaf b₀).evalFrom
        (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val σ' =
        mapLeaf (D.evalFrom i σ) := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    let D' := restrictDecisionDAG D emb fixVal mapLeaf b₀
    change decisionDAGEval D'.step (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val σ' =
      mapLeaf (decisionDAGEval D.step i σ)
    cases hst : D.step i with
    | leaf a =>
      have hres := restrictDecisionTarget_leaf D emb fixVal mapLeaf b₀ hst
      have hstep : D'.step i = .leaf (mapLeaf a) := congrArg Prod.fst hres
      rw [show (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val = i from
        congrArg (fun p => p.2.val) hres,
        decisionDAGEval_leaf D'.step hstep, decisionDAGEval_leaf D.step hst]
    | branch e zero one =>
      let iz : Fin D.size := ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
      let io : Fin D.size := ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
      have ihz := ih iz zero.isLt
      have iho := ih io one.isLt
      rw [decisionDAGEval_branch D.step hst]
      cases hpre : Function.extend emb some (fun _ => none) e with
      | some e' =>
        have hres := restrictDecisionTarget_branch_some D emb fixVal mapLeaf b₀ hst hpre
        have hstep : D'.step i = _ := congrArg Prod.fst hres
        rw [show (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val = i from
          congrArg (fun p => p.2.val) hres, decisionDAGEval_branch D'.step hstep]
        have hσe : σ e = σ' e' :=
          (congrArg σ ((extend_some_eq_some_iff hemb).1 hpre)).symm.trans (hagree e')
        rw [hσe]
        cases σ' e' with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ihz
        | true =>
          simp only [↓reduceIte]
          exact iho
      | none =>
        have hres := restrictDecisionTarget_branch_none D emb fixVal mapLeaf b₀ hst hpre
        have hσe : σ e = fixVal e := hfix e fun e' h => by
          rw [← h, hemb.extend_apply] at hpre
          cases hpre
        rw [hσe]
        cases hf : fixVal e with
        | false =>
          have htgt : (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val =
              (restrictDecisionTarget D emb fixVal mapLeaf b₀ iz).2.val := by
            rw [hres, hf]
            rfl
          simpa only [htgt, Bool.false_eq_true, ↓reduceIte] using ihz
        | true =>
          have htgt : (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val =
              (restrictDecisionTarget D emb fixVal mapLeaf b₀ io).2.val := by
            rw [hres, hf]
            rfl
          simpa only [htgt, ↓reduceIte] using iho

private theorem restrictDecisionDAG_isReadOnce {E E' α β : Type*}
    (D : DecisionDAG E α) {emb : E' → E} (hemb : emb.Injective)
    (fixVal : E → Bool) (mapLeaf : α → β) (b₀ : β) (hro : D.IsReadOnce) :
    (restrictDecisionDAG D emb fixVal mapLeaf b₀).IsReadOnce := by
  let D' := restrictDecisionDAG D emb fixVal mapLeaf b₀
  have hlift : ∀ (i : Fin D.size) (k : Fin D'.size),
      k = (restrictDecisionTarget D emb fixVal mapLeaf b₀ i).2.val → ∀ vs : List E',
        D'.Path k vs → ∃ ws : List E, D.Path i ws ∧ List.Sublist (vs.map emb) ws := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro k hk vs hp
      cases hst : D.step i with
      | leaf a =>
        have hres := restrictDecisionTarget_leaf D emb fixVal mapLeaf b₀ hst
        have hstep : D'.step k = .leaf (mapLeaf a) :=
          (hk.trans (congrArg (fun p => p.2.val) hres)) ▸ congrArg Prod.fst hres
        cases hp with
        | leaf _ => exact ⟨[], .leaf hst, .slnil⟩
        | branch_zero hm _ => cases hstep.symm.trans hm
        | branch_one hm _ => cases hstep.symm.trans hm
      | branch e zero one =>
        cases hpre : Function.extend emb some (fun _ => none) e with
        | some e' =>
          have hres := restrictDecisionTarget_branch_some D emb fixVal mapLeaf b₀ hst hpre
          rcases hk.trans (congrArg (fun p => p.2.val) hres) with rfl
          have hstep : D'.step k = _ := congrArg Prod.fst hres
          have hemb_e : emb e' = e := (extend_some_eq_some_iff hemb).1 hpre
          have hbranch {c : Fin k.val} {ic : Fin D.size} {vs' : List E'} (hic : ic.val < k.val)
              (hcv : c.val = (restrictDecisionTarget D emb fixVal mapLeaf b₀ ic).2.val.val)
              (hp' : D'.Path ⟨c.val, Nat.lt_trans c.isLt k.isLt⟩ vs')
              (hmk : ∀ ws, D.Path ic ws → D.Path k (e :: ws)) :
              ∃ ws : List E, D.Path k ws ∧ List.Sublist ((e' :: vs').map emb) ws := by
            obtain ⟨ws, hws, hsub⟩ := ih ic hic _ (Fin.ext hcv) vs' hp'
            exact ⟨e :: ws, hmk ws hws,
              List.map_cons.symm ▸ hemb_e ▸ List.Sublist.cons_cons e hsub⟩
          cases hp with
          | leaf hm => cases hstep.symm.trans hm
          | @branch_zero _ v l' r' vs' hm hp' =>
            rw [hstep] at hm
            injection hm with hveq hleq _
            subst hveq
            exact hbranch zero.isLt (congrArg Fin.val hleq).symm hp' (fun _ => .branch_zero hst)
          | @branch_one _ v l' r' vs' hm hp' =>
            rw [hstep] at hm
            injection hm with hveq _ hreq
            subst hveq
            exact hbranch one.isLt (congrArg Fin.val hreq).symm hp' (fun _ => .branch_one hst)
        | none =>
          have hres := restrictDecisionTarget_branch_none D emb fixVal mapLeaf b₀ hst hpre
          rw [hres] at hk
          cases hf : fixVal e with
          | false =>
            simp only [hf, Bool.false_eq_true, ↓reduceIte] at hk
            obtain ⟨ws, hws, hsub⟩ := ih _ zero.isLt k hk vs hp
            exact ⟨e :: ws, .branch_zero hst hws, List.Sublist.cons e hsub⟩
          | true =>
            simp only [hf, ↓reduceIte] at hk
            obtain ⟨ws, hws, hsub⟩ := ih _ one.isLt k hk vs hp
            exact ⟨e :: ws, .branch_one hst hws, List.Sublist.cons e hsub⟩
  intro vs hp
  obtain ⟨ws, hws, hsub⟩ := hlift D.start D'.start rfl vs hp
  exact List.Nodup.of_map emb ((hro ws hws).sublist hsub)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- Contracting a nonempty subset `S` to `none` and dropping internal edges `ES` preserves
connectedness. -/
private theorem connected_contract_complement {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    let proj : V → Option {v : V // v ∉ S} := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
    (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Connected := by
  intro proj
  have : Nonempty (Option {v : V // v ∉ S}) := ⟨none⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have htoNone : ∀ z : Option {v : V // v ∉ S},
      (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Reachable z none := by
    rintro (_ | ⟨v, hv⟩)
    · exact SimpleGraph.Reachable.refl none
    · obtain ⟨s₀, hs₀⟩ := hSne
      obtain ⟨p⟩ := hG.preconnected v s₀
      suffices ∀ {a b : V} (q : (toSimpleGraph ends).Walk a b),
          (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Reachable
            (proj a) (proj b) by
        have hr := this p
        have hpv : proj v = some ⟨v, hv⟩ := by simp [proj, hv]
        have hps : proj s₀ = none := by simp [proj, hs₀]
        rwa [hpv, hps] at hr
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u w t huw q' ih =>
        obtain ⟨⟨e, heends⟩, _⟩ := (SimpleGraph.fromEdgeSet_adj _).1 huw
        by_cases hpeq : proj u = proj w
        · exact hpeq ▸ ih
        · have heNotES : e ∉ ES := fun heES => by
            have huS : u ∈ S := hES e heES u (heends ▸ Sym2.mem_mk_left u w)
            have hwS : w ∈ S := hES e heES w (heends ▸ Sym2.mem_mk_right u w)
            exact hpeq (by simp [proj, huS, hwS])
          have hadj : (toSimpleGraph (fun e : {e : E // e ∉ ES} => (ends e.val).map proj)).Adj
              (proj u) (proj w) := by
            rw [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]
            refine ⟨⟨⟨e, heNotES⟩, ?_⟩, hpeq⟩
            dsimp only
            rw [heends]
            rfl
          exact hadj.reachable.trans ih
  exact (htoNone x).trans (htoNone y).symm

omit [Fintype V] in
private theorem parityOn_incidence_contract_eq {ends : E → Sym2 V}
    {S : Finset V} {ES : Finset E} (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S)
    (σ' : {e : E // e ∉ ES} → Bool) {v : V} (hv : v ∉ S) :
    let proj : V → Option {v : V // v ∉ S} := fun v => if hv : v ∈ S then none else some ⟨v, hv⟩
    let ends' : {e : E // e ∉ ES} → Sym2 (Option {v : V // v ∉ S}) :=
      fun e => (ends e.val).map proj
    let αOut : E → Bool := fun e => if he : e ∈ ES then false else σ' ⟨e, he⟩
    Cslib.parityOn (incidence ends v) αOut =
      Cslib.parityOn (incidence ends' (some ⟨v, hv⟩)) σ' := by
  classical
  intro proj ends' αOut
  have hproj_eq_some : ∀ {x : V}, proj x = some ⟨v, hv⟩ → x = v := fun {x} hx => by
    by_cases hxS : x ∈ S
    · simp [proj, hxS] at hx
    · simp only [proj, hxS, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at hx
      exact hx
  simp only [Cslib.parityOn_eq_sum]
  refine Finset.sum_bij (fun e he => ⟨e, fun heES => hv (hES e heES v (mem_incidence.1 he).1)⟩)
    ?_ (fun _ _ _ _ h => congrArg Subtype.val h) ?_ ?_
  · intro e he
    rw [mem_incidence] at he ⊢
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
    have hvab : v = a ∨ v = b := by simpa [hab] using he.1
    have hne : a ≠ b := by simpa [hab] using he.2
    have hproj : proj v = some ⟨v, hv⟩ := by simp [proj, hv]
    dsimp only [ends']
    rw [hab]
    refine ⟨hvab.elim (fun h => h ▸ hproj ▸ Sym2.mem_mk_left _ _)
        (fun h => h ▸ hproj ▸ Sym2.mem_mk_right _ _), ?_⟩
    dsimp only [Sym2.map_mk]
    rw [Sym2.mk_isDiag_iff]
    intro hpeq
    rcases hvab with rfl | rfl
    · exact hne (hproj_eq_some (hpeq.symm.trans hproj)).symm
    · exact hne (hproj_eq_some (hpeq.trans hproj))
  · intro ⟨e, heNotES⟩ heinc
    rw [mem_incidence] at heinc
    obtain ⟨a, b, hab⟩ : ∃ a b, ends e = s(a, b) :=
      Sym2.ind (motive := fun z => ∃ a b, z = s(a, b)) (fun a b => ⟨a, b, rfl⟩) (ends e)
    dsimp only [ends'] at heinc
    rw [hab] at heinc
    have hne_ab : a ≠ b := fun h => heinc.2 (h ▸ Sym2.mk_isDiag_iff.2 rfl)
    have hmem_ab : some ⟨v, hv⟩ = proj a ∨ some ⟨v, hv⟩ = proj b := by simpa using heinc.1
    refine ⟨e, (mem_incidence_of_ends_eq hab).2
      ⟨hmem_ab.elim (fun h => Or.inl (hproj_eq_some h.symm).symm)
        (fun h => Or.inr (hproj_eq_some h.symm).symm), hne_ab⟩, rfl⟩
  · intro e he
    exact dite_eq_right (fun heES => hv (hES e heES v (mem_incidence.1 he).1))

omit [DecidableEq E] in
/-- **External-vertex satisfaction lemma**: given a connected multigraph `ends : E → Sym2 V` with
odd total charge `χ` and any nonempty vertex subset `S` with internal edge set `ES` (every edge in
`ES` has both endpoints in `S`), there exists a fixed assignment `αOut : E → Bool` (zero on `ES`)
satisfying every vertex `v ∉ S`, leaving an odd induced charge `χS` on `S`. -/
private theorem exists_external_satisfying_assignment {ends : E → Sym2 V}
    (hG : (toSimpleGraph ends).Connected) {χ : V → Bool}
    (hodd : Cslib.parityOn Finset.univ χ = true)
    {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    ∃ (αOut : E → Bool),
      (∀ e ∈ ES, αOut e = false) ∧
      (∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v) ∧
      Cslib.parityOn S (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) = true := by
  classical
  let proj (v : V) : Option {v : V // v ∉ S} := if hv : v ∈ S then none else some ⟨v, hv⟩
  let ends' : {e : E // e ∉ ES} → Sym2 (Option {v : V // v ∉ S}) := fun e => (ends e.val).map proj
  let χ' : Option {v : V // v ∉ S} → Bool
    | none => false
    | some v => χ v.val
  obtain ⟨σ', hσ'⟩ :=
    exists_forall_parityOn_incidence_eq (connected_contract_complement hG hSne hES) χ' none
  let αOut : E → Bool := fun e => if he : e ∈ ES then false else σ' ⟨e, he⟩
  have hαext : ∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v := fun v hv => by
    rw [parityOn_incidence_contract_eq hES σ' hv, hσ' (some ⟨v, hv⟩)]
    simp [χ']
  refine ⟨αOut, fun e he => dite_eq_left he, hαext, ?_⟩
  have hhand := parityOn_univ_parityOn_incidence_eq_false (ends := ends) αOut
  have hsplit :
      Cslib.parityOn Finset.univ (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) =
      true := by
    have hxor := map_add (Cslib.parityOnAddMonoidHom (Finset.univ : Finset V))
      χ (fun v => Cslib.parityOn (incidence ends v) αOut)
    change Cslib.parityOn Finset.univ (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) =
      (Cslib.parityOn Finset.univ χ ^^
        Cslib.parityOn Finset.univ (fun v => Cslib.parityOn (incidence ends v) αOut)) at hxor
    rw [hxor, hodd, hhand]
    rfl
  have hpart : (Finset.univ : Finset V) = S ∪ Sᶜ := (Finset.union_compl S).symm
  rw [hpart, Cslib.parityOn_union disjoint_compl_right] at hsplit
  have hcompl_zero : Cslib.parityOn Sᶜ (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) =
      false := by
    rw [Cslib.parityOn_eq_sum]
    exact Finset.sum_eq_zero fun v hv => by
      rw [hαext v (Finset.mem_compl.1 hv), Bool.xor_self]
      rfl
  simpa [hcompl_zero] using hsplit

omit [Fintype V] in
/-- Parity splitting on `incidence ends v` between internal edges `ES` and external edges `E \ ES`
when `αOut` vanishes on `ES` and `g` agrees with `αOut` outside `ES`. -/
private theorem parityOn_incidence_split_subgraph {ends : E → Sym2 V} {S : Finset V} {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) {v : V} (hvS : v ∈ S)
    {g αOut : E → Bool} (hαES : ∀ e ∈ ES, αOut e = false)
    (hagree_out : ∀ e ∈ incidence ends v, e ∉ ES → g e = αOut e) :
    Cslib.parityOn (incidence ends v) g =
      (Cslib.parityOn (incidence (subgraphEnds hES) ⟨v, hvS⟩)
        (fun e =>
          decide (e ∈ (incidence (subgraphEnds hES) ⟨v, hvS⟩).filter fun e => g e.val = true)) ^^
        Cslib.parityOn (incidence ends v) αOut) := by
  classical
  have hpart : incidence ends v = (incidence ends v ∩ ES) ∪ (incidence ends v \ ES) := by
    ext e
    by_cases he : e ∈ ES <;> simp
  have hdisj : Disjoint (incidence ends v ∩ ES) (incidence ends v \ ES) :=
    Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
  rw [hpart, Cslib.parityOn_union hdisj, Cslib.parityOn_union hdisj]
  have hES_zero : Cslib.parityOn (incidence ends v ∩ ES) αOut = false := by
    rw [Cslib.parityOn_eq_sum]
    exact Finset.sum_eq_zero fun e he => hαES e (Finset.mem_inter.1 he).2
  have hout_eq : Cslib.parityOn (incidence ends v \ ES) g =
      Cslib.parityOn (incidence ends v \ ES) αOut :=
    Cslib.parityOn_congr fun e he =>
      hagree_out e (Finset.mem_sdiff.1 he).1 (Finset.mem_sdiff.1 he).2
  have hin_eq : Cslib.parityOn (incidence ends v ∩ ES) g =
      Cslib.parityOn (incidence (subgraphEnds hES) ⟨v, hvS⟩)
        (fun e =>
          decide (e ∈ (incidence (subgraphEnds hES) ⟨v, hvS⟩).filter fun e => g e.val = true)) := by
    simp only [Cslib.parityOn_eq_sum]
    refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_inter.1 he).2⟩) ?_ ?_ ?_ ?_
    · exact fun e he => (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ _).2 (Finset.mem_inter.1 he).1
    · exact fun _ _ _ _ h => congrArg Subtype.val h
    · intro ⟨e, heES⟩ heinc
      exact ⟨e, Finset.mem_inter.2
        ⟨(mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, heES⟩).1 heinc, heES⟩, rfl⟩
    · intro e he
      have heinc := (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, (Finset.mem_inter.1 he).2⟩).2
        (Finset.mem_inter.1 he).1
      simp [heinc]
  rw [hES_zero, Bool.false_xor, hout_eq, hin_eq]

omit [DecidableEq E] in
private theorem exists_external_odd_charge {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} (hodd : Cslib.parityOn Finset.univ χ = true)
    {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) :
    ∃ (αOut : E → Bool) (χS : {v // v ∈ S} → Bool),
      (∀ e ∈ ES, αOut e = false) ∧
      (∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v) ∧
      (∀ v : {v // v ∈ S}, χS v = (χ v.val ^^ Cslib.parityOn (incidence ends v.val) αOut)) ∧
      Cslib.parityOn Finset.univ χS = true := by
  obtain ⟨αOut, hαES, hαext, hoddS⟩ := exists_external_satisfying_assignment hG hodd hSne hES
  let χS : {v // v ∈ S} → Bool := fun v => χ v.val ^^ Cslib.parityOn (incidence ends v.val) αOut
  have hoddS' : Cslib.parityOn Finset.univ χS = true := by
    have heq : Cslib.parityOn Finset.univ χS =
        Cslib.parityOn S (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut) := by
      rw [Cslib.parityOn_eq_sum, Cslib.parityOn_eq_sum]
      exact Finset.sum_coe_sort S (fun v => χ v ^^ Cslib.parityOn (incidence ends v) αOut)
    exact heq ▸ hoddS
  exact ⟨αOut, χS, hαES, hαext, fun _ => rfl, hoddS'⟩

omit [Fintype V] in
/-- Project a wrong-parity vertex clause of `tseitinFormula ends χ` whose assignment agrees with
`αOut` outside `ES` onto a clause of `tseitinFormula (subgraphEnds hES) χS`. -/
private theorem exists_subgraph_clause_of_agree {ends : E → Sym2 V} {χ : V → Bool}
    {S : Finset V} {ES : Finset E} (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S)
    {αOut : E → Bool} {χS : {v // v ∈ S} → Bool}
    (hαES : ∀ e ∈ ES, αOut e = false)
    (hαext : ∀ v : V, v ∉ S → Cslib.parityOn (incidence ends v) αOut = χ v)
    (hχS : ∀ v : {v // v ∈ S}, χS v = (χ v.val ^^ Cslib.parityOn (incidence ends v.val) αOut))
    {v : V} {g : E → Bool}
    (hg_neq : Cslib.parityOn (incidence ends v) g ≠ χ v)
    (hagree_out : ∀ e ∈ incidence ends v, e ∉ ES → g e = αOut e) :
    ∃ (hvS : v ∈ S) (A' : Finset {e // e ∈ ES}),
      Clause.exclude (incidence (subgraphEnds hES) ⟨v, hvS⟩) (fun e => decide (e ∈ A')) ∈
        CNF.tseitinFormula (subgraphEnds hES) χS ∧
      ∀ e ∈ incidence (subgraphEnds hES) ⟨v, hvS⟩, decide (e ∈ A') = g e.val := by
  classical
  have hvS : v ∈ S := by
    by_contra hvnot
    have heq : Cslib.parityOn (incidence ends v) g = Cslib.parityOn (incidence ends v) αOut :=
      Cslib.parityOn_congr fun e he =>
        hagree_out e he fun heES => hvnot (hES e heES v (mem_incidence.1 he).1)
    exact hg_neq (heq.trans (hαext v hvnot))
  let A' : Finset {e // e ∈ ES} :=
    (incidence (subgraphEnds hES) ⟨v, hvS⟩).filter fun e => g e.val = true
  have hpar_split := parityOn_incidence_split_subgraph hES hvS hαES hagree_out
  have hA'neq : Cslib.parityOn (incidence (subgraphEnds hES) ⟨v, hvS⟩)
      (fun e => decide (e ∈ A')) ≠ χS ⟨v, hvS⟩ := by
    intro heq
    apply hg_neq
    rw [hpar_split, heq, hχS ⟨v, hvS⟩]
    cases χ v <;> cases Cslib.parityOn (incidence ends v) αOut <;> rfl
  refine ⟨hvS, A', CNF.mem_tseitinFormula.2 ⟨⟨v, hvS⟩, ?_⟩, fun e he => by simp [A', he]⟩
  simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_powerset]
  exact ⟨A', ⟨Finset.filter_subset _ _, hA'neq⟩, rfl⟩

/-- **Subgraph monotonicity for general Resolution**: if `ends` is a connected multigraph and `S`
is a nonempty vertex subset with internal edge subset `ES`, then any Resolution refutation of
`tseitinFormula ends χ` of size `s` restricts to a Resolution refutation of
`tseitinFormula (subgraphEnds hES) χS` of size `s` for some odd charge `χS` on `S`. -/
theorem refutableInSize_of_subgraph {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) {s : ℕ}
    (h : (CNF.tseitinFormula ends χ).RefutableInSize s) :
    ∃ χS : {v // v ∈ S} → Bool, Cslib.parityOn Finset.univ χS = true ∧
      (CNF.tseitinFormula (subgraphEnds hES) χS).RefutableInSize s := by
  classical
  have hodd := parityOn_univ_eq_true_of_refutableInSize hG h
  obtain ⟨αOut, χS, hαES, hαext, hχS, hoddS'⟩ := exists_external_odd_charge hG hodd hSne hES
  refine ⟨χS, hoddS', ?_⟩
  let ρ : E → Option Bool := fun e => if e ∈ ES then none else some (αOut e)
  obtain ⟨ls, hpf, hnil, hlen⟩ := h
  obtain ⟨ls', hpf', hsub_nil, ks, hks, -, hF2⟩ := hpf.restrictBy ρ
  obtain ⟨c0, hc0, hc0_sub⟩ := hsub_nil [] hnil (by simp)
  have hc0_eq : c0 = [] := List.sublist_nil.1 hc0_sub
  have hres_size : ((CNF.tseitinFormula ends χ).restrictBy ρ).RefutableInSize s :=
    ⟨ls', hpf', hc0_eq ▸ hc0, hF2.length_eq.le.trans (hks.length_le.trans hlen)⟩
  have hsubsumed : ∀ c ∈ (CNF.tseitinFormula ends χ).restrictBy ρ,
      ∃ d ∈ (CNF.tseitinFormula (subgraphEnds hES) χS).relabel (Subtype.val : {e // e ∈ ES} → E),
        ∀ l ∈ d, l ∈ c := by
    intro c hc
    obtain ⟨c₀, hc₀, hnsat, rfl⟩ := CNF.mem_restrictBy.1 hc
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc₀
    simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_powerset] at hv
    obtain ⟨A, ⟨_, hAneq⟩, rfl⟩ := hv
    let y : E → Bool := fun e => decide (e ∈ A)
    have hagree_out : ∀ e ∈ incidence ends v, e ∉ ES → y e = αOut e := by
      intro e he heES
      have hne := hnsat (e, !y e) (Clause.mem_exclude.2 ⟨he, rfl⟩)
      simp only [ρ, heES, ↓reduceIte, ne_eq, Option.some.injEq] at hne
      revert hne
      cases y e <;> cases αOut e <;> decide
    obtain ⟨hvS, A', hcl_mem, hval⟩ :=
      exists_subgraph_clause_of_agree hES hαES hαext hχS hAneq hagree_out
    refine ⟨Clause.relabel Subtype.val (Clause.exclude (incidence (subgraphEnds hES) ⟨v, hvS⟩)
        (fun e => decide (e ∈ A'))), List.mem_map.2 ⟨_, hcl_mem, rfl⟩, fun l hl => ?_⟩
    simp only [Clause.relabel, List.mem_map] at hl
    obtain ⟨⟨⟨e, heES⟩, b⟩, hl', rfl⟩ := hl
    have hm := Clause.mem_exclude.1 hl'
    rw [List.mem_filter]
    refine ⟨Clause.mem_exclude.2 ⟨(mem_incidence_subgraphEnds hES ⟨v, hvS⟩ ⟨e, heES⟩).1 hm.1,
      ?_⟩, by simp [ρ, heES]⟩
    dsimp at hm ⊢
    rw [hm.2, hval ⟨e, heES⟩ hm.1]
  exact (refutableInSize_of_subsumed hsubsumed hres_size).of_relabel Subtype.val_injective

/-- **Subgraph monotonicity for regular Resolution**: if `ends` is connected, any regular
Resolution refutation of `tseitinFormula ends χ` of size `s` restricts to a regular Resolution
refutation of `tseitinFormula (subgraphEnds hES) χS` of size `s` for some odd charge `χS` on `S`. -/
theorem regularRefutableInSize_of_subgraph {ends : E → Sym2 V} (hG : (toSimpleGraph ends).Connected)
    {χ : V → Bool} {S : Finset V} (hSne : S.Nonempty) {ES : Finset E}
    (hES : ∀ e ∈ ES, ∀ v : V, v ∈ ends e → v ∈ S) {s : ℕ}
    (h : (CNF.tseitinFormula ends χ).RegularRefutableInSize s) :
    ∃ χS : {v // v ∈ S} → Bool, Cslib.parityOn Finset.univ χS = true ∧
      (CNF.tseitinFormula (subgraphEnds hES) χS).RegularRefutableInSize s := by
  classical
  have hodd := parityOn_univ_eq_true_of_refutableInSize hG h.refutableInSize
  obtain ⟨αOut, χS, hαES, hαext, hχS, hoddS'⟩ := exists_external_odd_charge hG hodd hSne hES
  refine ⟨χS, hoddS', ?_⟩
  obtain ⟨D, hro, hfind, hDsz⟩ :=
    (CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG _ _).1 h
  let φS := CNF.tseitinFormula (subgraphEnds hES) χS
  have hφS_ne : ∃ d₀, d₀ ∈ φS := by
    have hunsat : ¬ φS.Satisfiable := CNF.not_satisfiable_tseitinFormula hoddS'
    by_contra hnone
    push Not at hnone
    exact hunsat ⟨fun _ => false, (CNF.eval_eq_true_iff _ _).2 fun c hc => absurd hc (hnone c)⟩
  obtain ⟨d₀, hd₀⟩ := hφS_ne
  let mapLeaf (c : Clause E) : Clause {e // e ∈ ES} :=
    if h : ∃ d ∈ φS, ∀ l ∈ d, (l.1.val, l.2) ∈ c then Classical.choose h else d₀
  let D' := restrictDecisionDAG D (Subtype.val : {e // e ∈ ES} → E) αOut mapLeaf d₀
  rw [CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG]
  refine ⟨D', restrictDecisionDAG_isReadOnce D Subtype.val_injective αOut mapLeaf d₀ hro, ?_, hDsz⟩
  intro σ'
  let σ : E → Bool := fun e => if he : e ∈ ES then σ' ⟨e, he⟩ else αOut e
  have hagree : ∀ e' : {e // e ∈ ES}, σ e'.val = σ' e' := fun ⟨e, he⟩ => by simp [σ, he]
  have hfix : ∀ e : E, (∀ e' : {e // e ∈ ES}, e'.val ≠ e) → σ e = αOut e := fun e hne => by
    have he : e ∉ ES := fun he => hne ⟨e, he⟩ rfl
    simp [σ, he]
  have hev : D'.eval σ' = mapLeaf (D.eval σ) :=
    restrictDecisionDAG_eval D Subtype.val_injective αOut mapLeaf d₀ σ' σ hagree hfix D.start
  obtain ⟨hc_mem, hc_false⟩ := hfind σ
  have hex_d : ∃ d ∈ φS, ∀ l ∈ d, (l.1.val, l.2) ∈ D.eval σ := by
    obtain ⟨v, hv⟩ := CNF.mem_tseitinFormula.1 hc_mem
    simp only [CNF.parityOnEq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_powerset] at hv
    obtain ⟨A, ⟨_, hAneq⟩, hc_eq⟩ := hv
    let y : E → Bool := fun e => decide (e ∈ A)
    have hσy : ∀ e ∈ incidence ends v, σ e = y e := fun e he => by
      by_contra hne
      have ht : (D.eval σ).eval σ = true := by
        rw [← hc_eq, Clause.eval_exclude_eq_true_iff]
        exact ⟨e, he, hne⟩
      rw [ht] at hc_false
      exact Bool.false_ne_true hc_false.symm
    have hσ_neq : Cslib.parityOn (incidence ends v) σ ≠ χ v := by
      rwa [Cslib.parityOn_congr fun e he => hσy e he]
    obtain ⟨hvS, A', hcl_mem, hval⟩ :=
      exists_subgraph_clause_of_agree hES hαES hαext hχS hσ_neq fun e _ henot => by simp [σ, henot]
    refine ⟨_, hcl_mem, fun l hl => ?_⟩
    have hm := Clause.mem_exclude.1 hl
    rw [← hc_eq]
    have heinc : l.1.val ∈ incidence ends v := (mem_incidence_subgraphEnds hES ⟨v, hvS⟩ l.1).1 hm.1
    exact Clause.mem_exclude.2 ⟨heinc, by rw [hm.2, hval l.1 hm.1, hσy l.1.val heinc]⟩
  rw [hev, show mapLeaf (D.eval σ) = Classical.choose hex_d from dite_eq_left hex_d]
  obtain ⟨hd_mem, hd_sub⟩ := Classical.choose_spec hex_d
  refine ⟨hd_mem, ?_⟩
  rw [Clause.eval_eq_false_iff] at hc_false ⊢
  intro l hl
  simpa [hagree l.1] using hc_false (l.1.val, l.2) (hd_sub l hl)

end SubgraphMonotonicity

end Cslib.Logic.PL.Tseitin
