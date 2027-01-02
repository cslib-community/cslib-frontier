/-
Copyright (c) 2027 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Irreducible
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.ZhukSolver.Defs

import CslibFrontier.Tactic.PolyTime

/-!
# Deficit Measure and Active-Pin Readout Certificates

Internal support module for the finite-domain CSP Zhuk solver providing:
1. **Current-box deficit measure** (`Deficit.miss`, `Deficit.Bound`, and preservation under
   initialization, domain restriction, duplicate-free weakening, cycle-consistency closure,
   strict covers, variable pinning, zero-deficit completeness, and Step 3 transitions).
2. **Active-pin guard and child projection certificates**: `pinGuard_spec`, `image_pinGuard`,
   `computableInPolyTime_pinGuard`, and `computableInPolyTime_pinChild`.

## Main definitions

* `Cslib.Complexity.FinCSP.ZhukSolver.Deficit.miss`,
  `Cslib.Complexity.FinCSP.ZhukSolver.Deficit.Bound`: current-box missing-tuple count and uniform
  per-constraint deficit bound `H` for lexicographic `(M, H)` recursion.
* `Cslib.Complexity.FinCSP.ZhukSolver.MaxDomCard`: uniform per-variable domain cardinality bound
  `M`.

## Main results

* `Cslib.Complexity.FinCSP.ZhukSolver.Deficit.initial`, `.initial_any`, `.restrict`, `.weaken`,
  `.closure`, `.zero`, `.step3`: deficit-measure invariants across solver transitions.
* `Cslib.Complexity.FinCSP.ZhukSolver.pinGuard_spec`,
  `Cslib.Complexity.FinCSP.ZhukSolver.image_pinGuard`,
  `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_pinGuard`,
  `Cslib.Complexity.FinCSP.ZhukSolver.computableInPolyTime_pinChild`: active-pin semantics and
  polynomial-time certificates.

## References

* [L. Barto and M. Kozik, *Absorbing Subalgebras, Cyclic Terms, and the Constraint Satisfaction
  Problem*][BartoKozik2012]
* [L. Barto, A. Krokhin, and R. Willard, *Polymorphisms, and How to Use
  Them*][BartoKrokhinWillard2017]
-/

public section

namespace Cslib.Complexity.FinCSP.ZhukSolver

open Cslib.Logic Cslib.Logic.Polymorphism Turing.MultiTapeTM

/-! ### Domain-cardinality bound `MaxDomCard` -/

/-- Uniform upper bound `M` on the domain cardinality `(I.domSet d x).ncard` of every variable
`x < I.numVars`. -/
@[expose] def MaxDomCard (d M : ℕ) (I : MultiSortedCSP) : Prop :=
  ∀ x : Fin I.numVars, (I.domSet d x.val).ncard ≤ M

/-- Every `MultiSortedCSP` over `Fin d` satisfies `MaxDomCard d d I`. -/
theorem maxDomCard_self (d : ℕ) (I : MultiSortedCSP) : MaxDomCard d d I := by
  intro x
  calc
    (I.domSet d x.val).ncard ≤ Nat.card (Fin d) := Set.ncard_le_card _
    _ = d := Nat.card_fin d

/-- Domain subset inclusion preserves `MaxDomCard`. -/
theorem maxDomCard_mono_dom {d M : ℕ} {I J : MultiSortedCSP}
    (hM : MaxDomCard d M I) (hnum : J.numVars = I.numVars)
    (hdom : ∀ x, J.domSet d x ⊆ I.domSet d x) : MaxDomCard d M J := fun x =>
  (Set.ncard_le_ncard (hdom x.val)).trans (hM ⟨x.val, hnum ▸ x.isLt⟩)

/-! ### Current-box deficit measure `Deficit.Bound d H I` -/

namespace Deficit

variable {d H : ℕ} {I J : MultiSortedCSP} {c : MultiConstraint}

/-- Number of forbidden tuples in `c`'s current variable-domain product. -/
@[expose] noncomputable def miss (d : ℕ) (I : MultiSortedCSP) (c : MultiConstraint) : ℕ :=
  (c.domRelSet d I)ᶜ.ncard

/-- Uniform upper bound `H` on `miss d I c` over all constraints `c ∈ I.constraints`. -/
@[expose] def Bound (d H : ℕ) (I : MultiSortedCSP) : Prop :=
  ∀ c ∈ I.constraints, miss d I c ≤ H

/-- Initial deficit bound `d ^ r` for positive `d` and scope arity `≤ r`. -/
theorem initial {r : ℕ} (hd : 0 < d) (har : ∀ c ∈ I.constraints, c.scope.length ≤ r) :
    Bound d (d ^ r) I := by
  intro c hc
  let f := fun t : (∀ i : Fin c.scope.length, I.domSet d c.scope[i.val]) => fun i => (t i).val
  have hinj : Function.Injective f := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  apply le_trans (Set.ncard_le_card _)
  apply le_trans (Nat.card_le_card_of_injective f hinj)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact Nat.pow_le_pow_right hd (har c hc)

/-- Initial deficit bound `max 1 (d ^ r)` for every `d : ℕ` (including `d = 0`) and scope arity
`≤ r`. -/
theorem initial_any {r : ℕ} (har : ∀ c ∈ I.constraints, c.scope.length ≤ r) :
    Bound d (max 1 (d ^ r)) I := by
  by_cases hd : 0 < d
  · exact fun c hc => (initial hd har c hc).trans (le_max_right 1 _)
  · obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd
    intro c _
    refine le_trans (Set.ncard_le_card _) (le_trans ?_ (le_max_left 1 _))
    let f := fun t : (∀ i : Fin c.scope.length, I.domSet 0 c.scope[i.val]) => fun i => (t i).val
    have hinj : Function.Injective f := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
    calc
      Nat.card (∀ i : Fin c.scope.length, I.domSet 0 c.scope[i.val])
        ≤ Nat.card (Fin c.scope.length → Fin 0) := Nat.card_le_card_of_injective f hinj
      _ = 0 ^ c.scope.length := by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
      _ ≤ 1 := by cases c.scope.length <;> simp

/-- Domain restriction preserves `Deficit.Bound`. -/
theorem restrict (hb : Bound d H I) (hd : ∀ x, J.domSet d x ⊆ I.domSet d x)
    (hcs : J.constraints = I.constraints) : Bound d H J := by
  intro c hc
  refine le_trans ?_ (hb c (hcs ▸ hc))
  let f := fun t : (∀ i : Fin c.scope.length, J.domSet d c.scope[i.val]) =>
    fun i => (⟨(t i).val, hd _ (t i).property⟩ : I.domSet d c.scope[i.val])
  exact Set.ncard_le_ncard_of_injOn f (fun _ ht => ht)
    (fun _ _ _ _ e => funext fun i => by
      have he := congrArg Subtype.val (congrFun e i)
      exact Subtype.ext he)

/-- Duplicate-free constraint weakening preserves `Deficit.Bound` when original constraint scopes
have nonempty domains. -/
theorem weaken (hb : Bound d H I) (hw : J.IsWeakeningOf d I)
    (hne : ∀ c ∈ I.constraints, ∀ i : Fin c.scope.length, (I.domSet d c.scope[i.val]).Nonempty)
    (hnd : ∀ c ∈ J.constraints, c.scope.Nodup) : Bound d H J := by
  classical
  intro b hbJ
  obtain ⟨a, ha, idx, hsc, hrel⟩ := hw.2.2 b hbJ
  refine le_trans ?_ (hb a ha)
  let f := fun t : (∀ i : Fin b.scope.length, J.domSet d b.scope[i.val]) =>
    fun j : Fin a.scope.length => if h : ∃ i, idx i = j then
      (⟨(t h.choose).val, by
        have es : a.scope[j.val] = b.scope[h.choose.val] :=
          (congrArg (fun k : Fin a.scope.length => a.scope[k.val]) h.choose_spec.symm).trans (hsc _)
        rw [es, ← (MultiSortedCSP.isWeakeningOf_spec hw).1]
        exact (t h.choose).property⟩ : I.domSet d a.scope[j.val])
      else (⟨(hne a ha j).choose, (hne a ha j).choose_spec⟩ : I.domSet d a.scope[j.val])
  have hf (t : ∀ i : Fin b.scope.length, J.domSet d b.scope[i.val]) (i : Fin b.scope.length) :
      (f t (idx i)).val = (t i).val := by
    have h : ∃ u, idx u = idx i := ⟨i, rfl⟩
    simp only [f, h, ↓reduceDIte]
    have heq : h.choose = i := Fin.ext ((hnd b hbJ).getElem_inj_iff.mp
      ((hsc h.choose).symm.trans ((congrArg (fun j : Fin a.scope.length => a.scope[j.val])
        h.choose_spec).trans (hsc i))))
    exact congrArg (fun j => (t j).val) heq
  apply Set.ncard_le_ncard_of_injOn f
  · intro t ht ha'
    apply ht
    have e : ((fun j => (f t j).val) ∘ idx) = (fun i => (t i).val) := funext (hf t)
    have hmem := hrel (fun j => (f t j).val) ha'
    rw [e] at hmem
    exact hmem
  · intro u _ v _ e
    exact funext fun i => Subtype.ext (by rw [← hf u i, ← hf v i, e])

/-- Cycle-consistency closure preserves `Deficit.Bound` on duplicate-free well-formed instances. -/
theorem closure (hb : Bound d H I) (hwf : ∀ c ∈ I.constraints, c.WellFormed d I.numVars)
    (hnd : ∀ c ∈ I.constraints, c.scope.Nodup) : Bound d H (I.cycleConsistentClosure d) := by
  have go (n : ℕ) : let K := (closureRound d)^[n] I
      Bound d H K ∧ ∀ c ∈ K.constraints, c.WellFormed d I.numVars ∧ c.scope.Nodup := by
    induction n with
    | zero => exact ⟨hb, fun c hc => ⟨hwf c hc, hnd c hc⟩⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let K := (closureRound d)^[n] I
      constructor
      · intro c hc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        obtain ⟨hw, hn⟩ := ih.2 a ha
        refine le_trans ?_ (ih.1 a ha)
        let f := fun t : (∀ i : Fin a.scope.length, (closureRound d K).domSet d a.scope[i.val]) =>
          fun i => (⟨(t i).val, closureRound_domSet_subset d K _ (t i).property⟩ :
            K.domSet d a.scope[i.val])
        apply Set.ncard_le_ncard_of_injOn f
        · intro t ht hpos
          exact ht ((filterConstraint_spec K.domains hw).2 (fun i => (t i).val) |>.mpr
            ⟨hpos, fun i => (f t i).property, fun i j e =>
              congrArg (fun k => (t k).val) (Fin.ext (hn.getElem_inj_iff.mp e))⟩)
        · exact fun _ _ _ _ e => funext fun i => by
            have he := congrArg Subtype.val (congrFun e i)
            exact Subtype.ext he
      · intro c hc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact ⟨(filterConstraint_spec K.domains (ih.2 a ha).1).1, (ih.2 a ha).2⟩
  exact (go (I.numVars * d + 1)).1

/-- Replacing every constraint by a strict cover drops `Deficit.Bound` from `H + 1` to `H`. -/
private theorem covers (hb : Bound d (H + 1) I)
    (hc : ∀ b ∈ J.constraints, ∃ a ∈ I.constraints,
      ∃ _ : b.scope = a.scope,
        a.domRelSet d I ⊂ ({ b with scope := a.scope } : MultiConstraint).domRelSet d I)
    (hdom : J.domains = I.domains) : Bound d H J := by
  rintro ⟨s, t⟩ hm
  obtain ⟨a, ha, e, hlt⟩ := hc _ hm
  change s = a.scope at e
  subst s
  have h : miss d I ⟨a.scope, t⟩ < miss d I a := by
    have hss : (({ a with tuples := t } : MultiConstraint).domRelSet d I)ᶜ ⊂ (a.domRelSet d I)ᶜ :=
      ⟨fun _ hn h => hn (hlt.1 h), fun sub => hlt.2 fun x hx =>
        Classical.byContradiction fun h => sub h hx⟩
    exact Set.ncard_lt_ncard hss
  have eq : miss d J ⟨a.scope, t⟩ = miss d I ⟨a.scope, t⟩ := by
    cases I; cases J; cases hdom; rfl
  rw [eq]
  exact Nat.le_of_lt_succ (lt_of_lt_of_le h (hb a ha))

/-- Pinning a variable to an existing domain value preserves `Deficit.Bound`. -/
private theorem pin (hb : Bound d H I) (hwf : I.WellFormed d) {x : ℕ} {a : Fin d}
    (ha : a ∈ I.domSet d x) :
    Bound d H (I.fixVar x a.val) := by
  have hx : x < I.numVars := by
    rw [← hwf.1]
    by_contra h
    simp [MultiSortedCSP.domSet, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt h)] at ha
  exact restrict hb (MultiSortedCSP.fixVar_spec.{0} hwf hx ha).2.1 rfl

/-- At `H = 0`, every domain-valid assignment solves `I`. -/
theorem zero (hb : Bound d 0 I) (hwf : I.WellFormed d)
    (σ : Fin I.numVars → Fin d) (hdom : ∀ x, σ x ∈ I.domSet d x.val) : σ ∈ I.solutionSet d := by
  refine ⟨hdom, fun c hc => ?_⟩
  let x := fun i : Fin c.scope.length => (⟨c.scope[i.val], (hwf.2.2 c hc).1 _
    (List.getElem_mem i.isLt)⟩ : Fin I.numVars)
  refine ⟨fun i => (x i).isLt, ?_⟩
  by_contra h
  have hn : (c.domRelSet d I)ᶜ.Nonempty := ⟨fun i => ⟨σ (x i), hdom _⟩, h⟩
  exact (Nat.not_lt_of_le (hb c hc)) ((Set.ncard_pos).mpr hn)

/-- Step 3 composite deficit drop: locally nonempty parent → duplicate-free weakening → simultaneous
strict covers → variable pin → cycle-consistency closure drops `Deficit.Bound` from `H + 1` to
`H`. -/
theorem step3 {K : MultiSortedCSP} (hb : Bound d (H + 1) I)
    (hwf : I.WellFormed d) (hloc : I.isLocallyNonempty = true)
    (hw : J.IsWeakeningOf d I) (hnd : ∀ c ∈ J.constraints, c.scope.Nodup)
    (hc : ∀ b ∈ K.constraints, ∃ a ∈ J.constraints,
      ∃ _ : b.scope = a.scope,
        a.domRelSet d J ⊂ ({ b with scope := a.scope } : MultiConstraint).domRelSet d J)
    (hdom : K.domains = J.domains) (hwfK : K.WellFormed d)
    {x : ℕ} {a : Fin d} (ha : a ∈ K.domSet d x) :
    Bound d H ((K.fixVar x a.val).cycleConsistentClosure d) := by
  have hne := ((MultiSortedCSP.isLocallyNonempty_iff hwf).mp hloc).1
  have hJ := weaken hb hw (fun c h i => hne ⟨c.scope[i.val],
    (hwf.2.2 c h).1 _ (List.getElem_mem i.isLt)⟩) hnd
  have hK := covers hJ hc hdom
  apply closure (pin hK hwfK ha) (fun c h => hwfK.2.2 c h)
  intro b h
  obtain ⟨c, hc', e, _⟩ := hc b h
  rw [e]
  exact hnd _ hc'

end Deficit

/-! ### Active-pin guard and child projection specifications -/

/-- Exact Boolean specification of `pinGuard d I x`. -/
theorem pinGuard_spec {d x : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d) (hx : x < I.numVars) :
    pinGuard d I x = true ↔ ∀ a ∈ I.domSet d x, ∀ c ∈ I.constraints, ∀ y ∈ c.scope,
      y ∈ I.shrunkVars ((I.fixVar x a.val).cycleConsistentClosure d) := by
  have h : x < I.domains.length := hwf.1.symm ▸ hx
  simp only [pinGuard, List.all_eq_true, List.any_eq_true, beq_iff_eq, exists_eq_right,
    MultiSortedCSP.domSet, Set.mem_ofPred_eq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some]
  exact ⟨fun H a ha => H a.val ha, fun H a ha => H ⟨a, hwf.2.1 _ (List.getElem_mem h) _ ha⟩ ha⟩

/-- When `pinGuard d I x = true`, arbitrary readouts of active variables agree between `I` and the
union of its shrunk-pin children `I.shrunkSubinstance d x a` over `a ∈ I.domSet d x`. -/
theorem image_pinGuard {d x : ℕ} {I : MultiSortedCSP} (hwf : I.WellFormed d)
    (hloc : I.isLocallyNonempty = true) (hx : x < I.numVars) (hg : pinGuard d I x = true)
    {ι β : Type*} (v : ι → Fin I.numVars) (hv : ∀ i, ∃ c ∈ I.constraints, (v i).val ∈ c.scope)
    (readout : (ι → Fin d) → β) (z : β) :
    (∃ σ ∈ I.solutionSet d, readout (σ ∘ v) = z) ↔
    ∃ a : I.domSet d x, ∃ τ ∈ (I.shrunkSubinstance d x a.val.val).solutionSet d,
      let S := I.shrunkVars ((I.fixVar x a.val.val).cycleConsistentClosure d)
      readout (fun i => τ ⟨S.idxOf (v i).val, List.idxOf_lt_length_of_mem (by
        obtain ⟨c, hc, hi⟩ := hv i
        exact (pinGuard_spec hwf hx).mp hg a.val a.property c hc _ hi)⟩) = z := by
  constructor
  · rintro ⟨σ, hs, rfl⟩
    let a : I.domSet d x := ⟨σ ⟨x, hx⟩, hs.1 _⟩
    have hp := (MultiSortedCSP.shrunkSubinstance_spec.{0} d I hwf hx a.property).2.2.2.2.2.2.1
    refine ⟨a, _, hp σ hs rfl, congrArg readout (funext fun i => congrArg σ (Fin.ext ?_))⟩
    exact List.getElem_idxOf _
  · rintro ⟨a, τ, ht, rfl⟩
    obtain ⟨σ, hs, _, he⟩ := MultiSortedCSP.lift_active_pin hwf hx a.property
      ((pinGuard_spec hwf hx).mp hg a.val a.property)
      (fun y _ => ((MultiSortedCSP.isLocallyNonempty_iff hwf).mp hloc).1 y) ht
    refine ⟨σ, hs, congrArg readout (funext fun i => ?_)⟩
    obtain ⟨c, hc, hi⟩ := hv i
    exact he c hc _ hi (v i).isLt

/-- Uniform multi-tape polynomial-time certificate for `pinGuard d`. -/
theorem computableInPolyTime_pinGuard (d : ℕ) :
    ComputableInPolyTime (fun p : MultiSortedCSP × ℕ => pinGuard d p.1 p.2)
      (encProd encMultiSortedCSP encUnary) encBool := by
  polytime [pinGuard, MultiSortedCSP.fixVar, MultiSortedCSP.shrunkVars]

/-- Uniform multi-tape polynomial-time certificate for `pinChild d`. -/
theorem computableInPolyTime_pinChild (d : ℕ) :
    ComputableInPolyTime (fun p : ((MultiSortedCSP × ℕ) × ℕ) × List ℕ =>
      pinChild d p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encMultiSortedCSP encUnary) encUnary) (encList encUnary))
      (encProd encMultiSortedCSP (encList encUnary)) := by
  polytime [pinChild, MultiSortedCSP.fixVar, MultiSortedCSP.shrunkVars]

end Cslib.Complexity.FinCSP.ZhukSolver

end
