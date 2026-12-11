/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.PDA.Basic
public import CslibFrontier.Computability.Automata.MPDA.Underapprox
public import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import CslibFrontier.Computability.Automata.MPDA.OneHole

/-!
# Equivalence of context-free grammars and pushdown automata

This module proves both directions of the equivalence between Mathlib's `ContextFreeGrammar` and
nondeterministic pushdown automata (`Cslib.Automata.PDA`, `PDA.FinalState`, and `PDA.EmptyStack`),
formalizing [Autebert, Berstel, and Boasson, Section 5.1][AutebertBerstelBoasson1997] and
[Hopcroft, Motwani, and Ullman, Section 6.3][Hopcroft2006]:

* **Grammar to pushdown automaton (`ContextFreeGrammar.toPDA`):** compiles a `ContextFreeGrammar T`
  into a finite one-stack `PDA` over the finite subtype of active grammar symbols via the shared
  `PushdownRule.compileMPDA` and `MPDA.prependPush` infrastructure, simulating leftmost derivations
  top-down with ε-transitions for productions and terminal-matching pops for input letters.
* **Pushdown automaton to grammar (`PDA.toCFG`):** reuses `MPDA.WellNested`,
  `MPDA.balanced_of_configLTS_mTr`, and `MPDA.IsContextOf.wellNested` to observe that every
  empty-to-empty run of a one-stack `MPDA` is well-nested, then constructs the standard state-pair
  grammar `Option (State × State)` generating the exact same language.
* **Characterization of context-free languages:** combines both translations with the
  acceptance-mode conversions in `CslibFrontier.Computability.Automata.PDA.Basic` to show that
  `L.IsContextFree` is equivalent to recognition by a finite `PDA`, a finite `PDA.FinalState`, or
  a finite `PDA.EmptyStack` (with `FiniteTransitions` over arbitrary alphabets, and without any
  transition finiteness side condition over finite alphabets).

## Main definitions

* `ContextFreeGrammar.ActiveSymbol`, `ContextFreeGrammar.toPDA`: translation from a context-free
  grammar to a finite one-stack `PDA`.
* `Cslib.Automata.PDA.toCFG`: translation from a finite-state, finite-transition `PDA` to a
  Mathlib `ContextFreeGrammar`.

## Main results

* `ContextFreeGrammar.language_toPDA`: exact language preservation for `CFG → PDA`.
* `Cslib.Automata.MPDA.wellNested_of_configLTS_mTr_one`: every empty-to-empty run of a one-stack
  `MPDA` is well-nested.
* `Cslib.Automata.PDA.language_toCFG`: exact language preservation for `PDA → CFG`.
* `Language.isContextFree_iff_exists_pda`, `Language.isContextFree_iff_exists_pdaFinalState`,
  `Language.isContextFree_iff_exists_pdaEmptyStack`: equivalence over arbitrary alphabets.
* `Language.isContextFree_iff_exists_pda_of_finite`,
  `Language.isContextFree_iff_exists_pdaFinalState_of_finite`,
  `Language.isContextFree_iff_exists_pdaEmptyStack_of_finite`: equivalence over finite alphabets.

## References

* [J.-M. Autebert, J. Berstel, L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
* [J. E. Hopcroft, R. Motwani, J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*][Hopcroft2006]
-/

public section

open Cslib Cslib.Automata

/-! ### Reindexing a one-stack PDA along equivalences -/

namespace Cslib.Automata.PDA

section Reindex

variable {State State' Symbol Γ Γ' : Type*}

private def mapOp (e : Γ → Γ') : MPDA.Op 1 Γ → MPDA.Op 1 Γ'
  | .nop => .nop
  | .push i γ => .push i (e γ)
  | .pop i γ => .pop i (e γ)

private theorem mapOp_symm_apply (e : Γ ≃ Γ') (op : MPDA.Op 1 Γ') :
    mapOp e (mapOp e.symm op) = op := by
  cases op <;> simp [mapOp]

private theorem mapOp_apply_symm (e : Γ ≃ Γ') (op : MPDA.Op 1 Γ) :
    mapOp e.symm (mapOp e op) = op := by
  cases op <;> simp [mapOp]

private def mapStacks (e : Γ → Γ') (σ : MPDA.Stacks 1 Γ) : MPDA.Stacks 1 Γ' :=
  fun i => (σ i).map e

private theorem mapOp_apply_iff (e : Γ ≃ Γ') {op : MPDA.Op 1 Γ} {σ σ' : MPDA.Stacks 1 Γ} :
    (mapOp e op).Apply (mapStacks e σ) (mapStacks e σ') ↔ op.Apply σ σ' := by
  have hσ : σ = MPDA.Stacks.single (σ 0) := MPDA.Stacks.eq_single_iff.mpr rfl
  have hσ' : σ' = MPDA.Stacks.single (σ' 0) := MPDA.Stacks.eq_single_iff.mpr rfl
  have hm : mapStacks e σ = MPDA.Stacks.single ((σ 0).map e) := MPDA.Stacks.eq_single_iff.mpr rfl
  have hm' : mapStacks e σ' = MPDA.Stacks.single ((σ' 0).map e) := MPDA.Stacks.eq_single_iff.mpr rfl
  cases op with
  | nop =>
    simp only [mapOp, MPDA.Op.apply_nop]
    constructor
    · intro h
      funext i
      exact List.map_injective_iff.mpr e.injective (congrFun h i)
    · intro h
      rw [h]
  | push i γ =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [mapOp]
    conv_lhs => rw [hm, hm']
    conv_rhs => rw [hσ, hσ']
    rw [MPDA.Op.apply_push_single, MPDA.Op.apply_push_single, MPDA.Stacks.eq_single_iff,
      MPDA.Stacks.eq_single_iff]
    change (σ' 0).map e = e γ :: (σ 0).map e ↔ σ' 0 = γ :: σ 0
    rw [← List.map_cons]
    exact (List.map_injective_iff.mpr e.injective).eq_iff
  | pop i γ =>
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [mapOp]
    conv_lhs => rw [hm, hm']
    conv_rhs => rw [hσ, hσ']
    rw [MPDA.Op.apply_pop_single, MPDA.Op.apply_pop_single]
    constructor
    · rintro ⟨t, ht, hst⟩
      cases h0 : σ 0 with
      | nil => simp [h0] at ht
      | cons x xs =>
        simp only [h0, List.map_cons, List.cons.injEq] at ht
        obtain ⟨hx, rfl⟩ := ht
        refine ⟨xs, by rw [e.injective hx], ?_⟩
        rw [MPDA.Stacks.eq_single_iff] at hst ⊢
        exact List.map_injective_iff.mpr e.injective hst
    · rintro ⟨t, ht, hst⟩
      rw [MPDA.Stacks.eq_single_iff] at hst
      change σ' 0 = t at hst
      refine ⟨t.map e, by rw [ht, List.map_cons], MPDA.Stacks.eq_single_iff.mpr ?_⟩
      change (σ' 0).map e = t.map e
      rw [hst]

/-- Reindex the control states and stack alphabet of a `PDA` along equivalences. -/
private def reindex (M : PDA State Symbol Γ) (eS : State ≃ State') (eΓ : Γ ≃ Γ') :
    PDA State' Symbol Γ' where
  Tr q μ q' := M.Tr (eS.symm q) (μ.1, mapOp eΓ.symm μ.2) (eS.symm q')
  start := eS '' M.start
  accept := eS '' M.accept

private theorem language_reindex (M : PDA State Symbol Γ) (eS : State ≃ State') (eΓ : Γ ≃ Γ') :
    Acceptor.language (M.reindex eS eΓ) = Acceptor.language M := by
  have hlift : ∀ {c c' : MPDA.Config 1 State Γ} {μs},
      M.configLTS.MTr c μs c' →
      (M.reindex eS eΓ).configLTS.MTr ⟨eS c.state, mapStacks eΓ c.contents⟩
        (μs.map fun μ => (μ.1, mapOp eΓ μ.2)) ⟨eS c'.state, mapStacks eΓ c'.contents⟩ := by
    intro c c' μs h
    induction h with
    | refl => exact .refl
    | stepL htr _ ih =>
      obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
      exact .stepL (MPDA.configLTS_tr.mpr ⟨by simpa [reindex, mapOp_apply_symm] using hctr,
        (mapOp_apply_iff eΓ).mpr happ⟩) ih
  have hunlift : ∀ {c c' : MPDA.Config 1 State' Γ'} {μs},
      (M.reindex eS eΓ).configLTS.MTr c μs c' →
      M.configLTS.MTr ⟨eS.symm c.state, mapStacks eΓ.symm c.contents⟩
        (μs.map fun μ => (μ.1, mapOp eΓ.symm μ.2))
        ⟨eS.symm c'.state, mapStacks eΓ.symm c'.contents⟩ := by
    intro c c' μs h
    induction h with
    | refl => exact .refl
    | @stepL c₁ μ c₂ _ _ htr _ ih =>
      obtain ⟨hctr, happ⟩ := MPDA.configLTS_tr.mp htr
      have hstep : M.configLTS.Tr ⟨eS.symm c₁.state, mapStacks eΓ.symm c₁.contents⟩
          (μ.1, mapOp eΓ.symm μ.2) ⟨eS.symm c₂.state, mapStacks eΓ.symm c₂.contents⟩ :=
        MPDA.configLTS_tr.mpr ⟨hctr, (mapOp_apply_iff eΓ.symm).mpr happ⟩
      exact .stepL hstep ih
  ext xs
  rw [Acceptor.mem_language, Acceptor.mem_language, PDA.accepts_iff, PDA.accepts_iff]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨s', hs', rfl⟩, μs, hred, hrun⟩
    have hm := hunlift hrun
    have hempty : mapStacks eΓ.symm (MPDA.Stacks.empty : MPDA.Stacks 1 Γ') = MPDA.Stacks.empty :=
      funext fun _ => rfl
    simp only [Equiv.symm_apply_apply, hempty] at hm
    exact ⟨s, hs, s', hs', μs.map fun μ => (μ.1, mapOp eΓ.symm μ.2),
      by simpa [Function.comp_def] using hred, hm⟩
  · rintro ⟨s, hs, s', hs', μs, hred, hrun⟩
    have hm := hlift hrun
    have hempty : mapStacks eΓ (MPDA.Stacks.empty : MPDA.Stacks 1 Γ) = MPDA.Stacks.empty :=
      funext fun _ => rfl
    simp only [hempty] at hm
    exact ⟨eS s, ⟨s, hs, rfl⟩, eS s', ⟨s', hs', rfl⟩, μs.map fun μ => (μ.1, mapOp eΓ μ.2),
      by simpa [Function.comp_def] using hred, hm⟩

private theorem reindex_finiteTransitions (M : PDA State Symbol Γ) (eS : State ≃ State')
    (eΓ : Γ ≃ Γ') (hfin : M.FiniteTransitions) : (M.reindex eS eΓ).FiniteTransitions := by
  refine (hfin.image fun t =>
    ⟨eS t.src, t.symbol, mapOp eΓ t.op, eS t.dst⟩).subset ?_
  rintro ⟨src, sym, op, dst⟩ ht
  refine ⟨⟨eS.symm src, sym, mapOp eΓ.symm op, eS.symm dst⟩, ht, ?_⟩
  simp [mapOp_symm_apply]

end Reindex

end Cslib.Automata.PDA

/-! ### Part 1: Context-free grammar to pushdown automaton -/

namespace ContextFreeGrammar

variable {T : Type*}

/-- The grammar symbols (terminals and nonterminals) appearing as the start symbol or in some rule
of `g`. Because `g.rules` is a `Finset`, this type is always finite even when `T` or `g.NT` is
infinite. -/
abbrev ActiveSymbol (g : ContextFreeGrammar T) : Type _ :=
  {s : Symbol T g.NT // s = .nonterminal g.initial ∨
    ∃ r ∈ g.rules, s = .nonterminal r.input ∨ s ∈ r.output}

/-- `g.ActiveSymbol` is always finite. -/
instance (g : ContextFreeGrammar T) : Finite g.ActiveSymbol := by
  classical
  let syms : Finset (Symbol T g.NT) :=
    insert (.nonterminal g.initial)
      (g.rules.biUnion fun r => insert (.nonterminal r.input) r.output.toFinset)
  have hfin : ({s : Symbol T g.NT | s = .nonterminal g.initial ∨
      ∃ r ∈ g.rules, s = .nonterminal r.input ∨ s ∈ r.output}).Finite := by
    refine syms.finite_toSet.subset ?_
    intro s hs
    rcases hs with rfl | ⟨r, hr, rfl | hmem⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hmem)⟩)
  exact hfin.to_subtype

/-- Lift the right-hand side of a rule `r ∈ g.rules` into `g.ActiveSymbol`. -/
private def liftOutput (g : ContextFreeGrammar T) (r : ContextFreeRule T g.NT)
    (hr : r ∈ g.rules) : List g.ActiveSymbol :=
  r.output.attach.map fun ⟨s, hs⟩ => ⟨s, Or.inr ⟨r, hr, Or.inr hs⟩⟩

private theorem map_val_liftOutput (g : ContextFreeGrammar T) (r : ContextFreeRule T g.NT)
    (hr : r ∈ g.rules) : (g.liftOutput r hr).map Subtype.val = r.output := by
  refine List.ext_getElem (by simp [liftOutput]) fun i hi _ => ?_
  simp [liftOutput]

/-- The stack-replacement rules simulating `g` top-down on a single-state stack:
* For each production `r ∈ g.rules`, pop `.nonterminal r.input` on ε and push `r.output`.
* For each active terminal `a`, pop `.terminal a` while reading `some a` and push `[]`. -/
def toPushdownRules (g : ContextFreeGrammar T) :
    Set (PushdownRule Unit T g.ActiveSymbol) :=
  {p | (∃ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules),
      p = ⟨(), none, ⟨.nonterminal r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩, (), g.liftOutput r hr⟩) ∨
    (∃ (a : T) (ha : (Symbol.terminal a : Symbol T g.NT) = Symbol.nonterminal g.initial ∨
        ∃ r ∈ g.rules, (Symbol.terminal a : Symbol T g.NT) = Symbol.nonterminal r.input ∨
          Symbol.terminal a ∈ r.output),
      p = ⟨(), some a, ⟨.terminal a, ha⟩, (), []⟩)}

/-- `g.toPushdownRules` is always finite. -/
theorem toPushdownRules_finite (g : ContextFreeGrammar T) : g.toPushdownRules.Finite := by
  let f₁ : g.rules → PushdownRule Unit T g.ActiveSymbol :=
    fun ⟨r, hr⟩ =>
      ⟨(), none, ⟨.nonterminal r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩, (), g.liftOutput r hr⟩
  let f₂ : g.ActiveSymbol → Option (PushdownRule Unit T g.ActiveSymbol) :=
    fun ⟨s, hs⟩ => match s, hs with
      | .terminal a, ha => some ⟨(), some a, ⟨.terminal a, ha⟩, (), []⟩
      | .nonterminal _, _ => none
  have h₁ : (Set.range f₁).Finite := Set.finite_range f₁
  have h₂ : {p | some p ∈ Set.range f₂}.Finite :=
    Set.Finite.of_finite_image ((Set.finite_range f₂).subset (by rintro _ ⟨p, hp, rfl⟩; exact hp))
      (fun _ _ _ _ h => Option.some.inj h)
  refine (h₁.union h₂).subset ?_
  intro p hp
  rcases hp with ⟨r, hr, rfl⟩ | ⟨a, ha, rfl⟩
  · exact Or.inl ⟨⟨r, hr⟩, rfl⟩
  · exact Or.inr ⟨⟨.terminal a, ha⟩, rfl⟩

/-- The finite one-stack `PDA` simulating a context-free grammar `g` by top-down leftmost
expansion. -/
def toPDA (g : ContextFreeGrammar T) :
    PDA (Option (PushdownRule.SimState g.toPushdownRules)) T g.ActiveSymbol :=
  ⟨(PushdownRule.compileMPDA g.toPushdownRules {()} {()}).prependPush
    ⟨.nonterminal g.initial, Or.inl rfl⟩⟩

/-- `g.toPDA` always has finitely many transitions. -/
theorem toPDA_finiteTransitions (g : ContextFreeGrammar T) : g.toPDA.FiniteTransitions :=
  MPDA.prependPush_finiteTransitions ((Set.finite_singleton ()).image _)
    (PushdownRule.compileMPDA_finiteTransitions {()} {()} g.toPushdownRules_finite)

private theorem replaceLTS_append_right {g : ContextFreeGrammar T}
    {σ σ' τ : List g.ActiveSymbol} {νs : List (Option T)}
    (h : (PushdownRule.replaceLTS g.toPushdownRules).MTr
      ⟨(), MPDA.Stacks.single σ⟩ νs ⟨(), MPDA.Stacks.single σ'⟩) :
    (PushdownRule.replaceLTS g.toPushdownRules).MTr
      ⟨(), MPDA.Stacks.single (σ ++ τ)⟩ νs ⟨(), MPDA.Stacks.single (σ' ++ τ)⟩ := by
  generalize hc₁ : (⟨(), MPDA.Stacks.single σ⟩ : MPDA.Config 1 Unit g.ActiveSymbol) = c₁ at h
  generalize hc₂ : (⟨(), MPDA.Stacks.single σ'⟩ : MPDA.Config 1 Unit g.ActiveSymbol) = c₂ at h
  induction h generalizing σ with
  | refl =>
    have hEq := congrFun (congrArg MPDA.Config.contents (hc₁.trans hc₂.symm)) 0
    simp only [MPDA.Stacks.single] at hEq
    subst hEq
    exact .refl
  | @stepL c₁ a c₂ νs c₃ htr _ ih =>
    subst hc₁
    obtain ⟨r, hr, -, rfl, -, tail, htop, hnext⟩ := PushdownRule.replaceLTS_tr.mp htr
    simp only [MPDA.Stacks.single] at htop
    subst htop
    have hσ₂ : c₂.contents = MPDA.Stacks.single (r.push ++ tail) :=
      MPDA.Stacks.eq_single_iff.mpr hnext
    have hstep : (PushdownRule.replaceLTS g.toPushdownRules).Tr
        ⟨(), MPDA.Stacks.single ((r.pop :: tail) ++ τ)⟩ r.label
        ⟨(), MPDA.Stacks.single ((r.push ++ tail) ++ τ)⟩ :=
      PushdownRule.replaceLTS_tr.mpr
        ⟨r, hr, rfl, rfl, rfl, tail ++ τ,
          by simp [MPDA.Stacks.single], by simp [MPDA.Stacks.single]⟩
    exact .stepL hstep (ih (MPDA.Config.ext rfl hσ₂.symm) hc₂)

private theorem replaceLTS_append_split {g : ContextFreeGrammar T} :
    ∀ {νs : List (Option T)} {α β : List g.ActiveSymbol},
      (PushdownRule.replaceLTS g.toPushdownRules).MTr
        ⟨(), MPDA.Stacks.single (α ++ β)⟩ νs ⟨(), MPDA.Stacks.single []⟩ →
      ∃ νs₁ νs₂, νs = νs₁ ++ νs₂ ∧
        (PushdownRule.replaceLTS g.toPushdownRules).MTr
          ⟨(), MPDA.Stacks.single α⟩ νs₁ ⟨(), MPDA.Stacks.single []⟩ ∧
        (PushdownRule.replaceLTS g.toPushdownRules).MTr
          ⟨(), MPDA.Stacks.single β⟩ νs₂ ⟨(), MPDA.Stacks.single []⟩
  | νs, [], β, h => ⟨[], νs, rfl, .refl, h⟩
  | [], x :: α, β, h => by
    have hEq := congrFun (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ h)) 0
    simp [MPDA.Stacks.single] at hEq
  | a :: νs, x :: α, β, h => by
    obtain ⟨c₂, htr, hrest⟩ := LTS.MTr.cons_iff.mp h
    obtain ⟨r, hr, -, rfl, -, tail, htop, hnext⟩ := PushdownRule.replaceLTS_tr.mp htr
    simp only [MPDA.Stacks.single, List.cons_append, List.cons.injEq] at htop
    obtain ⟨rfl, rfl⟩ := htop
    have hσ₂ : c₂.contents = MPDA.Stacks.single ((r.push ++ α) ++ β) :=
      MPDA.Stacks.eq_single_iff.mpr (by simpa [List.append_assoc] using hnext)
    have hc₂ : c₂ = ⟨(), MPDA.Stacks.single ((r.push ++ α) ++ β)⟩ :=
      MPDA.Config.ext rfl hσ₂
    have hrest' : (PushdownRule.replaceLTS g.toPushdownRules).MTr
        ⟨(), MPDA.Stacks.single ((r.push ++ α) ++ β)⟩ νs ⟨(), MPDA.Stacks.single []⟩ :=
      hc₂ ▸ hrest
    obtain ⟨νs₁, νs₂, rfl, h₁, h₂⟩ := replaceLTS_append_split hrest'
    have hstep : (PushdownRule.replaceLTS g.toPushdownRules).Tr
        ⟨(), MPDA.Stacks.single (r.pop :: α)⟩ r.label ⟨(), MPDA.Stacks.single (r.push ++ α)⟩ :=
      PushdownRule.replaceLTS_tr.mpr ⟨r, hr, rfl, rfl, rfl, α, rfl, rfl⟩
    exact ⟨r.label :: νs₁, νs₂, rfl, .stepL hstep h₁, h₂⟩

private theorem replaceLTS_of_terminals {g : ContextFreeGrammar T} :
    ∀ {σ : List g.ActiveSymbol} {w : List T},
      σ.map Subtype.val = w.map Symbol.terminal →
      (PushdownRule.replaceLTS g.toPushdownRules).MTr
        ⟨(), MPDA.Stacks.single σ⟩ (w.map some) ⟨(), MPDA.Stacks.single []⟩
  | [], [], _ => .refl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | ⟨s, hs⟩ :: σ, a :: w, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hs_eq, htail⟩ := h
    have hterm : (Symbol.terminal a : Symbol T g.NT) = Symbol.nonterminal g.initial ∨
        ∃ r ∈ g.rules, (Symbol.terminal a : Symbol T g.NT) = Symbol.nonterminal r.input ∨
          Symbol.terminal a ∈ r.output := hs_eq ▸ hs
    have heq : (⟨s, hs⟩ : g.ActiveSymbol) = ⟨.terminal a, hterm⟩ := Subtype.ext hs_eq
    rw [heq]
    have hstep : (PushdownRule.replaceLTS g.toPushdownRules).Tr
        ⟨(), MPDA.Stacks.single (⟨.terminal a, hterm⟩ :: σ)⟩ (some a) ⟨(), MPDA.Stacks.single σ⟩ :=
      PushdownRule.replaceLTS_tr.mpr ⟨⟨(), some a, ⟨.terminal a, hterm⟩, (), []⟩,
        Or.inr ⟨a, hterm, rfl⟩, rfl, rfl, rfl, σ, rfl, rfl⟩
    exact .stepL hstep (replaceLTS_of_terminals htail)

private theorem derives_of_replaceLTS_mTr {g : ContextFreeGrammar T}
    {σ : List g.ActiveSymbol} {νs : List (Option T)}
    (h : (PushdownRule.replaceLTS g.toPushdownRules).MTr
      ⟨(), MPDA.Stacks.single σ⟩ νs ⟨(), MPDA.Stacks.single []⟩) :
    g.Derives (σ.map Subtype.val) (νs.reduceOption.map Symbol.terminal) := by
  generalize hc₁ : (⟨(), MPDA.Stacks.single σ⟩ : MPDA.Config 1 Unit g.ActiveSymbol) = c₁ at h
  generalize hc₂ : (⟨(), MPDA.Stacks.single []⟩ : MPDA.Config 1 Unit g.ActiveSymbol) = c₂ at h
  induction h generalizing σ with
  | refl =>
    have hEq := congrFun (congrArg MPDA.Config.contents (hc₁.trans hc₂.symm)) 0
    simp only [MPDA.Stacks.single] at hEq
    subst hEq
    exact .refl _
  | @stepL c₁ a c₂ νs c₃ htr _ ih =>
    subst hc₁
    obtain ⟨p, hp, -, rfl, -, tail, htop, hnext⟩ := PushdownRule.replaceLTS_tr.mp htr
    simp only [MPDA.Stacks.single] at htop
    subst htop
    have hσ₂ : c₂.contents = MPDA.Stacks.single (p.push ++ tail) :=
      MPDA.Stacks.eq_single_iff.mpr hnext
    have hih := ih (MPDA.Config.ext rfl hσ₂.symm) hc₂
    rcases hp with ⟨r, hr, rfl⟩ | ⟨b, hb, rfl⟩
    · dsimp only at hih ⊢
      rw [List.map_append, map_val_liftOutput] at hih
      have hred : (none :: νs).reduceOption = νs.reduceOption := by
        rw [← List.singleton_append, List.reduceOption_append]; rfl
      rw [hred]
      exact (show g.Produces (.nonterminal r.input :: tail.map Subtype.val)
        (r.output ++ tail.map Subtype.val) from ⟨r, hr, .head _⟩).trans_derives hih
    · dsimp only at hih ⊢
      rw [List.nil_append] at hih
      have hred : (some b :: νs).reduceOption = b :: νs.reduceOption := by
        rw [← List.singleton_append, List.reduceOption_append]; rfl
      rw [hred, List.map_cons, List.map_cons]
      simpa using hih.append_left [.terminal b]

private theorem replaceLTS_mTr_of_derives {g : ContextFreeGrammar T}
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) :
    ∀ {σ : List g.ActiveSymbol} {w : List T}, σ.map Subtype.val = u →
      (∀ τ : List g.ActiveSymbol, τ.map Subtype.val = v →
        ∃ νs : List (Option T), νs.reduceOption = w ∧
          (PushdownRule.replaceLTS g.toPushdownRules).MTr
            ⟨(), MPDA.Stacks.single τ⟩ νs ⟨(), MPDA.Stacks.single []⟩) →
      ∃ νs : List (Option T), νs.reduceOption = w ∧
        (PushdownRule.replaceLTS g.toPushdownRules).MTr
          ⟨(), MPDA.Stacks.single σ⟩ νs ⟨(), MPDA.Stacks.single []⟩ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro σ w hσ hbase
    exact hbase σ hσ
  | @head u₁ u₂ hprod _ ih =>
    intro σ w hσ hbase
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    rw [hpq] at hσ
    obtain ⟨σ₁, σ₂, hσeq, hσ₁, hσ₂⟩ := List.map_eq_append_iff.mp hσ
    obtain ⟨σ_p, σ_mid, hσ₁eq, hσp, hσmid⟩ := List.map_eq_append_iff.mp hσ₁
    obtain ⟨s_r, rfl, hs_r⟩ := List.map_eq_singleton_iff.mp hσmid
    have hτ_map : (σ_p ++ g.liftOutput r hr ++ σ₂).map Subtype.val = p ++ r.output ++ q := by
      simp [hσp, map_val_liftOutput, hσ₂]
    obtain ⟨νs, hred, hrun⟩ := ih hτ_map hbase
    rw [List.append_assoc] at hrun
    obtain ⟨νs₁, νs₂, rfl, hrun₁, hrun₂⟩ := replaceLTS_append_split hrun
    have hstep : (PushdownRule.replaceLTS g.toPushdownRules).Tr
        ⟨(), MPDA.Stacks.single (s_r :: σ₂)⟩ none
        ⟨(), MPDA.Stacks.single (g.liftOutput r hr ++ σ₂)⟩ := by
      refine PushdownRule.replaceLTS_tr.mpr
        ⟨⟨(), none, ⟨.nonterminal r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩, (),
          g.liftOutput r hr⟩, Or.inl ⟨r, hr, rfl⟩, rfl, rfl, rfl, σ₂, ?_, rfl⟩
      simp only [MPDA.Stacks.single, List.cons.injEq, and_true]
      exact Subtype.ext hs_r
    have hcomb : (PushdownRule.replaceLTS g.toPushdownRules).MTr
        ⟨(), MPDA.Stacks.single (σ_p ++ (s_r :: σ₂))⟩ (νs₁ ++ none :: νs₂)
        ⟨(), MPDA.Stacks.single []⟩ :=
      (replaceLTS_append_right hrun₁).comp _ (.stepL hstep hrun₂)
    refine ⟨νs₁ ++ none :: νs₂, ?_, ?_⟩
    · simpa [List.reduceOption_append, List.reduceOption] using hred
    · rwa [hσeq, hσ₁eq, List.append_assoc, List.singleton_append]

/-- `ContextFreeGrammar.toPDA` generates the exact same language as `g`. -/
theorem language_toPDA (g : ContextFreeGrammar T) : Acceptor.language g.toPDA = g.language := by
  ext w
  rw [Acceptor.mem_language, ContextFreeGrammar.mem_language_iff]
  simp only [Acceptor.Accepts, toPDA]
  have hvis : ∀ μ ∈ w.map some, μ ≠ (HasTau.τ : Option T) := by
    intro μ hμ
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hμ
    exact Option.some_ne_none x
  let s₀ : g.ActiveSymbol := ⟨.nonterminal g.initial, Or.inl rfl⟩
  constructor
  · rintro ⟨_, rfl, _, ⟨_, ⟨_, rfl, rfl⟩, rfl⟩, hrun⟩
    obtain ⟨_, hs₀, hrun'⟩ := MPDA.prependPush_inputLTS_sMTr_iff.mp hrun
    simp only [PushdownRule.compileMPDA_start, Set.mem_image, Set.mem_singleton_iff] at hs₀
    obtain ⟨⟨⟩, -, rfl⟩ := hs₀
    have hsm : (PushdownRule.replaceLTS g.toPushdownRules).SMTr
        ⟨(), MPDA.Stacks.single [s₀]⟩ (w.map some) ⟨(), MPDA.Stacks.empty⟩ :=
      (PushdownRule.compileMPDA_sMTr_iff g.toPushdownRules {()} {()}).mp hrun'
    obtain ⟨νs, hνs, hmtr⟩ := (LTS.sMTr_iff_exists_mTr_filter hvis).mp hsm
    rw [εNA.filter_ne_τ_eq_map_some] at hνs
    have hred : νs.reduceOption = w :=
      List.map_injective_iff.mpr (fun _ _ => Option.some.inj) hνs
    rw [MPDA.Stacks.empty_eq_single] at hmtr
    simpa [s₀, hred] using derives_of_replaceLTS_mTr hmtr
  · intro hder
    obtain ⟨νs, hred, hmtr⟩ := replaceLTS_mTr_of_derives hder (σ := [s₀]) (w := w) rfl
      fun τ hτ => ⟨w.map some, by simp [List.reduceOption], replaceLTS_of_terminals hτ⟩
    rw [← MPDA.Stacks.empty_eq_single] at hmtr
    have hsm : (PushdownRule.replaceLTS g.toPushdownRules).SMTr
        ⟨(), MPDA.Stacks.single [s₀]⟩ (w.map some) ⟨(), MPDA.Stacks.empty⟩ :=
      (LTS.sMTr_iff_exists_mTr_filter hvis).mpr
        ⟨νs, by rw [εNA.filter_ne_τ_eq_map_some, hred], hmtr⟩
    have hcomp :=
      (PushdownRule.compileMPDA_sMTr_iff g.toPushdownRules {()} {()}).mpr hsm
    refine ⟨none, rfl, some (.ready ()), ⟨.ready (), ⟨(), rfl, rfl⟩, rfl⟩, ?_⟩
    exact MPDA.prependPush_inputLTS_sMTr_iff.mpr
      ⟨PushdownRule.SimState.ready (), ⟨(), rfl, rfl⟩, hcomp⟩

end ContextFreeGrammar

/-! ### Part 2: Pushdown automaton to context-free grammar -/

namespace Cslib.Automata

/-- Every empty-to-empty run of a one-stack `MPDA` is well-nested, obtained directly from
`MPDA.balanced_of_configLTS_mTr` and `MPDA.IsContextOf.wellNested`. -/
theorem MPDA.wellNested_of_configLTS_mTr_one {State Symbol Γ : Type*}
    {M : MPDA 1 State Symbol Γ} {s s' : State} {w : List (Symbol × MPDA.Op 1 Γ)}
    (h : M.configLTS.MTr ⟨s, MPDA.Stacks.empty⟩ w ⟨s', MPDA.Stacks.empty⟩) :
    MPDA.WellNested w := by
  have hctx : MPDA.IsContextOf 0 w := fun μ _ => by
    cases hμ : μ.2 with
    | nop => left; rfl
    | push i _ => right; exact congrArg some (Subsingleton.elim i 0)
    | pop i _ => right; exact congrArg some (Subsingleton.elim i 0)
  exact hctx.wellNested h (MPDA.balanced_of_configLTS_mTr h 0).1
    (MPDA.balanced_of_configLTS_mTr h 0).2

namespace PDA

section ToCFG

variable {State : Type} {T Γ : Type*}

private def optTerm {N : Type*} (a : Option T) : List (Symbol T N) :=
  match a with
  | none => []
  | some b => [.terminal b]

private theorem optTerm_eq_map {N : Type*} (a : Option T) :
    optTerm (N := N) a = (Option.toList a).map Symbol.terminal := by
  cases a <;> rfl

open Classical in
/-- The finite rule set of `M.toCFG hfin`. -/
private noncomputable def toCFGRules (M : PDA State T Γ) [Finite State]
    (hfin : M.FiniteTransitions) : Finset (ContextFreeRule T (Option (State × State))) :=
  let Tfin := hfin.toFinset
  let Fstart : Finset (ContextFreeRule T (Option (State × State))) :=
    ((Set.toFinite M.start).prod (Set.toFinite M.accept)).toFinset.image
      fun ⟨s, t⟩ => ⟨none, [.nonterminal (some (s, t))]⟩
  let Frefl : Finset (ContextFreeRule T (Option (State × State))) :=
    (Set.toFinite (Set.univ : Set State)).toFinset.image
      fun p => ⟨some (p, p), []⟩
  let Fcomp : Finset (ContextFreeRule T (Option (State × State))) :=
    (Set.toFinite (Set.univ : Set (State × State × State))).toFinset.image
      fun ⟨p, q, r⟩ =>
        ⟨some (p, r), [.nonterminal (some (p, q)), .nonterminal (some (q, r))]⟩
  let Fnop : Finset (ContextFreeRule T (Option (State × State))) :=
    Tfin.biUnion fun t =>
      match t.op with
      | .nop => {⟨some (t.src, t.dst), optTerm t.symbol⟩}
      | _ => ∅
  let FpushPop : Finset (ContextFreeRule T (Option (State × State))) :=
    (Tfin ×ˢ Tfin).biUnion fun ⟨t₁, t₂⟩ =>
      match t₁.op, t₂.op with
      | .push 0 γ₁, .pop 0 γ₂ =>
        if γ₁ = γ₂ then
          {⟨some (t₁.src, t₂.dst),
            optTerm t₁.symbol ++ [.nonterminal (some (t₁.dst, t₂.src))] ++ optTerm t₂.symbol⟩}
        else ∅
      | _, _ => ∅
  Fstart ∪ Frefl ∪ Fcomp ∪ Fnop ∪ FpushPop

/-- The context-free grammar associated with a finite-state, finite-transition one-stack `PDA`.
Nonterminals are `none` (the start symbol) and `some (p, q)` (representing balanced runs from
control state `p` to control state `q`). -/
noncomputable def toCFG (M : PDA State T Γ) [Finite State] (hfin : M.FiniteTransitions) :
    ContextFreeGrammar T where
  NT := Option (State × State)
  initial := none
  rules := toCFGRules M hfin

private theorem mem_toCFG_rules_start {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) {s t : State} (hs : s ∈ M.start) (ht : t ∈ M.accept) :
    ⟨none, [.nonterminal (some (s, t))]⟩ ∈ (M.toCFG hfin).rules := by
  classical
  change _ ∈ toCFGRules M hfin
  unfold toCFGRules
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(s, t), (Set.Finite.mem_toFinset _).mpr ⟨hs, ht⟩, rfl⟩))))

private theorem mem_toCFG_rules_refl {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) (p : State) :
    ⟨some (p, p), []⟩ ∈ (M.toCFG hfin).rules := by
  classical
  change _ ∈ toCFGRules M hfin
  unfold toCFGRules
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨p, (Set.Finite.mem_toFinset _).mpr trivial, rfl⟩))))

private theorem mem_toCFG_rules_comp {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) (p q r : State) :
    ⟨some (p, r), [.nonterminal (some (p, q)), .nonterminal (some (q, r))]⟩ ∈
      (M.toCFG hfin).rules := by
  classical
  change _ ∈ toCFGRules M hfin
  unfold toCFGRules
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(p, q, r), (Set.Finite.mem_toFinset _).mpr trivial, rfl⟩)))

private theorem mem_toCFG_rules_nop {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) {p q : State} {a : Option T} (h : M.Tr p (a, .nop) q) :
    ⟨some (p, q), optTerm a⟩ ∈ (M.toCFG hfin).rules := by
  classical
  change _ ∈ toCFGRules M hfin
  unfold toCFGRules
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨⟨p, a, .nop, q⟩, (Set.Finite.mem_toFinset _).mpr h,
      Finset.mem_singleton_self _⟩))

private theorem mem_toCFG_rules_pushPop {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) {p₁ p₂ p₃ p₄ : State} {a b : Option T} {γ : Γ}
    (h₁ : M.Tr p₁ (a, .push 0 γ) p₂) (h₂ : M.Tr p₃ (b, .pop 0 γ) p₄) :
    ⟨some (p₁, p₄), optTerm a ++ [.nonterminal (some (p₂, p₃))] ++ optTerm b⟩ ∈
      (M.toCFG hfin).rules := by
  classical
  change _ ∈ toCFGRules M hfin
  unfold toCFGRules
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨(⟨p₁, a, .push 0 γ, p₂⟩, ⟨p₃, b, .pop 0 γ, p₄⟩),
      Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr h₁,
        (Set.Finite.mem_toFinset _).mpr h₂⟩,
      by simp only [↓reduceIte]; exact Finset.mem_singleton_self _⟩)

private theorem derives_of_wellNested {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) {w : List (Option T × MPDA.Op 1 Γ)} (hw : MPDA.WellNested w) :
    ∀ {p q : State}, M.MTr p w q →
      (M.toCFG hfin).Derives [.nonterminal (some (p, q))]
        ((w.map Prod.fst).reduceOption.map Symbol.terminal) := by
  induction hw with
  | nil =>
    intro p q hm
    obtain rfl := LTS.MTr.nil_eq _ hm
    exact ContextFreeGrammar.Produces.single
      ⟨⟨some (p, p), []⟩, mem_toCFG_rules_refl hfin p, ContextFreeRule.Rewrites.input_output⟩
  | @nop a w _ ih =>
    intro p q hm
    obtain ⟨p₁, htr, hrest⟩ := LTS.MTr.cons_iff.mp hm
    have hcomp : (M.toCFG hfin).Produces [.nonterminal (some (p, q))]
        [.nonterminal (some (p, p₁)), .nonterminal (some (p₁, q))] :=
      ⟨_, mem_toCFG_rules_comp hfin p p₁ q, ContextFreeRule.Rewrites.input_output⟩
    have hfirst : (M.toCFG hfin).Derives [.nonterminal (some (p, p₁))] (optTerm a) :=
      ContextFreeGrammar.Produces.single
        ⟨_, mem_toCFG_rules_nop hfin htr, ContextFreeRule.Rewrites.input_output⟩
    have hsecond := ih hrest
    have hcomb := hcomp.trans_derives (ContextFreeGrammar.Derives.append hfirst hsecond)
    have hred : (((a, MPDA.Op.nop (n := 1) (Γ := Γ)) :: w).map Prod.fst).reduceOption =
        a.toList ++ (w.map Prod.fst).reduceOption := by
      rw [List.map_cons, ← List.singleton_append, List.reduceOption_append]
      cases a <;> rfl
    rw [hred]
    simpa [optTerm_eq_map, List.map_append] using hcomb
  | @pushPop a b i γ w₁ w₂ _ _ ih₁ ih₂ =>
    intro p q hm
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨p₁, hpush, hrest⟩ := LTS.MTr.cons_iff.mp hm
    obtain ⟨p₂, hm₁, hrest⟩ := LTS.MTr.split hrest
    obtain ⟨p₃, hpop, hm₂⟩ := LTS.MTr.cons_iff.mp hrest
    have hcomp : (M.toCFG hfin).Produces [.nonterminal (some (p, q))]
        [.nonterminal (some (p, p₃)), .nonterminal (some (p₃, q))] :=
      ⟨_, mem_toCFG_rules_comp hfin p p₃ q, ContextFreeRule.Rewrites.input_output⟩
    have hpp : (M.toCFG hfin).Produces [.nonterminal (some (p, p₃))]
        (optTerm a ++ [.nonterminal (some (p₁, p₂))] ++ optTerm b) :=
      ⟨_, mem_toCFG_rules_pushPop hfin hpush hpop, ContextFreeRule.Rewrites.input_output⟩
    have hinner : (M.toCFG hfin).Derives (optTerm a ++ [.nonterminal (some (p₁, p₂))] ++ optTerm b)
        (optTerm a ++ ((w₁.map Prod.fst).reduceOption.map Symbol.terminal) ++ optTerm b) :=
      ((ih₁ hm₁).append_left (optTerm a)).append_right (optTerm b)
    have hleft := hpp.trans_derives hinner
    have hright := ih₂ hm₂
    have hcomb := hcomp.trans_derives (ContextFreeGrammar.Derives.append hleft hright)
    have hred : (((a, MPDA.Op.push 0 γ) :: (w₁ ++ (b, MPDA.Op.pop 0 γ) :: w₂)).map
        Prod.fst).reduceOption =
        Option.toList a ++ (w₁.map Prod.fst).reduceOption ++ Option.toList b ++
          (w₂.map Prod.fst).reduceOption := by
      rw [List.map_cons, List.map_append, List.map_cons,
        ← List.singleton_append (x := a), ← List.singleton_append (x := b),
        List.reduceOption_append, List.reduceOption_append, List.reduceOption_append]
      cases a <;> cases b <;> simp [List.append_assoc]
    rw [hred]
    simp only [optTerm_eq_map, List.map_append, List.append_assoc] at hcomb ⊢
    exact hcomb

/-- Semantic interpretation of a sentential form of `M.toCFG`: concatenates the accepted /
balanced-run words of its symbols. -/
private def Eval (M : PDA State T Γ) :
    List (Symbol T (Option (State × State))) → List T → Prop
  | [], xs => xs = []
  | .terminal a :: u, xs => ∃ ys, xs = a :: ys ∧ Eval M u ys
  | .nonterminal none :: u, xs => ∃ x y, xs = x ++ y ∧ Acceptor.Accepts M x ∧ Eval M u y
  | .nonterminal (some (p, q)) :: u, xs =>
      ∃ x y, xs = x ++ y ∧
        M.inputLTS.SMTr ⟨p, MPDA.Stacks.empty⟩ (x.map some) ⟨q, MPDA.Stacks.empty⟩ ∧
        Eval M u y

private theorem eval_map_terminal (M : PDA State T Γ) :
    ∀ xs : List T, Eval M (xs.map Symbol.terminal) xs
  | [] => rfl
  | _ :: xs => ⟨xs, rfl, eval_map_terminal M xs⟩

private theorem eval_append {M : PDA State T Γ} :
    ∀ {u v : List (Symbol T (Option (State × State)))} {xs : List T},
      Eval M (u ++ v) xs ↔ ∃ x y, xs = x ++ y ∧ Eval M u x ∧ Eval M v y
  | [], v, xs => by
    simp only [List.nil_append, Eval]
    exact ⟨fun h => ⟨[], xs, rfl, rfl, h⟩, by rintro ⟨_, _, rfl, rfl, h⟩; exact h⟩
  | .terminal a :: u, v, xs => by
    simp only [List.cons_append, Eval]
    constructor
    · rintro ⟨ys, rfl, h⟩
      obtain ⟨x, y, rfl, hx, hy⟩ := eval_append.mp h
      exact ⟨a :: x, y, rfl, ⟨x, rfl, hx⟩, hy⟩
    · rintro ⟨_, y, rfl, ⟨x, rfl, hx⟩, hy⟩
      exact ⟨x ++ y, rfl, eval_append.mpr ⟨x, y, rfl, hx, hy⟩⟩
  | .nonterminal none :: u, v, xs => by
    simp only [List.cons_append, Eval]
    constructor
    · rintro ⟨x₁, ys, rfl, hacc, h⟩
      obtain ⟨x₂, y, rfl, hx₂, hy⟩ := eval_append.mp h
      exact ⟨x₁ ++ x₂, y, by simp [List.append_assoc], ⟨x₁, x₂, rfl, hacc, hx₂⟩, hy⟩
    · rintro ⟨_, y, rfl, ⟨x₁, x₂, rfl, hacc, hx₂⟩, hy⟩
      exact ⟨x₁, x₂ ++ y, by simp [List.append_assoc], hacc, eval_append.mpr ⟨x₂, y, rfl, hx₂, hy⟩⟩
  | .nonterminal (some (p, q)) :: u, v, xs => by
    simp only [List.cons_append, Eval]
    constructor
    · rintro ⟨x₁, ys, rfl, hrun, h⟩
      obtain ⟨x₂, y, rfl, hx₂, hy⟩ := eval_append.mp h
      exact ⟨x₁ ++ x₂, y, by simp [List.append_assoc], ⟨x₁, x₂, rfl, hrun, hx₂⟩, hy⟩
    · rintro ⟨_, y, rfl, ⟨x₁, x₂, rfl, hrun, hx₂⟩, hy⟩
      exact ⟨x₁, x₂ ++ y, by simp [List.append_assoc], hrun, eval_append.mpr ⟨x₂, y, rfl, hx₂, hy⟩⟩

private theorem eval_optTerm_iff {M : PDA State T Γ} {a : Option T} {xs : List T} :
    Eval M (optTerm a) xs ↔ xs = Option.toList a := by
  cases a <;> simp [optTerm, Eval]

private theorem eval_of_rule {M : PDA State T Γ} [Finite State] (hfin : M.FiniteTransitions)
    {r : ContextFreeRule T (Option (State × State))} (hr : r ∈ (M.toCFG hfin).rules)
    {xs : List T} (h : Eval M r.output xs) : Eval M [.nonterminal r.input] xs := by
  classical
  change r ∈ toCFGRules M hfin at hr
  simp only [toCFGRules, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_product, Set.Finite.mem_toFinset] at hr
  rcases hr with (((⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ | ⟨p, -, rfl⟩) | ⟨⟨p, q, r'⟩, -, rfl⟩) |
      ⟨t, ht, hmem⟩) | ⟨⟨t₁, t₂⟩, ⟨ht₁, ht₂⟩, hmem⟩
  · simp only [Eval] at h ⊢
    obtain ⟨x, y, rfl, hrun, rfl⟩ := h
    rw [List.append_nil]
    exact ⟨x, [], by simp, ⟨s, hs, t, ht, hrun⟩, rfl⟩
  · simp only [Eval] at h ⊢
    subst h
    exact ⟨[], [], rfl, LTS.SMTr.refl _ _, rfl⟩
  · simp only [Eval] at h ⊢
    obtain ⟨x₁, ys, rfl, hrun₁, x₂, y, rfl, hrun₂, rfl⟩ := h
    rw [List.append_nil]
    refine ⟨x₁ ++ x₂, [], by simp, ?_, rfl⟩
    rw [List.map_append]
    exact hrun₁.comp hrun₂
  · cases hop : t.op with
    | push _ _ | pop _ _ => simp [hop] at hmem
    | nop =>
      simp only [hop, Finset.mem_singleton] at hmem
      subst hmem
      have ht' : M.Tr t.src (t.symbol, t.op) t.dst := (Set.Finite.mem_toFinset _).mp ht
      have htr : M.Tr t.src (t.symbol, .nop) t.dst := by rwa [hop] at ht'
      have hxs : xs = Option.toList t.symbol := eval_optTerm_iff.mp h
      subst hxs
      refine ⟨Option.toList t.symbol, [], by simp, ?_, rfl⟩
      rw [MPDA.inputLTS_sMTr_iff]
      refine ⟨[(t.symbol, .nop)], ?_,
        LTS.MTr.single _ (MPDA.configLTS_tr.mpr ⟨htr, MPDA.Op.apply_nop.mpr rfl⟩)⟩
      cases t.symbol <;> rfl
  · cases hop₁ : t₁.op with
    | nop | pop _ _ => simp [hop₁] at hmem
    | push i₁ γ₁ =>
      obtain rfl : i₁ = 0 := Subsingleton.elim i₁ 0
      cases hop₂ : t₂.op with
      | nop | push _ _ => simp [hop₁, hop₂] at hmem
      | pop i₂ γ₂ =>
        obtain rfl : i₂ = 0 := Subsingleton.elim i₂ 0
        simp only [hop₁, hop₂] at hmem
        split_ifs at hmem with hγ
        · subst hγ
          simp only [Finset.mem_singleton] at hmem
          subst hmem
          have ht₁' : M.Tr t₁.src (t₁.symbol, t₁.op) t₁.dst := (Set.Finite.mem_toFinset _).mp ht₁
          have ht₂' : M.Tr t₂.src (t₂.symbol, t₂.op) t₂.dst := (Set.Finite.mem_toFinset _).mp ht₂
          have h₁ : M.Tr t₁.src (t₁.symbol, .push 0 γ₁) t₁.dst := by rwa [hop₁] at ht₁'
          have h₂ : M.Tr t₂.src (t₂.symbol, .pop 0 γ₁) t₂.dst := by rwa [hop₂] at ht₂'
          obtain ⟨xy, z, rfl, hxy, hz⟩ := eval_append.mp h
          obtain ⟨x, y, rfl, hx, hy⟩ := eval_append.mp hxy
          rw [eval_optTerm_iff] at hx hz
          subst hx; subst hz
          simp only [Eval] at hy
          obtain ⟨ym, yn, rfl, hmid, rfl⟩ := hy
          rw [List.append_nil]
          obtain ⟨μs, hred, hrun⟩ := MPDA.inputLTS_sMTr_iff.mp hmid
          have hwn : MPDA.WellNested μs := MPDA.wellNested_of_configLTS_mTr_one hrun
          have hctrl : M.MTr t₁.dst μs t₂.src := MPDA.configLTS_mTr_state hrun
          have hfull_wn : MPDA.WellNested
              ((t₁.symbol, MPDA.Op.push 0 γ₁) :: (μs ++ [(t₂.symbol, MPDA.Op.pop 0 γ₁)])) :=
            .pushPop hwn .nil
          have hfull_ctrl : M.MTr t₁.src
              ((t₁.symbol, MPDA.Op.push 0 γ₁) :: (μs ++ [(t₂.symbol, MPDA.Op.pop 0 γ₁)])) t₂.dst :=
            .stepL h₁ (hctrl.comp _ (LTS.MTr.single _ h₂))
          refine ⟨Option.toList t₁.symbol ++ ym ++ Option.toList t₂.symbol, [], by simp, ?_, rfl⟩
          rw [MPDA.inputLTS_sMTr_iff]
          refine ⟨_, ?_, hfull_wn.configLTS_mTr hfull_ctrl MPDA.Stacks.empty⟩
          rw [List.map_cons, List.map_append, List.map_singleton,
            ← List.singleton_append (x := t₁.symbol), ← List.append_assoc,
            List.reduceOption_append, List.reduceOption_append, hred]
          cases t₁.symbol <;> cases t₂.symbol <;> rfl
        · simp at hmem

private theorem eval_of_produces {M : PDA State T Γ} [Finite State] (hfin : M.FiniteTransitions)
    {u v : List (Symbol T (Option (State × State)))} (hp : (M.toCFG hfin).Produces u v)
    {xs : List T} (h : Eval M v xs) : Eval M u xs := by
  obtain ⟨r, hr, hrw⟩ := hp
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  obtain ⟨xy, z, rfl, hxy, hz⟩ := eval_append.mp h
  obtain ⟨x, y, rfl, hx, hy⟩ := eval_append.mp hxy
  exact eval_append.mpr ⟨x ++ y, z, rfl,
    eval_append.mpr ⟨x, y, rfl, hx, eval_of_rule hfin hr hy⟩, hz⟩

/-- `PDA.toCFG` generates the exact same language as `M`. -/
theorem language_toCFG (M : PDA State T Γ) [Finite State] (hfin : M.FiniteTransitions) :
    (M.toCFG hfin).language = Acceptor.language M := by
  ext xs
  rw [ContextFreeGrammar.mem_language_iff, Acceptor.mem_language]
  constructor
  · intro hder
    have heval : Eval M [.nonterminal none] xs := by
      suffices ∀ u : List (Symbol T (Option (State × State))),
          (M.toCFG hfin).Derives u (xs.map Symbol.terminal) → Eval M u xs from
        this [.nonterminal none] hder
      intro u hu
      induction hu using Relation.ReflTransGen.head_induction_on with
      | refl => exact eval_map_terminal M xs
      | head hp _ ih => exact eval_of_produces hfin hp ih
    simp only [Eval] at heval
    obtain ⟨x, y, rfl, hacc, rfl⟩ := heval
    simpa using hacc
  · intro hacc
    obtain ⟨s, hs, t, ht, μs, hred, hrun⟩ := (PDA.accepts_iff M xs).mp hacc
    have hwn := MPDA.wellNested_of_configLTS_mTr_one hrun
    have hctrl := MPDA.configLTS_mTr_state hrun
    have hstart : (M.toCFG hfin).Produces [.nonterminal none] [.nonterminal (some (s, t))] :=
      ⟨_, mem_toCFG_rules_start hfin hs ht, ContextFreeRule.Rewrites.input_output⟩
    change (M.toCFG hfin).Derives [.nonterminal none] (xs.map Symbol.terminal)
    simpa [hred] using hstart.trans_derives (derives_of_wellNested hfin hwn hctrl)

end ToCFG

/-- Every language accepted by a finite-state, finite-transition `PDA` (with states in any
universe) is context-free. -/
theorem isContextFree_language {State T Γ : Type*} [Finite State] (M : PDA State T Γ)
    (hfin : M.FiniteTransitions) : (Acceptor.language M).IsContextFree := by
  obtain ⟨nS, ⟨eS⟩⟩ := Finite.exists_equiv_fin State
  refine ⟨(M.reindex eS (Equiv.refl Γ)).toCFG
    (M.reindex_finiteTransitions eS (Equiv.refl Γ) hfin), ?_⟩
  rw [language_toCFG, language_reindex]

end PDA

end Cslib.Automata

/-! ### Equivalence theorems for context-free languages -/

section Equivalences

variable {T : Type*} {L : Language T}

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA` (final state and empty stack) with finitely many transitions. -/
theorem Language.isContextFree_iff_exists_pda :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  constructor
  · rintro ⟨g, rfl⟩
    have : Finite g.toPushdownRules := g.toPushdownRules_finite.to_subtype
    obtain ⟨nS, ⟨eS⟩⟩ := Finite.exists_equiv_fin (Option (PushdownRule.SimState g.toPushdownRules))
    obtain ⟨nΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin g.ActiveSymbol
    refine ⟨Fin nS, Fin nΓ, inferInstance, inferInstance, g.toPDA.reindex eS eΓ,
      g.toPDA.reindex_finiteTransitions eS eΓ g.toPDA_finiteTransitions, ?_⟩
    rw [PDA.language_reindex, ContextFreeGrammar.language_toPDA]
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨M.toCFG hfin, M.language_toCFG hfin⟩

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA.FinalState` (final state with arbitrary final stack) with finitely many transitions. -/
theorem Language.isContextFree_iff_exists_pdaFinalState :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.FinalState State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  constructor
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨Option (Option State), Option Γ, inferInstance, inferInstance, M.toFinalState,
      M.toFinalState_finiteTransitions (Set.toFinite _) (Set.toFinite _) hfin,
      M.language_toFinalState⟩
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨Option State, Γ, inferInstance, inferInstance, M.toPDA,
      M.toPDA_finiteTransitions (Set.toFinite _) hfin, M.language_toPDA⟩

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA.EmptyStack` (empty stack in any state, from an initial stack symbol) with finitely many
transitions. -/
theorem Language.isContextFree_iff_exists_pdaEmptyStack :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.EmptyStack State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  constructor
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨Option State, Option Γ, inferInstance, inferInstance, M.toEmptyStack,
      M.toEmptyStack_finiteTransitions (Set.toFinite _) hfin, M.language_toEmptyStack⟩
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨Option State, Γ, inferInstance, inferInstance, M.toPDA,
      M.toPDA_finiteTransitions (Set.toFinite _) hfin, M.language_toPDA⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA` (final state and empty stack), as in [AutebertBerstelBoasson1997, Section 5.1] and
[Hopcroft2006, Section 6.3]. -/
theorem Language.isContextFree_iff_exists_pda_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ => ⟨S, Γ, hS, hΓ, M, MPDA.FiniteTransitions.of_finite M.toMPDA, hL⟩⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA.FinalState` (final state with arbitrary final stack). -/
theorem Language.isContextFree_iff_exists_pdaFinalState_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.FinalState State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pdaFinalState]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ => ⟨S, Γ, hS, hΓ, M, MPDA.FiniteTransitions.of_finite M.toMPDA, hL⟩⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA.EmptyStack` (empty stack in any state, from an initial stack symbol). -/
theorem Language.isContextFree_iff_exists_pdaEmptyStack_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.EmptyStack State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pdaEmptyStack]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ =>
      ⟨S, Γ, hS, hΓ, M, PDA.EmptyStack.FiniteTransitions.of_finite M, hL⟩⟩

end Equivalences
