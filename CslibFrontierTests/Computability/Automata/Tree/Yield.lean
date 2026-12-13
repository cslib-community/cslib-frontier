/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Yield

/-!
# Tests for Context-Free Languages as Yields of Recognizable Tree Languages

Strict `module` client tests exercising `derivationTreesTopDownDFTA`,
`language_derivationTreesTopDownDFTA`, `isContextFree_iff_exists_topDownDFTA_yield`,
`NFTA.toCFG`, `NFTA.language_toCFG`, `IsRegular.isContextFree_yieldLanguage`, `RTree.yield_nullary`,
and `Context.yield_iter` across nullary operator symbols, frontier leaves, and `ε`-rules.
-/

public section

namespace CslibFrontierTests.Computability.Automata.Tree.Yield

open Cslib.Automata.Tree

/-- `ε`-rule `S → ε` for `abGrammar`. -/
abbrev epsRule : ContextFreeRule Bool Unit := ⟨(), []⟩

/-- Bracketing rule `S → true S false` for `abGrammar`. -/
abbrev stepRule : ContextFreeRule Bool Unit :=
  ⟨(), [.terminal true, .nonterminal (), .terminal false]⟩

/-- Concrete CFG `S → ε | true S false` over `Bool`. -/
abbrev abGrammar : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {epsRule, stepRule}

/-- Membership proof of `epsRule` in `abGrammar.rules`. -/
abbrev epsRuleIn : { r // r ∈ abGrammar.rules } := ⟨epsRule, Finset.mem_insert_self _ _⟩

/-- Membership proof of `stepRule` in `abGrammar.rules`. -/
abbrev stepRuleIn : { r // r ∈ abGrammar.rules } :=
  ⟨stepRule, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- Nullary `ε`-derivation tree for `abGrammar`. -/
abbrev epsTree : RTree ((ruleAlphabet abGrammar).withLeaves Bool) :=
  .node (Sum.inl epsRuleIn) Fin.elim0

/-- Derivation tree for `[true, false]` in `abGrammar`. -/
abbrev pairTree : RTree ((ruleAlphabet abGrammar).withLeaves Bool) :=
  .node (Sum.inl stepRuleIn)
    ![.node (Sum.inr true) Fin.elim0, epsTree, .node (Sum.inr false) Fin.elim0]

/-- Invalid tree with swapped terminal leaves, rejected by `derivationTreesTopDownDFTA`. -/
abbrev swappedTree : RTree ((ruleAlphabet abGrammar).withLeaves Bool) :=
  .node (Sum.inl stepRuleIn)
    ![.node (Sum.inr false) Fin.elim0, epsTree, .node (Sum.inr true) Fin.elim0]

private theorem yield_eq_singleton_of_terminal {T : Type*} [Fintype T] [DecidableEq T]
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {a : T}
    {c : RTree ((ruleAlphabet g).withLeaves T)}
    (h : IsDerivationTree g (.terminal a) c) : c.yield = [a] := by
  cases h
  rfl

/-- Concrete witness for `derivationTreesTopDownDFTA`, `language_derivationTreesTopDownDFTA`,
and `isContextFree_iff_exists_topDownDFTA_yield` on `abGrammar`. -/
theorem topDownDFTA_abGrammar_witness :
    epsTree ∈ (derivationTreesTopDownDFTA abGrammar).language ∧
    pairTree ∈ (derivationTreesTopDownDFTA abGrammar).language ∧
    swappedTree ∉ (derivationTreesTopDownDFTA abGrammar).language ∧
    [] ∈ yieldLanguage (derivationTreesTopDownDFTA abGrammar).language ∧
    [true, false] ∈ yieldLanguage (derivationTreesTopDownDFTA abGrammar).language ∧
    [false, true] ∉ yieldLanguage (derivationTreesTopDownDFTA abGrammar).language := by
  have heps : IsDerivationTree abGrammar (.nonterminal ()) epsTree :=
    .rule epsRuleIn Fin.elim0 fun i => i.elim0
  have hpair : IsDerivationTree abGrammar (.nonterminal ()) pairTree := by
    refine .rule stepRuleIn _ fun i => ?_
    match i with
    | ⟨0, _⟩ => exact .terminal true Fin.elim0
    | ⟨1, _⟩ => exact heps
    | ⟨2, _⟩ => exact .terminal false Fin.elim0
  have hswap : ¬ IsDerivationTree abGrammar (.nonterminal ()) swappedTree := by
    intro h
    rcases (isDerivationTree_rule_iff (g := abGrammar)).mp h with ⟨_, hch⟩
    have h0 := (isDerivationTree_leaf_iff (g := abGrammar)).mp (hch ⟨0, by decide⟩)
    cases h0
  have hbadWord : [false, true] ∉ yieldLanguage (derivationTrees abGrammar) := by
    rintro ⟨t, ht, hy⟩
    cases ht with
    | rule r ch hch =>
      obtain ⟨rval, hr⟩ := r
      have hr' := hr
      simp only [abGrammar, Finset.mem_insert, Finset.mem_singleton] at hr'
      rcases hr' with rfl | rfl
      · have hy' : (RTree.node (A := (ruleAlphabet abGrammar).withLeaves Bool)
            (Sum.inl ⟨epsRule, hr⟩) ch).yield = [] :=
          RTree.yield_nullary (A := ruleAlphabet abGrammar) (f := ⟨epsRule, hr⟩) rfl ch
        rw [hy'] at hy
        cases hy
      · have h0 : (ch 0).yield = [true] := yield_eq_singleton_of_terminal (hch 0)
        rw [RTree.yield_node, List.ofFn_succ, List.flatten_cons, h0, List.singleton_append] at hy
        cases hy
  rw [language_derivationTreesTopDownDFTA]
  exact ⟨heps, hpair, hswap, ⟨epsTree, heps, rfl⟩, ⟨pairTree, hpair, rfl⟩, hbadWord⟩

/-- Ranked alphabet with a single nullary operator symbol `()`. -/
abbrev nullaryAlphabet : RankedAlphabet.{0} where
  Symbol := Unit
  rank _ := 0

/-- `NFTA` over `nullaryAlphabet.withLeaves Bool` accepting the nullary operator symbol and the
frontier leaf `true`, while rejecting `false`. -/
def nullaryOrTrueNFTA : NFTA (nullaryAlphabet.withLeaves Bool) where
  State := Unit
  delta sym _ :=
    match sym with
    | .inl () => {()}
    | .inr true => {()}
    | .inr false => ∅
  accept := {()}

/-- Concrete `NFTA.toCFG` witness verifying `[]` and `[true]` membership and `[false]`
non-membership, plus `IsContextFree` via `IsRegular.isContextFree_yieldLanguage`. -/
theorem nullaryOrTrueNFTA_toCFG_witness :
    [] ∈ nullaryOrTrueNFTA.toCFG.language ∧
    [true] ∈ nullaryOrTrueNFTA.toCFG.language ∧
    [false] ∉ nullaryOrTrueNFTA.toCFG.language ∧
    nullaryOrTrueNFTA.toCFG.language.IsContextFree := by
  rw [NFTA.language_toCFG]
  refine ⟨⟨.node (Sum.inl ()) Fin.elim0, ⟨(), Finset.mem_singleton_self _,
      @NFTA.Reaches.node _ nullaryOrTrueNFTA (Sum.inl ()) Fin.elim0 Fin.elim0 ()
        (fun i => i.elim0) (Finset.mem_singleton_self _)⟩, rfl⟩,
    ⟨.node (Sum.inr true) Fin.elim0, ⟨(), Finset.mem_singleton_self _,
      @NFTA.Reaches.node _ nullaryOrTrueNFTA (Sum.inr true) Fin.elim0 Fin.elim0 ()
        (fun i => i.elim0) (Finset.mem_singleton_self _)⟩, rfl⟩,
    ?_, ?_⟩
  · rintro ⟨t, ⟨q, _, hreach⟩, hy⟩
    cases hreach with
    | node s children qs _ _ hstep =>
      cases s with
      | inl u =>
        cases u
        change [] = [false] at hy
        cases hy
      | inr b =>
        cases b
        · exact Finset.notMem_empty q hstep
        · change [true] = [false] at hy
          cases hy
  · exact IsRegular.isContextFree_yieldLanguage
      ((isRegular_iff_exists_nfta _).mpr ⟨nullaryOrTrueNFTA, rfl⟩)

/-- Concrete round-trip from `NFTA` yield to `ContextFreeGrammar` and back to a
`TopDownDFTA` yield witness via `isContextFree_iff_exists_topDownDFTA_yield`. -/
theorem nullaryOrTrue_exists_topDownDFTA_yield :
    ∃ (A : RankedAlphabet.{0}) (M : TopDownDFTA (A.withLeaves Bool)),
      yieldLanguage M.language = yieldLanguage nullaryOrTrueNFTA.language :=
  (isContextFree_iff_exists_topDownDFTA_yield _).mp
    (NFTA.language_toCFG nullaryOrTrueNFTA ▸ nullaryOrTrueNFTA_toCFG_witness.2.2.2)

/-- Ranked alphabet with a nullary operator symbol (`0`) and a ternary operator symbol (`1`). -/
abbrev ternaryAlphabet : RankedAlphabet.{0} where
  Symbol := Fin 2
  rank
    | 0 => 0
    | 1 => 3

/-- Single-hole `ΣX`-context `f(false, □, nullary)` over `ternaryAlphabet.withLeaves Bool`. -/
def ternaryHoleCtx : Context (ternaryAlphabet.withLeaves Bool) :=
  .node (Sum.inl 1) ⟨1, by decide⟩ .hole fun i _ =>
    if i.val = 0 then .node (Sum.inr false) Fin.elim0
    else .node (Sum.inl 0) Fin.elim0

/-- Iterating `ternaryHoleCtx` twice around leaf `true` yields `[false, false, true]` via
`Context.yield_iter`. -/
theorem ternaryHoleCtx_iter_yield :
    (ternaryHoleCtx.iter 2 (.node (Sum.inr true) Fin.elim0)).yield = [false, false, true] := by
  rw [Context.yield_iter]
  rfl

end CslibFrontierTests.Computability.Automata.Tree.Yield
