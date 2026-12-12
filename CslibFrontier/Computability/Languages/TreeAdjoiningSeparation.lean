/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.TreeAdjoiningGrammar
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Computability.Languages.ContextFreePumping

/-!
# Generative-Capacity Separations for Tree-Adjoining Grammars

This module establishes the classical generative-capacity milestones of Joshi and Schabes
[JoshiSchabes1997] using the TAG formalization in
`CslibFrontier.Computability.Languages.TreeAdjoiningGrammar`:

* **Classical `{a^n b^n c^n d^n}` TAG witness (`Cslib.Language.anbncndn`,
  `Cslib.TreeAdjoiningGrammar.anbncndnTAG`)**: a TAG over `anbncndnOpAlphabet.withLeaves (Fin 4)`
  with one initial tree `S(ε)` and one auxiliary tree `S_NA(a, S_SA(b, S*_NA, c), d)` whose exact
  tree language `anbncndnTAG.treeLanguage` consists of balanced
  `(a, _, d)^n[(b, _, c)^n[S(ε)]]` spine trees (`treeLanguage_anbncndnTAG`) and whose string yield
  equals `Cslib.Language.anbncndn` (`stringLanguage_anbncndnTAG`).
* **Strict weak inclusion `CFL ⊊ TAL`**: `Cslib.Language.anbncndn` is a tree-adjoining language
  (`Cslib.Language.isTreeAdjoining_anbncndn`) that reduces to `Cslib.Language.not_isContextFree_aba`
  via homomorphism image (`IsContextFree.image`) and regular intersection
  (`IsContextFree.inf_isRegular`), and is therefore not context-free
  (`Cslib.Language.not_isContextFree_anbncndn`,
  `Cslib.Language.exists_isTreeAdjoining_not_isContextFree`).
* **Strong (tree-language) separation `TAGTree ⊈ RegTree`**: `anbncndnTAG.treeLanguage` is not
  a regular tree language (`Cslib.TreeAdjoiningGrammar.not_isRegular_treeLanguage_anbncndnTAG`),
  following directly from `isContextFree_stringLanguage_of_isRegular` and contrasting with
  substitution-only CFG embeddings (`isRegular_treeLanguage_ofCFG`).
* **Weak vs. strong equivalence**: `TreeAdjoiningGrammar.exists_same_stringLanguage_ne_treeLanguage`
  exhibits two TAGs over the same ranked alphabet with equal string yields and distinct tree
  languages.

## Main definitions

* `Cslib.Language.anbncndn`: the 4-way counting language `{a^n b^n c^n d^n | n : ℕ}` over `Fin 4`.
* `Cslib.TreeAdjoiningGrammar.AnbncndnOp`, `Cslib.TreeAdjoiningGrammar.anbncndnOpAlphabet`,
  `Cslib.TreeAdjoiningGrammar.anbncndnTAG`, `Cslib.TreeAdjoiningGrammar.anbncndnTree`:
  the Joshi–Schabes TAG witness and its `n`-th derived spine tree.

## Main results

* `Cslib.TreeAdjoiningGrammar.treeLanguage_anbncndnTAG`,
  `Cslib.TreeAdjoiningGrammar.stringLanguage_anbncndnTAG`: exact tree and string languages of
  `anbncndnTAG`.
* `Cslib.Language.isTreeAdjoining_anbncndn`, `Cslib.Language.not_isContextFree_anbncndn`,
  `Cslib.Language.exists_isTreeAdjoining_not_isContextFree`: strict inclusion `CFL ⊊ TAL`
  [JoshiSchabes1997].
* `Cslib.TreeAdjoiningGrammar.not_isRegular_treeLanguage_anbncndnTAG`: non-regularity of
  `anbncndnTAG.treeLanguage`.
* `Cslib.TreeAdjoiningGrammar.exists_same_stringLanguage_ne_treeLanguage`: weak equivalence does
  not imply tree-language equivalence.

## References

* [Y. Bar-Hillel, M. Perles, and E. Shamir, *On formal properties of simple phrase structure
  grammars*][BarHillelPerlesShamir1961]
* [A. K. Joshi and Y. Schabes, *Tree-Adjoining Grammars*][JoshiSchabes1997]
-/

public section

universe u

namespace Cslib

open Automata.Tree

/-! ### Non-Context-Freeness of `{a^n b^n c^n d^n | n : ℕ}` -/

namespace Language

/-- The classical 4-way counting language `{a^n b^n c^n d^n | n : ℕ}` over `Fin 4`
[JoshiSchabes1997]. -/
@[expose] def anbncndn : _root_.Language (Fin 4) :=
  {w | ∃ n : ℕ, w = List.replicate n 0 ++ List.replicate n 1 ++
    List.replicate n 2 ++ List.replicate n 3}

/-- `{a^n b^n c^n d^n | n : ℕ}` is not context-free [BarHillelPerlesShamir1961]. -/
theorem not_isContextFree_anbncndn : ¬ anbncndn.IsContextFree := by
  intro hcf
  let φ : _root_.Language.Hom (Fin 4) (Fin 2) := _root_.Language.Hom.lift fun
    | 0 => [0]
    | 1 => [1]
    | 2 => [0]
    | 3 => []
  have hφ (n : ℕ) :
      φ (List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 2 ++ List.replicate n 3) =
        List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n 0 := by
    simp only [φ, _root_.Language.Hom.map_append, _root_.Language.Hom.lift_eq_flatMap,
      List.flatMap_replicate, List.flatten_replicate_singleton, List.flatten_replicate_nil,
      List.append_nil]
  have heq : (anbncndn.image φ) ⊓ (1 : _root_.Language (Fin 2))ᶜ = aba (0 : Fin 2) 1 := by
    ext w
    simp only [_root_.Language.mem_inf, anbncndn, aba]
    constructor
    · rintro ⟨⟨_, ⟨n, rfl⟩, rfl⟩, hne⟩
      rw [hφ] at hne ⊢
      rcases n with _ | k
      · exact absurd rfl hne
      · exact ⟨k + 1, Nat.succ_pos _, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      refine ⟨⟨_, ⟨n, rfl⟩, hφ n⟩, fun hnil => ?_⟩
      have hlen := congrArg List.length hnil
      simp only [List.length_append, List.length_replicate, List.length_nil] at hlen
      omega
  exact not_isContextFree_aba (by decide : (0 : Fin 2) ≠ 1)
    (heq ▸ IsContextFree.inf_isRegular (IsContextFree.image hcf φ) IsRegular.one.compl)

end Language

/-! ### Classical Joshi–Schabes TAG Witness for `{a^n b^n c^n d^n | n : ℕ}` -/

namespace TreeAdjoiningGrammar

/-- Operator symbols of `anbncndnTAG` (terminal leaves `0, 1, 2, 3 : Fin 4` live in
`anbncndnOpAlphabet.withLeaves (Fin 4)`). -/
inductive AnbncndnOp : Type
  /-- Unary `S` root above `ε` in the initial tree. -/
  | sUnary
  /-- Ternary `S` branching node used in the auxiliary tree (`a S d` and `b S c`). -/
  | sBranch
  /-- Empty-string leaf `ε`. -/
  | symEps
deriving DecidableEq

instance : Fintype AnbncndnOp where
  elems := {.sUnary, .sBranch, .symEps}
  complete s := by cases s <;> decide

/-- Operator ranked alphabet for `anbncndnTAG`. -/
abbrev anbncndnOpAlphabet : RankedAlphabet.{0} where
  Symbol := AnbncndnOp
  rank
    | .sUnary => 1
    | .sBranch => 3
    | .symEps => 0

private abbrev anbncndnAdjYes : AdjoinConstraint Unit := .sa {()}
private abbrev anbncndnAdjNo : AdjoinConstraint Unit := .na

private def anbncndnCtxAD :
    Context ((anbncndnOpAlphabet.withLeaves (Fin 4)).withConstraint (AdjoinConstraint Unit)) :=
  .node ⟨.inl .sBranch, anbncndnAdjNo⟩ (⟨1, by decide⟩ : Fin 3) .hole fun i _ =>
    if i.val = 0 then .node ⟨.inr 0, anbncndnAdjNo⟩ Fin.elim0
    else .node ⟨.inr 3, anbncndnAdjNo⟩ Fin.elim0

private def anbncndnCtxBC (κ : AdjoinConstraint Unit) :
    Context ((anbncndnOpAlphabet.withLeaves (Fin 4)).withConstraint (AdjoinConstraint Unit)) :=
  .node ⟨.inl .sBranch, κ⟩ (⟨1, by decide⟩ : Fin 3) .hole fun i _ =>
    if i.val = 0 then .node ⟨.inr 1, anbncndnAdjNo⟩ Fin.elim0
    else .node ⟨.inr 2, anbncndnAdjNo⟩ Fin.elim0

private def anbncndnInit :
    RTree ((anbncndnOpAlphabet.withLeaves (Fin 4)).withConstraint (AdjoinConstraint Unit)) :=
  .node ⟨.inl .sUnary, anbncndnAdjYes⟩ fun _ => .node ⟨.inl .symEps, anbncndnAdjNo⟩ Fin.elim0

/-- Classical Joshi–Schabes TAG [JoshiSchabes1997] generating
`{a^n b^n c^n d^n | n : ℕ}` from one initial tree `S(ε)` and one auxiliary tree
`S_NA(a, S_SA(b, S*_NA, c), d)`. -/
abbrev anbncndnTAG : TreeAdjoiningGrammar (Fin 4) where
  opAlphabet := anbncndnOpAlphabet
  TermId := Fin 4
  termLabel := id
  NT := Unit
  InitId := Unit
  AuxId := Unit
  start := ()
  opKind
    | .sUnary | .sBranch => .internal ()
    | .symEps => .epsilon
  rank_eq_zero_of_not_internal f hf := by
    cases f with
    | symEps => rfl
    | _ => exact (hf () rfl).elim
  initTree := fun _ =>
    .node ⟨.inl .sUnary, .sa {()}⟩ fun _ => .node ⟨.inl .symEps, .na⟩ Fin.elim0
  initRoot := fun _ => ⟨.sUnary, (), rfl, rfl⟩
  auxTree := fun _ =>
    { ctx :=
        Context.comp
          (.node ⟨.inl .sBranch, .na⟩ (⟨1, by decide⟩ : Fin 3) .hole fun i _ =>
            if i.val = 0 then .node ⟨.inr 0, .na⟩ Fin.elim0
            else .node ⟨.inr 3, .na⟩ Fin.elim0)
          (.node ⟨.inl .sBranch, .sa {()}⟩ (⟨1, by decide⟩ : Fin 3) .hole fun i _ =>
            if i.val = 0 then .node ⟨.inr 1, .na⟩ Fin.elim0
            else .node ⟨.inr 2, .na⟩ Fin.elim0)
      rootSym := ⟨.inl .sBranch, .na⟩
      rootSym_eq := rfl
      footConstraint := .na }
  auxRoot := fun _ => ⟨.sBranch, (), rfl, rfl⟩

/-- The `n`-th plain derived tree of `anbncndnTAG`: `n` nested `(a, _, d)` frames above `n` nested
`(b, _, c)` frames around `S(ε)`. -/
@[expose] def anbncndnTree (n : ℕ) : RTree anbncndnTAG.alphabet :=
  let ctxAD : Context anbncndnTAG.alphabet :=
    .node (.inl .sBranch) (⟨1, by decide⟩ : Fin 3) .hole fun i _ =>
      if i.val = 0 then .node (.inr 0) Fin.elim0 else .node (.inr 3) Fin.elim0
  let ctxBC : Context anbncndnTAG.alphabet :=
    .node (.inl .sBranch) (⟨1, by decide⟩ : Fin 3) .hole fun i _ =>
      if i.val = 0 then .node (.inr 1) Fin.elim0 else .node (.inr 2) Fin.elim0
  let init : RTree anbncndnTAG.alphabet :=
    .node (.inl .sUnary) fun _ => .node (.inl .symEps) Fin.elim0
  ctxAD.iter n (ctxBC.iter n init)

private def anbncndnIterCtx
    (c : Context anbncndnTAG.annotatedAlphabet) : ℕ → Context anbncndnTAG.annotatedAlphabet
  | 0 => .hole
  | n + 1 => c.comp (anbncndnIterCtx c n)

private theorem anbncndnIterCtx_subst
    (c : Context anbncndnTAG.annotatedAlphabet) (n : ℕ)
    (t : RTree anbncndnTAG.annotatedAlphabet) :
    (anbncndnIterCtx c n).subst t = c.iter n t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [anbncndnIterCtx, Context.comp_subst, ih, Context.iter_succ]

private theorem anbncndnIterCtx_countSym
    (p : anbncndnTAG.annotatedAlphabet.Symbol → Bool)
    (c : Context anbncndnTAG.annotatedAlphabet) (n : ℕ) :
    (anbncndnIterCtx c n).countSym p = n * c.countSym p := by
  induction n with
  | zero => simp [anbncndnIterCtx]
  | succ n ih =>
    rw [anbncndnIterCtx, Context.countSym_comp, ih, Nat.succ_mul, Nat.add_comm]

private def anbncndnSpine : ℕ → RTree anbncndnTAG.annotatedAlphabet
  | 0 => anbncndnInit
  | n + 1 =>
    anbncndnCtxAD.iter (n + 1)
      ((anbncndnCtxBC anbncndnAdjYes).subst
        ((anbncndnCtxBC anbncndnAdjNo).iter n
          (anbncndnInit.setRootConstraint anbncndnAdjNo)))

private theorem anbncndnTree_eq_forget (n : ℕ) :
    anbncndnTree n =
      anbncndnCtxAD.forgetConstraint.iter n
        ((anbncndnCtxBC anbncndnAdjNo).forgetConstraint.iter n anbncndnInit.forgetConstraint) := by
  have hctx (a b : Fin 4) :
      (Context.node (A := anbncndnTAG.alphabet) (.inl .sBranch) (⟨1, by decide⟩ : Fin 3) .hole
        fun i _ => if i.val = 0 then .node (.inr a) Fin.elim0 else .node (.inr b) Fin.elim0) =
      (Context.node (A := anbncndnTAG.annotatedAlphabet) ⟨.inl .sBranch, anbncndnAdjNo⟩
        (⟨1, by decide⟩ : Fin 3) .hole fun i _ =>
          if i.val = 0 then .node ⟨.inr a, anbncndnAdjNo⟩ Fin.elim0
          else .node ⟨.inr b, anbncndnAdjNo⟩ Fin.elim0).forgetConstraint := by
    congr 1
    funext i _
    dsimp only
    split_ifs
    · exact congrArg (RTree.node (A := anbncndnTAG.alphabet) (.inr a)) (Subsingleton.elim _ _)
    · exact congrArg (RTree.node (A := anbncndnTAG.alphabet) (.inr b)) (Subsingleton.elim _ _)
  have hinit : (RTree.node (A := anbncndnTAG.alphabet) (.inl .sUnary) fun _ =>
      .node (.inl .symEps) Fin.elim0) = anbncndnInit.forgetConstraint :=
    congrArg (RTree.node _) (funext fun _ =>
      congrArg (RTree.node (A := anbncndnTAG.alphabet) (.inl .symEps)) (Subsingleton.elim _ _))
  dsimp only [anbncndnTree, anbncndnCtxAD, anbncndnCtxBC]
  rw [hctx 0 3, hctx 1 2, hinit]

private theorem forgetConstraint_anbncndnSpine (n : ℕ) :
    (anbncndnSpine n).forgetConstraint = anbncndnTree n := by
  rw [anbncndnTree_eq_forget]
  cases n with
  | zero => rfl
  | succ n =>
    simp only [anbncndnSpine, Context.forgetConstraint_iter,
      Context.forgetConstraint_subst, RTree.forgetConstraint_setRootConstraint]
    have hbc : (anbncndnCtxBC anbncndnAdjYes).forgetConstraint =
        (anbncndnCtxBC anbncndnAdjNo).forgetConstraint := rfl
    rw [hbc, ← Context.iter_succ]

private theorem countSym_pos_of_root {A : RankedAlphabet.{u}} (p : A.Symbol → Bool)
    {t : RTree A} (hp : p t.rootSym = true) : 1 ≤ t.countSym p := by
  cases t with
  | node s ch =>
    simp only [RTree.rootSym_node] at hp
    simp only [RTree.countSym_node, hp, ↓reduceIte]
    exact Nat.le_add_right _ _

private theorem eq_of_subst_eq_of_unique_marked {A : RankedAlphabet.{u}} (p : A.Symbol → Bool) :
    ∀ {c₁ c₂ : Context A} {t₁ t₂ : RTree A},
      c₁.subst t₁ = c₂.subst t₂ →
      c₁.countSym p = 0 →
      t₁.countSym p = 1 →
      p t₁.rootSym = true →
      p t₂.rootSym = true →
      c₁ = c₂ ∧ t₁ = t₂
  | .hole, .hole, _, _, heq, _, _, _, _ => ⟨rfl, heq⟩
  | .hole, .node s idx hc₂ oc₂, t₁, t₂, heq, _, ht₁, hp₁, hp₂ => by
    have hcnt : t₁.countSym p = (Context.node s idx hc₂ oc₂).countSym p + t₂.countSym p := by
      rw [← Context.countSym_subst, ← heq]
      rfl
    have hs : p s = true := by
      have hr := congrArg RTree.rootSym heq
      simp only [Context.subst_hole, Context.subst_node, RTree.rootSym_node] at hr
      exact hr ▸ hp₁
    have := countSym_pos_of_root p hp₂
    simp only [Context.countSym, hs, ↓reduceIte] at hcnt
    omega
  | .node s₁ idx₁ hc₁ oc₁, .hole, t₁, t₂, heq, hc₁0, _, _, hp₂ => by
    have hs : p s₁ = true := by
      have hr := congrArg RTree.rootSym heq
      simp only [Context.subst_hole, Context.subst_node, RTree.rootSym_node] at hr
      exact hr.symm ▸ hp₂
    simp only [Context.countSym, hs, ↓reduceIte] at hc₁0
    omega
  | .node s₁ idx₁ hc₁ oc₁, .node s₂ idx₂ hc₂ oc₂, t₁, t₂, heq, hc₁0, ht₁, hp₁, hp₂ => by
    simp only [Context.subst_node] at heq
    obtain ⟨rfl, hch_heq⟩ := RTree.node.inj heq
    have hch := eq_of_heq hch_heq
    simp only [Context.countSym] at hc₁0
    have hidx : idx₁ = idx₂ := by
      by_contra hne
      have h1 := congrFun hch idx₂
      simp only [↓reduceDIte, Ne.symm hne] at h1
      have hsum0 : ∑ i, (if h : i = idx₁ then 0 else (oc₁ i h).countSym p) = 0 := by omega
      have hoc0 : (oc₁ idx₂ (Ne.symm hne)).countSym p = 0 := by
        simpa [Ne.symm hne] using Finset.sum_eq_zero_iff.mp hsum0 idx₂ (Finset.mem_univ _)
      have := countSym_pos_of_root p hp₂
      rw [h1, Context.countSym_subst] at hoc0
      omega
    subst hidx
    obtain ⟨rfl, rfl⟩ := eq_of_subst_eq_of_unique_marked p (by simpa using congrFun hch idx₁)
      (by omega) ht₁ hp₁ hp₂
    exact ⟨congrArg (Context.node s₁ idx₁ hc₁) (funext fun i => funext fun hi => by
      simpa [hi] using congrFun hch i), rfl⟩

private theorem step_anbncndnSpine_iff (n : ℕ)
    (t' : RTree anbncndnTAG.annotatedAlphabet) :
    anbncndnTAG.Step (anbncndnSpine n) t' ↔ t' = anbncndnSpine (n + 1) := by
  let p : anbncndnTAG.annotatedAlphabet.Symbol → Bool := fun s => decide (() ∈ s.constraint.allowed)
  let c₀ : Context anbncndnTAG.annotatedAlphabet := anbncndnIterCtx anbncndnCtxAD n
  let t₀ : RTree anbncndnTAG.annotatedAlphabet :=
    match n with
    | 0 => anbncndnInit
    | k + 1 =>
      (anbncndnCtxBC anbncndnAdjYes).subst
        ((anbncndnCtxBC anbncndnAdjNo).iter k (anbncndnInit.setRootConstraint anbncndnAdjNo))
  have hdecomp : anbncndnSpine n = c₀.subst t₀ := by
    cases n with
    | zero => rfl
    | succ k => exact (anbncndnIterCtx_subst anbncndnCtxAD (k + 1) _).symm
  have hc₀0 : c₀.countSym p = 0 := by
    simp [c₀, anbncndnIterCtx_countSym, show anbncndnCtxAD.countSym p = 0 by decide]
  have ht₀1 : t₀.countSym p = 1 := by
    cases n with
    | zero => decide
    | succ k =>
      simp only [t₀, Context.countSym_subst, Context.countSym_iter,
        show (anbncndnCtxBC anbncndnAdjYes).countSym p = 1 by decide,
        show (anbncndnCtxBC anbncndnAdjNo).countSym p = 0 by decide,
        show (anbncndnInit.setRootConstraint anbncndnAdjNo).countSym p = 0 by decide]
      omega
  have hp₀ : p t₀.rootSym = true := by
    cases n <;> simp [t₀, anbncndnInit, anbncndnCtxBC, p, AdjoinConstraint.sa]
  have hnext :
      c₀.subst ((anbncndnTAG.auxTree ()).ctx.subst
        (t₀.setRootConstraint (anbncndnTAG.auxTree ()).footConstraint)) =
      anbncndnSpine (n + 1) := by
    change c₀.subst ((anbncndnCtxAD.comp (anbncndnCtxBC anbncndnAdjYes)).subst
      (t₀.setRootConstraint anbncndnAdjNo)) = anbncndnSpine (n + 1)
    cases n with
    | zero => simp [c₀, t₀, anbncndnIterCtx, anbncndnSpine, Context.comp_subst]
    | succ k =>
      have hsetBC (u : RTree anbncndnTAG.annotatedAlphabet) :
          ((anbncndnCtxBC anbncndnAdjYes).subst u).setRootConstraint anbncndnAdjNo =
            (anbncndnCtxBC anbncndnAdjNo).subst u := rfl
      simp only [c₀, t₀, anbncndnSpine, hsetBC, Context.comp_subst,
        anbncndnIterCtx_subst, ← Context.iter_succ]
      exact (Context.iter_add anbncndnCtxAD (k + 1) 1 _).symm
  constructor
  · intro hstep
    generalize hsrc : anbncndnSpine n = s at hstep
    cases hstep with
    | subst _ sym _ _ _ _ hleaf _ =>
      rcases sym with (_ | _ | _) | _ <;> simp [substNT?, anbncndnTAG] at hleaf
    | adjoin c t _ b _ hallow _ =>
      cases b
      obtain ⟨hc_eq, ht_eq⟩ := eq_of_subst_eq_of_unique_marked p (hdecomp.symm.trans hsrc)
        hc₀0 ht₀1 hp₀ (by simpa [p] using hallow)
      rw [← hc_eq, ← ht_eq, hnext]
  · rintro rfl
    rw [hdecomp, ← hnext]
    refine TreeAdjoiningGrammar.Step.adjoin (G := anbncndnTAG) c₀ t₀ () () (by cases n <;> rfl)
      (by cases n <;> simp [t₀, anbncndnInit, anbncndnCtxBC, anbncndnAdjYes, AdjoinConstraint.sa])
      rfl

private theorem derives_anbncndnInit_iff (t' : RTree anbncndnTAG.annotatedAlphabet) :
    anbncndnTAG.Derives anbncndnInit t' ↔ ∃ n : ℕ, t' = anbncndnSpine n := by
  constructor
  · intro hder
    induction hder with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, rfl⟩
      exact ⟨n + 1, (step_anbncndnSpine_iff n _).mp hstep⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.tail ((step_anbncndnSpine_iff n _).mpr rfl)

private theorem isComplete_of_countSym_obligatory_zero
    (t : RTree anbncndnTAG.annotatedAlphabet)
    (hob : t.countSym (fun s : anbncndnTAG.annotatedAlphabet.Symbol =>
      s.constraint.obligatory) = 0) :
    anbncndnTAG.IsComplete t := by
  induction t with
  | node s ch ih =>
    refine ⟨?_, ?_, fun i => ih i ?_⟩
    · rcases hs : s.sym with (_ | _ | _) | _ <;> rfl
    · by_contra htrue
      have h1 : s.constraint.obligatory = true := Bool.eq_true_of_not_eq_false htrue
      simp only [RTree.countSym_node, h1, ↓reduceIte] at hob
      omega
    · simp only [RTree.countSym_node] at hob
      exact Finset.sum_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp hob).2 i (Finset.mem_univ i)

private theorem isComplete_anbncndnSpine (n : ℕ) :
    anbncndnTAG.IsComplete (anbncndnSpine n) := by
  apply isComplete_of_countSym_obligatory_zero
  let q : anbncndnTAG.annotatedAlphabet.Symbol → Bool := fun s => s.constraint.obligatory
  change (anbncndnSpine n).countSym q = 0
  have hAD : anbncndnCtxAD.countSym q = 0 := by decide
  have hBC1 : (anbncndnCtxBC anbncndnAdjYes).countSym q = 0 := by decide
  have hBC0 : (anbncndnCtxBC anbncndnAdjNo).countSym q = 0 := by decide
  have hInit : anbncndnInit.countSym q = 0 := by decide
  have hInit0 : (anbncndnInit.setRootConstraint anbncndnAdjNo).countSym q = 0 := by decide
  cases n with
  | zero => exact hInit
  | succ k =>
    simp only [anbncndnSpine, Context.countSym_iter, Context.countSym_subst, hAD, hBC1, hBC0,
      hInit0]
    omega

/-- Exact tree language of `anbncndnTAG`: the infinite family `{anbncndnTree n | n : ℕ}` of
balanced `(a, _, d)^n[(b, _, c)^n[S(ε)]]` spine trees [JoshiSchabes1997]. -/
theorem treeLanguage_anbncndnTAG :
    anbncndnTAG.treeLanguage = {t | ∃ n : ℕ, t = anbncndnTree n} := by
  ext t
  simp only [treeLanguage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, t', -, hder, -, rfl⟩
    obtain ⟨n, rfl⟩ := (derives_anbncndnInit_iff t').mp hder
    exact ⟨n, forgetConstraint_anbncndnSpine n⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(), anbncndnSpine n, rfl, (derives_anbncndnInit_iff _).mpr ⟨n, rfl⟩,
      isComplete_anbncndnSpine n, forgetConstraint_anbncndnSpine n⟩

/-- The frontier yield of `anbncndnTree n` is `a^n b^n c^n d^n`. -/
theorem yield_anbncndnTree (n : ℕ) :
    (anbncndnTree n).yield =
      List.replicate n (0 : Fin 4) ++ List.replicate n 1 ++
        List.replicate n 2 ++ List.replicate n 3 := by
  have hAD_L : anbncndnCtxAD.forgetConstraint.leftYield = [0] := rfl
  have hAD_R : anbncndnCtxAD.forgetConstraint.rightYield = [3] := rfl
  have hBC_L : (anbncndnCtxBC anbncndnAdjNo).forgetConstraint.leftYield = [1] := rfl
  have hBC_R : (anbncndnCtxBC anbncndnAdjNo).forgetConstraint.rightYield = [2] := rfl
  have hInit_Y : anbncndnInit.forgetConstraint.yield = [] := rfl
  rw [anbncndnTree_eq_forget, Context.yield_iter, Context.yield_iter, hAD_L, hAD_R, hBC_L, hBC_R,
    hInit_Y, List.flatten_replicate_singleton, List.flatten_replicate_singleton,
    List.flatten_replicate_singleton, List.flatten_replicate_singleton]
  simp [List.append_assoc]

/-- The string language of `anbncndnTAG` is `{a^n b^n c^n d^n | n : ℕ}`
[JoshiSchabes1997]. -/
theorem stringLanguage_anbncndnTAG :
    anbncndnTAG.stringLanguage = Cslib.Language.anbncndn := by
  ext w
  simp only [mem_stringLanguage_iff, treeLanguage_anbncndnTAG, Cslib.Language.anbncndn,
    anbncndnTAG, List.map_id, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨n, rfl⟩, hw⟩ => ⟨n, hw.symm.trans (yield_anbncndnTree n)⟩,
    fun ⟨n, hw⟩ => ⟨anbncndnTree n, ⟨n, rfl⟩, (yield_anbncndnTree n).trans hw.symm⟩⟩

/-- The tree language `anbncndnTAG.treeLanguage` is not a regular tree language in the sense of
`Cslib.Automata.Tree.IsRegular`: adjoining strictly exceeds regular tree automata as well as
context-free string grammars [JoshiSchabes1997]. -/
theorem not_isRegular_treeLanguage_anbncndnTAG :
    ¬ IsRegular anbncndnTAG.treeLanguage := fun hreg =>
  Cslib.Language.not_isContextFree_anbncndn
    (stringLanguage_anbncndnTAG ▸ anbncndnTAG.isContextFree_stringLanguage_of_isRegular hreg)

end TreeAdjoiningGrammar

namespace Language

/-- `{a^n b^n c^n d^n | n : ℕ}` is a tree-adjoining language [JoshiSchabes1997]. -/
theorem isTreeAdjoining_anbncndn : IsTreeAdjoining anbncndn :=
  ⟨TreeAdjoiningGrammar.anbncndnTAG, TreeAdjoiningGrammar.stringLanguage_anbncndnTAG⟩

/-- **Strict inclusion `CFL ⊊ TAL`** [JoshiSchabes1997]: there exists a tree-adjoining
language over a 4-letter alphabet that is not context-free. -/
theorem exists_isTreeAdjoining_not_isContextFree :
    ∃ L : _root_.Language (Fin 4), IsTreeAdjoining L ∧ ¬ L.IsContextFree :=
  ⟨anbncndn, isTreeAdjoining_anbncndn, not_isContextFree_anbncndn⟩

end Language

/-! ### Weak Equivalence Versus Strong (Tree-Language) Equivalence -/

namespace TreeAdjoiningGrammar

private abbrev weakStrongTAG
    (init : RTree (((RankedAlphabet.mk Unit fun _ => 1).withLeaves (Fin 1)).withConstraint
      (AdjoinConstraint Empty)))
    (hroot : init.rootSym.sym = .inl ()) : TreeAdjoiningGrammar (Fin 1) where
  opAlphabet := { Symbol := Unit, rank := fun _ => 1 }
  TermId := Fin 1
  termLabel := id
  NT := Unit
  InitId := Unit
  AuxId := Empty
  start := ()
  opKind _ := .internal ()
  rank_eq_zero_of_not_internal _ h := (h () rfl).elim
  initTree _ := init
  initRoot _ := ⟨(), (), hroot, rfl⟩
  auxTree := Empty.elim
  auxRoot b := Empty.elim b

/-- Two TAGs over the same ranked alphabet can be weakly equivalent (equal string yields) without
being strongly equivalent (different tree languages) [JoshiSchabes1997]. -/
theorem exists_same_stringLanguage_ne_treeLanguage :
    ∃ (G₁ G₂ : TreeAdjoiningGrammar (Fin 1)) (hA : G₁.alphabet = G₂.alphabet),
      G₁.stringLanguage = G₂.stringLanguage ∧
      (hA ▸ G₁.treeLanguage) ≠ G₂.treeLanguage := by
  let t₁ : RTree (((RankedAlphabet.mk Unit fun _ => 1).withLeaves (Fin 1)).withConstraint
      (AdjoinConstraint Empty)) :=
    .node ⟨.inl (), .na⟩ fun _ => .node ⟨.inr 0, .na⟩ Fin.elim0
  let t₂ : RTree (((RankedAlphabet.mk Unit fun _ => 1).withLeaves (Fin 1)).withConstraint
      (AdjoinConstraint Empty)) :=
    .node ⟨.inl (), .na⟩ fun _ => t₁
  have htree (init : RTree (((RankedAlphabet.mk Unit fun _ => 1).withLeaves (Fin 1)).withConstraint
      (AdjoinConstraint Empty))) (hroot : init.rootSym.sym = .inl ())
      (hcomp : (weakStrongTAG init hroot).IsComplete init) :
      (weakStrongTAG init hroot).treeLanguage = {init.forgetConstraint} := by
    ext t
    simp only [treeLanguage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, t', -, hder, -, rfl⟩
      cases hder with
      | refl => rfl
      | tail _ hstep =>
        cases hstep with
        | subst _ sym _ _ _ _ hleaf =>
          rcases sym with u | a <;> simp [substNT?, weakStrongTAG] at hleaf
        | adjoin _ _ _ b => exact Empty.elim b
    · rintro rfl
      exact ⟨(), init, by simp [internalNT?, weakStrongTAG, hroot], .refl, hcomp, rfl⟩
  have hT₁ : (weakStrongTAG t₁ rfl).treeLanguage = {t₁.forgetConstraint} :=
    htree t₁ rfl ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun i => i.elim0⟩⟩
  have hT₂ : (weakStrongTAG t₂ rfl).treeLanguage = {t₂.forgetConstraint} :=
    htree t₂ rfl ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun i => i.elim0⟩⟩⟩
  refine ⟨weakStrongTAG t₁ rfl, weakStrongTAG t₂ rfl, rfl, ?_, ?_⟩
  · ext w
    simp only [mem_stringLanguage_iff, hT₁, hT₂, Set.mem_singleton_iff, exists_eq_left,
      weakStrongTAG, List.map_id]
    have hy₁ : t₁.forgetConstraint.yield = [0] := rfl
    have hy₂ : t₂.forgetConstraint.yield = [0] := rfl
    rw [hy₁, hy₂]
  · intro heq
    have hmem : t₁.forgetConstraint ∈ (weakStrongTAG t₂ rfl).treeLanguage := by
      rw [← heq, hT₁]
      rfl
    rw [hT₂, Set.mem_singleton_iff] at hmem
    have hsz := congrArg RTree.size hmem
    simp [t₁, t₂, RTree.size] at hsz

/-! ### Checked Boundary Witnesses (Substitution + Adjoining, NA, OA, Incomplete Trees) -/

private abbrev boundaryTAG : TreeAdjoiningGrammar (Fin 2) where
  opAlphabet :=
    { Symbol := Fin 3
      rank
        | 0 => 1
        | 1 => 2
        | 2 => 0 }
  TermId := Fin 2
  termLabel := id
  NT := Unit
  InitId := Bool
  AuxId := Unit
  start := ()
  opKind
    | 0 | 1 => .internal ()
    | 2 => .subst ()
  rank_eq_zero_of_not_internal f hf := by
    match f with
    | ⟨0, _⟩ => exact (hf () rfl).elim
    | ⟨1, _⟩ => exact (hf () rfl).elim
    | ⟨2, _⟩ => rfl
  initTree
    | true => .node ⟨.inl 0, .na⟩ fun _ => .node ⟨.inr 0, .na⟩ Fin.elim0
    | false => .node ⟨.inl 0, .oa {()}⟩ fun _ => .node ⟨.inl 2, .na⟩ Fin.elim0
  initRoot b := by cases b <;> exact ⟨0, (), rfl, rfl⟩
  auxTree _ :=
    { ctx := .node ⟨.inl 1, .na⟩ (⟨1, by decide⟩ : Fin 2) .hole fun _ _ =>
        .node ⟨.inr 1, .na⟩ Fin.elim0
      rootSym := ⟨.inl 1, .na⟩
      rootSym_eq := rfl
      footConstraint := .na }
  auxRoot _ := ⟨1, (), rfl, rfl⟩

private theorem not_step_of_countSym_zero {T : Type u} {G : TreeAdjoiningGrammar T}
    {s t' : RTree G.annotatedAlphabet}
    (hsub : s.countSym (fun x : G.annotatedAlphabet.Symbol => (G.substNT? x.sym).isSome) = 0)
    (hadj : s.countSym (fun x : G.annotatedAlphabet.Symbol =>
      decide (x.constraint.allowed.Nonempty)) = 0) :
    ¬ G.Step s t' := by
  intro h
  cases h with
  | subst c sym κ ch X i hleaf _ =>
    rw [Context.countSym_subst] at hsub
    have := countSym_pos_of_root (fun x : G.annotatedAlphabet.Symbol => (G.substNT? x.sym).isSome)
      (t := .node ⟨sym, κ⟩ ch) (by simp [hleaf])
    omega
  | adjoin c t X b _ hallow _ =>
    rw [Context.countSym_subst] at hadj
    have := countSym_pos_of_root (fun x : G.annotatedAlphabet.Symbol =>
      decide (x.constraint.allowed.Nonempty)) (t := t)
      (by simp only [decide_eq_true_eq]; exact ⟨b, hallow⟩)
    omega

/-- Inline boundary witness exercising combined substitution and obligatory adjoining (`OA`):
(1) an initial tree with an unresolved substitution leaf and `OA` fails `IsComplete`, and still
fails `IsComplete` after substitution until `OA` is discharged; (2) an `NA`-only tree admits no
`Step`; (3) performing both substitution and `OA`-discharging adjoining yields `[1, 0]`. -/
private example :
    ∃ G : TreeAdjoiningGrammar (Fin 2),
      ∃ (iOA iNA : G.InitId) (tMid : RTree G.annotatedAlphabet),
        ¬ G.IsComplete (G.initTree iOA) ∧
        G.Step (G.initTree iOA) tMid ∧
        ¬ G.IsComplete tMid ∧
        (∀ t', ¬ G.Step (G.initTree iNA) t') ∧
        [1, 0] ∈ G.stringLanguage := by
  let ctxSub : Context boundaryTAG.annotatedAlphabet :=
    .node ⟨.inl 0, .oa {()}⟩ (⟨0, by decide⟩ : Fin 1) .hole fun i hi => (hi (Fin.eq_zero i)).elim
  let tMid := ctxSub.subst (boundaryTAG.initTree true)
  let tDone := (boundaryTAG.auxTree ()).ctx.subst
    (tMid.setRootConstraint (boundaryTAG.auxTree ()).footConstraint)
  have hstep1 : boundaryTAG.Step (boundaryTAG.initTree false) tMid := by
    have hEq : ctxSub.subst (.node ⟨.inl 2, .na⟩ Fin.elim0) = boundaryTAG.initTree false :=
      congrArg (RTree.node _) (funext fun i => by obtain rfl := Fin.eq_zero i; rfl)
    exact hEq ▸ TreeAdjoiningGrammar.Step.subst (G := boundaryTAG) ctxSub (.inl 2) .na
      Fin.elim0 () true rfl rfl
  have hstep2 : boundaryTAG.Step tMid tDone :=
    TreeAdjoiningGrammar.Step.adjoin (G := boundaryTAG) .hole tMid () () rfl
      (by simp [tMid, ctxSub, AdjoinConstraint.oa]) rfl
  have hnoStepNA : ∀ t', ¬ boundaryTAG.Step (boundaryTAG.initTree true) t' :=
    fun _ => not_step_of_countSym_zero (by decide) (by decide)
  have hcompDone : boundaryTAG.IsComplete tDone :=
    ⟨rfl, rfl, fun i => by
      fin_cases i
      · exact ⟨rfl, rfl, fun j => j.elim0⟩
      · exact ⟨rfl, rfl, fun j => by
          obtain rfl := Fin.eq_zero j
          exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, fun l => l.elim0⟩⟩⟩⟩
  exact ⟨boundaryTAG, false, true, tMid, (fun ⟨_, h, _⟩ => by cases h), hstep1,
    (fun ⟨_, h, _⟩ => by cases h), hnoStepNA, (boundaryTAG.mem_stringLanguage_iff).mpr
      ⟨tDone.forgetConstraint, ⟨false, tDone, rfl, .head hstep1 (.single hstep2), hcompDone, rfl⟩,
        rfl⟩⟩

end TreeAdjoiningGrammar

end Cslib
