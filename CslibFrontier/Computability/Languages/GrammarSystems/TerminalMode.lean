/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.ContextFreePumping
public import CslibFrontier.Computability.Languages.ET0L
public import CslibFrontier.Computability.Languages.GrammarSystems.Basic
import Cslib.Foundations.Relation.Termination
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Terminal-mode generative capacity of cooperating distributed grammar systems

This module proves the Csuhaj-Varjú–Dassow characterization [CsuhajVarjuDassow1990] reported in
[DassowPaunRozenberg1997, §3.3]: for cooperating distributed (`CD`) grammar systems operating in
terminal (`t`) mode,

$$\mathrm{CF} = \mathrm{CD}_1(t) = \mathrm{CD}_2(t) \subsetneq \mathrm{CD}_3(t) =
  \mathrm{CD}_n(t) = \mathrm{CD}_\infty(t) = \mathrm{ET0L} \qquad (n \ge 3),$$

where the strict inclusion holds over every nonempty terminal alphabet `T` (witnessed by
`Cslib.Language.pow2 a = {a^{2^n} | n ∈ ℕ}`).

## Main results

* `Cslib.cdLanguageClass_one_terminal`: `CD_1(t) = CF`.
* `Cslib.cdLanguageClass_two_terminal`: `CD_2(t) = CF` (two-component collapse).
* `Cslib.CDGrammarSystem.isET0L_language_terminal`: every `t`-mode `CD` language is `ET0L`
  (`CD_∞(t) ⊆ ET0L`).
* `Cslib.Language.IsET0L.mem_cdLanguageClass_three_terminal`: every `ET0L` language is generated
  by a 3-component `t`-mode `CD` grammar system (`ET0L ⊆ CD_3(t)`).
* `Cslib.cdLanguageClass_terminal_eq_isET0L`: `CD_n(t) = ET0L` for all `n ≥ 3`.
* `Cslib.cdLanguageClassInf_terminal_eq_isET0L`: `CD_∞(t) = ET0L`.
* `Cslib.pow2_mem_cdLanguageClass_three_terminal`: `{a^{2^n} | n ∈ ℕ} ∈ CD_3(t)`.
* `Cslib.cdLanguageClass_two_terminal_ssubset_three`: `CD_2(t) ⊂ CD_3(t)` over any nonempty
  alphabet `T`.
* `Cslib.contextFree_ssubset_isET0L`: `CF ⊂ ET0L` over any nonempty alphabet `T`.

## References

* [E. Csuhaj-Varjú and J. Dassow, *On Cooperating/Distributed Grammar
  Systems*][CsuhajVarjuDassow1990]
* [J. Dassow, G. Păun, and G. Rozenberg, *Grammar Systems*, Handbook of Formal Languages,
  Vol. 2, Ch. 4][DassowPaunRozenberg1997]
* [G. Rozenberg, *Extension of Tabled 0L-Systems and Languages*][Rozenberg1973]
-/

public section

namespace Cslib

variable {T : Type*}

/-! ### Shared helpers: active alphabets and bipartite `t`-mode phases -/

section SharedHelpers

open Classical in
private noncomputable def foldrNT {N : Type*} (l : List (Symbol T N)) : Finset N :=
  l.foldr (fun s acc => match s with
    | .nonterminal B => insert B acc
    | .terminal _ => acc) ∅

private theorem mem_foldrNT_iff {N : Type*} (l : List (Symbol T N)) (A : N) :
    A ∈ foldrNT l ↔ Symbol.nonterminal A ∈ l := by
  classical
  induction l with
  | nil => simp [foldrNT]
  | cons s l ih =>
    simp only [foldrNT] at ih ⊢
    cases s with
    | terminal a => simp [ih]
    | nonterminal B => simp [ih]

open Classical in
/-- Finite set of nonterminals occurring in `Γ.initial` or in the right-hand side of any rule. -/
private noncomputable def activeNT (Γ : CDGrammarSystem T) : Finset Γ.NT :=
  insert Γ.initial (Γ.unionCFG.rules.biUnion fun r => foldrNT r.output)

private theorem mem_activeNT_of_unionCFG_derives {Γ : CDGrammarSystem T}
    {u : List (Symbol T Γ.NT)} (h : Γ.unionCFG.Derives [.nonterminal Γ.initial] u) :
    ∀ A : Γ.NT, Symbol.nonterminal A ∈ u → A ∈ activeNT Γ := by
  classical
  induction h with
  | refl =>
    intro A hA
    simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hA
    subst hA
    exact Finset.mem_insert_self _ _
  | tail _ hprod ih =>
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    intro A hA
    simp only [List.mem_append] at hA
    rcases hA with (hp | hrout) | hq
    · exact ih A (by simp [hp])
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩)
      exact (mem_foldrNT_iff r.output A).mpr hrout
    · exact ih A (by simp [hq])

private theorem mem_activeNT_of_derives {Γ : CDGrammarSystem T} {mode : DerivationMode}
    {u : List (Symbol T Γ.NT)} (h : Γ.Derives mode [.nonterminal Γ.initial] u) :
    ∀ A : Γ.NT, Symbol.nonterminal A ∈ u → A ∈ activeNT Γ :=
  mem_activeNT_of_unionCFG_derives (Γ.unionCFG_derives_of_derives h)

open Classical in
private noncomputable def foldrTerm {N : Type*} (l : List (Symbol T N)) : Finset T :=
  l.foldr (fun s acc => match s with
    | .terminal b => insert b acc
    | .nonterminal _ => acc) ∅

private theorem mem_foldrTerm_iff {N : Type*} (l : List (Symbol T N)) (a : T) :
    a ∈ foldrTerm l ↔ Symbol.terminal a ∈ l := by
  classical
  induction l with
  | nil => simp [foldrTerm]
  | cons s l ih =>
    simp only [foldrTerm] at ih ⊢
    cases s with
    | terminal b => simp [ih]
    | nonterminal _ => simp [ih]

open Classical in
/-- Finite set of terminals occurring in the right-hand side of any rule of `Γ`. -/
private noncomputable def activeTerm (Γ : CDGrammarSystem T) : Finset T :=
  Γ.unionCFG.rules.biUnion fun r => foldrTerm r.output

private noncomputable def domComp (Γ : CDGrammarSystem T) (i : Fin Γ.degree) : Finset Γ.NT := by
  classical
  exact (Γ.components i).image (·.input)

private theorem normal_iff_notMem_domComp (Γ : CDGrammarSystem T) (i : Fin Γ.degree)
    (v : List (Symbol T Γ.NT)) :
    Relation.Normal (Γ.component i).Produces v ↔
      ∀ A : Γ.NT, Symbol.nonterminal A ∈ v → A ∉ domComp Γ i := by
  classical
  rw [Γ.normal_component_produces_iff]
  simp only [domComp, Finset.mem_image, not_exists, not_and]
  exact ⟨fun h A hA r hr hri => h r hr (hri ▸ hA),
    fun h r hr hmem => h r.input hmem r hr rfl⟩

/-- Parallel one-shot characterization of a `t`-mode phase for a bipartite CFG (where no rule's
left-hand side appears in any rule's right-hand side). -/
private inductive BipartiteStep (g : ContextFreeGrammar T) :
    List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | nil : BipartiteStep g [] []
  | terminal (a : T) {u v : List (Symbol T g.NT)} (h : BipartiteStep g u v) :
      BipartiteStep g (.terminal a :: u) (.terminal a :: v)
  | rewrite {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) {u v : List (Symbol T g.NT)}
      (h : BipartiteStep g u v) :
      BipartiteStep g (.nonterminal r.input :: u) (r.output ++ v)
  | keep {A : g.NT} (hno : ∀ r ∈ g.rules, r.input ≠ A) {u v : List (Symbol T g.NT)}
      (h : BipartiteStep g u v) :
      BipartiteStep g (.nonterminal A :: u) (.nonterminal A :: v)

private theorem bipartiteStep_nil_iff {g : ContextFreeGrammar T} {v : List (Symbol T g.NT)} :
    BipartiteStep g [] v ↔ v = [] :=
  ⟨fun h => by cases h; rfl, by rintro rfl; exact .nil⟩

private theorem bipartiteStep_nonterminal_cons_iff {g : ContextFreeGrammar T} {A : g.NT}
    {u v : List (Symbol T g.NT)} :
    BipartiteStep g (.nonterminal A :: u) v ↔
      (∃ r ∈ g.rules, r.input = A ∧ ∃ v', BipartiteStep g u v' ∧ v = r.output ++ v') ∨
      ((∀ r ∈ g.rules, r.input ≠ A) ∧ ∃ v', BipartiteStep g u v' ∧ v = .nonterminal A :: v') := by
  constructor
  · intro h
    cases h with
    | rewrite hr htail => exact Or.inl ⟨_, hr, rfl, _, htail, rfl⟩
    | keep hno htail => exact Or.inr ⟨hno, _, htail, rfl⟩
  · rintro (⟨r, hr, rfl, v', hv', rfl⟩ | ⟨hno, v', hv', rfl⟩)
    · exact .rewrite hr hv'
    · exact .keep hno hv'

private theorem normal_cfg_produces_iff {g : ContextFreeGrammar T} (v : List (Symbol T g.NT)) :
    Relation.Normal g.Produces v ↔ ∀ r ∈ g.rules, Symbol.nonterminal r.input ∉ v := by
  rw [Relation.normal_iff]
  constructor
  · intro hnorm r hr hmem
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
    have hrw := ContextFreeRule.rewrites_of_exists_parts r p q
    exact hnorm (p ++ r.output ++ q) ⟨r, hr, by simpa [List.append_assoc] using hrw⟩
  · intro hno w ⟨r, hr, hrw⟩
    exact hno r hr hrw.nonterminal_input_mem

private theorem bipartiteStep_iff_derives_normal {g : ContextFreeGrammar T}
    (hbip : ∀ r ∈ g.rules, ∀ r' ∈ g.rules, Symbol.nonterminal r'.input ∉ r.output)
    (u v : List (Symbol T g.NT)) :
    BipartiteStep g u v ↔ (g.Derives u v ∧ Relation.Normal g.Produces v) := by
  constructor
  · intro h
    induction h with
    | nil =>
      refine ⟨.refl _, (normal_cfg_produces_iff []).mpr fun _ _ => by simp⟩
    | terminal a _ ih =>
      refine ⟨ContextFreeGrammar.Derives.append (u := [.terminal a]) (.refl _) ih.1, ?_⟩
      rw [normal_cfg_produces_iff] at ih ⊢
      intro r hr hmem
      rcases List.mem_cons.mp hmem with hc | ht
      · cases hc
      · exact ih.2 r hr ht
    | rewrite hr _ ih =>
      refine ⟨ContextFreeGrammar.Derives.append (u := [.nonterminal _])
        (ContextFreeGrammar.Produces.single ⟨_, hr, ContextFreeRule.Rewrites.input_output⟩) ih.1,
        ?_⟩
      rw [normal_cfg_produces_iff] at ih ⊢
      intro r' hr' hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hbip _ hr r' hr' h1
      · exact ih.2 r' hr' h2
    | keep hno _ ih =>
      refine ⟨ContextFreeGrammar.Derives.append (u := [.nonterminal _]) (.refl _) ih.1, ?_⟩
      rw [normal_cfg_produces_iff] at ih ⊢
      intro r hr hmem
      rcases List.mem_cons.mp hmem with hc | ht
      · exact hno r hr (Symbol.nonterminal.inj hc)
      · exact ih.2 r hr ht
  · intro ⟨hder, hnorm⟩
    induction u generalizing v with
    | nil =>
      have hv := (ContextFreeGrammar.derives_map_terminal_iff (g := g) (w := [])).mp hder
      subst hv
      exact .nil
    | cons s rest ih =>
      obtain ⟨v₁, v₂, hv₁, hv₂, rfl⟩ :=
        (show g.Derives ([s] ++ rest) v from hder).append_split
      rw [normal_cfg_produces_iff] at hnorm
      have hn₁ : Relation.Normal g.Produces v₁ :=
        (normal_cfg_produces_iff v₁).mpr fun r hr hm => hnorm r hr (List.mem_append_left _ hm)
      have hn₂ : Relation.Normal g.Produces v₂ :=
        (normal_cfg_produces_iff v₂).mpr fun r hr hm => hnorm r hr (List.mem_append_right _ hm)
      have hrest := ih v₂ hv₂ hn₂
      cases s with
      | terminal a =>
        have h1 := (ContextFreeGrammar.derives_map_terminal_iff (g := g) (w := [a])).mp hv₁
        subst h1
        exact .terminal a hrest
      | nonterminal A =>
        by_cases hex : ∃ r ∈ g.rules, r.input = A
        · rw [ContextFreeGrammar.derives_nonterminal_iff] at hv₁
          rcases hv₁ with rfl | ⟨r, hr, rfl, hro⟩
          · obtain ⟨r, hr, rfl⟩ := hex
            exact absurd List.mem_cons_self
              ((normal_cfg_produces_iff _).mp hn₁ r hr)
          · have hnorm_out : Relation.Normal g.Produces r.output :=
              (normal_cfg_produces_iff r.output).mpr fun r' hr' => hbip r hr r' hr'
            have hvo : r.output = v₁ := Relation.Normal.reflTransGen_eq hnorm_out hro
            subst hvo
            exact .rewrite hr hrest
        · push Not at hex
          have hnormA : Relation.Normal g.Produces [.nonterminal A] := by
            rw [normal_cfg_produces_iff]
            intro r hr hm
            simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hm
            exact hex r hr hm
          have h1 : [.nonterminal A] = v₁ := Relation.Normal.reflTransGen_eq hnormA hv₁
          subst h1
          exact .keep hex hrest

end SharedHelpers

/-! ### One- and two-component `t`-mode collapse to `CF` -/

section TwoComponentCollapse

/-- **Degree-1 `t`-mode equals `CF`** [DassowPaunRozenberg1997, §3.3]. -/
theorem cdLanguageClass_one_terminal :
    CDLanguageClass T 1 .terminal = { L : _root_.Language T | L.IsContextFree } := by
  ext L
  constructor
  · rintro ⟨Γ, hdeg, rfl⟩
    refine ⟨Γ.unionCFG, le_antisymm ?_ (Γ.language_le_unionCFG .terminal)⟩
    intro w hw
    let i0 : Fin Γ.degree := ⟨0, by omega⟩
    have hcomp : Γ.unionCFG = Γ.component i0 := by
      classical
      cases Γ with | mk NT init deg comps =>
      dsimp only at hdeg
      subst hdeg
      have hrules : Finset.univ.biUnion comps = comps i0 := by
        ext r
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ => by rwa [Subsingleton.elim j i0] at hj, fun h => ⟨i0, h⟩⟩
      exact congrArg (ContextFreeGrammar.mk NT init) hrules
    rw [hcomp] at hw
    exact Relation.ReflTransGen.single ⟨i0, hw, Γ.normal_component_produces_map_terminal i0 w⟩
  · rintro ⟨g, rfl⟩
    exact ⟨CDGrammarSystem.ofCFG g, rfl, CDGrammarSystem.ofCFG_language_terminal g⟩

private def compIdx {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2) (b : Bool) : Fin Γ.degree :=
  ⟨if b then 1 else 0, by cases b <;> simp <;> omega⟩

private theorem exists_compIdx {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
    (i : Fin Γ.degree) : ∃ b : Bool, compIdx hdeg b = i := by
  refine ⟨decide (i.val = 1), Fin.ext ?_⟩
  have hi : i.val < 2 := hdeg ▸ i.isLt
  by_cases h1 : i.val = 1
  · simp [compIdx, h1]
  · simp only [compIdx, h1, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

private def tagSym2 {N : Type} (b : Bool) : Symbol T N → Symbol T (Option (N × Bool))
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (some (A, b))

private def tagWord2 {N : Type} (b : Bool) (u : List (Symbol T N)) :
    List (Symbol T (Option (N × Bool))) :=
  u.map (tagSym2 b)

private theorem tagWord2_map_terminal {N : Type} (b : Bool) (w : List T) :
    tagWord2 b (w.map (Symbol.terminal : T → Symbol T N)) = w.map Symbol.terminal := by
  simp [tagWord2, tagSym2]

open Classical in
private noncomputable abbrev twoCompCFG (Γ : CDGrammarSystem T) (hdeg : Γ.degree = 2) :
    ContextFreeGrammar T where
  NT := Option (Γ.NT × Bool)
  initial := none
  rules :=
    ({ ⟨none, [.nonterminal (some (Γ.initial, false))]⟩,
       ⟨none, [.nonterminal (some (Γ.initial, true))]⟩ } :
        Finset (ContextFreeRule T (Option (Γ.NT × Bool)))) ∪
    (({false, true} : Finset Bool).biUnion fun b =>
      (Γ.components (compIdx hdeg b)).image fun r =>
        ⟨some (r.input, b), tagWord2 b r.output⟩) ∪
    (({false, true} : Finset Bool).biUnion fun b =>
      ((activeNT Γ).filter fun A => A ∉ domComp Γ (compIdx hdeg b)).image fun A =>
        ⟨some (A, b), [.nonterminal (some (A, !b))]⟩)

private theorem mem_twoCompCFG_rules_iff {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
    (r : ContextFreeRule T (Option (Γ.NT × Bool))) :
    r ∈ (twoCompCFG Γ hdeg).rules ↔
      (∃ b : Bool, r = ⟨none, [.nonterminal (some (Γ.initial, b))]⟩) ∨
      (∃ (b : Bool) (r₀ : ContextFreeRule T Γ.NT), r₀ ∈ Γ.components (compIdx hdeg b) ∧
        r = ⟨some (r₀.input, b), tagWord2 b r₀.output⟩) ∨
      (∃ (b : Bool) (A : Γ.NT), A ∈ activeNT Γ ∧ A ∉ domComp Γ (compIdx hdeg b) ∧
        r = ⟨some (A, b), [.nonterminal (some (A, !b))]⟩) := by
  classical
  simp only [twoCompCFG, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro (((rfl | rfl) | ⟨b, -, r₀, hr₀, rfl⟩) | ⟨b, -, A, ⟨hA, hnot⟩, rfl⟩)
    · exact Or.inl ⟨false, rfl⟩
    · exact Or.inl ⟨true, rfl⟩
    · exact Or.inr (Or.inl ⟨b, r₀, hr₀, rfl⟩)
    · exact Or.inr (Or.inr ⟨b, A, hA, hnot, rfl⟩)
  · rintro (⟨b, rfl⟩ | ⟨b, r₀, hr₀, rfl⟩ | ⟨b, A, hA, hnot, rfl⟩)
    · cases b
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
    · refine Or.inl (Or.inr ⟨b, ?_, r₀, hr₀, rfl⟩)
      cases b <;> simp
    · refine Or.inr ⟨b, ?_, A, ⟨hA, hnot⟩, rfl⟩
      cases b <;> simp

private theorem twoCompCFG_derives_of_component {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
    (b : Bool) {u v : List (Symbol T Γ.NT)} (h : (Γ.component (compIdx hdeg b)).Derives u v) :
    (twoCompCFG Γ hdeg).Derives (tagWord2 b u) (tagWord2 b v) := by
  induction h with
  | refl => exact .refl _
  | tail _ hprod ih =>
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    refine ih.trans_produces ⟨⟨some (r.input, b), tagWord2 b r.output⟩,
      (mem_twoCompCFG_rules_iff hdeg _).mpr (Or.inr (Or.inl ⟨b, r, hr, rfl⟩)), ?_⟩
    simpa [tagWord2, tagSym2, List.map_append] using
      ContextFreeRule.rewrites_of_exists_parts
        (⟨some (r.input, b), tagWord2 b r.output⟩ : ContextFreeRule T (Option (Γ.NT × Bool)))
        (tagWord2 b p) (tagWord2 b q)

private theorem twoCompCFG_switch_of_normal {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2)
    (b : Bool) {v : List (Symbol T Γ.NT)}
    (hnorm : Relation.Normal (Γ.component (compIdx hdeg b)).Produces v)
    (hact : ∀ A : Γ.NT, Symbol.nonterminal A ∈ v → A ∈ activeNT Γ) :
    (twoCompCFG Γ hdeg).Derives (tagWord2 b v) (tagWord2 (!b) v) := by
  induction v with
  | nil => exact .refl _
  | cons s rest ih =>
    have hnorm_rest : Relation.Normal (Γ.component (compIdx hdeg b)).Produces rest := by
      rw [normal_iff_notMem_domComp] at hnorm ⊢
      exact fun A hA => hnorm A (List.mem_cons_of_mem _ hA)
    have hrest := ih hnorm_rest fun A hA => hact A (List.mem_cons_of_mem _ hA)
    simp only [tagWord2, List.map_cons]
    cases s with
    | terminal a =>
      exact ContextFreeGrammar.Derives.append (u := [.terminal a]) (.refl _) hrest
    | nonterminal A =>
      have hA_act : A ∈ activeNT Γ := hact A List.mem_cons_self
      have hA_not : A ∉ domComp Γ (compIdx hdeg b) :=
        (normal_iff_notMem_domComp Γ _ _).mp hnorm A List.mem_cons_self
      have hstep : (twoCompCFG Γ hdeg).Produces [.nonterminal (some (A, b))]
          [.nonterminal (some (A, !b))] :=
        ⟨⟨some (A, b), [.nonterminal (some (A, !b))]⟩,
          (mem_twoCompCFG_rules_iff hdeg _).mpr (Or.inr (Or.inr ⟨b, A, hA_act, hA_not, rfl⟩)),
          ContextFreeRule.Rewrites.input_output⟩
      exact ContextFreeGrammar.Derives.append (u := [.nonterminal (some (A, b))])
        hstep.single hrest

/-- Alternating `t`-mode phases of exact depth `d` starting with component `b`. -/
private def AltDerives (Γ : CDGrammarSystem T) (hdeg : Γ.degree = 2) :
    ℕ → Bool → List (Symbol T Γ.NT) → List (Symbol T Γ.NT) → Prop
  | 0, _, u, v => u = v
  | d + 1, b, u, v =>
    ∃ m, Γ.PhaseStep .terminal (compIdx hdeg b) u m ∧ AltDerives Γ hdeg d (!b) m v

private theorem AltDerives.derives {Γ : CDGrammarSystem T} {hdeg : Γ.degree = 2}
    {d : ℕ} {b : Bool} {u v : List (Symbol T Γ.NT)} (h : AltDerives Γ hdeg d b u v) :
    Γ.Derives .terminal u v := by
  induction d generalizing b u with
  | zero => exact h ▸ .refl
  | succ d ih =>
    obtain ⟨m, hm, hrest⟩ := h
    exact Relation.ReflTransGen.head ⟨compIdx hdeg b, hm⟩ (ih hrest)

private theorem AltDerives.pad_terminal {Γ : CDGrammarSystem T} {hdeg : Γ.degree = 2}
    {d d' : ℕ} {b : Bool} {u : List (Symbol T Γ.NT)} {w : List T}
    (h : AltDerives Γ hdeg d b u (w.map Symbol.terminal)) (hle : d ≤ d') :
    AltDerives Γ hdeg d' b u (w.map Symbol.terminal) := by
  induction d generalizing d' b u with
  | zero =>
    subst h
    clear hle
    induction d' generalizing b with
    | zero => rfl
    | succ k ih =>
      exact ⟨w.map Symbol.terminal,
        ⟨.refl _, Γ.normal_component_produces_map_terminal _ w⟩, ih⟩
  | succ d ih =>
    cases d' with
    | zero => omega
    | succ d' =>
      obtain ⟨m, hm, hrest⟩ := h
      exact ⟨m, hm, ih hrest (by omega)⟩

private theorem AltDerives.append {Γ : CDGrammarSystem T} {hdeg : Γ.degree = 2}
    {d : ℕ} {b : Bool} {u₁ u₂ v₁ v₂ : List (Symbol T Γ.NT)}
    (h₁ : AltDerives Γ hdeg d b u₁ v₁) (h₂ : AltDerives Γ hdeg d b u₂ v₂) :
    AltDerives Γ hdeg d b (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction d generalizing b u₁ u₂ with
  | zero => rw [h₁, h₂]; rfl
  | succ d ih =>
    obtain ⟨m₁, ⟨hd₁, hn₁⟩, hr₁⟩ := h₁
    obtain ⟨m₂, ⟨hd₂, hn₂⟩, hr₂⟩ := h₂
    refine ⟨m₁ ++ m₂, ⟨ContextFreeGrammar.Derives.append hd₁ hd₂, ?_⟩, ih hr₁ hr₂⟩
    rw [CDGrammarSystem.normal_component_produces_iff] at hn₁ hn₂ ⊢
    intro r hr hm
    rcases List.mem_append.mp hm with h | h
    · exact hn₁ r hr h
    · exact hn₂ r hr h

private theorem AltDerives.prepend_produces {Γ : CDGrammarSystem T} {hdeg : Γ.degree = 2}
    {d : ℕ} {b : Bool} {u₁ u₂ v : List (Symbol T Γ.NT)}
    (hp : (Γ.component (compIdx hdeg b)).Produces u₁ u₂)
    (h : AltDerives Γ hdeg (d + 1) b u₂ v) :
    AltDerives Γ hdeg (d + 1) b u₁ v := by
  obtain ⟨m, ⟨hd, hn⟩, hrest⟩ := h
  exact ⟨m, ⟨hp.trans_derives hd, hn⟩, hrest⟩

private theorem twoCompCFG_sound_aux {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2) :
    ∀ n : ℕ, ∀ (b : Bool) (u : List (Symbol T Γ.NT)) (w : List T),
      Relation.RelatesInSteps (twoCompCFG Γ hdeg).Produces (tagWord2 b u)
        (w.map Symbol.terminal) n →
      ∃ d : ℕ, AltDerives Γ hdeg d b u (w.map Symbol.terminal) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b u
    induction u generalizing n with
    | nil =>
      intro w h
      have h0 := (ContextFreeGrammar.derives_map_terminal_iff
        (g := twoCompCFG Γ hdeg) (w := [])).mp h.reflTransGen
      simp only [List.map_nil] at h0
      have hw : w = [] := List.map_eq_nil_iff.mp h0
      subst hw
      exact ⟨0, rfl⟩
    | cons s rest ihu =>
      intro w h
      obtain ⟨x, y, n₁, n₂, hx, hy, hsum, hxy⟩ :=
        ContextFreeGrammar.relatesInSteps_append_split
          (u := [tagSym2 b s]) (v := tagWord2 b rest)
          (by simpa only [tagWord2, List.map_cons, List.singleton_append] using h)
      obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      obtain ⟨d₂, hd₂⟩ := ihu n₂ (fun m hm => ih m (by omega)) w₂ hy
      have hhead : ∃ d₁, AltDerives Γ hdeg d₁ b [s] (w₁.map Symbol.terminal) := by
        cases s with
        | terminal a =>
          have hax := (ContextFreeGrammar.derives_map_terminal_iff
            (g := twoCompCFG Γ hdeg) (w := [a])).mp hx.reflTransGen
          have hw₁ : w₁ = [a] := List.map_injective_iff.mpr
            (fun _ _ e => Symbol.terminal.inj e) hax
          subst hw₁
          exact ⟨0, rfl⟩
        | nonterminal A =>
          cases n₁ with
          | zero =>
            have h0 := hx.zero
            cases w₁ <;> simp [tagSym2] at h0
          | succ m =>
            obtain ⟨v, hv, hvm⟩ := hx.succ'
            obtain ⟨r, hr, hri, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hv
            rcases (mem_twoCompCFG_rules_iff hdeg r).mp hr with
              ⟨_, rfl⟩ | ⟨b', r₀, hr₀, rfl⟩ | ⟨b', A', _, hnot, rfl⟩
            · cases hri
            · injection hri with hpair
              obtain ⟨hA, hb⟩ := Prod.mk.inj hpair
              subst b'
              obtain ⟨d₀, hd₀⟩ := ih m (by omega) b r₀.output w₁ hvm
              let D := max 1 d₀
              have hD : AltDerives Γ hdeg (D - 1 + 1) b r₀.output (w₁.map Symbol.terminal) := by
                have heq : D - 1 + 1 = D := by omega
                rw [heq]
                exact hd₀.pad_terminal (le_max_right 1 d₀)
              have hprod : (Γ.component (compIdx hdeg b)).Produces [.nonterminal A]
                  r₀.output := hA ▸ ⟨r₀, hr₀, ContextFreeRule.Rewrites.input_output⟩
              exact ⟨D - 1 + 1, hD.prepend_produces hprod⟩
            · injection hri with hpair
              obtain ⟨hA, hb⟩ := Prod.mk.inj hpair
              subst A' b'
              obtain ⟨d₀, hd₀⟩ := ih m (by omega) (!b) [.nonterminal A] w₁ hvm
              have hnormA : Relation.Normal (Γ.component (compIdx hdeg b)).Produces
                  [.nonterminal A] := by
                rw [normal_iff_notMem_domComp]
                intro B hB
                simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hB
                exact hB ▸ hnot
              exact ⟨d₀ + 1, [.nonterminal A], ⟨.refl _, hnormA⟩, hd₀⟩
      obtain ⟨d₁, hd₁⟩ := hhead
      exact ⟨max d₁ d₂, by simpa [List.map_append] using
        (hd₁.pad_terminal (le_max_left d₁ d₂)).append (hd₂.pad_terminal (le_max_right d₁ d₂))⟩

private theorem twoCompCFG_language_eq {Γ : CDGrammarSystem T} (hdeg : Γ.degree = 2) :
    (twoCompCFG Γ hdeg).language = Γ.language .terminal := by
  ext w
  constructor
  · intro hw
    rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff] at hw
    rcases hw with heq | ⟨r, hr, hri, hder⟩
    · cases w <;> simp at heq
    · rcases (mem_twoCompCFG_rules_iff hdeg r).mp hr with
        ⟨b, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · obtain ⟨n, hn⟩ := hder.relatesInSteps
        obtain ⟨d, hd⟩ := twoCompCFG_sound_aux hdeg n b [.nonterminal Γ.initial] w hn
        exact hd.derives
      · cases hri
      · cases hri
  · intro hw
    have hinv :
        ∀ {u : List (Symbol T Γ.NT)}, Γ.Derives .terminal [.nonterminal Γ.initial] u →
          u = [.nonterminal Γ.initial] ∨
          ∃ b : Bool, (twoCompCFG Γ hdeg).Derives [.nonterminal none] (tagWord2 b u) ∧
            Relation.Normal (Γ.component (compIdx hdeg (!b))).Produces u := by
      intro u hu
      induction hu with
      | refl => exact Or.inl rfl
      | tail hprev hstep ih =>
        rename_i u₁ u₂
        obtain ⟨i, hphase⟩ := hstep
        obtain ⟨b', rfl⟩ := exists_compIdx hdeg i
        have hact : ∀ A : Γ.NT, Symbol.nonterminal A ∈ u₂ → A ∈ activeNT Γ :=
          mem_activeNT_of_derives (hprev.tail ⟨compIdx hdeg b', hphase⟩)
        have hlift : (twoCompCFG Γ hdeg).Derives (tagWord2 b' u₁) (tagWord2 (!b') u₂) :=
          (twoCompCFG_derives_of_component hdeg b' hphase.1).trans
            (twoCompCFG_switch_of_normal hdeg b' hphase.2 hact)
        rcases ih with rfl | ⟨b, hder, hnorm⟩
        · have hstart : (twoCompCFG Γ hdeg).Derives [.nonterminal none]
              (tagWord2 b' [.nonterminal Γ.initial]) :=
            ContextFreeGrammar.Produces.single
              ⟨⟨none, [.nonterminal (some (Γ.initial, b'))]⟩,
                (mem_twoCompCFG_rules_iff hdeg _).mpr (Or.inl ⟨b', rfl⟩),
                ContextFreeRule.Rewrites.input_output⟩
          exact Or.inr ⟨!b', hstart.trans hlift, by rw [Bool.not_not]; exact hphase.2⟩
        · by_cases hbb : b' = b
          · subst hbb
            exact Or.inr ⟨!b', hder.trans hlift, by rw [Bool.not_not]; exact hphase.2⟩
          · have hneq : b' = !b := by cases b <;> cases b' <;> simp_all
            subst hneq
            have hu_eq : u₁ = u₂ := Relation.Normal.reflTransGen_eq hnorm hphase.1
            subst hu_eq
            exact Or.inr ⟨b, hder, hnorm⟩
    rcases hinv hw with heq | ⟨b, hder, -⟩
    · cases w <;> simp at heq
    · simpa [ContextFreeGrammar.mem_language_iff, tagWord2_map_terminal] using hder

/-- **Two-component `t`-mode collapse** [CsuhajVarjuDassow1990; DassowPaunRozenberg1997, §3.3]:
cooperating distributed grammar systems with two components in `t`-mode generate exactly the
context-free languages (`CD_2(t) = CF`). -/
theorem cdLanguageClass_two_terminal :
    CDLanguageClass T 2 .terminal = { L : _root_.Language T | L.IsContextFree } := by
  apply Set.Subset.antisymm
  · rintro L ⟨Γ, hdeg, rfl⟩
    exact ⟨twoCompCFG Γ hdeg, twoCompCFG_language_eq hdeg⟩
  · rw [← cdLanguageClass_one_terminal]
    exact cdLanguageClass_mono (by decide) .terminal

end TwoComponentCollapse

/-! ### Arbitrary-degree `t`-mode is contained in `ET0L` (`CD_∞(t) ⊆ ET0L`) -/

section CDToET0L

/-- Nonterminals of the `ET0L` simulation of `Γ`: `none` is a trap symbol, `some (A, none)` is a
neutral nonterminal between phases, and `some (A, some i)` is active in component `i`. -/
private abbrev SimET0LNT (Γ : CDGrammarSystem T) : Type :=
  Option (Γ.NT × Option (Fin Γ.degree))

private def tagSymET (Γ : CDGrammarSystem T) (st : Option (Fin Γ.degree)) :
    Symbol T Γ.NT → Symbol T (SimET0LNT Γ)
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (some (A, st))

private def tagWordET (Γ : CDGrammarSystem T) (st : Option (Fin Γ.degree))
    (u : List (Symbol T Γ.NT)) : List (Symbol T (SimET0LNT Γ)) :=
  u.map (tagSymET Γ st)

private theorem tagWordET_map_terminal (Γ : CDGrammarSystem T) (st : Option (Fin Γ.degree))
    (w : List T) :
    tagWordET Γ st (w.map Symbol.terminal) = w.map Symbol.terminal := by
  simp [tagWordET, tagSymET]

private noncomputable def cdET0LAlphabet (Γ : CDGrammarSystem T) :
    Finset (Symbol T (SimET0LNT Γ)) := by
  classical
  let states : Finset (Option (Fin Γ.degree)) :=
    insert none (Finset.univ.image some)
  exact insert (.nonterminal none)
    (((activeNT Γ ×ˢ states).image fun p => Symbol.nonterminal (some p)) ∪
    (activeTerm Γ).image Symbol.terminal)

private theorem mem_cdET0LAlphabet_iff (Γ : CDGrammarSystem T)
    (x : Symbol T (SimET0LNT Γ)) :
    x ∈ cdET0LAlphabet Γ ↔
      x = .nonterminal none ∨
      (∃ A ∈ activeNT Γ, ∃ st : Option (Fin Γ.degree), x = .nonterminal (some (A, st))) ∨
      (∃ a ∈ activeTerm Γ, x = .terminal a) := by
  classical
  simp only [cdET0LAlphabet, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨⟨A, st⟩, ⟨hA, -⟩, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨A, hA, st, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
  · rintro (rfl | ⟨A, hA, st, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ⟨(A, st), ⟨hA, ?_⟩, rfl⟩)
      cases st with
      | none => exact Or.inl rfl
      | some i => exact Or.inr ⟨i, rfl⟩
    · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

private noncomputable def idTableET (Γ : CDGrammarSystem T) :
    Finset (ET0LRule T (SimET0LNT Γ)) := by
  classical
  exact (cdET0LAlphabet Γ).image fun s => ⟨s, [s]⟩

private noncomputable def enterTableET (Γ : CDGrammarSystem T) (i : Fin Γ.degree) :
    Finset (ET0LRule T (SimET0LNT Γ)) := by
  classical
  exact (cdET0LAlphabet Γ).image fun s =>
    match s with
    | .terminal a => ⟨.terminal a, [.terminal a]⟩
    | .nonterminal none => ⟨.nonterminal none, [.nonterminal none]⟩
    | .nonterminal (some (A, none)) =>
      ⟨.nonterminal (some (A, none)), [.nonterminal (some (A, some i))]⟩
    | .nonterminal (some (A, some j)) => ⟨.nonterminal (some (A, some j)), [.nonterminal none]⟩

private noncomputable def workTableET (Γ : CDGrammarSystem T) (i : Fin Γ.degree) :
    Finset (ET0LRule T (SimET0LNT Γ)) := by
  classical
  let base : Finset (ET0LRule T (SimET0LNT Γ)) :=
    (cdET0LAlphabet Γ).image fun s =>
      match s with
      | .terminal a => ⟨.terminal a, [.terminal a]⟩
      | .nonterminal none => ⟨.nonterminal none, [.nonterminal none]⟩
      | .nonterminal (some (A, st)) =>
        if st = some i then ⟨.nonterminal (some (A, st)), [.nonterminal (some (A, st))]⟩
        else ⟨.nonterminal (some (A, st)), [.nonterminal none]⟩
  let stepRules : Finset (ET0LRule T (SimET0LNT Γ)) :=
    ((Γ.components i).filter fun r => r.input ∈ activeNT Γ).image fun r =>
      ⟨.nonterminal (some (r.input, some i)), tagWordET Γ (some i) r.output⟩
  exact base ∪ stepRules

private noncomputable def exitTableET (Γ : CDGrammarSystem T) (i : Fin Γ.degree) :
    Finset (ET0LRule T (SimET0LNT Γ)) := by
  classical
  exact (cdET0LAlphabet Γ).image fun s =>
    match s with
    | .terminal a => ⟨.terminal a, [.terminal a]⟩
    | .nonterminal none => ⟨.nonterminal none, [.nonterminal none]⟩
    | .nonterminal (some (A, st)) =>
      if st = some i ∧ A ∉ domComp Γ i then
        ⟨.nonterminal (some (A, st)), [.nonterminal (some (A, none))]⟩
      else ⟨.nonterminal (some (A, st)), [.nonterminal none]⟩

private noncomputable def cdET0LTables (Γ : CDGrammarSystem T) (k : Fin (3 * Γ.degree + 1)) :
    Finset (ET0LRule T (SimET0LNT Γ)) :=
  if hk : k.val = 0 then idTableET Γ
  else
    let i : Fin Γ.degree := ⟨(k.val - 1) / 3, by omega⟩
    match (k.val - 1) % 3 with
    | 0 => enterTableET Γ i
    | 1 => workTableET Γ i
    | _ => exitTableET Γ i

private theorem cdET0LTables_phase (Γ : CDGrammarSystem T) (i : Fin Γ.degree) (r : Fin 3) :
    cdET0LTables Γ ⟨1 + r.val + 3 * i.val, by omega⟩ =
      match r.val with
      | 0 => enterTableET Γ i
      | 1 => workTableET Γ i
      | _ => exitTableET Γ i := by
  simp only [cdET0LTables]
  split_ifs with h0
  · omega
  · have hdiv : (1 + r.val + 3 * i.val - 1) / 3 = i.val := by omega
    have hmod : (1 + r.val + 3 * i.val - 1) % 3 = r.val := by omega
    have hi : (⟨(1 + r.val + 3 * i.val - 1) / 3, by omega⟩ : Fin Γ.degree) = i := Fin.ext hdiv
    rw [hmod, hi]

private theorem cdET0LTables_enter (Γ : CDGrammarSystem T) (i : Fin Γ.degree) :
    cdET0LTables Γ ⟨1 + 3 * i.val, by omega⟩ = enterTableET Γ i := by
  simpa using cdET0LTables_phase Γ i 0

private theorem cdET0LTables_work (Γ : CDGrammarSystem T) (i : Fin Γ.degree) :
    cdET0LTables Γ ⟨2 + 3 * i.val, by omega⟩ = workTableET Γ i := by
  simpa using cdET0LTables_phase Γ i 1

private theorem cdET0LTables_exit (Γ : CDGrammarSystem T) (i : Fin Γ.degree) :
    cdET0LTables Γ ⟨3 + 3 * i.val, by omega⟩ = exitTableET Γ i := by
  simpa using cdET0LTables_phase Γ i 2

private theorem tagWordET_mem_alphabet {Γ : CDGrammarSystem T} {i : Fin Γ.degree}
    {r : ContextFreeRule T Γ.NT} (hr : r ∈ Γ.components i) (st : Option (Fin Γ.degree)) :
    ∀ x ∈ tagWordET Γ st r.output, x ∈ cdET0LAlphabet Γ := by
  classical
  intro x hx
  simp only [tagWordET, List.mem_map] at hx
  obtain ⟨s, hs, rfl⟩ := hx
  have hrun : r ∈ Γ.unionCFG.rules := (Γ.mem_unionCFG_rules_iff r).mpr ⟨i, hr⟩
  cases s with
  | terminal a =>
    refine (mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inr ⟨a, ?_, rfl⟩))
    exact Finset.mem_biUnion.mpr ⟨r, hrun, (mem_foldrTerm_iff r.output a).mpr hs⟩
  | nonterminal A =>
    refine (mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inl ⟨A, ?_, st, rfl⟩))
    exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨r, hrun, (mem_foldrNT_iff r.output A).mpr hs⟩)

private noncomputable abbrev toET0L (Γ : CDGrammarSystem T) : ET0LSystem T where
  NT := SimET0LNT Γ
  alphabet := cdET0LAlphabet Γ
  initial := [.nonterminal (some (Γ.initial, none))]
  numTables := 3 * Γ.degree + 1
  numTables_pos := Nat.succ_pos _
  tables := cdET0LTables Γ
  initial_mem s hs := by
    classical
    simp only [List.mem_singleton] at hs; subst hs
    exact (mem_cdET0LAlphabet_iff Γ _).mpr
      (Or.inr (Or.inl ⟨Γ.initial, Finset.mem_insert_self _ _, none, rfl⟩))
  rules_mem k r hr := by
    classical
    simp only [cdET0LTables] at hr
    split_ifs at hr with hk
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨hs, by simp [hs]⟩
    · split at hr
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
        rcases (mem_cdET0LAlphabet_iff Γ s).mp hs with
          rfl | ⟨A, hA, st, rfl⟩ | ⟨a, ha, rfl⟩
        · exact ⟨hs, by simp [mem_cdET0LAlphabet_iff]⟩
        · cases st with
          | none =>
            exact ⟨hs, by
              intro x hx; simp only [List.mem_singleton] at hx; subst hx
              exact (mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inl ⟨A, hA, some _, rfl⟩))⟩
          | some j => exact ⟨hs, by simp [mem_cdET0LAlphabet_iff]⟩
        · exact ⟨hs, by simp [hs]⟩
      · rcases Finset.mem_union.mp hr with hbase | hstep
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hbase
          rcases (mem_cdET0LAlphabet_iff Γ s).mp hs with
            rfl | ⟨A, hA, st, rfl⟩ | ⟨a, ha, rfl⟩
          · exact ⟨hs, by simp [mem_cdET0LAlphabet_iff]⟩
          · dsimp only
            split_ifs
            · exact ⟨hs, by simp [hs]⟩
            · exact ⟨hs, by simp [mem_cdET0LAlphabet_iff]⟩
          · exact ⟨hs, by simp [hs]⟩
        · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hstep
          obtain ⟨hr₀mem, hr₀act⟩ := Finset.mem_filter.mp hr₀
          exact ⟨(mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inl ⟨r₀.input, hr₀act, some _, rfl⟩)),
            tagWordET_mem_alphabet hr₀mem (some _)⟩
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
        rcases (mem_cdET0LAlphabet_iff Γ s).mp hs with
          rfl | ⟨A, hA, st, rfl⟩ | ⟨a, ha, rfl⟩
        · exact ⟨hs, by simp [mem_cdET0LAlphabet_iff]⟩
        · dsimp only
          split_ifs
          · refine ⟨hs, ?_⟩
            intro x hx; simp only [List.mem_singleton] at hx; subst hx
            exact (mem_cdET0LAlphabet_iff Γ _).mpr (Or.inr (Or.inl ⟨A, hA, none, rfl⟩))
          · exact ⟨hs, by simp [mem_cdET0LAlphabet_iff]⟩
        · exact ⟨hs, by simp [hs]⟩
  complete k s hs := by
    classical
    simp only [cdET0LTables]
    split_ifs with hk
    · exact ⟨⟨s, [s]⟩, Finset.mem_image_of_mem _ hs, rfl⟩
    · split
      · refine ⟨_, Finset.mem_image_of_mem _ hs, ?_⟩
        cases s with
        | terminal _ => rfl
        | nonterminal x =>
          cases x with
          | none => rfl
          | some p => rcases p with ⟨A, st⟩; cases st <;> rfl
      · refine ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs), ?_⟩
        cases s with
        | terminal _ => rfl
        | nonterminal x =>
          cases x with
          | none => rfl
          | some p => dsimp only; split_ifs <;> rfl
      · refine ⟨_, Finset.mem_image_of_mem _ hs, ?_⟩
        cases s with
        | terminal _ => rfl
        | nonterminal x =>
          cases x with
          | none => rfl
          | some p => dsimp only; split_ifs <;> rfl

private theorem tableStep_idTableET {Γ : CDGrammarSystem T}
    {u v : List (Symbol T (SimET0LNT Γ))}
    (h : ET0LRule.TableStep (idTableET Γ) u v) : u = v := by
  classical
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hr
    simpa using ih

private theorem tableStep_trap_cdET0L {Γ : CDGrammarSystem T} {k : Fin (3 * Γ.degree + 1)}
    {u v : List (Symbol T (SimET0LNT Γ))}
    (h : ET0LRule.TableStep (cdET0LTables Γ k) u v)
    (htrap : Symbol.nonterminal none ∈ u) : Symbol.nonterminal none ∈ v := by
  classical
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem htrap
  obtain ⟨v₁, v₂, -, hv₂, rfl⟩ := h.append_split
  rw [ET0LRule.tableStep_cons_iff] at hv₂
  obtain ⟨r, hr, hri, v', -, rfl⟩ := hv₂
  have hout : r.output = [.nonterminal none] := by
    simp only [cdET0LTables] at hr
    split_ifs at hr with hk
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hr
      cases hri; rfl
    · split at hr
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hr
        cases s with
        | terminal _ => cases hri
        | nonterminal x =>
          cases x with
          | none => rfl
          | some p => rcases p with ⟨A, st⟩; cases st <;> cases hri
      · rcases Finset.mem_union.mp hr with hbase | hstep
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hbase
          cases s with
          | terminal _ => cases hri
          | nonterminal x =>
            cases x with
            | none => rfl
            | some p => dsimp only at hri; split_ifs at hri <;> cases hri
        · obtain ⟨r₀, -, rfl⟩ := Finset.mem_image.mp hstep
          cases hri
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hr
        cases s with
        | terminal _ => cases hri
        | nonterminal x =>
          cases x with
          | none => rfl
          | some p => dsimp only at hri; split_ifs at hri <;> cases hri
  simp [hout]

private theorem tableStep_enterTableET {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    (st : Option (Fin Γ.degree)) {u : List (Symbol T Γ.NT)}
    {v : List (Symbol T (SimET0LNT Γ))}
    (h : ET0LRule.TableStep (enterTableET Γ i) (tagWordET Γ st u) v) :
    (st = none ∧ v = tagWordET Γ (some i) u) ∨
    (∃ w : List T, u = w.map Symbol.terminal ∧ v = w.map Symbol.terminal) ∨
    Symbol.nonterminal none ∈ v := by
  classical
  induction u generalizing v with
  | nil =>
    simp only [tagWordET, List.map_nil, ET0LRule.tableStep_nil_iff] at h
    subst h
    exact Or.inr (Or.inl ⟨[], rfl, rfl⟩)
  | cons s u ih =>
    simp only [tagWordET, List.map_cons, ET0LRule.tableStep_cons_iff] at h
    obtain ⟨r, hr, hri, v', hv', rfl⟩ := h
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hr
    cases s with
    | terminal a =>
      cases s' with
      | terminal b =>
        simp only [tagSymET, Symbol.terminal.injEq] at hri
        subst b
        rcases ih hv' with ⟨hst, rfl⟩ | ⟨w, rfl, rfl⟩ | htr
        · exact Or.inl ⟨hst, rfl⟩
        · exact Or.inr (Or.inl ⟨a :: w, rfl, rfl⟩)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ htr))
      | nonterminal x =>
        cases x with
        | none => cases hri
        | some p => rcases p with ⟨_, st'⟩; cases st' <;> cases hri
    | nonterminal A =>
      cases s' with
      | terminal _ => cases hri
      | nonterminal x =>
        cases x with
        | none => cases hri
        | some p =>
          rcases p with ⟨A', st'⟩
          cases st' with
          | none =>
            injection hri with h1; injection h1 with h2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            rcases ih hv' with ⟨-, rfl⟩ | ⟨w, rfl, rfl⟩ | htr
            · exact Or.inl ⟨rfl, by simp [tagWordET, tagSymET]⟩
            · exact Or.inl ⟨rfl, by simp [tagWordET, tagSymET]⟩
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ htr))
          | some j =>
            exact Or.inr (Or.inr List.mem_cons_self)

private theorem tableStep_workTableET {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    (st : Option (Fin Γ.degree)) {u : List (Symbol T Γ.NT)}
    {v : List (Symbol T (SimET0LNT Γ))}
    (h : ET0LRule.TableStep (workTableET Γ i) (tagWordET Γ st u) v) :
    (st = some i ∧ ∃ u', (Γ.component i).Derives u u' ∧ v = tagWordET Γ (some i) u') ∨
    (∃ w : List T, u = w.map Symbol.terminal ∧ v = w.map Symbol.terminal) ∨
    Symbol.nonterminal none ∈ v := by
  classical
  induction u generalizing v with
  | nil =>
    simp only [tagWordET, List.map_nil, ET0LRule.tableStep_nil_iff] at h
    subst h
    exact Or.inr (Or.inl ⟨[], rfl, rfl⟩)
  | cons s u ih =>
    simp only [tagWordET, List.map_cons, ET0LRule.tableStep_cons_iff] at h
    obtain ⟨r, hr, hri, v', hv', rfl⟩ := h
    rcases Finset.mem_union.mp hr with hbase | hstep
    · obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hbase
      cases s with
      | terminal a =>
        cases s' with
        | terminal b =>
          simp only [tagSymET, Symbol.terminal.injEq] at hri
          subst b
          rcases ih hv' with ⟨hst, u', hu', rfl⟩ | ⟨w, rfl, rfl⟩ | htr
          · exact Or.inl ⟨hst, .terminal a :: u',
              ContextFreeGrammar.Derives.append (u := [.terminal a]) (.refl _) hu', rfl⟩
          · exact Or.inr (Or.inl ⟨a :: w, rfl, rfl⟩)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ htr))
        | nonterminal x =>
          cases x with
          | none => cases hri
          | some p => dsimp only at hri; split_ifs at hri <;> cases hri
      | nonterminal A =>
        cases s' with
        | terminal _ => cases hri
        | nonterminal x =>
          cases x with
          | none => cases hri
          | some p =>
            rcases p with ⟨A', st'⟩
            dsimp only at hri ⊢
            split_ifs at hri with hp
            · injection hri with h1; injection h1 with h2
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
              rcases ih hv' with ⟨-, u', hu', rfl⟩ | ⟨w, rfl, rfl⟩ | htr
              · exact Or.inl ⟨hp, .nonterminal A' :: u', hu'.append_left [.nonterminal A'],
                  by simp [tagWordET, tagSymET, hp]⟩
              · exact Or.inl ⟨hp, .nonterminal A' :: w.map Symbol.terminal, .refl _,
                  by simp [tagWordET, tagSymET, hp]⟩
              · exact Or.inr (Or.inr (by simp [hp, htr]))
            · exact Or.inr (Or.inr (by simp [hp]))
    · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hstep
      obtain ⟨hr₀mem, -⟩ := Finset.mem_filter.mp hr₀
      cases s with
      | terminal _ => cases hri
      | nonterminal A =>
        injection hri with h1; injection h1 with h2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        have hp1 : (Γ.component i).Derives [.nonterminal r₀.input] r₀.output :=
          ContextFreeGrammar.Produces.single ⟨r₀, hr₀mem, ContextFreeRule.Rewrites.input_output⟩
        rcases ih hv' with ⟨-, u', hu', rfl⟩ | ⟨w, rfl, rfl⟩ | htr
        · exact Or.inl ⟨rfl, r₀.output ++ u', hp1.append hu', by simp [tagWordET]⟩
        · exact Or.inl ⟨rfl, r₀.output ++ w.map Symbol.terminal, hp1.append (.refl _),
            by simp [tagWordET, tagSymET]⟩
        · exact Or.inr (Or.inr (List.mem_append_right _ htr))

private theorem tableStep_exitTableET {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    (st : Option (Fin Γ.degree)) {u : List (Symbol T Γ.NT)}
    {v : List (Symbol T (SimET0LNT Γ))}
    (h : ET0LRule.TableStep (exitTableET Γ i) (tagWordET Γ st u) v) :
    (st = some i ∧ Relation.Normal (Γ.component i).Produces u ∧ v = tagWordET Γ none u) ∨
    (∃ w : List T, u = w.map Symbol.terminal ∧ v = w.map Symbol.terminal) ∨
    Symbol.nonterminal none ∈ v := by
  classical
  induction u generalizing v with
  | nil =>
    simp only [tagWordET, List.map_nil, ET0LRule.tableStep_nil_iff] at h
    subst h
    exact Or.inr (Or.inl ⟨[], rfl, rfl⟩)
  | cons s u ih =>
    simp only [tagWordET, List.map_cons, ET0LRule.tableStep_cons_iff] at h
    obtain ⟨r, hr, hri, v', hv', rfl⟩ := h
    obtain ⟨s', -, rfl⟩ := Finset.mem_image.mp hr
    cases s with
    | terminal a =>
      cases s' with
      | terminal b =>
        simp only [tagSymET, Symbol.terminal.injEq] at hri
        subst b
        rcases ih hv' with ⟨hst, hnorm, rfl⟩ | ⟨w, rfl, rfl⟩ | htr
        · refine Or.inl ⟨hst, ?_, rfl⟩
          rw [normal_iff_notMem_domComp] at hnorm ⊢
          intro B hB
          rcases List.mem_cons.mp hB with hc | ht
          · cases hc
          · exact hnorm B ht
        · exact Or.inr (Or.inl ⟨a :: w, rfl, rfl⟩)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ htr))
      | nonterminal x =>
        cases x with
        | none => cases hri
        | some p => dsimp only at hri; split_ifs at hri <;> cases hri
    | nonterminal A =>
      cases s' with
      | terminal _ => cases hri
      | nonterminal x =>
        cases x with
        | none => cases hri
        | some p =>
          dsimp only at hri ⊢
          split_ifs at hri with hp
          · injection hri with h1; injection h1 with h2
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
            rcases ih hv' with ⟨-, hnorm, rfl⟩ | ⟨w, rfl, rfl⟩ | htr
            · refine Or.inl ⟨hp.1, ?_, by simp [tagWordET, tagSymET, hp.1, hp.2]⟩
              rw [normal_iff_notMem_domComp] at hnorm ⊢
              intro B hB
              rcases List.mem_cons.mp hB with hc | ht
              · cases hc; exact hp.2
              · exact hnorm B ht
            · refine Or.inl ⟨hp.1, ?_, by simp [tagWordET, tagSymET, hp.1, hp.2]⟩
              rw [normal_iff_notMem_domComp]
              intro B hB
              rcases List.mem_cons.mp hB with hc | ht
              · cases hc; exact hp.2
              · simp at ht
            · exact Or.inr (Or.inr (by simp [hp.1, hp.2, htr]))
          · exact Or.inr (Or.inr (by simp [hp]))

private theorem tableStep_enter_mk {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    {u : List (Symbol T Γ.NT)}
    (hu : ∀ s ∈ tagWordET Γ none u, s ∈ cdET0LAlphabet Γ) :
    ET0LRule.TableStep (enterTableET Γ i) (tagWordET Γ none u) (tagWordET Γ (some i) u) := by
  classical
  induction u with
  | nil => exact .nil
  | cons s u ih =>
    simp only [tagWordET, List.map_cons] at hu ⊢
    have hmem := hu _ List.mem_cons_self
    have hrest := ih fun x hx => hu x (List.mem_cons_of_mem _ hx)
    cases s with
    | terminal a =>
      exact ET0LRule.TableStep.cons (Finset.mem_image.mpr ⟨.terminal a, hmem, rfl⟩) hrest
    | nonterminal A =>
      exact ET0LRule.TableStep.cons
        (Finset.mem_image.mpr ⟨.nonterminal (some (A, none)), hmem, rfl⟩) hrest

private theorem tableStep_work_id_mk {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    {u : List (Symbol T Γ.NT)}
    (hu : ∀ s ∈ tagWordET Γ (some i) u, s ∈ cdET0LAlphabet Γ) :
    ET0LRule.TableStep (workTableET Γ i) (tagWordET Γ (some i) u) (tagWordET Γ (some i) u) := by
  classical
  induction u with
  | nil => exact .nil
  | cons s u ih =>
    simp only [tagWordET, List.map_cons] at hu ⊢
    have hmem := hu _ List.mem_cons_self
    have hrest := ih fun x hx => hu x (List.mem_cons_of_mem _ hx)
    cases s with
    | terminal a =>
      exact ET0LRule.TableStep.cons
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨.terminal a, hmem, rfl⟩)) hrest
    | nonterminal A =>
      have hr : ⟨.nonterminal (some (A, some i)), [.nonterminal (some (A, some i))]⟩ ∈
          workTableET Γ i :=
        Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨.nonterminal (some (A, some i)), hmem, by simp⟩)
      exact ET0LRule.TableStep.cons hr hrest

private theorem tableStep_work_produces_mk {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    {u v : List (Symbol T Γ.NT)}
    (hprod : (Γ.component i).Produces u v)
    (hu : ∀ s ∈ tagWordET Γ (some i) u, s ∈ cdET0LAlphabet Γ) :
    ET0LRule.TableStep (workTableET Γ i) (tagWordET Γ (some i) u) (tagWordET Γ (some i) v) := by
  classical
  obtain ⟨r, hr, hrw⟩ := hprod
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  simp only [tagWordET, List.map_append, List.map_cons, List.map_nil] at hu ⊢
  have hp : ∀ s ∈ tagWordET Γ (some i) p, s ∈ cdET0LAlphabet Γ := fun s hs =>
    hu s (List.mem_append_left _ (List.mem_append_left _ hs))
  have hq : ∀ s ∈ tagWordET Γ (some i) q, s ∈ cdET0LAlphabet Γ := fun s hs =>
    hu s (List.mem_append_right _ hs)
  have hmid_mem : Symbol.nonterminal (some (r.input, some i)) ∈ cdET0LAlphabet Γ :=
    hu _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hract : r.input ∈ activeNT Γ := by
    rcases (mem_cdET0LAlphabet_iff Γ _).mp hmid_mem with hc | ⟨A, hA, _, h2⟩ | ⟨_, _, hc⟩
    · cases hc
    · injection h2 with h3; injection h3 with h4
      obtain ⟨rfl, -⟩ := Prod.mk.inj h4
      exact hA
    · cases hc
  have hrule : ⟨.nonterminal (some (r.input, some i)), tagWordET Γ (some i) r.output⟩ ∈
      workTableET Γ i :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hract⟩, rfl⟩)
  have hmid : ET0LRule.TableStep (workTableET Γ i) [tagSymET Γ (some i) (.nonterminal r.input)]
      (tagWordET Γ (some i) r.output) := by
    simpa [tagSymET] using ET0LRule.TableStep.cons hrule .nil
  exact ((tableStep_work_id_mk i hp).append hmid).append (tableStep_work_id_mk i hq)

private theorem tableStep_exit_mk {Γ : CDGrammarSystem T} (i : Fin Γ.degree)
    {u : List (Symbol T Γ.NT)}
    (hnorm : Relation.Normal (Γ.component i).Produces u)
    (hu : ∀ s ∈ tagWordET Γ (some i) u, s ∈ cdET0LAlphabet Γ) :
    ET0LRule.TableStep (exitTableET Γ i) (tagWordET Γ (some i) u) (tagWordET Γ none u) := by
  classical
  induction u with
  | nil => exact .nil
  | cons s u ih =>
    simp only [tagWordET, List.map_cons] at hu ⊢
    have hmem := hu _ List.mem_cons_self
    have hnorm_u : Relation.Normal (Γ.component i).Produces u := by
      rw [normal_iff_notMem_domComp] at hnorm ⊢
      exact fun B hB => hnorm B (List.mem_cons_of_mem _ hB)
    have hrest := ih hnorm_u fun x hx => hu x (List.mem_cons_of_mem _ hx)
    cases s with
    | terminal a =>
      exact ET0LRule.TableStep.cons (Finset.mem_image.mpr ⟨.terminal a, hmem, rfl⟩) hrest
    | nonterminal A =>
      have hnot : A ∉ domComp Γ i := (normal_iff_notMem_domComp Γ i _).mp hnorm A List.mem_cons_self
      have hr : ⟨.nonterminal (some (A, some i)), [.nonterminal (some (A, none))]⟩ ∈
          exitTableET Γ i :=
        Finset.mem_image.mpr ⟨.nonterminal (some (A, some i)), hmem, by simp [hnot]⟩
      exact ET0LRule.TableStep.cons hr hrest

private theorem toET0L_derives_inv (Γ : CDGrammarSystem T)
    {v : List (Symbol T (toET0L Γ).NT)} (hv : (toET0L Γ).Derives (toET0L Γ).initial v) :
    (∃ u, v = tagWordET Γ none u ∧ Γ.Derives .terminal [.nonterminal Γ.initial] u) ∨
    (∃ (i : Fin Γ.degree) (u₀ u : List (Symbol T Γ.NT)),
      v = tagWordET Γ (some i) u ∧
      Γ.Derives .terminal [.nonterminal Γ.initial] u₀ ∧
      (Γ.component i).Derives u₀ u) ∨
    Symbol.nonterminal none ∈ v := by
  induction hv with
  | refl => exact Or.inl ⟨[.nonterminal Γ.initial], rfl, .refl⟩
  | tail _ hstep ih =>
    obtain ⟨k, hk⟩ := hstep
    rcases ih with ⟨u, rfl, hu⟩ | ⟨i, u₀, u, rfl, hu₀, hiu⟩ | htr
    · change ET0LRule.TableStep (cdET0LTables Γ k) _ _ at hk
      simp only [cdET0LTables] at hk
      split_ifs at hk with hk0
      · rw [← tableStep_idTableET hk]; exact Or.inl ⟨u, rfl, hu⟩
      · split at hk
        · rcases tableStep_enterTableET _ none hk with ⟨-, rfl⟩ | ⟨w', rfl, rfl⟩ | htr
          · exact Or.inr (Or.inl ⟨_, u, u, rfl, hu, .refl _⟩)
          · exact Or.inl ⟨w'.map Symbol.terminal, (tagWordET_map_terminal Γ none w').symm, hu⟩
          · exact Or.inr (Or.inr htr)
        · rcases tableStep_workTableET _ none hk with ⟨hc, -⟩ | ⟨w', rfl, rfl⟩ | htr
          · cases hc
          · exact Or.inl ⟨w'.map Symbol.terminal, (tagWordET_map_terminal Γ none w').symm, hu⟩
          · exact Or.inr (Or.inr htr)
        · rcases tableStep_exitTableET _ none hk with ⟨hc, -⟩ | ⟨w', rfl, rfl⟩ | htr
          · cases hc
          · exact Or.inl ⟨w'.map Symbol.terminal, (tagWordET_map_terminal Γ none w').symm, hu⟩
          · exact Or.inr (Or.inr htr)
    · change ET0LRule.TableStep (cdET0LTables Γ k) _ _ at hk
      simp only [cdET0LTables] at hk
      split_ifs at hk with hk0
      · rw [← tableStep_idTableET hk]; exact Or.inr (Or.inl ⟨i, u₀, u, rfl, hu₀, hiu⟩)
      · split at hk
        · rcases tableStep_enterTableET _ (some i) hk with ⟨hc, -⟩ | ⟨w', rfl, rfl⟩ | htr
          · cases hc
          · exact Or.inr (Or.inl ⟨i, u₀, w'.map Symbol.terminal,
              (tagWordET_map_terminal Γ (some i) w').symm, hu₀, hiu⟩)
          · exact Or.inr (Or.inr htr)
        · rcases tableStep_workTableET _ (some i) hk with
            ⟨hEq, u', hu', rfl⟩ | ⟨w', rfl, rfl⟩ | htr
          · injection hEq with hiEq; subst hiEq
            exact Or.inr (Or.inl ⟨_, u₀, u', rfl, hu₀, hiu.trans hu'⟩)
          · exact Or.inr (Or.inl ⟨i, u₀, w'.map Symbol.terminal,
              (tagWordET_map_terminal Γ (some i) w').symm, hu₀, hiu⟩)
          · exact Or.inr (Or.inr htr)
        · rcases tableStep_exitTableET _ (some i) hk with
            ⟨hEq, hnorm, rfl⟩ | ⟨w', rfl, rfl⟩ | htr
          · injection hEq with hiEq; subst hiEq
            exact Or.inl ⟨u, rfl, hu₀.tail ⟨_, hiu, hnorm⟩⟩
          · exact Or.inr (Or.inl ⟨i, u₀, w'.map Symbol.terminal,
              (tagWordET_map_terminal Γ (some i) w').symm, hu₀, hiu⟩)
          · exact Or.inr (Or.inr htr)
    · exact Or.inr (Or.inr (tableStep_trap_cdET0L hk htr))

private theorem toET0L_language_eq (Γ : CDGrammarSystem T) :
    (toET0L Γ).language = Γ.language .terminal := by
  ext w
  constructor
  · intro hw
    have tag_eq_term : ∀ (w' : List T) (st : Option (Fin Γ.degree)) (u : List (Symbol T Γ.NT)),
        w'.map Symbol.terminal = tagWordET Γ st u → u = w'.map Symbol.terminal := by
      intro w' st u heq
      induction u generalizing w' with
      | nil =>
        simp only [tagWordET, List.map_nil, List.map_eq_nil_iff] at heq
        subst heq; rfl
      | cons s u ih =>
        cases w' with
        | nil => simp [tagWordET] at heq
        | cons a w' =>
          cases s with
          | terminal b =>
            simp only [tagWordET, tagSymET, List.map_cons, List.cons.injEq,
              Symbol.terminal.injEq] at heq
            obtain ⟨rfl, ht⟩ := heq
            simp [ih w' ht]
          | nonterminal _ => simp [tagWordET, tagSymET] at heq
    rcases toET0L_derives_inv Γ hw with ⟨u, hu, hder⟩ | ⟨i, u₀, u, hu, hu₀, hiu⟩ | htr
    · rwa [tag_eq_term w none u hu] at hder
    · rw [tag_eq_term w (some i) u hu] at hiu
      exact hu₀.tail ⟨i, hiu, Γ.normal_component_produces_map_terminal i w⟩
    · rcases List.mem_map.mp htr with ⟨_, _, hc⟩; cases hc
  · intro hw
    have hsim : ∀ {u : List (Symbol T Γ.NT)}, Γ.Derives .terminal [.nonterminal Γ.initial] u →
        (toET0L Γ).Derives (toET0L Γ).initial (tagWordET Γ none u) := by
      intro u hu
      induction hu with
      | refl => exact .refl
      | @tail u₁ u₂ _ hstep ih =>
        obtain ⟨i, hcomp, hnorm⟩ := hstep
        have hu₁_alph := (toET0L Γ).mem_alphabet_of_derives ih
        have h1 : (toET0L Γ).Derives (toET0L Γ).initial (tagWordET Γ (some i) u₁) :=
          ih.tail ⟨⟨1 + 3 * i.val, by change 1 + 3 * i.val < 3 * Γ.degree + 1; omega⟩,
            (cdET0LTables_enter Γ i).symm ▸ tableStep_enter_mk i hu₁_alph⟩
        have h2 : (toET0L Γ).Derives (toET0L Γ).initial (tagWordET Γ (some i) u₂) := by
          clear hnorm
          induction hcomp with
          | refl => exact h1
          | tail _ hprod ihc =>
            have hcur := (toET0L Γ).mem_alphabet_of_derives ihc
            exact ihc.tail ⟨⟨2 + 3 * i.val, by change 2 + 3 * i.val < 3 * Γ.degree + 1; omega⟩,
              (cdET0LTables_work Γ i).symm ▸ tableStep_work_produces_mk i hprod hcur⟩
        have hu₂_alph := (toET0L Γ).mem_alphabet_of_derives h2
        exact h2.tail ⟨⟨3 + 3 * i.val, by change 3 + 3 * i.val < 3 * Γ.degree + 1; omega⟩,
          (cdET0LTables_exit Γ i).symm ▸ tableStep_exit_mk i hnorm hu₂_alph⟩
    simpa [ET0LSystem.mem_language_iff, tagWordET_map_terminal] using hsim hw

/-- **Every `t`-mode `CD` grammar system generates an `ET0L` language**
(`CD_∞(t) ⊆ ET0L`, [CsuhajVarjuDassow1990; DassowPaunRozenberg1997, §3.3]). -/
theorem CDGrammarSystem.isET0L_language_terminal (Γ : CDGrammarSystem T) :
    Language.IsET0L (Γ.language .terminal) :=
  ⟨toET0L Γ, toET0L_language_eq Γ⟩

end CDToET0L

/-! ### Every `ET0L` language is in `CD_3(t)` (`ET0L ⊆ CD_3(t)`) -/

section ET0LToCD3

/-- Nonterminals of the 3-component `CD` grammar system simulating an `ET0L` system `H`,
indexed by `Fin H.alphabet.card` so the type lies in `Type 0` for arbitrary `T`. -/
private inductive FromET0LNT (H : ET0LSystem T) : Type
  | start
  | trap
  | sym (c : Fin H.alphabet.card) (k : Fin (H.numTables + 1)) (primed : Bool)

private def rotNext3 {m : ℕ} (k : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(k.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

private noncomputable def encWord (H : ET0LSystem T) (k : Fin (H.numTables + 1)) (primed : Bool)
    (u : List (Symbol T H.NT)) : List (Symbol T (FromET0LNT H)) :=
  (H.encodeWord u).map fun c => Symbol.nonterminal (.sym c k primed)

private theorem encWord_cons {H : ET0LSystem T} (k : Fin (H.numTables + 1)) (primed : Bool)
    {s : Symbol T H.NT} (hs : s ∈ H.alphabet) (u : List (Symbol T H.NT)) :
    encWord H k primed (s :: u) =
      .nonterminal (.sym (H.encodeSym s hs) k primed) :: encWord H k primed u := by
  simp [encWord, H.encodeWord_cons hs]

private theorem encWord_append (H : ET0LSystem T) (k : Fin (H.numTables + 1)) (primed : Bool)
    (u₁ u₂ : List (Symbol T H.NT)) :
    encWord H k primed (u₁ ++ u₂) = encWord H k primed u₁ ++ encWord H k primed u₂ := by
  simp [encWord, ET0LSystem.encodeWord_append]

private noncomputable def comp0Rules (H : ET0LSystem T) :
    Finset (ContextFreeRule T (FromET0LNT H)) := by
  classical
  exact insert ⟨.start, encWord H 0 true H.initial⟩
    (((Finset.univ : Finset (Fin H.alphabet.card)) ×ˢ
        (Finset.univ : Finset (Fin (H.numTables + 1)))).image fun p =>
      ⟨.sym p.1 p.2 false, [.nonterminal (.sym p.1 (rotNext3 p.2) true)]⟩)

private noncomputable def comp1Rules (H : ET0LSystem T) :
    Finset (ContextFreeRule T (FromET0LNT H)) := by
  classical
  let simRules : Finset (ContextFreeRule T (FromET0LNT H)) :=
    (Finset.univ : Finset (Fin H.numTables)).biUnion fun j =>
      (H.tables j).attach.image fun ⟨r, hr⟩ =>
        ⟨.sym (H.encodeSym r.input (H.rules_mem j r hr).1)
            ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ false,
          encWord H 0 true r.output⟩
  let termRules : Finset (ContextFreeRule T (FromET0LNT H)) :=
    (Finset.univ : Finset (Fin H.alphabet.card)).image fun c =>
      match H.decodeSym c with
      | .terminal a => ⟨.sym c ⟨H.numTables, Nat.lt_succ_self _⟩ false, [.terminal a]⟩
      | .nonterminal _ => ⟨.sym c ⟨H.numTables, Nat.lt_succ_self _⟩ false, [.nonterminal .trap]⟩
  exact simRules ∪ termRules

private noncomputable def comp2Rules (H : ET0LSystem T) :
    Finset (ContextFreeRule T (FromET0LNT H)) := by
  classical
  exact ((Finset.univ : Finset (Fin H.alphabet.card)) ×ˢ
      (Finset.univ : Finset (Fin (H.numTables + 1)))).image fun p =>
    ⟨.sym p.1 p.2 true, [.nonterminal (.sym p.1 p.2 false)]⟩

/-- A 3-component `CD` grammar system simulating an arbitrary `ET0L` system `H` in `t`-mode. -/
private noncomputable abbrev fromET0L (H : ET0LSystem T) : CDGrammarSystem T where
  NT := FromET0LNT H
  initial := .start
  degree := 3
  components i :=
    match i.val with
    | 0 => comp0Rules H
    | 1 => comp1Rules H
    | _ => comp2Rules H

private theorem mem_comp0Rules_iff (H : ET0LSystem T) (r : ContextFreeRule T (FromET0LNT H)) :
    r ∈ comp0Rules H ↔
      r = ⟨.start, encWord H 0 true H.initial⟩ ∨
      (∃ (c : Fin H.alphabet.card) (k : Fin (H.numTables + 1)),
        r = ⟨.sym c k false, [.nonterminal (.sym c (rotNext3 k) true)]⟩) := by
  classical
  simp only [comp0Rules, Finset.mem_insert, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, and_true, true_and]
  constructor
  · rintro (rfl | ⟨⟨c, k⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨c, k, rfl⟩
  · rintro (rfl | ⟨c, k, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(c, k), rfl⟩

private theorem mem_comp1Rules_iff (H : ET0LSystem T) (r : ContextFreeRule T (FromET0LNT H)) :
    r ∈ comp1Rules H ↔
      (∃ (j : Fin H.numTables) (r₀ : ET0LRule T H.NT) (hr₀ : r₀ ∈ H.tables j),
        r = ⟨.sym (H.encodeSym r₀.input (H.rules_mem j r₀ hr₀).1)
            ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ false,
          encWord H 0 true r₀.output⟩) ∨
      (∃ (c : Fin H.alphabet.card) (a : T), H.decodeSym c = .terminal a ∧
        r = ⟨.sym c ⟨H.numTables, Nat.lt_succ_self _⟩ false, [.terminal a]⟩) ∨
      (∃ (c : Fin H.alphabet.card) (A : H.NT), H.decodeSym c = .nonterminal A ∧
        r = ⟨.sym c ⟨H.numTables, Nat.lt_succ_self _⟩ false, [.nonterminal .trap]⟩) := by
  classical
  simp only [comp1Rules, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_attach, Subtype.exists]
  constructor
  · rintro (⟨j, r₀, hr₀, rfl⟩ | ⟨c, rfl⟩)
    · exact Or.inl ⟨j, r₀, hr₀, rfl⟩
    · cases hc : H.decodeSym c with
      | terminal a => exact Or.inr (Or.inl ⟨c, a, hc, rfl⟩)
      | nonterminal A => exact Or.inr (Or.inr ⟨c, A, hc, rfl⟩)
  · rintro (⟨j, r₀, hr₀, rfl⟩ | ⟨c, a, hc, rfl⟩ | ⟨c, A, hc, rfl⟩)
    · exact Or.inl ⟨j, r₀, hr₀, rfl⟩
    · exact Or.inr ⟨c, by simp [hc]⟩
    · exact Or.inr ⟨c, by simp [hc]⟩

private theorem mem_comp2Rules_iff (H : ET0LSystem T) (r : ContextFreeRule T (FromET0LNT H)) :
    r ∈ comp2Rules H ↔
      ∃ (c : Fin H.alphabet.card) (k : Fin (H.numTables + 1)),
        r = ⟨.sym c k true, [.nonterminal (.sym c k false)]⟩ := by
  classical
  simp only [comp2Rules, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, true_and]
  exact ⟨by rintro ⟨⟨c, k⟩, rfl⟩; exact ⟨c, k, rfl⟩,
    by rintro ⟨c, k, rfl⟩; exact ⟨(c, k), rfl⟩⟩

private theorem comp0_bipartite (H : ET0LSystem T) :
    ∀ r ∈ comp0Rules H, ∀ r' ∈ comp0Rules H, Symbol.nonterminal r'.input ∉ r.output := by
  intro r hr r' hr' hm
  have hprim : ∀ x ∈ r.output, ∃ c k, x = Symbol.nonterminal (.sym c k true) := by
    rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨c, k, rfl⟩
    · intro x hx
      simp only [encWord, List.mem_map] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact ⟨c, 0, rfl⟩
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact ⟨c, rotNext3 k, rfl⟩
  obtain ⟨c, k, hEq⟩ := hprim _ hm
  rcases (mem_comp0Rules_iff H r').mp hr' with rfl | ⟨_, _, rfl⟩ <;> cases hEq

private theorem comp1_bipartite (H : ET0LSystem T) :
    ∀ r ∈ comp1Rules H, ∀ r' ∈ comp1Rules H, Symbol.nonterminal r'.input ∉ r.output := by
  intro r hr r' hr' hm
  have hnotF : ∀ c k, Symbol.nonterminal (.sym c k false) ∉ r.output := by
    intro c k hm'
    rcases (mem_comp1Rules_iff H r).mp hr with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · simp [encWord] at hm'
    · simp at hm'
    · simp at hm'
  rcases (mem_comp1Rules_iff H r').mp hr' with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact hnotF _ _ hm
  · exact hnotF _ _ hm
  · exact hnotF _ _ hm

private theorem comp2_bipartite (H : ET0LSystem T) :
    ∀ r ∈ comp2Rules H, ∀ r' ∈ comp2Rules H, Symbol.nonterminal r'.input ∉ r.output := by
  intro r hr r' hr' hm
  obtain ⟨c, k, rfl⟩ := (mem_comp2Rules_iff H r).mp hr
  obtain ⟨c', k', rfl⟩ := (mem_comp2Rules_iff H r').mp hr'
  simp at hm

private theorem phaseStep_encWord_relabel (H : ET0LSystem T) (idx : Fin 3)
    (hbip : ∀ r ∈ ((fromET0L H).component idx).rules,
      ∀ r' ∈ ((fromET0L H).component idx).rules, Symbol.nonterminal r'.input ∉ r.output)
    (k₁ k₂ : Fin (H.numTables + 1)) (p₁ p₂ : Bool)
    (hrule : ∀ (c : Fin H.alphabet.card) (r : ContextFreeRule T (FromET0LNT H)),
      r ∈ ((fromET0L H).component idx).rules → r.input = .sym c k₁ p₁ →
      r.output = [.nonterminal (.sym c k₂ p₂)])
    (hmem : ∀ c : Fin H.alphabet.card,
      ⟨.sym c k₁ p₁, [.nonterminal (.sym c k₂ p₂)]⟩ ∈ ((fromET0L H).component idx).rules)
    {u : List (Symbol T H.NT)} (hu : ∀ s ∈ u, s ∈ H.alphabet)
    {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal idx (encWord H k₁ p₁ u) v ↔
      v = encWord H k₂ p₂ u := by
  change ((fromET0L H).component idx).Derives _ _ ∧ _ ↔ _
  rw [← bipartiteStep_iff_derives_normal hbip]
  induction u generalizing v with
  | nil =>
    simp only [encWord, ET0LSystem.encodeWord_nil, List.map_nil]
    exact bipartiteStep_nil_iff (g := (fromET0L H).component idx)
  | cons s u ih =>
    have hs := hu s List.mem_cons_self
    have hrest := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    rw [encWord_cons k₁ p₁ hs, encWord_cons k₂ p₂ hs]
    constructor
    · intro h
      rcases (bipartiteStep_nonterminal_cons_iff (g := (fromET0L H).component idx)).mp h with
        ⟨r, hr, hri, v', htail, rfl⟩ | ⟨hno, -⟩
      · rw [hrule _ r hr hri, (ih hrest).mp htail]; rfl
      · exact absurd rfl (hno _ (hmem (H.encodeSym s hs)))
    · rintro rfl
      exact BipartiteStep.rewrite (g := (fromET0L H).component idx)
        (hmem (H.encodeSym s hs)) ((ih hrest).mpr rfl)

private theorem phaseStep_comp0_unprimed (H : ET0LSystem T) (k : Fin (H.numTables + 1))
    {u : List (Symbol T H.NT)} (hu : ∀ s ∈ u, s ∈ H.alphabet)
    {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal (0 : Fin 3) (encWord H k false u) v ↔
      v = encWord H (rotNext3 k) true u :=
  phaseStep_encWord_relabel H (0 : Fin 3) (comp0_bipartite H) k (rotNext3 k) false true
    (fun c r hr hri => by
      rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨c', k', rfl⟩
      · cases hri
      · injection hri with hc hk; subst hc hk; rfl)
    (fun c => (mem_comp0Rules_iff H _).mpr (Or.inr ⟨c, k, rfl⟩)) hu

private theorem phaseStep_comp2_primed (H : ET0LSystem T) (k : Fin (H.numTables + 1))
    {u : List (Symbol T H.NT)} (hu : ∀ s ∈ u, s ∈ H.alphabet)
    {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal (2 : Fin 3) (encWord H k true u) v ↔
      v = encWord H k false u :=
  phaseStep_encWord_relabel H (2 : Fin 3) (comp2_bipartite H) k k true false
    (fun c r hr hri => by
      obtain ⟨c', k', rfl⟩ := (mem_comp2Rules_iff H r).mp hr
      injection hri with hc hk; subst hc hk; rfl)
    (fun c => (mem_comp2Rules_iff H _).mpr ⟨c, k, rfl⟩) hu

private theorem phaseStep_comp1_lt (H : ET0LSystem T) (j : Fin H.numTables)
    {u : List (Symbol T H.NT)} (hu : ∀ s ∈ u, s ∈ H.alphabet)
    {v : List (Symbol T (FromET0LNT H))} :
    (fromET0L H).PhaseStep .terminal (1 : Fin 3)
      (encWord H ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ false u) v ↔
      ∃ u', ET0LRule.TableStep (H.tables j) u u' ∧ v = encWord H 0 true u' := by
  change ((fromET0L H).component (1 : Fin 3)).Derives _ _ ∧ _ ↔ _
  rw [← bipartiteStep_iff_derives_normal (comp1_bipartite H)]
  induction u generalizing v with
  | nil =>
    simp only [encWord, ET0LSystem.encodeWord_nil, List.map_nil]
    rw [bipartiteStep_nil_iff (g := (fromET0L H).component (1 : Fin 3))]
    constructor
    · rintro rfl; exact ⟨[], .nil, by simp⟩
    · rintro ⟨u', hu', rfl⟩
      rw [ET0LRule.tableStep_nil_iff] at hu'; subst hu'
      simp only [ET0LSystem.encodeWord_nil, List.map_nil]
  | cons s u ih =>
    have hs := hu s List.mem_cons_self
    have hrest := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    rw [encWord_cons _ false hs]
    constructor
    · intro h
      rcases (bipartiteStep_nonterminal_cons_iff
          (g := (fromET0L H).component (1 : Fin 3))).mp h with
        ⟨r, hr, hri, v', htail, rfl⟩ | ⟨hno, -⟩
      · rcases (mem_comp1Rules_iff H r).mp hr with
          ⟨j', r₀, hr₀, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · injection hri with hc hj
          have hjeq : j' = j := Fin.ext (Fin.mk.inj hj)
          subst hjeq
          have hseq : r₀.input = s := by
            have := congrArg H.decodeSym hc
            simpa using this
          subst hseq
          obtain ⟨u', hu', rfl⟩ := (ih hrest).mp htail
          exact ⟨r₀.output ++ u', .cons hr₀ hu', (encWord_append H 0 true r₀.output u').symm⟩
        · injection hri with _ h2
          have := congrArg Fin.val h2; dsimp at this; omega
        · injection hri with _ h2
          have := congrArg Fin.val h2; dsimp at this; omega
      · obtain ⟨r₀, hr₀, rfl⟩ := H.complete j s hs
        exact absurd rfl (hno _ ((mem_comp1Rules_iff H _).mpr (Or.inl ⟨j, r₀, hr₀, rfl⟩)))
    · rintro ⟨u', hu', rfl⟩
      rw [ET0LRule.tableStep_cons_iff] at hu'
      obtain ⟨r₀, hr₀, rfl, u'', hu'', rfl⟩ := hu'
      rw [encWord_append]
      exact BipartiteStep.rewrite (g := (fromET0L H).component (1 : Fin 3))
        ((mem_comp1Rules_iff H _).mpr (Or.inl ⟨j, r₀, hr₀, rfl⟩))
        ((ih hrest).mpr ⟨u'', hu'', rfl⟩)

private theorem phaseStep_comp1_last (H : ET0LSystem T) {u : List (Symbol T H.NT)}
    (hu : ∀ s ∈ u, s ∈ H.alphabet) {v : List (Symbol T (FromET0LNT H))}
    (h : (fromET0L H).PhaseStep .terminal (1 : Fin 3)
      (encWord H ⟨H.numTables, Nat.lt_succ_self _⟩ false u) v) :
    (∃ w : List T, u = w.map Symbol.terminal ∧ v = w.map Symbol.terminal) ∨
      Symbol.nonterminal FromET0LNT.trap ∈ v := by
  change ((fromET0L H).component (1 : Fin 3)).Derives _ _ ∧ _ at h
  rw [← bipartiteStep_iff_derives_normal (comp1_bipartite H)] at h
  induction u generalizing v with
  | nil =>
    simp only [encWord, ET0LSystem.encodeWord_nil, List.map_nil] at h
    rw [bipartiteStep_nil_iff (g := (fromET0L H).component (1 : Fin 3))] at h
    subst h; exact Or.inl ⟨[], rfl, rfl⟩
  | cons s u ih =>
    have hs := hu s List.mem_cons_self
    have hrest := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    rw [encWord_cons _ false hs] at h
    rcases (bipartiteStep_nonterminal_cons_iff (g := (fromET0L H).component (1 : Fin 3))).mp h with
      ⟨r, hr, hri, v', htail, rfl⟩ | ⟨hno, -⟩
    · rcases (mem_comp1Rules_iff H r).mp hr with
        ⟨j', _, _, rfl⟩ | ⟨c, a, hc, rfl⟩ | ⟨_, _, _, rfl⟩
      · injection hri with _ h2
        have := congrArg Fin.val h2; dsimp at this; omega
      · injection hri with hce _
        have hseq : s = .terminal a := by rw [← H.decodeSym_encodeSym s hs, ← hce, hc]
        subst hseq
        rcases ih hrest htail with ⟨w, rfl, rfl⟩ | htr
        · exact Or.inl ⟨a :: w, rfl, rfl⟩
        · exact Or.inr (List.mem_cons_of_mem _ htr)
      · exact Or.inr List.mem_cons_self
    · cases s with
      | terminal a =>
        exact absurd rfl (hno _ ((mem_comp1Rules_iff H _).mpr
          (Or.inr (Or.inl ⟨H.encodeSym (.terminal a) hs, a, by simp, rfl⟩))))
      | nonterminal A =>
        exact absurd rfl (hno _ ((mem_comp1Rules_iff H _).mpr
          (Or.inr (Or.inr ⟨H.encodeSym (.nonterminal A) hs, A, by simp, rfl⟩))))

private theorem phaseStep_comp1_last_term (H : ET0LSystem T) {w : List T}
    (hw : ∀ a ∈ w, Symbol.terminal a ∈ H.alphabet) :
    (fromET0L H).PhaseStep .terminal (1 : Fin 3)
      (encWord H ⟨H.numTables, Nat.lt_succ_self _⟩ false (w.map Symbol.terminal))
      (w.map Symbol.terminal) := by
  change ((fromET0L H).component (1 : Fin 3)).Derives _ _ ∧ _
  rw [← bipartiteStep_iff_derives_normal (comp1_bipartite H)]
  induction w with
  | nil =>
    simp only [encWord, ET0LSystem.encodeWord_nil, List.map_nil]
    exact .nil
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    rw [List.map_cons, encWord_cons _ false ha]
    exact BipartiteStep.rewrite (g := (fromET0L H).component (1 : Fin 3))
      ((mem_comp1Rules_iff H _).mpr
        (Or.inr (Or.inl ⟨H.encodeSym (.terminal a) ha, a, by simp, rfl⟩)))
      (ih fun b hb => hw b (List.mem_cons_of_mem _ hb))

private theorem trap_preserved_fromET0L (H : ET0LSystem T) {i : Fin 3}
    {u v : List (Symbol T (FromET0LNT H))}
    (h : ((fromET0L H).component i).Derives u v)
    (htr : Symbol.nonterminal FromET0LNT.trap ∈ u) :
    Symbol.nonterminal FromET0LNT.trap ∈ v := by
  induction h with
  | refl => exact htr
  | tail _ hprod ih =>
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨p, q, hpq, rfl⟩ := hrw.exists_parts
    rw [hpq] at ih
    simp only [List.mem_append, List.mem_singleton] at ih ⊢
    rcases ih with (hp | hmid) | hq
    · exact Or.inl (Or.inl hp)
    · exfalso
      have hne : r.input ≠ FromET0LNT.trap := by
        match i with
        | ⟨0, _⟩ => rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨_, _, rfl⟩ <;> simp
        | ⟨1, _⟩ =>
          rcases (mem_comp1Rules_iff H r).mp hr with
            ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
        | ⟨2, _⟩ => obtain ⟨_, _, rfl⟩ := (mem_comp2Rules_iff H r).mp hr; simp
      exact hne (Symbol.nonterminal.inj hmid).symm
    · exact Or.inr hq

private theorem fromET0L_derives_rot (H : ET0LSystem T) {u : List (Symbol T H.NT)}
    (hu : ∀ s ∈ u, s ∈ H.alphabet) :
    ∀ n : ℕ, (hn : n ≤ H.numTables) →
      (fromET0L H).Derives .terminal (encWord H 0 true u)
        (encWord H ⟨n, Nat.lt_succ_of_le hn⟩ true u)
  | 0, _ => .refl
  | n + 1, hn => by
    have hprev := fromET0L_derives_rot H hu n (by omega)
    have hreset : (fromET0L H).PhaseStep .terminal (2 : Fin 3)
        (encWord H ⟨n, by omega⟩ true u) (encWord H ⟨n, by omega⟩ false u) :=
      (phaseStep_comp2_primed H ⟨n, by omega⟩ hu).mpr rfl
    have hrot : (fromET0L H).PhaseStep .terminal (0 : Fin 3)
        (encWord H ⟨n, by omega⟩ false u) (encWord H (rotNext3 ⟨n, by omega⟩) true u) :=
      (phaseStep_comp0_unprimed H ⟨n, by omega⟩ hu).mpr rfl
    have hnext : rotNext3 ⟨n, by omega⟩ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hn))
    rw [hnext] at hrot
    exact (hprev.tail ⟨(2 : Fin 3), hreset⟩).tail ⟨(0 : Fin 3), hrot⟩

private theorem fromET0L_derives_inv (H : ET0LSystem T)
    {v : List (Symbol T (FromET0LNT H))}
    (hv : (fromET0L H).Derives .terminal [.nonterminal .start] v) :
    v = [.nonterminal .start] ∨
    (∃ w' : List T, v = w'.map Symbol.terminal ∧
      H.Derives H.initial (w'.map Symbol.terminal)) ∨
    (∃ (u : List (Symbol T H.NT)) (k : Fin (H.numTables + 1)) (primed : Bool),
      v = encWord H k primed u ∧ H.Derives H.initial u) ∨
    Symbol.nonterminal FromET0LNT.trap ∈ v := by
  induction hv with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    obtain ⟨i, hphase⟩ := hstep
    rcases ih with rfl | ⟨w', rfl, hw'⟩ | ⟨u, k, primed, rfl, hu⟩ | htr
    · match i with
      | ⟨0, _⟩ =>
        have hbip := (bipartiteStep_iff_derives_normal (comp0_bipartite H) _ _).mpr hphase
        rcases (bipartiteStep_nonterminal_cons_iff
            (g := (fromET0L H).component (0 : Fin 3))).mp hbip with
          ⟨r, hr, hri, v', htail, rfl⟩ | ⟨hno, -⟩
        · rw [bipartiteStep_nil_iff] at htail; subst htail
          rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨_, _, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨H.initial, 0, true, by simp, .refl⟩))
          · cases hri
        · exact absurd rfl (hno _ ((mem_comp0Rules_iff H _).mpr (Or.inl rfl)))
      | ⟨1, _⟩ =>
        rw [← (fromET0L H).phaseStep_terminal_eq_of_forall_notMem (by
          intro r hr hm
          simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hm
          rcases (mem_comp1Rules_iff H r).mp hr with
            ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hm) hphase]
        exact Or.inl rfl
      | ⟨2, _⟩ =>
        rw [← (fromET0L H).phaseStep_terminal_eq_of_forall_notMem (by
          intro r hr hm
          simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hm
          obtain ⟨_, _, rfl⟩ := (mem_comp2Rules_iff H r).mp hr; cases hm) hphase]
        exact Or.inl rfl
    · rw [← Relation.Normal.reflTransGen_eq
        ((fromET0L H).normal_component_produces_map_terminal i w') hphase.1]
      exact Or.inr (Or.inl ⟨w', rfl, hw'⟩)
    · have hu_alph := H.mem_alphabet_of_derives hu
      cases primed with
      | true =>
        match i with
        | ⟨0, _⟩ =>
          rw [← (fromET0L H).phaseStep_terminal_eq_of_forall_notMem (by
            intro r hr hm
            simp only [encWord, List.mem_map] at hm
            obtain ⟨_, -, heq⟩ := hm
            rcases (mem_comp0Rules_iff H r).mp hr with rfl | ⟨_, _, rfl⟩ <;> cases heq) hphase]
          exact Or.inr (Or.inr (Or.inl ⟨u, k, true, rfl, hu⟩))
        | ⟨1, _⟩ =>
          rw [← (fromET0L H).phaseStep_terminal_eq_of_forall_notMem (by
            intro r hr hm
            simp only [encWord, List.mem_map] at hm
            obtain ⟨_, -, heq⟩ := hm
            rcases (mem_comp1Rules_iff H r).mp hr with
              ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases heq) hphase]
          exact Or.inr (Or.inr (Or.inl ⟨u, k, true, rfl, hu⟩))
        | ⟨2, _⟩ =>
          rw [(phaseStep_comp2_primed H k hu_alph).mp hphase]
          exact Or.inr (Or.inr (Or.inl ⟨u, k, false, rfl, hu⟩))
      | false =>
        match i with
        | ⟨0, _⟩ =>
          rw [(phaseStep_comp0_unprimed H k hu_alph).mp hphase]
          exact Or.inr (Or.inr (Or.inl ⟨u, rotNext3 k, true, rfl, hu⟩))
        | ⟨1, _⟩ =>
          by_cases hk : k.val < H.numTables
          · have hk' : k = ⟨k.val, Nat.lt_succ_of_lt hk⟩ := rfl
            rw [hk'] at hphase
            obtain ⟨u', hu', rfl⟩ := (phaseStep_comp1_lt H ⟨k.val, hk⟩ hu_alph).mp hphase
            exact Or.inr (Or.inr (Or.inl ⟨u', 0, true, rfl, hu.tail ⟨⟨k.val, hk⟩, hu'⟩⟩))
          · have hk' : k = ⟨H.numTables, Nat.lt_succ_self _⟩ :=
              Fin.ext (by change k.val = H.numTables; have := k.isLt; omega)
            rw [hk'] at hphase
            rcases phaseStep_comp1_last H hu_alph hphase with ⟨w', rfl, rfl⟩ | htr
            · exact Or.inr (Or.inl ⟨w', rfl, hu⟩)
            · exact Or.inr (Or.inr (Or.inr htr))
        | ⟨2, _⟩ =>
          rw [← (fromET0L H).phaseStep_terminal_eq_of_forall_notMem (by
            intro r hr hm
            simp only [encWord, List.mem_map] at hm
            obtain ⟨_, -, heq⟩ := hm
            obtain ⟨_, _, rfl⟩ := (mem_comp2Rules_iff H r).mp hr; cases heq) hphase]
          exact Or.inr (Or.inr (Or.inl ⟨u, k, false, rfl, hu⟩))
    · exact Or.inr (Or.inr (Or.inr (trap_preserved_fromET0L H hphase.1 htr)))

private theorem fromET0L_language_eq (H : ET0LSystem T) :
    (fromET0L H).language .terminal = H.language := by
  ext w
  constructor
  · intro hw
    rcases fromET0L_derives_inv H hw with hst | ⟨w', hw', h⟩ | ⟨u, k, primed, hu, h⟩ | htr
    · cases w <;> cases hst
    · have hweq : w = w' := List.map_injective_iff.mpr (fun _ _ e => Symbol.terminal.inj e) hw'
      rwa [hweq]
    · have hu_alph := H.mem_alphabet_of_derives h
      cases w with
      | nil =>
        cases u with
        | nil => exact h
        | cons s u =>
          rw [encWord_cons k primed (hu_alph s List.mem_cons_self)] at hu
          simp at hu
      | cons _ _ =>
        cases u with
        | nil => simp [encWord] at hu
        | cons s u =>
          rw [encWord_cons k primed (hu_alph s List.mem_cons_self)] at hu
          cases hu
    · rcases List.mem_map.mp htr with ⟨_, _, hc⟩; cases hc
  · intro hw
    have hinit : (fromET0L H).Derives .terminal [.nonterminal .start]
        (encWord H 0 true H.initial) := by
      refine Relation.ReflTransGen.single ⟨(0 : Fin 3), ?_⟩
      change ((fromET0L H).component (0 : Fin 3)).Derives _ _ ∧ _
      rw [← bipartiteStep_iff_derives_normal (comp0_bipartite H)]
      simpa using BipartiteStep.rewrite (g := (fromET0L H).component (0 : Fin 3))
        ((mem_comp0Rules_iff H _).mpr (Or.inl rfl)) .nil
    have hsim : ∀ {u : List (Symbol T H.NT)}, H.Derives H.initial u →
        (fromET0L H).Derives .terminal [.nonterminal .start] (encWord H 0 true u) := by
      intro u hu
      induction hu with
      | refl => exact hinit
      | tail hprev hstep ih =>
        obtain ⟨j, hj⟩ := hstep
        have hprev_alph := H.mem_alphabet_of_derives hprev
        have hrot := fromET0L_derives_rot H hprev_alph j.val (le_of_lt j.isLt)
        have hreset : (fromET0L H).PhaseStep .terminal (2 : Fin 3)
            (encWord H ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ true _)
            (encWord H ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ false _) :=
          (phaseStep_comp2_primed H _ hprev_alph).mpr rfl
        have hexec : (fromET0L H).PhaseStep .terminal (1 : Fin 3)
            (encWord H ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ false _)
            (encWord H 0 true _) :=
          (phaseStep_comp1_lt H j hprev_alph).mpr ⟨_, hj, rfl⟩
        exact ((ih.trans hrot).tail ⟨(2 : Fin 3), hreset⟩).tail ⟨(1 : Fin 3), hexec⟩
    have hterm_alph := H.mem_alphabet_of_derives hw
    have hrot := fromET0L_derives_rot H hterm_alph H.numTables le_rfl
    have hreset : (fromET0L H).PhaseStep .terminal (2 : Fin 3)
        (encWord H ⟨H.numTables, Nat.lt_succ_self _⟩ true (w.map Symbol.terminal))
        (encWord H ⟨H.numTables, Nat.lt_succ_self _⟩ false (w.map Symbol.terminal)) :=
      (phaseStep_comp2_primed H _ hterm_alph).mpr rfl
    have hterm := phaseStep_comp1_last_term H fun a ha =>
      hterm_alph (.terminal a) (List.mem_map_of_mem ha)
    exact (((hsim hw).trans hrot).tail ⟨(2 : Fin 3), hreset⟩).tail ⟨(1 : Fin 3), hterm⟩

/-- **Every `ET0L` language is generated by a 3-component `t`-mode `CD` grammar system**
(`ET0L ⊆ CD_3(t)`, [CsuhajVarjuDassow1990; DassowPaunRozenberg1997, §3.3]). -/
theorem Language.IsET0L.mem_cdLanguageClass_three_terminal {L : _root_.Language T}
    (hL : Language.IsET0L L) : L ∈ CDLanguageClass T 3 .terminal := by
  obtain ⟨H, rfl⟩ := hL
  exact ⟨fromET0L H, rfl, fromET0L_language_eq H⟩

/-- **Terminal-mode characterization for `n ≥ 3`** [CsuhajVarjuDassow1990;
DassowPaunRozenberg1997, §3.3]: every degree `n ≥ 3` in `t`-mode characterizes the `ET0L`
languages (`CD_n(t) = ET0L`). -/
theorem cdLanguageClass_terminal_eq_isET0L {n : ℕ} (hn : 3 ≤ n) :
    CDLanguageClass T n .terminal = { L : _root_.Language T | Language.IsET0L L } := by
  apply Set.Subset.antisymm
  · rintro L ⟨Γ, -, rfl⟩
    exact Γ.isET0L_language_terminal
  · intro L hL
    exact cdLanguageClass_mono hn .terminal hL.mem_cdLanguageClass_three_terminal

/-- **Unbounded-degree `t`-mode characterization** (`CD_∞(t) = ET0L`,
[CsuhajVarjuDassow1990; DassowPaunRozenberg1997, §3.3]). -/
theorem cdLanguageClassInf_terminal_eq_isET0L :
    CDLanguageClassInf T .terminal = { L : _root_.Language T | Language.IsET0L L } := by
  apply Set.Subset.antisymm
  · rintro L ⟨Γ, rfl⟩
    exact Γ.isET0L_language_terminal
  · intro L hL
    exact cdLanguageClass_subset_inf 3 .terminal hL.mem_cdLanguageClass_three_terminal

end ET0LToCD3

/-! ### Strict separation `CF = CD_2(t) ⊂ CD_3(t) = ET0L` via `{a^{2^n}}` -/

section StrictSeparation

/-- 3-component `CD` grammar system generating `{a^{2^n} | n ∈ ℕ}` in `t`-mode:
`P₀ = {S → A A}`, `P₁ = {A → S}`, `P₂ = {S → a}` (`false` = `S`, `true` = `A`). -/
private abbrev pow2CD (a : T) : CDGrammarSystem T where
  NT := Bool
  initial := false
  degree := 3
  components i :=
    match i.val with
    | 0 => {⟨false, [.nonterminal true, .nonterminal true]⟩}
    | 1 => {⟨true, [.nonterminal false]⟩}
    | _ => {⟨false, [.terminal a]⟩}

private theorem bipartite_singleton_replicate {g : ContextFreeGrammar T} {A : g.NT}
    {rhs : List (Symbol T g.NT)} (hrules : g.rules = {⟨A, rhs⟩})
    (hnot : Symbol.nonterminal A ∉ rhs) (m : ℕ) (v : List (Symbol T g.NT)) :
    (g.Derives (List.replicate m (.nonterminal A)) v ∧ Relation.Normal g.Produces v) ↔
      v = (List.replicate m rhs).flatten := by
  rw [← bipartiteStep_iff_derives_normal (by
    intro r hr r' hr'; simp only [hrules, Finset.mem_singleton] at hr hr'
    subst hr hr'; exact hnot)]
  induction m generalizing v with
  | zero => exact ⟨by intro h; cases h; rfl, by rintro rfl; exact .nil⟩
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    constructor
    · intro h
      cases h with
      | @rewrite r hr _ _ htail =>
        simp only [hrules, Finset.mem_singleton] at hr
        have hout : r.output = rhs := congrArg ContextFreeRule.output hr
        rw [hout, (ih _).mp htail]
      | keep hno _ =>
        exact absurd rfl (hno ⟨A, rhs⟩ (by simp [hrules]))
    · rintro rfl
      exact BipartiteStep.rewrite (r := ⟨A, rhs⟩) (by simp [hrules]) ((ih _).mpr rfl)

private theorem pow2CD_phase0 (a : T) (m : ℕ) (v : List (Symbol T Bool)) :
    (pow2CD a).PhaseStep .terminal (0 : Fin 3) (List.replicate m (.nonterminal false)) v ↔
      v = List.replicate (2 * m) (.nonterminal true) := by
  change ((pow2CD a).component (0 : Fin 3)).Derives _ _ ∧ _ ↔ _
  rw [bipartite_singleton_replicate (g := (pow2CD a).component (0 : Fin 3)) (A := false)
    (rhs := [.nonterminal true, .nonterminal true]) rfl (by simp)]
  suffices (List.replicate m [Symbol.nonterminal (T := T) true, .nonterminal true]).flatten =
      List.replicate (2 * m) (.nonterminal true) by rw [this]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm (2 * m) 2,
      List.replicate_add]
    rfl

private theorem pow2CD_phase1 (a : T) (m : ℕ) (v : List (Symbol T Bool)) :
    (pow2CD a).PhaseStep .terminal (1 : Fin 3) (List.replicate m (.nonterminal true)) v ↔
      v = List.replicate m (.nonterminal false) := by
  change ((pow2CD a).component (1 : Fin 3)).Derives _ _ ∧ _ ↔ _
  rw [bipartite_singleton_replicate (g := (pow2CD a).component (1 : Fin 3)) (A := true)
    (rhs := [.nonterminal false]) rfl (by simp)]
  simp [List.flatten_replicate_singleton]

private theorem pow2CD_phase2 (a : T) (m : ℕ) (v : List (Symbol T Bool)) :
    (pow2CD a).PhaseStep .terminal (2 : Fin 3) (List.replicate m (.nonterminal false)) v ↔
      v = List.replicate m (.terminal a) := by
  change ((pow2CD a).component (2 : Fin 3)).Derives _ _ ∧ _ ↔ _
  rw [bipartite_singleton_replicate (g := (pow2CD a).component (2 : Fin 3)) (A := false)
    (rhs := [.terminal a]) rfl (by simp)]
  simp [List.flatten_replicate_singleton]

private theorem pow2CD_language (a : T) : (pow2CD a).language .terminal = Language.pow2 a := by
  ext w
  constructor
  · intro hw
    have hinv : ∀ {v : List (Symbol T Bool)}, (pow2CD a).Derives .terminal [.nonterminal false] v →
        ∃ n : ℕ,
          v = List.replicate (2 ^ n) (.nonterminal false) ∨
          v = List.replicate (2 ^ (n + 1)) (.nonterminal true) ∨
          v = List.replicate (2 ^ n) (.terminal a) := by
      intro v hv
      induction hv with
      | refl => exact ⟨0, Or.inl rfl⟩
      | tail _ hstep ih =>
        obtain ⟨i, hphase⟩ := hstep
        obtain ⟨n, rfl | rfl | rfl⟩ := ih
        · match i with
          | ⟨0, _⟩ =>
            rw [(pow2CD_phase0 a (2 ^ n) _).mp hphase]
            exact ⟨n, Or.inr (Or.inl (by rw [pow_succ']))⟩
          | ⟨1, _⟩ =>
            rw [← (pow2CD a).phaseStep_terminal_eq_of_forall_notMem (by simp [pow2CD]) hphase]
            exact ⟨n, Or.inl rfl⟩
          | ⟨2, _⟩ =>
            rw [(pow2CD_phase2 a (2 ^ n) _).mp hphase]
            exact ⟨n, Or.inr (Or.inr rfl)⟩
        · match i with
          | ⟨0, _⟩ =>
            rw [← (pow2CD a).phaseStep_terminal_eq_of_forall_notMem (by simp [pow2CD]) hphase]
            exact ⟨n, Or.inr (Or.inl rfl)⟩
          | ⟨1, _⟩ =>
            rw [(pow2CD_phase1 a (2 ^ (n + 1)) _).mp hphase]
            exact ⟨n + 1, Or.inl rfl⟩
          | ⟨2, _⟩ =>
            rw [← (pow2CD a).phaseStep_terminal_eq_of_forall_notMem (by simp [pow2CD]) hphase]
            exact ⟨n, Or.inr (Or.inl rfl)⟩
        · have hnorm : Relation.Normal ((pow2CD a).component i).Produces
              ((List.replicate (2 ^ n) a).map Symbol.terminal) :=
            (pow2CD a).normal_component_produces_map_terminal i _
          rw [List.map_replicate] at hnorm
          rw [← Relation.Normal.reflTransGen_eq hnorm hphase.1]
          exact ⟨n, Or.inr (Or.inr rfl)⟩
    obtain ⟨n, h1 | h2 | h3⟩ := hinv hw
    · exfalso
      have hmem : Symbol.nonterminal false ∈ w.map Symbol.terminal := by
        rw [h1]; exact List.mem_replicate.mpr ⟨(Nat.two_pow_pos n).ne', rfl⟩
      simp at hmem
    · exfalso
      have hmem : Symbol.nonterminal true ∈ w.map Symbol.terminal := by
        rw [h2]; exact List.mem_replicate.mpr ⟨(Nat.two_pow_pos (n + 1)).ne', rfl⟩
      simp at hmem
    · rw [← List.map_replicate] at h3
      exact ⟨n, List.map_injective_iff.mpr (fun _ _ e => Symbol.terminal.inj e) h3⟩
  · rintro ⟨n, rfl⟩
    have hpow : ∀ k : ℕ, (pow2CD a).Derives .terminal [.nonterminal false]
        (List.replicate (2 ^ k) (.nonterminal false)) := by
      intro k
      induction k with
      | zero => exact .refl
      | succ k ih =>
        have h0 := (pow2CD_phase0 a (2 ^ k) _).mpr rfl
        have h1 := (pow2CD_phase1 a (2 * 2 ^ k) _).mpr rfl
        rw [pow_succ']
        exact (ih.tail ⟨(0 : Fin 3), h0⟩).tail ⟨(1 : Fin 3), h1⟩
    have h2 := (pow2CD_phase2 a (2 ^ n) _).mpr rfl
    rw [CDGrammarSystem.mem_language_iff, List.map_replicate]
    exact (hpow n).tail ⟨(2 : Fin 3), h2⟩

/-- `{a^{2^n} | n ∈ ℕ}` is generated by a 3-component `t`-mode `CD` grammar system. -/
theorem pow2_mem_cdLanguageClass_three_terminal (a : T) :
    Language.pow2 a ∈ CDLanguageClass T 3 .terminal :=
  ⟨pow2CD a, rfl, pow2CD_language a⟩

/-- **Strict hierarchy at degree 3 in `t`-mode** [CsuhajVarjuDassow1990;
DassowPaunRozenberg1997, §3.3]: over any nonempty terminal alphabet `T`, `CD_2(t) ⊂ CD_3(t)`.
(The hypothesis `Nonempty T` is sharp: over an empty alphabet every language is finite and
therefore context-free.) -/
theorem cdLanguageClass_two_terminal_ssubset_three [Nonempty T] :
    CDLanguageClass T 2 .terminal ⊂ CDLanguageClass T 3 .terminal := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨cdLanguageClass_mono (by decide) .terminal, fun heq => ?_⟩
  obtain ⟨a⟩ := ‹Nonempty T›
  have hmem : Language.pow2 a ∈ CDLanguageClass T 2 .terminal :=
    heq ▸ pow2_mem_cdLanguageClass_three_terminal a
  rw [cdLanguageClass_two_terminal] at hmem
  exact Language.not_isContextFree_pow2 a hmem

/-- Over any nonempty terminal alphabet `T`, the context-free languages form a strict subset of
the `ET0L` languages (`CF ⊂ ET0L`). -/
theorem contextFree_ssubset_isET0L [Nonempty T] :
    { L : _root_.Language T | L.IsContextFree } ⊂
      { L : _root_.Language T | Language.IsET0L L } := by
  rw [← cdLanguageClass_two_terminal, ← cdLanguageClass_terminal_eq_isET0L le_rfl]
  exact cdLanguageClass_two_terminal_ssubset_three

end StrictSeparation

end Cslib
