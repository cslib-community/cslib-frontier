/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.ValidTriple

/-!
# Dependencies and assurances in the Egidy–Glaßer–Pleyer oracle construction

In a valid triple `(w, ϱ, Δ)` of the oracle construction of Egidy, Glaßer and Pleyer
[EgidyGlasserPleyer2026], the answer `w(v)` at a required codeword `v = code(j, x) ∈ R_ϱ` is
justified by an accepting path of `N_j^w(x)` that starts with `w(v)`. That path queries shorter
words, whose answers may again be justified by paths, and so on. A *path selector* fixes one
justifying path for every such codeword; the words reachable from `u` along the queries of the
selected paths form the set `R^w_p(u)`, and the restriction of `w` to it is an *assurance* of `u`:
an oracle that agrees with it everywhere keeps `u` correctly encoded. The construction of Lemma 64
changes the oracle while keeping such assurances fixed.

## Representation

* A path selector (`PathSelector w ϱ`) is a function `List Bool → List Bool` with the property of
  Definition 40 on `R_ϱ ∩ dom w`; its values elsewhere are irrelevant. The neighbourhood
  `Adj^w_p(u)` (`PathSelector.adj`) is empty outside `R_ϱ ∩ dom w`, as `p(u)` is defined only there.
* `R^w_p(u)` (`PathSelector.reach`) is a `Finset`: the reflexive–transitive closure of `u` under
  `Adj^w_p` (`PathSelector.mem_reach`), finite because the queries of a path are shorter than its
  codeword (Claim 47).
* An assurance is a partial oracle `τ` with `dom τ = R^w_p(u)` and `τ = w` on its domain
  (`IsAssuranceAt`). The set `D^w_ϱ(u)` (`assurances`) is defined by the two cases of Definition 49:
  for `u ∉ dom w` it is the union over the valid extensions `(w', ϱ, Δ) ⊒ (w, ϱ, Δ)` with
  `u ∈ dom w'`. `exists_of_mem_assurances` unifies both cases for a valid triple.

## Main definitions

* `Cslib.Complexity.EgidyGlasserPleyer.PathSelector`: Definition 40.
* `Cslib.Complexity.EgidyGlasserPleyer.PathSelector.adj`, `.reach`: Definitions 43 and 44.
* `Cslib.Complexity.EgidyGlasserPleyer.IsAssuranceAt`, `.assurances`: Definition 49.

## Main results

* `Triple.Valid.nonempty_pathSelector`: Claim 41. `PathSelector.restrict`: Observation 42.
* `PathSelector.reach_eq_singleton`: Claim 45, for every `u ∉ R_ϱ`.
* `PathSelector.sum_adj_le`: Claim 46, `∑_{v ∈ Adj(u)} (|v| + 1) ≤ |u| / 2` (rounded down).
* `PathSelector.length_lt_of_mem_reach`: Claim 47; with `PathSelector.self_mem_reach` this is
  Eq. (6), `max R^w_p(u) = u`.
* `PathSelector.card_reach_le`: Claim 48.
* `finite_assurances`: Observation 50. `Triple.Valid.assurances_nonempty`: Claim 51.
* `eqOn_of_mem_assurances`, `extends_of_mem_assurances`: Claim 52.
* `Triple.Valid.assurances_eq_of_extends`: Observation 53.
* `Triple.Valid.assurances_subset_of_extends`: Claim 54.
* `Triple.Valid.eq_some_false_of_mem_assurances`: Claim 55, stated for a single assurance: on a
  word of `dom τ` whose length is not in `S ∪ D`, `τ` answers *no*. The source states it for the
  union `T` of pairwise agreeing assurances `τ_q`, where it follows since `T(v) = τ_q(v)` for
  `v ∈ dom τ_q`.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

open OracleComp PartialOracle

variable {w w' : PartialOracle} {ϱ : ℕ → Part ℕ}

/-! ### Path selectors -/

/-- A *path selector* for `w` and `ϱ` [EgidyGlasserPleyer2026, Definition 40]: for every codeword
`code(j, x) ∈ R_ϱ ∩ dom w`, an accepting path of `N_j^w(x)` whose first bit is `w(code(j, x))`.
The values at other words are irrelevant. -/
structure PathSelector (w : PartialOracle) (ϱ : ℕ → Part ℕ) where
  /-- The selected path `p(v)`. -/
  path : List Bool → List Bool
  /-- `p(v) ∈ α^w(v)`. -/
  mem_acceptingPaths : ∀ ⦃j x⦄, code j x ∈ requiredCodewords ϱ → code j x ∈ w.dom →
    path (code j x) ∈ acceptingPaths w.toSet j x
  /-- `w(v) = p(v)(0)`. -/
  head?_eq : ∀ ⦃j x⦄, code j x ∈ requiredCodewords ϱ → code j x ∈ w.dom →
    (path (code j x)).head? = w (code j x)

/-- Every word has a path that, if the word is a codeword in `R_ϱ ∩ dom w`, is an accepting path
justifying its answer (Claim 29). -/
private theorem Triple.Valid.exists_path {t : Triple} (ht : t.Valid) (v : List Bool) :
    ∃ y, ∀ j x, v = code j x → v ∈ requiredCodewords t.rho → v ∈ t.oracle.dom →
      y ∈ acceptingPaths t.oracle.toSet j x ∧ y.head? = t.oracle v := by
  by_cases h : ∃ j x, v = code j x ∧ v ∈ requiredCodewords t.rho ∧ v ∈ t.oracle.dom
  · obtain ⟨j, x, rfl, hR, hd⟩ := h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨y, hy, hhead⟩ := ht.exists_mem_acceptingPaths hb hR
    refine ⟨y, fun j' x' h' _ _ => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (code_injective (a₁ := (j', x')) (a₂ := (j, x)) h'.symm)
    exact ⟨hy, hhead.trans hb.symm⟩
  · exact ⟨[], fun j x hv hR hd => absurd ⟨j, x, hv, hR, hd⟩ h⟩

/-- **Claim 41** [EgidyGlasserPleyer2026]: a valid triple has a path selector. The source selects
the lexicographically least path; any choice serves. -/
theorem Triple.Valid.nonempty_pathSelector {t : Triple} (ht : t.Valid) :
    Nonempty (PathSelector t.oracle t.rho) :=
  ⟨⟨fun v => (ht.exists_path v).choose,
    fun j x hR hd => ((ht.exists_path _).choose_spec j x rfl hR hd).1,
    fun j x hR hd => ((ht.exists_path _).choose_spec j x rfl hR hd).2⟩⟩

/-- **Observation 42** [EgidyGlasserPleyer2026]: a path selector for an extension `w'` of a valid
`w` is, restricted to `R_ϱ ∩ dom w`, a path selector for `w`. The source also assumes `w'` valid;
it is not needed. -/
@[expose] def PathSelector.restrict {t : Triple} (ht : t.Valid) (hext : t.oracle.Extends w')
    (p : PathSelector w' t.rho) : PathSelector t.oracle t.rho where
  path := p.path
  mem_acceptingPaths _ _ hR hd := by
    rw [← ht.acceptingPaths_eq_of_extends hd hext]
    exact p.mem_acceptingPaths hR (hext.dom_subset hd)
  head?_eq _ _ hR hd := by
    rw [p.head?_eq hR (hext.dom_subset hd), extends_iff_eqOn.mp hext hd]

@[simp] theorem PathSelector.restrict_path {t : Triple} (ht : t.Valid) (hext : t.oracle.Extends w')
    (p : PathSelector w' t.rho) : (p.restrict ht hext).path = p.path := rfl

/-! ### The dependency graph -/

namespace PathSelector

variable (p : PathSelector w ϱ)

open Classical in
/-- The neighbourhood `Adj^w_p(u)` of `u` in the dependency graph `G^w_p`
[EgidyGlasserPleyer2026, Definitions 43 and 44]: for `u = code(j, x) ∈ R_ϱ ∩ dom w`, the distinct
words queried on the selected path `p(u)` of `N_j^w(x)`; empty for other `u`. -/
noncomputable def adj (u : List Bool) : Finset (List Bool) :=
  if u ∈ requiredCodewords ϱ ∧ u ∈ w.dom then
    ((queriesWith (languageOracle w.toSet)
      (verifierPath (codeArgs u).1 (codeArgs u).2 (p.path u))).toFinset.image Prod.snd)
  else ∅

theorem adj_eq_empty {u : List Bool} (hu : u ∉ requiredCodewords ϱ) : p.adj u = ∅ := by
  simp [adj, hu]

theorem adj_eq_empty_of_notMem_dom {u : List Bool} (hu : u ∉ w.dom) : p.adj u = ∅ := by
  simp [adj, hu]

/-- At a codeword in `R_ϱ ∩ dom w`, the neighbourhood is the set of words queried on the selected
path. -/
theorem adj_code {j : ℕ} {x : List Bool} (hR : code j x ∈ requiredCodewords ϱ)
    (hd : code j x ∈ w.dom) : p.adj (code j x) =
      (queriesWith (languageOracle w.toSet) (verifierPath j x (p.path (code j x)))).toFinset.image
        Prod.snd := by
  simp [adj, hR, hd, codeArgs_code]

/-- The words of `Adj^w_p(code(j, x))` fit, with one step each for the answer, into the time bound
`p_j(|x|)` of `N_j(x)`. -/
private theorem sum_adj_code_le {j : ℕ} {x : List Bool} (hR : code j x ∈ requiredCodewords ϱ)
    (hd : code j x ∈ w.dom) :
    ∑ v ∈ p.adj (code j x), (v.length + 1) ≤ timeBound j x.length := by
  rw [p.adj_code hR hd, Finset.sum_image fun a _ b _ h => Prod.ext rfl h]
  exact sum_length_add_one_le _ (p.mem_acceptingPaths hR hd).1

/-- **Claim 46** [EgidyGlasserPleyer2026]: `∑_{v ∈ Adj^w_p(u)} (|v| + 1) ≤ |u| / 2`, the sum
over distinct neighbours. -/
theorem sum_adj_le (u : List Bool) : ∑ v ∈ p.adj u, (v.length + 1) ≤ u.length / 2 := by
  by_cases h : u ∈ requiredCodewords ϱ ∧ u ∈ w.dom
  · obtain ⟨hR, hd⟩ := h
    obtain ⟨j, x, r, rfl, -⟩ := id hR
    have := p.sum_adj_code_le hR hd
    have := two_mul_timeBound_lt_length_code j x
    omega
  · rw [adj, ite_eq_right h, Finset.sum_empty]
    exact Nat.zero_le _

/-- Neighbours are shorter: the edge step of [EgidyGlasserPleyer2026, Claim 47]. -/
theorem length_lt_of_mem_adj {u v : List Bool} (hv : v ∈ p.adj u) : v.length < u.length := by
  have h := Finset.single_le_sum (f := fun v : List Bool => v.length + 1)
    (fun _ _ => Nat.zero_le _) hv
  have := p.sum_adj_le u
  omega

/-- The edge relation `u → v` of the dependency graph `G^w_p`. -/
private abbrev Edge (a b : List Bool) : Prop := b ∈ p.adj a

private theorem length_le_of_reflTransGen {u v : List Bool}
    (h : Relation.ReflTransGen p.Edge u v) : v.length ≤ u.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (p.length_lt_of_mem_adj hbc).le.trans ih

private theorem finite_reflTransGen (u : List Bool) :
    {v | Relation.ReflTransGen p.Edge u v}.Finite :=
  (List.finite_length_le Bool u.length).subset fun _ h => p.length_le_of_reflTransGen h

/-- The set `R^w_p(u)` of words reachable from `u` in the dependency graph `G^w_p`
[EgidyGlasserPleyer2026, Definition 44]: the reflexive–transitive closure of `u` under
`Adj^w_p` (`mem_reach`). -/
noncomputable def reach (u : List Bool) : Finset (List Bool) :=
  (p.finite_reflTransGen u).toFinset

theorem mem_reach {u v : List Bool} :
    v ∈ p.reach u ↔ Relation.ReflTransGen (fun a b => b ∈ p.adj a) u v := by
  simp [reach]

theorem self_mem_reach (u : List Bool) : u ∈ p.reach u :=
  p.mem_reach.2 .refl

/-- `R^w_p(u)` is `u` together with the sets reachable from its neighbours. -/
theorem reach_eq_insert (u : List Bool) :
    p.reach u = insert u ((p.adj u).biUnion p.reach) := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_biUnion, mem_reach]
  rw [Relation.ReflTransGen.cases_head_iff]
  exact or_congr eq_comm Iff.rfl

/-- **Claim 47** [EgidyGlasserPleyer2026]: the words reachable from `u` other than `u` are shorter
than `u`. -/
theorem length_lt_of_mem_reach {u v : List Bool} (hv : v ∈ p.reach u) (hne : v ≠ u) :
    v.length < u.length := by
  rw [reach_eq_insert, Finset.mem_insert, Finset.mem_biUnion] at hv
  obtain ⟨a, ha, hva⟩ := hv.resolve_left hne
  exact (p.length_le_of_reflTransGen (p.mem_reach.1 hva)).trans_lt (p.length_lt_of_mem_adj ha)

theorem length_le_of_mem_reach {u v : List Bool} (hv : v ∈ p.reach u) : v.length ≤ u.length :=
  p.length_le_of_reflTransGen (p.mem_reach.1 hv)

/-- **Claim 45** [EgidyGlasserPleyer2026]: `R^w_p(u) = {u}` for `u ∉ R_ϱ`. The source assumes
`u ∈ dom w`; it is not needed. -/
theorem reach_eq_singleton {u : List Bool} (hu : u ∉ requiredCodewords ϱ) : p.reach u = {u} := by
  rw [reach_eq_insert, p.adj_eq_empty hu, Finset.biUnion_empty, insert_empty_eq]

/-- **Claim 48** [EgidyGlasserPleyer2026]: `card R^w_p(u) ≤ |u| / 2 + 1`. -/
theorem card_reach_le (u : List Bool) : (p.reach u).card ≤ u.length / 2 + 1 := by
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    calc (p.reach u).card ≤ ((p.adj u).biUnion p.reach).card + 1 := by
          rw [reach_eq_insert]; exact Finset.card_insert_le _ _
      _ ≤ ∑ v ∈ p.adj u, (v.length + 1) + 1 := by
          gcongr
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v hv => ?_)
          have := ih v.length (hn ▸ p.length_lt_of_mem_adj hv) v rfl
          omega
      _ ≤ n / 2 + 1 := by have := p.sum_adj_le u; omega

end PathSelector

/-! ### Dependency graphs of extensions -/

namespace Triple.Valid

variable {t : Triple}

/-- The words reachable from a word of the domain of a valid oracle lie in that domain. -/
theorem reach_subset_dom (ht : t.Valid) (p : PathSelector t.oracle t.rho) {u : List Bool}
    (hu : u ∈ t.oracle.dom) : ↑(p.reach u) ⊆ t.oracle.dom := fun v hv => by
  obtain ⟨i, hdom⟩ := ht.dom_eq
  rw [hdom] at hu ⊢
  exact (p.length_le_of_mem_reach hv).trans hu

/-- Selectors for a valid `w` and an extension `w'` that select the same path at a word of `dom w`
have the same neighbourhood there: the selected run is definite against `w` (Claim 17), so its
queries do not change. -/
private theorem adj_eq_of_extends (ht : t.Valid) (hext : t.oracle.Extends w')
    (p : PathSelector t.oracle t.rho) (p' : PathSelector w' t.rho) {u : List Bool}
    (hu : u ∈ t.oracle.dom) (hpath : p.path u = p'.path u) : p.adj u = p'.adj u := by
  by_cases hR : u ∈ requiredCodewords t.rho
  · obtain ⟨j, x, r, rfl, -⟩ := id hR
    rw [p.adj_code hR hu, p'.adj_code hR (hext.dom_subset hu), ← hpath]
    obtain ⟨i, hdom⟩ := ht.dom_eq
    have hdef := isDefinite_verifierPath (w := t.oracle) (fun v hv => by
      rw [hdom] at hu ⊢; exact hv.le.trans hu) (p.mem_acceptingPaths hR hu).1
    rw [(hdef.interpret_eq_of_extends hext).2]
  · rw [p.adj_eq_empty hR, p'.adj_eq_empty hR]

/-- Selectors for a valid `w` and an extension `w'` that select the same paths on `dom w` have the
same reachable sets from the words of `dom w`. -/
private theorem reach_eq_of_extends (ht : t.Valid) (hext : t.oracle.Extends w')
    (p : PathSelector t.oracle t.rho) (p' : PathSelector w' t.rho)
    (hpath : ∀ v ∈ t.oracle.dom, p.path v = p'.path v) {u : List Bool}
    (hu : u ∈ t.oracle.dom) : p.reach u = p'.reach u := by
  obtain ⟨i, hdom⟩ := ht.dom_eq
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    rw [p.reach_eq_insert, p'.reach_eq_insert, ← adj_eq_of_extends ht hext p p' hu (hpath u hu)]
    refine congrArg _ (Finset.biUnion_congr rfl fun v hv => ?_)
    have hlt := p.length_lt_of_mem_adj hv
    refine ih v.length (hn ▸ hlt) ?_ rfl
    rw [hdom] at hu ⊢
    exact hlt.le.trans hu

/-- A path selector for `w` extends to a path selector for a valid extension `w'` of `w` with the
same paths on `dom w`. -/
private theorem exists_pathSelector_extends (ht : t.Valid) (hext : t.oracle.Extends w')
    (ht' : ({ t with oracle := w' }).Valid) (p : PathSelector t.oracle t.rho) :
    ∃ p' : PathSelector w' t.rho, ∀ v ∈ t.oracle.dom, p.path v = p'.path v := by
  classical
  obtain ⟨q⟩ := ht'.nonempty_pathSelector
  refine ⟨⟨fun v => if v ∈ t.oracle.dom then p.path v else q.path v, fun j x hR hd => ?_,
    fun j x hR hd => ?_⟩, fun v hv => by simp [hv]⟩
  · by_cases h : code j x ∈ t.oracle.dom
    · rw [ite_eq_left h, ht.acceptingPaths_eq_of_extends h hext]
      exact p.mem_acceptingPaths hR h
    · rw [ite_eq_right h]; exact q.mem_acceptingPaths hR hd
  · by_cases h : code j x ∈ t.oracle.dom
    · rw [ite_eq_left h, p.head?_eq hR h, extends_iff_eqOn.mp hext h]
    · rw [ite_eq_right h]; exact q.head?_eq hR hd

end Triple.Valid

/-! ### Assurances -/

/-- `τ` is an assurance of `u` for `w` and `ϱ`, the first case of [EgidyGlasserPleyer2026,
Definition 49]: for some path selector `p`, `τ` is defined exactly on `R^w_p(u)` and agrees with
`w` there. -/
@[expose] def IsAssuranceAt (w : PartialOracle) (ϱ : ℕ → Part ℕ) (u : List Bool)
    (τ : PartialOracle) : Prop :=
  ∃ p : PathSelector w ϱ, τ.dom = ↑(p.reach u) ∧ Set.EqOn τ w τ.dom

open Classical in
/-- The set `D^w_ϱ(u)` of *assurances* of `u` for a triple `(w, ϱ, Δ)` [EgidyGlasserPleyer2026,
Definition 49]. For `u ∈ dom w`, the restrictions of `w` to `R^w_p(u)` for path selectors `p`
(`IsAssuranceAt`); for `u ∉ dom w`, the union of the sets `D^{w'}_ϱ(u)` over the valid extensions
`(w', ϱ, Δ) ⊒ (w, ϱ, Δ)` with `u ∈ dom w'`. -/
@[expose] noncomputable def assurances (t : Triple) (u : List Bool) : Set PartialOracle :=
  if u ∈ t.oracle.dom then {τ | IsAssuranceAt t.oracle t.rho u τ}
  else {τ | ∃ w', t.oracle.Extends w' ∧ ({ t with oracle := w' }).Valid ∧ u ∈ w'.dom ∧
    IsAssuranceAt w' t.rho u τ}

/-- The partial oracles defined only on words of length at most `n` form a finite set. -/
private theorem finite_dom_subset (n : ℕ) :
    {τ : PartialOracle | τ.dom ⊆ {v | v.length ≤ n}}.Finite := by
  set S := {v : List Bool | v.length ≤ n}
  have : Finite S := (List.finite_length_le Bool n).to_subtype
  refine Set.Finite.of_injOn (f := fun (τ : PartialOracle) (v : S) => τ v)
    (Set.mapsTo_univ _ _) (fun τ hτ τ' hτ' h => funext fun v => ?_) Set.finite_univ
  by_cases hv : v ∈ S
  · exact congrFun h ⟨v, hv⟩
  · rw [Option.not_isSome_iff_eq_none.mp fun h => hv (hτ h),
      Option.not_isSome_iff_eq_none.mp fun h => hv (hτ' h)]

private theorem dom_subset_of_isAssuranceAt {u : List Bool} {τ : PartialOracle}
    (h : IsAssuranceAt w ϱ u τ) : τ.dom ⊆ {v | v.length ≤ u.length} := by
  obtain ⟨p, hdom, -⟩ := h
  rw [hdom]
  exact fun v hv => p.length_le_of_mem_reach hv

/-- An assurance of `u` is an assurance at some extension of `w` defined at `u`. -/
private theorem exists_isAssuranceAt_of_mem_assurances {t : Triple} {u : List Bool}
    {τ : PartialOracle} (hτ : τ ∈ assurances t u) :
    ∃ w', t.oracle.Extends w' ∧ IsAssuranceAt w' t.rho u τ := by
  unfold assurances at hτ
  split_ifs at hτ
  · exact ⟨_, .refl _, hτ⟩
  · obtain ⟨w', hext, -, -, h⟩ := hτ
    exact ⟨w', hext, h⟩

/-- **Observation 50** [EgidyGlasserPleyer2026]: `D^w_ϱ(u)` is finite. -/
theorem finite_assurances (t : Triple) (u : List Bool) : (assurances t u).Finite := by
  refine (finite_dom_subset u.length).subset fun τ hτ => ?_
  obtain ⟨_, -, h⟩ := exists_isAssuranceAt_of_mem_assurances hτ
  exact dom_subset_of_isAssuranceAt h

/-- An assurance at `w` is a restriction of `w`. -/
private theorem extends_of_isAssuranceAt {u : List Bool} {τ : PartialOracle}
    (h : IsAssuranceAt w ϱ u τ) : τ.Extends w :=
  extends_iff_eqOn.mpr fun _ hv => (h.choose_spec.2 hv).symm

/-- **Claim 52** [EgidyGlasserPleyer2026], second part: for `u ∈ dom w`, an assurance of `u` is a
restriction of `w` (`τ ⊆ w`). -/
theorem extends_of_mem_assurances {t : Triple} {u : List Bool} {τ : PartialOracle}
    (hτ : τ ∈ assurances t u) (hu : u ∈ t.oracle.dom) : τ.Extends t.oracle := by
  rw [assurances, ite_eq_left hu] at hτ
  exact extends_of_isAssuranceAt hτ

/-- An assurance of `u` is defined at `u`. -/
theorem mem_dom_of_mem_assurances {t : Triple} {u : List Bool} {τ : PartialOracle}
    (hτ : τ ∈ assurances t u) : u ∈ τ.dom := by
  obtain ⟨_, -, p, hdom, -⟩ := exists_isAssuranceAt_of_mem_assurances hτ
  rw [hdom]
  exact p.self_mem_reach u

/-- The words of the domain of an assurance of `u` other than `u` are shorter than `u`
[EgidyGlasserPleyer2026, Claim 47 and Eq. (6)]. -/
theorem length_lt_of_mem_assurances {t : Triple} {u : List Bool} {τ : PartialOracle}
    (hτ : τ ∈ assurances t u) {v : List Bool} (hv : v ∈ τ.dom) (hne : v ≠ u) :
    v.length < u.length := by
  obtain ⟨_, -, p, hdom, -⟩ := exists_isAssuranceAt_of_mem_assurances hτ
  rw [hdom] at hv
  exact p.length_lt_of_mem_reach hv hne

/-- An assurance of `u` is defined on at most `|u| / 2 + 1` words, by Claim 48
[EgidyGlasserPleyer2026, proof of Claim 68]. -/
theorem ncard_dom_le_of_mem_assurances {t : Triple} {u : List Bool} {τ : PartialOracle}
    (hτ : τ ∈ assurances t u) : τ.dom.ncard ≤ u.length / 2 + 1 := by
  obtain ⟨_, -, p, hdom, -⟩ := exists_isAssuranceAt_of_mem_assurances hτ
  rw [hdom, Set.ncard_coe_finset]
  exact p.card_reach_le u

/-- **Claim 52** [EgidyGlasserPleyer2026], first part: an assurance agrees with `w`. -/
theorem eqOn_of_mem_assurances {t : Triple} {u : List Bool} {τ : PartialOracle}
    (hτ : τ ∈ assurances t u) : Set.EqOn τ t.oracle (τ.dom ∩ t.oracle.dom) := by
  obtain ⟨w', hext, -, -, heq⟩ := exists_isAssuranceAt_of_mem_assurances hτ
  exact fun v hv => (heq hv.1).trans (extends_iff_eqOn.mp hext hv.2)

namespace Triple.Valid

variable {t : Triple} {u : List Bool} {τ : PartialOracle}

/-- Every assurance of `u` for a valid triple is, for some valid extension `(w', ϱ, Δ)` with
`u ∈ dom w'`, the restriction of `w'` to `R^{w'}_p(u)` for a path selector `p` for `w'`. For
`u ∈ dom w` the extension is `w` itself. -/
theorem exists_of_mem_assurances (ht : t.Valid) (hτ : τ ∈ assurances t u) :
    ∃ w', t.oracle.Extends w' ∧ ({ t with oracle := w' }).Valid ∧ u ∈ w'.dom ∧
      IsAssuranceAt w' t.rho u τ := by
  unfold assurances at hτ
  split_ifs at hτ with hu
  · exact ⟨t.oracle, .refl _, ht, hu, hτ⟩
  · exact hτ

/-- **Claim 51** [EgidyGlasserPleyer2026]: for a valid triple and `u ∈ dom w`, `D^w_ϱ(u)` is not
empty. -/
theorem assurances_nonempty (ht : t.Valid) (hu : u ∈ t.oracle.dom) :
    (assurances t u).Nonempty := by
  classical
  obtain ⟨p⟩ := ht.nonempty_pathSelector
  refine ⟨fun v => if v ∈ p.reach u then t.oracle v else none, ?_⟩
  rw [assurances, ite_eq_left hu]
  refine ⟨p, Set.ext fun v => ?_, fun v hv => ?_⟩
  · by_cases hv : v ∈ p.reach u
    · simpa [hv] using ht.reach_subset_dom p hu hv
    · simp [hv]
  · have hv : v ∈ p.reach u := by by_contra h; simp [h] at hv
    simp [hv]

/-- Observation 53 for `IsAssuranceAt`. -/
private theorem isAssuranceAt_iff (ht : t.Valid) (hext : t.oracle.Extends w')
    (ht' : ({ t with oracle := w' }).Valid) (hu : u ∈ t.oracle.dom) :
    IsAssuranceAt w' t.rho u τ ↔ IsAssuranceAt t.oracle t.rho u τ := by
  -- On `R^w_p(u) ⊆ dom w`, agreeing with `w'` and agreeing with `w` are the same.
  have heqOn : ∀ p : PathSelector t.oracle t.rho, τ.dom = ↑(p.reach u) →
      (Set.EqOn τ w' τ.dom ↔ Set.EqOn τ t.oracle τ.dom) := fun p hdom => by
    have hsub : τ.dom ⊆ t.oracle.dom := hdom ▸ ht.reach_subset_dom p hu
    exact ⟨fun h v hv => (h hv).trans (extends_iff_eqOn.mp hext (hsub hv)),
      fun h v hv => (h hv).trans (extends_iff_eqOn.mp hext (hsub hv)).symm⟩
  constructor
  · rintro ⟨p', hdom, heq⟩
    let p := p'.restrict ht hext
    have hreach := reach_eq_of_extends ht hext p p' (fun _ _ => rfl) hu
    exact ⟨p, hdom.trans (congrArg _ hreach.symm),
      (heqOn p (hdom.trans (congrArg _ hreach.symm))).1 heq⟩
  · rintro ⟨p, hdom, heq⟩
    obtain ⟨p', hpath⟩ := exists_pathSelector_extends ht hext ht' p
    exact ⟨p', hdom.trans (congrArg _ (reach_eq_of_extends ht hext p p' hpath hu)),
      (heqOn p hdom).2 heq⟩

/-- **Observation 53** [EgidyGlasserPleyer2026]: for a valid extension `(w', ϱ, Δ)` of a valid
`(w, ϱ, Δ)` and `u ∈ dom w`, `D^{w'}_ϱ(u) = D^w_ϱ(u)`. -/
theorem assurances_eq_of_extends (ht : t.Valid) (hext : t.oracle.Extends w')
    (ht' : ({ t with oracle := w' }).Valid) (hu : u ∈ t.oracle.dom) :
    assurances { t with oracle := w' } u = assurances t u := by
  ext τ
  rw [assurances, assurances, ite_eq_left (hext.dom_subset hu), ite_eq_left hu]
  exact isAssuranceAt_iff ht hext ht' hu

/-- **Claim 54** [EgidyGlasserPleyer2026]: for a valid extension `(w', ϱ, Δ)` of a valid
`(w, ϱ, Δ)`, `D^{w'}_ϱ(u) ⊆ D^w_ϱ(u)` for every `u`. -/
theorem assurances_subset_of_extends (ht : t.Valid) (hext : t.oracle.Extends w')
    (ht' : ({ t with oracle := w' }).Valid) (u : List Bool) :
    assurances { t with oracle := w' } u ⊆ assurances t u := by
  by_cases hu : u ∈ t.oracle.dom
  · exact (assurances_eq_of_extends ht hext ht' hu).le
  intro τ hτ
  rw [assurances, ite_eq_right hu]
  obtain ⟨w'', hext', ht'', hu'', hτ⟩ := ht'.exists_of_mem_assurances hτ
  exact ⟨w'', hext.trans hext', ht'', hu'', hτ⟩

/-- **Claim 55** [EgidyGlasserPleyer2026], for a single assurance: an assurance answers *no* on
the words of its domain whose length is not in `S ∪ D`. The source states this for the union of
pairwise agreeing assurances, which at each word of its domain answers as one of them. -/
theorem eq_some_false_of_mem_assurances (ht : t.Valid) (hτ : τ ∈ assurances t u)
    {v : List Bool} (hv : v ∈ τ.dom) (hlen : v.length ∉ stages ∪ searchLengths) :
    τ v = some false := by
  obtain ⟨w', -, ht', -, h⟩ := ht.exists_of_mem_assurances hτ
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
  rw [hb]
  cases b
  · rfl
  · exact absurd (ht'.length_mem (extends_of_isAssuranceAt h hb)) hlen

end Triple.Valid

end Cslib.Complexity.EgidyGlasserPleyer
