/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.DNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Finset.Card

/-!
# `Res(s)` Proofs and Branching `s`-Programs

This module formalizes Krajíček's `s`-DNF resolution system `Res(s)` and the dual branching
`s`-programs (search DAGs with `s`-CNF records) following
[DantchevGalesiMartin2019, §2 and §2.1, pp. 6:5–6:7]:

* `ResSIsProof s φ ls` and `ResSRefutableInSize s φ N` formalizing syntactic `Res(s)` derivations
  from a CNF formula `φ`, together with the term-length invariant `ResSIsProof.term_length_le` and
  soundness (`ResSIsProof.sound`, `ResSIsProof.not_satisfiable_of_refutable`);
* `SearchDAG s φ` and `SearchStep` formalizing branching `s`-programs with `s`-CNF records,
  soundness (`SearchDAG.not_satisfiable`), fixed-size partial-assignment restriction
  (`SearchDAG.restrictBy`), fixed-size syntactic tautology removal
  (`SearchDAG.stripTautologies`), and the exact size-preserving equivalence between `SearchDAG 1 φ`
  and ordinary `CNF.RefutableInSize` (`SearchDAG.exists_ofCNFIsProof`,
  `CNF.RefutableInSize.exists_searchDAG`, `SearchDAG.toCNFRefutableInSize`,
  `CNF.refutableInSize_iff_exists_searchDAG`);
* `DNF.IsCoveringSet`, `DNF.HasCoveringBound`, `CNF.IsCoveringSet`, and `CNF.HasCoveringBound`,
  the bounded literal-covering predicates on DNF and CNF formulas (paired by De Morgan negation in
  `DNF.isCoveringSet_negate_iff`).

## Representation and size conventions

Compared with [DantchevGalesiMartin2019, §2 and §2.1]:

* **Syntactic lines and width.** Formulas are plain lists (`DNF V = List (Term V)` and
  `Term V = List (Literal V)`). Conjunction width in `ResSIsProof` is bounded by list length
  (`t.length ≤ s`, `(t₁ ++ t₂).length ≤ s`), and `ResSIsProof.weakenEquiv` adds an explicit
  structural-equivalence step allowing terms of a derived DNF to be reordered or deduplicated.
  The derivation rules otherwise mirror [DantchevGalesiMartin2019, §2, p. 6:5]: initial clauses
  `c ∈ φ` as `1`-DNFs (`mem`, requiring `1 ≤ s`), `∧`-introduction (`andIntro`), cut (`cut`),
  term addition (`weakenAdd`), and literal deletion within a term (`weakenDrop`).
* **Proof size.** `ResSRefutableInSize s φ N` counts all lines of the list `ls`, including initial
  `mem` clauses and any `weakenEquiv` steps, matching `Cslib.Logic.PL.CNF.RefutableInSize` rather
  than counting only inference nodes.
* **DAG edges and unit-aware weakening.** A `SearchDAG s φ` is an acyclic ordered DAG on
  `Fin size` with empty root record `⊤` and record clauses of list length at most `s`. The
  transitions mirror [DantchevGalesiMartin2019, §2.1, eqs. (1)–(3), pp. 6:6–6:7]: querying a new
  `s`-disjunction (`newQuery`, eq. (1)), splitting a recorded clause `J₁ ++ J₂` (`splitQuery`,
  eq. (2)), forgetting (`forget`, eq. (3)), and terminating at a falsified axiom `c ∈ φ` (`sink`)
  or at a `dead` node containing `[]`. Each edge condition uses `UnitWeakens Φ Ψ`, allowing both
  clause deletion and clause widening (eq. (3)) as well as dropping literals whose negation is
  recorded as a unit clause `[l.negate] ∈ Φ`; `eval_of_unitWeakens` verifies that satisfied records
  are preserved.
* **Equivalence and restriction.** The proved size-preserving bridge is between `SearchDAG 1 φ`
  and ordinary `CNF.RefutableInSize` (`CNF.refutableInSize_iff_exists_searchDAG`), not directly
  with `ResSRefutableInSize`. Partial-assignment restriction is implemented on `SearchDAG s φ`
  (`SearchDAG.restrictBy`) at fixed allocated `size`, converting vertices whose record is killed
  (`CNF.KilledBy`, `[] ∈ (B.recs u).restrictBy ρ`) into `dead` vertices while restricting surviving
  records in place; `SearchDAG.stripTautologies` likewise preserves `size`.
* **Covering predicates.** `DNF.HasCoveringBound d D` and `CNF.HasCoveringBound d Φ` define the
  bounded-cover predicates (existence of a literal set of cardinality `< d` hitting every term or
  clause); they do not by themselves establish a covering bound or the width-reduction step of
  [DantchevGalesiMartin2019, §2.1, Lemma 1].

## References

* [S. Dantchev, N. Galesi, B. Martin, *Resolution and the Binary Encoding of Combinatorial
  Principles*][DantchevGalesiMartin2019]
-/

public section

namespace Cslib.Logic.PL

variable {V : Type*}

/-! ### Syntactic `Res(s)` refutation system -/

/-- A syntactic `Res(s)` proof from a CNF formula `φ`, listed from its last line to its first
[DantchevGalesiMartin2019, §2, p. 6:5]. Each line is a `DNF V` whose terms have list length at
most `s`; `weakenEquiv` provides explicit structural reordering/deduplication of terms. -/
inductive ResSIsProof (s : ℕ) (φ : CNF V) : List (DNF V) → Prop
  /-- The empty proof. -/
  | nil : ResSIsProof s φ []
  /-- An initial clause `c ∈ φ`, viewed as a `1`-DNF of singleton terms. -/
  | mem {ls : List (DNF V)} {c : Clause V} (h : ResSIsProof s φ ls) (hc : c ∈ φ)
      (hs : 1 ≤ s) : ResSIsProof s φ (c.map (fun l => [l]) :: ls)
  /-- The `∧`-introduction rule: conjoining distinguished terms `t₁` and `t₂` of two earlier
  lines provided `t₁ ++ t₂` has list length at most `s`. -/
  | andIntro {ls : List (DNF V)} {D₁ D₂ : DNF V} {t₁ t₂ : Term V} (h : ResSIsProof s φ ls)
      (h₁ : (t₁ :: D₁) ∈ ls) (h₂ : (t₂ :: D₂) ∈ ls) (hlen : (t₁ ++ t₂).length ≤ s) :
      ResSIsProof s φ (((t₁ ++ t₂) :: (D₁ ++ D₂)) :: ls)
  /-- The cut (resolution) rule: resolving `⋁_{l ∈ J} l` against `⋀_{l ∈ J} ¬l`. -/
  | cut {ls : List (DNF V)} {D₁ D₂ : DNF V} {J : List (Literal V)} (h : ResSIsProof s φ ls)
      (h₁ : (J.map (fun l => [l]) ++ D₁) ∈ ls)
      (h₂ : (J.map Std.Sat.Literal.negate :: D₂) ∈ ls) (hlen : J.length ≤ s) :
      ResSIsProof s φ ((D₁ ++ D₂) :: ls)
  /-- First weakening rule: adding a single term of list length at most `s`. -/
  | weakenAdd {ls : List (DNF V)} {D : DNF V} {t : Term V} (h : ResSIsProof s φ ls)
      (hD : D ∈ ls) (ht : t.length ≤ s) :
      ResSIsProof s φ ((t :: D) :: ls)
  /-- Second weakening rule: keeping a sub-term `t₂` of `t₁` of list length at most `s`. -/
  | weakenDrop {ls : List (DNF V)} {D : DNF V} {t₁ t₂ : Term V} (h : ResSIsProof s φ ls)
      (hD : (t₁ :: D) ∈ ls) (hsub : ∀ l ∈ t₂, l ∈ t₁) (ht₂ : t₂.length ≤ s) :
      ResSIsProof s φ ((t₂ :: D) :: ls)
  /-- Structural equivalence of DNFs (reordering and deduplicating terms). -/
  | weakenEquiv {ls : List (DNF V)} {D₁ D₂ : DNF V} (h : ResSIsProof s φ ls)
      (h₁ : D₁ ∈ ls) (heqv : ∀ t, t ∈ D₁ ↔ t ∈ D₂) :
      ResSIsProof s φ (D₂ :: ls)

/-- `φ` has a syntactic `Res(s)` refutation of at most `N` total list lines (counting initial
clauses and structural steps as well as inferences). -/
@[expose] def ResSRefutableInSize (s : ℕ) (φ : CNF V) (N : ℕ) : Prop :=
  ∃ ls, ResSIsProof s φ ls ∧ ([] : DNF V) ∈ ls ∧ ls.length ≤ N

namespace ResSIsProof

variable {s : ℕ} {φ ψ : CNF V} {ls : List (DNF V)}

/-- Monotonicity of `Res(s)` refutation line-count bounds. -/
theorem refutableInSize_mono {N M : ℕ} (h : ResSRefutableInSize s φ N) (hNM : N ≤ M) :
    ResSRefutableInSize s φ M :=
  let ⟨ls, hp, hnil, hlen⟩ := h
  ⟨ls, hp, hnil, hlen.trans hNM⟩

/-- Proofs survive adding clauses to the formula. -/
theorem mono (h : ResSIsProof s φ ls) (hφψ : φ ⊆ ψ) : ResSIsProof s ψ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc hs ih => exact ih.mem (hφψ hc) hs
  | andIntro _ h₁ h₂ hlen ih => exact ih.andIntro h₁ h₂ hlen
  | cut _ h₁ h₂ hlen ih => exact ih.cut h₁ h₂ hlen
  | weakenAdd _ hD ht ih => exact ih.weakenAdd hD ht
  | weakenDrop _ hD hsub ht₂ ih => exact ih.weakenDrop hD hsub ht₂
  | weakenEquiv _ h₁ heqv ih => exact ih.weakenEquiv h₁ heqv

/-- Increasing `s` preserves `Res(s)` proofs. -/
theorem mono_s {s' : ℕ} (h : ResSIsProof s φ ls) (hss' : s ≤ s') : ResSIsProof s' φ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc hs ih => exact ih.mem hc (hs.trans hss')
  | andIntro _ h₁ h₂ hlen ih => exact ih.andIntro h₁ h₂ (hlen.trans hss')
  | cut _ h₁ h₂ hlen ih => exact ih.cut h₁ h₂ (hlen.trans hss')
  | weakenAdd _ hD ht ih => exact ih.weakenAdd hD (ht.trans hss')
  | weakenDrop _ hD hsub ht₂ ih => exact ih.weakenDrop hD hsub (ht₂.trans hss')
  | weakenEquiv _ h₁ heqv ih => exact ih.weakenEquiv h₁ heqv

/-- Every term occurring in every line of a `Res(s)` proof has list length at most `s`. -/
theorem term_length_le (h : ResSIsProof s φ ls) {D : DNF V} (hD : D ∈ ls) {t : Term V}
    (ht : t ∈ D) : t.length ≤ s := by
  induction h generalizing D t with
  | nil => simp at hD
  | mem _ _ hs ih =>
    rcases List.mem_cons.mp hD with rfl | hD
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
      simpa using hs
    · exact ih hD ht
  | andIntro _ h₁ h₂ hlen ih =>
    rcases List.mem_cons.mp hD with rfl | hD
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact hlen
      · exact (List.mem_append.mp ht).elim
          (fun ht => ih h₁ (List.mem_cons_of_mem _ ht))
          (fun ht => ih h₂ (List.mem_cons_of_mem _ ht))
    · exact ih hD ht
  | cut _ h₁ h₂ _ ih =>
    rcases List.mem_cons.mp hD with rfl | hD
    · exact (List.mem_append.mp ht).elim
        (fun ht => ih h₁ (List.mem_append_right _ ht))
        (fun ht => ih h₂ (List.mem_cons_of_mem _ ht))
    · exact ih hD ht
  | weakenAdd _ hD' ht' ih =>
    rcases List.mem_cons.mp hD with rfl | hD
    · exact (List.mem_cons.mp ht).elim (fun h => h ▸ ht') (ih hD')
    · exact ih hD ht
  | weakenDrop _ hD' _ ht₂ ih =>
    rcases List.mem_cons.mp hD with rfl | hD
    · exact (List.mem_cons.mp ht).elim (fun h => h ▸ ht₂)
        (fun ht => ih hD' (List.mem_cons_of_mem _ ht))
    · exact ih hD ht
  | weakenEquiv _ h₁ heqv ih =>
    exact (List.mem_cons.mp hD).elim (fun h => ih h₁ ((heqv t).mpr (h ▸ ht))) (fun h => ih h ht)

/-- Soundness of the `Res(s)` cut step: if `(J.map (· :: []) ++ D₁)` and
`(J.map negate :: D₂)` both evaluate to `true` under `σ`, then `D₁ ++ D₂` evaluates to `true`. -/
private theorem eval_cut {σ : V → Bool} {D₁ D₂ : DNF V} {J : List (Literal V)}
    (h₁ : DNF.eval σ (J.map (fun l => [l]) ++ D₁) = true)
    (h₂ : DNF.eval σ (J.map Std.Sat.Literal.negate :: D₂) = true) :
    (D₁ ++ D₂).eval σ = true := by
  obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).mp h₁
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨l, hlJ, rfl⟩ := List.mem_map.mp ht
    have hσl : Literal.eval σ l = true :=
      (Literal.eval_eq_true_iff σ l).mpr ((Term.eval_eq_true_iff σ [l]).mp hte l List.mem_cons_self)
    obtain ⟨u, hu, hue⟩ := (DNF.eval_eq_true_iff σ _).mp h₂
    rcases List.mem_cons.mp hu with rfl | hu
    · have hneg : Literal.eval σ (Std.Sat.Literal.negate l) = true :=
        (Literal.eval_eq_true_iff σ _).mpr
          ((Term.eval_eq_true_iff σ _).mp hue _ (List.mem_map_of_mem hlJ))
      rw [Literal.eval_negate, hσl] at hneg
      cases hneg
    · exact (DNF.eval_eq_true_iff σ _).mpr ⟨u, List.mem_append_right _ hu, hue⟩
  · exact (DNF.eval_eq_true_iff σ _).mpr ⟨t, List.mem_append_left _ ht, hte⟩

/-- Soundness of syntactic `Res(s)` proofs: every derived line evaluates to `true` under any
assignment satisfying `φ`. -/
theorem sound (h : ResSIsProof s φ ls) {σ : V → Bool} (hφ : φ.eval σ = true) {D : DNF V}
    (hD : D ∈ ls) : D.eval σ = true := by
  induction h generalizing D with
  | nil => simp at hD
  | mem _ hc _ ih =>
    refine (List.mem_cons.mp hD).elim (fun h => h ▸ ?_) ih
    obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).mp ((CNF.eval_eq_true_iff σ φ).mp hφ _ hc)
    exact (DNF.eval_eq_true_iff σ _).mpr ⟨[l], List.mem_map.mpr ⟨l, hl, rfl⟩, by simp [hσl]⟩
  | andIntro _ h₁ h₂ _ ih =>
    refine (List.mem_cons.mp hD).elim (fun h => h ▸ ?_) ih
    obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).mp (ih h₁)
    refine (DNF.eval_eq_true_iff σ _).mpr ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · obtain ⟨u, hu, hue⟩ := (DNF.eval_eq_true_iff σ _).mp (ih h₂)
      rcases List.mem_cons.mp hu with rfl | hu
      · refine ⟨t ++ u, List.mem_cons_self, (Term.eval_eq_true_iff σ _).mpr fun l hl => ?_⟩
        exact (List.mem_append.mp hl).elim
          ((Term.eval_eq_true_iff σ t).mp hte l) ((Term.eval_eq_true_iff σ u).mp hue l)
      · exact ⟨u, List.mem_cons_of_mem _ (List.mem_append_right _ hu), hue⟩
    · exact ⟨t, List.mem_cons_of_mem _ (List.mem_append_left _ ht), hte⟩
  | cut _ h₁ h₂ _ ih =>
    exact (List.mem_cons.mp hD).elim (fun h => h ▸ eval_cut (ih h₁) (ih h₂)) ih
  | weakenAdd _ hD' _ ih =>
    refine (List.mem_cons.mp hD).elim (fun h => h ▸ ?_) ih
    obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).mp (ih hD')
    exact (DNF.eval_eq_true_iff σ _).mpr ⟨t, List.mem_cons_of_mem _ ht, hte⟩
  | weakenDrop _ hD' hsub _ ih =>
    refine (List.mem_cons.mp hD).elim (fun h => h ▸ ?_) ih
    obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).mp (ih hD')
    refine (DNF.eval_eq_true_iff σ _).mpr ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨_, List.mem_cons_self, (Term.eval_eq_true_iff σ _).mpr fun l hl =>
        (Term.eval_eq_true_iff σ t).mp hte l (hsub l hl)⟩
    · exact ⟨t, List.mem_cons_of_mem _ ht, hte⟩
  | weakenEquiv _ h₁ heqv ih =>
    refine (List.mem_cons.mp hD).elim (fun h => h ▸ ?_) ih
    obtain ⟨t, ht, hte⟩ := (DNF.eval_eq_true_iff σ _).mp (ih h₁)
    exact (DNF.eval_eq_true_iff σ _).mpr ⟨t, (heqv t).mp ht, hte⟩

/-- Any CNF formula admitting a syntactic `Res(s)` refutation is unsatisfiable. -/
theorem not_satisfiable_of_refutable {N : ℕ} (h : ResSRefutableInSize s φ N) :
    ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ls, hp, hnil, -⟩ := h
  simpa using hp.sound hσ hnil

end ResSIsProof

/-! ### Bounded literal-covering predicates -/

/-- A finite set of literals `L` **covers** a DNF `D` if every term of `D` contains some literal
from `L` [DantchevGalesiMartin2019, §1.4 and §2.1]. -/
@[expose] def DNF.IsCoveringSet (L : Finset (Literal V)) (D : DNF V) : Prop :=
  ∀ t ∈ D, ∃ l ∈ L, l ∈ t

/-- Bounded-cover predicate on DNFs: `D` admits a literal covering set of size `< d`. -/
@[expose] def DNF.HasCoveringBound (d : ℕ) (D : DNF V) : Prop :=
  ∃ L : Finset (Literal V), L.card < d ∧ DNF.IsCoveringSet L D

/-- A finite set of literals `L` **covers** a CNF `Φ` if every clause of `Φ` contains some literal
from `L` [DantchevGalesiMartin2019, §2.1, Lemma 1]. -/
@[expose] def CNF.IsCoveringSet (L : Finset (Literal V)) (Φ : CNF V) : Prop :=
  ∀ c ∈ Φ, ∃ l ∈ L, l ∈ c

/-- Bounded-cover predicate on CNFs: `Φ` admits a literal covering set of size `< d`. -/
@[expose] def CNF.HasCoveringBound (d : ℕ) (Φ : CNF V) : Prop :=
  ∃ L : Finset (Literal V), L.card < d ∧ CNF.IsCoveringSet L Φ

/-- Negating a CNF literal-covering set corresponds to covering the negated DNF. -/
theorem DNF.isCoveringSet_negate_iff [DecidableEq V] {L : Finset (Literal V)} {Φ : CNF V} :
    DNF.IsCoveringSet (L.image Std.Sat.Literal.negate) Φ.negate ↔ CNF.IsCoveringSet L Φ := by
  constructor
  · intro h c hc
    obtain ⟨l', hl', hm⟩ := h c.negate (List.mem_map.mpr ⟨c, hc, rfl⟩)
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨m, hm', heq⟩ := List.mem_map.mp hm
    have hml : m = l := by
      change m.negate = l.negate at heq
      rw [← Cslib.Logic.PL.negate_negate m, heq, Cslib.Logic.PL.negate_negate]
    exact ⟨l, hl, hml ▸ hm'⟩
  · intro h t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    obtain ⟨l, hl, hlc⟩ := h c hc
    exact ⟨Std.Sat.Literal.negate l, Finset.mem_image_of_mem _ hl,
      List.mem_map.mpr ⟨l, hlc, rfl⟩⟩

/-! ### Branching `s`-programs (search DAGs with `s`-CNF records) -/

/-- Unit-aware clause weakening from source record `Φ` to target record `Ψ`: every clause `c ∈ Ψ`
follows from some `c' ∈ Φ` by keeping literals of `c` and dropping literals whose negation is
present as a unit clause in `Φ` (subsuming both forgetting rules in
[DantchevGalesiMartin2019, §2.1, eq. (3)]). -/
@[expose] def CNF.UnitWeakens (Φ Ψ : CNF V) : Prop :=
  ∀ c ∈ Ψ, ∃ c' ∈ Φ, ∀ l ∈ c', l ∈ c ∨ [Std.Sat.Literal.negate l] ∈ Φ

/-- A step out of vertex `u` in a branching `s`-program of `N` vertices for CNF `φ`, with
record `recs u : CNF V` [DantchevGalesiMartin2019, §2.1, eqs. (1)–(3), pp. 6:6–6:7]. -/
inductive SearchStep {N : ℕ} (s : ℕ) (φ : CNF V) (recs : Fin N → CNF V) (u : Fin N) : Type _
  /-- Dead node whose record already contains the empty clause. -/
  | dead (hdead : ([] : Clause V) ∈ recs u) : SearchStep s φ recs u
  /-- Sink node falsifying an initial clause `c ∈ φ` (each literal's negation is a unit clause in
  `recs u`). -/
  | sink (c : Clause V) (hc : c ∈ φ) (hkill : ∀ l ∈ c, [Std.Sat.Literal.negate l] ∈ recs u) :
      SearchStep s φ recs u
  /-- Forgetting/weakening step ([DantchevGalesiMartin2019, §2.1, eq. (3)]) with unit-aware
  clause weakening. -/
  | forget (next : Fin N) (hnext : u < next)
      (hweaken : CNF.UnitWeakens (recs u) (recs next)) : SearchStep s φ recs u
  /-- New `s`-disjunction query `? ⋁_{l ∈ J} l` ([DantchevGalesiMartin2019, §2.1, eq. (1)]):
  `yes` branch adjoins `J`, `no` branch adjoins `[l.negate]` for each `l ∈ J`. -/
  | newQuery (J : Clause V) (hJ : J.length ≤ s) (yes no : Fin N) (hy : u < yes) (hn : u < no)
      (hy_weaken : CNF.UnitWeakens (J :: recs u) (recs yes))
      (hn_weaken : CNF.UnitWeakens (J.map (fun l => [Std.Sat.Literal.negate l]) ++ recs u)
        (recs no)) : SearchStep s φ recs u
  /-- Splitting a recorded clause `J₁ ++ J₂ ∈ recs u` into nonempty parts by querying
  `? ⋁_{l ∈ J₁} l` ([DantchevGalesiMartin2019, §2.1, eq. (2)]). -/
  | splitQuery (J₁ J₂ : Clause V) (hJ₁ : 0 < J₁.length) (hJ₂ : 0 < J₂.length)
      (hmem : (J₁ ++ J₂) ∈ recs u) (yes no : Fin N) (hy : u < yes) (hn : u < no)
      (hy_weaken : CNF.UnitWeakens (J₁ :: recs u) (recs yes))
      (hn_weaken : CNF.UnitWeakens (J₂ :: recs u) (recs no)) : SearchStep s φ recs u

/-- A **branching `s`-program** solving the falsified-clause search problem for CNF `φ`,
represented as an ordered acyclic DAG on `Fin size` with root `0`
[DantchevGalesiMartin2019, §2.1, pp. 6:6–6:7]. -/
structure SearchDAG (s : ℕ) (φ : CNF V) where
  /-- Number of allocated vertices in the DAG. -/
  size : ℕ
  /-- The DAG is nonempty (has root `0`). -/
  size_pos : 0 < size
  /-- The `s`-CNF record at each vertex. -/
  recs : Fin size → CNF V
  /-- The root record is empty (`⊤`). -/
  root_eq : recs ⟨0, size_pos⟩ = []
  /-- Every clause in every record has list length at most `s`. -/
  clause_length_le : ∀ u, ∀ c ∈ recs u, c.length ≤ s
  /-- Transition rule at each vertex. -/
  step : ∀ u : Fin size, SearchStep s φ recs u

/-! ### Negated-literal helpers -/

@[simp] private theorem negate_fst (l : Literal V) :
    (Std.Sat.Literal.negate l).fst = l.fst := by
  cases l with | mk _ b => cases b <;> rfl

@[simp] private theorem negate_snd (l : Literal V) :
    (Std.Sat.Literal.negate l).snd = !l.snd := by
  cases l with | mk _ b => cases b <;> rfl

private theorem negate_ne_self (l : Literal V) : Std.Sat.Literal.negate l ≠ l := by
  intro h
  have := congrArg Prod.snd h
  simp at this

private theorem eq_negate_iff {l m : Literal V} :
    Std.Sat.Literal.negate m = l ↔ m = Std.Sat.Literal.negate l :=
  ⟨fun h => by rw [← h, negate_negate], fun h => by rw [h, negate_negate]⟩

namespace SearchDAG

/-- A literal `l` true under `σ` contradicts the unit clause `[l.negate]` holding under `σ`. -/
private theorem false_of_eval_negate_singleton {σ : V → Bool} {l : Literal V}
    (h1 : Literal.eval σ l = true) (h2 : Clause.eval σ [Std.Sat.Literal.negate l] = true) :
    False := by
  rw [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate, h1] at h2
  cases h2

/-- Unit-aware clause weakening preserves satisfaction under every assignment `σ`. -/
private theorem eval_of_unitWeakens {σ : V → Bool} {Φ Ψ : CNF V} (hΦ : Φ.eval σ = true)
    (hw : CNF.UnitWeakens Φ Ψ) : Ψ.eval σ = true := by
  rw [CNF.eval_eq_true_iff] at hΦ ⊢
  intro c hc
  obtain ⟨c', hc', hsub⟩ := hw c hc
  obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ c').mp (hΦ c' hc')
  refine (hsub l hl).elim (fun hlc => (Clause.eval_eq_true_iff σ c).mpr ⟨l, hlc, hσl⟩)
    fun hneg => (false_of_eval_negate_singleton
      ((Literal.eval_eq_true_iff σ l).mpr hσl) (hΦ _ hneg)).elim

/-- Soundness of branching `s`-programs: if `φ` admits a `SearchDAG s φ`, then `φ` is
unsatisfiable [DantchevGalesiMartin2019, §2.1]. -/
theorem not_satisfiable {s : ℕ} {φ : CNF V} (B : SearchDAG s φ) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have hwalk : ∀ d (u : Fin B.size), B.size - u.val ≤ d → (B.recs u).eval σ = true → False := by
    intro d
    induction d with
    | zero => intro u hd; omega
    | succ d ih =>
      intro u hd hrec
      have hgo : ∀ {Φ : CNF V} {next : Fin B.size}, u < next → Φ.eval σ = true →
          CNF.UnitWeakens Φ (B.recs next) → False := fun {Φ next} hlt hΦ hw =>
        ih next (by have := Fin.lt_def.mp hlt; omega) (eval_of_unitWeakens hΦ hw)
      have hbranch : ∀ {J : Clause V} {next : Fin B.size}, u < next → J.eval σ = true →
          CNF.UnitWeakens (J :: B.recs u) (B.recs next) → False := fun hlt hJ hw =>
        hgo hlt (by rw [CNF.eval_cons, hJ, hrec, Bool.true_and]) hw
      cases B.step u with
      | dead hdead => simpa using (CNF.eval_eq_true_iff σ _).mp hrec [] hdead
      | sink c hc hkill =>
        obtain ⟨l, hl, hσl⟩ :=
          (Clause.eval_eq_true_iff σ c).mp ((CNF.eval_eq_true_iff σ φ).mp hσ c hc)
        exact false_of_eval_negate_singleton ((Literal.eval_eq_true_iff σ l).mpr hσl)
          ((CNF.eval_eq_true_iff σ _).mp hrec _ (hkill l hl))
      | forget _ hnext hw => exact hgo hnext hrec hw
      | newQuery J _ _ _ hy hn hyw hnw =>
        by_cases hJ : J.eval σ = true
        · exact hbranch hy hJ hyw
        · refine hgo hn ?_ hnw
          rw [CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff]
          refine ⟨fun l hl => ?_, hrec⟩
          have hfl : Literal.eval σ l = false := Bool.eq_false_iff.mpr fun ht =>
            hJ ((Clause.eval_eq_true_iff σ J).mpr ⟨l, hl, (Literal.eval_eq_true_iff σ l).mp ht⟩)
          simp [Literal.eval_negate, hfl]
      | splitQuery J₁ J₂ _ _ hmem _ _ hy hn hyw hnw =>
        obtain ⟨l, hl, hσl⟩ :=
          (Clause.eval_eq_true_iff σ _).mp ((CNF.eval_eq_true_iff σ _).mp hrec _ hmem)
        exact (List.mem_append.mp hl).elim
          (fun h1 => hbranch hy ((Clause.eval_eq_true_iff σ J₁).mpr ⟨l, h1, hσl⟩) hyw)
          (fun h2 => hbranch hn ((Clause.eval_eq_true_iff σ J₂).mpr ⟨l, h2, hσl⟩) hnw)
  exact hwalk B.size ⟨0, B.size_pos⟩ le_rfl (by simp [B.root_eq])

/-! ### Restricting a `SearchDAG` by a partial assignment -/

/-- A CNF record `Φ` is **killed** by a partial assignment `ρ` when `[] ∈ Φ.restrictBy ρ`. -/
@[expose] def _root_.Cslib.Logic.PL.CNF.KilledBy (Φ : CNF V) (ρ : V → Option Bool) : Prop :=
  [] ∈ Φ.restrictBy ρ

instance [DecidableEq V] {Φ : CNF V} {ρ : V → Option Bool} : Decidable (CNF.KilledBy Φ ρ) :=
  inferInstanceAs (Decidable ([] ∈ Φ.restrictBy ρ))

/-- If `l` is satisfied by `ρ` and `[l.negate] ∈ Φ`, then `[] ∈ Φ.restrictBy ρ`. -/
private theorem nil_mem_restrictBy_of_negate_unit {Φ : CNF V}
    {ρ : V → Option Bool} {l : Literal V} (hunit : [Std.Sat.Literal.negate l] ∈ Φ)
    (hρ : ρ l.fst = some l.snd) : [] ∈ Φ.restrictBy ρ :=
  CNF.mem_restrictBy.mpr ⟨[Std.Sat.Literal.negate l], hunit,
    fun m hm => by rw [List.mem_singleton.mp hm]; cases hb : l.snd <;> simp [hρ, hb],
    by simp [hρ]⟩

/-- If `l` is unassigned by `ρ` and `[l.negate] ∈ Φ`, then `[l.negate] ∈ Φ.restrictBy ρ`. -/
private theorem negate_unit_mem_restrictBy {Φ : CNF V} {ρ : V → Option Bool}
    {l : Literal V} (hunit : [Std.Sat.Literal.negate l] ∈ Φ) (hρ : ρ l.fst = none) :
    [Std.Sat.Literal.negate l] ∈ Φ.restrictBy ρ :=
  CNF.mem_restrictBy.mpr ⟨[Std.Sat.Literal.negate l], hunit,
    fun m hm => by rw [List.mem_singleton.mp hm]; simp [hρ], by simp [hρ]⟩

/-- Unit-aware weakening commutes with `CNF.restrictBy ρ` whenever the source record is not
killed by `ρ`. -/
private theorem unitWeakens_restrictBy {Φ Ψ : CNF V} {ρ : V → Option Bool}
    (hnot : [] ∉ Φ.restrictBy ρ) (hw : CNF.UnitWeakens Φ Ψ) :
    CNF.UnitWeakens (Φ.restrictBy ρ) (Ψ.restrictBy ρ) := fun _ hc => by
  obtain ⟨d, hd, hnd, rfl⟩ := CNF.mem_restrictBy.mp hc
  obtain ⟨d', hd', hdsub⟩ := hw d hd
  by_cases hsat' : ∀ l ∈ d', ρ l.fst ≠ some l.snd
  · refine ⟨d'.filter fun l => decide (ρ l.fst = none),
      CNF.mem_restrictBy.mpr ⟨d', hd', hsat', rfl⟩, fun l hl => ?_⟩
    obtain ⟨hld', hnone⟩ := List.mem_filter.mp hl
    exact (hdsub l hld').imp (fun hld => List.mem_filter.mpr ⟨hld, hnone⟩)
      fun hlneg => negate_unit_mem_restrictBy hlneg (of_decide_eq_true hnone)
  · push Not at hsat'
    obtain ⟨l, hl, hρl⟩ := hsat'
    exact (hdsub l hl).elim (fun hld => (hnd l hld hρl).elim)
      fun hlneg => (hnot (nil_mem_restrictBy_of_negate_unit hlneg hρl)).elim

/-- Restricting `J :: Φ` when `J` contains a literal satisfied by `ρ` collapses to
`Φ.restrictBy ρ`, turning a branch edge from `J :: Φ` into a `forget` edge from
`Φ.restrictBy ρ`. -/
private theorem unitWeakens_restrictBy_of_sat {Φ Ψ : CNF V} {J : Clause V}
    {ρ : V → Option Bool} (hnot : [] ∉ Φ.restrictBy ρ) (hJ : ∃ l ∈ J, ρ l.fst = some l.snd)
    (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (Φ.restrictBy ρ) (Ψ.restrictBy ρ) := by
  have hdrop : CNF.restrictBy (J :: Φ) ρ = Φ.restrictBy ρ := by
    simp only [CNF.restrictBy]
    rw [List.filter_cons, decide_eq_false (by push Not; exact hJ)]
    rfl
  exact hdrop ▸ unitWeakens_restrictBy (hdrop.symm ▸ hnot) hw

/-- Restricting `J :: Φ` when `J` has no literal satisfied by `ρ`. -/
private theorem restrictBy_cons_of_not_sat (Φ : CNF V) {J : Clause V}
    {ρ : V → Option Bool} (hJ : ∀ l ∈ J, ρ l.fst ≠ some l.snd) :
    CNF.restrictBy (J :: Φ) ρ =
      J.filter (fun l => decide (ρ l.fst = none)) :: Φ.restrictBy ρ := by
  simp only [CNF.restrictBy, List.filter_cons, decide_eq_true hJ, ↓reduceIte, List.map_cons]

/-- Restricting a branch `UnitWeakens (J :: Φ) Ψ` when `J'` is nonempty and `J` is unsatisfied. -/
private theorem unitWeakens_restrictBy_cons {Φ Ψ : CNF V} {J : Clause V}
    {ρ : V → Option Bool} (hnot : [] ∉ Φ.restrictBy ρ) (hJ : ∀ l ∈ J, ρ l.fst ≠ some l.snd)
    (hne : J.filter (fun l => decide (ρ l.fst = none)) ≠ [])
    (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (J.filter (fun l => decide (ρ l.fst = none)) :: Φ.restrictBy ρ)
      (Ψ.restrictBy ρ) := by
  have heq := restrictBy_cons_of_not_sat Φ hJ
  have hnot' : [] ∉ CNF.restrictBy (J :: Φ) ρ := by
    rw [heq]
    exact fun h => (List.mem_cons.mp h).elim (fun h0 => hne h0.symm) hnot
  exact heq ▸ unitWeakens_restrictBy hnot' hw

/-- When the restricted clause `J'` is already in `Φ.restrictBy ρ`, a branch edge from `J :: Φ`
collapses to a `forget` edge from `Φ.restrictBy ρ`. -/
private theorem unitWeakens_restrictBy_of_mem {Φ Ψ : CNF V} {J : Clause V}
    {ρ : V → Option Bool} (hnot : [] ∉ Φ.restrictBy ρ) (hJ : ∀ l ∈ J, ρ l.fst ≠ some l.snd)
    (hmem : J.filter (fun l => decide (ρ l.fst = none)) ∈ Φ.restrictBy ρ)
    (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (Φ.restrictBy ρ) (Ψ.restrictBy ρ) := fun c hc => by
  have hne : J.filter (fun l => decide (ρ l.fst = none)) ≠ [] := fun h0 => hnot (h0 ▸ hmem)
  obtain ⟨c', hc', hsub⟩ := unitWeakens_restrictBy_cons hnot hJ hne hw c hc
  have hdrop : ∀ {x}, x ∈ J.filter (fun l => decide (ρ l.fst = none)) :: Φ.restrictBy ρ →
      x ∈ Φ.restrictBy ρ := fun hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hmem) id
  exact ⟨c', hdrop hc', fun l hl => (hsub l hl).imp_right hdrop⟩

/-- Restricting the negated-unit list `K.map (fun l => [l.negate])` when `K` has no literal
satisfied by `ρ` filters to the unassigned literals of `K`. -/
private theorem restrictBy_map_negate_singleton {K : Clause V}
    {ρ : V → Option Bool} (hK : ∀ l ∈ K, ρ l.fst ≠ some l.snd) :
    CNF.restrictBy (K.map fun l => [Std.Sat.Literal.negate l]) ρ =
      (K.filter fun l => decide (ρ l.fst = none)).map fun l => [Std.Sat.Literal.negate l] := by
  induction K with
  | nil => simp [CNF.restrictBy]
  | cons l rs ihr =>
    have hrs : ∀ m ∈ rs, ρ m.fst ≠ some m.snd := fun m hm => hK m (List.mem_cons_of_mem _ hm)
    simp only [CNF.restrictBy, List.map_cons, List.filter_cons] at ihr ⊢
    rcases hρ : ρ l.fst with _ | b
    · have hf : decide (∀ m ∈ [Std.Sat.Literal.negate l], ρ m.fst ≠ some m.snd) = true :=
        decide_eq_true fun m hm => by rw [List.mem_singleton.mp hm]; simp [hρ]
      simp only [hf, ↓reduceIte, List.map_cons, List.filter_cons, negate_fst, hρ, decide_true,
        List.filter_nil]
      exact congrArg ([Std.Sat.Literal.negate l] :: ·) (ihr hrs)
    · have hb : b = !l.snd := by
        have hne := hρ ▸ hK l List.mem_cons_self
        cases b <;> cases hl : l.snd <;> simp [hl] at hne ⊢
      have hf : decide (∀ m ∈ [Std.Sat.Literal.negate l], ρ m.fst ≠ some m.snd) = false :=
        decide_eq_false (by push Not; exact ⟨_, List.mem_cons_self, by simp [hρ, hb]⟩)
      simp only [hf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, decide_false]
      exact ihr hrs

/-- Restricting one vertex transition of a `SearchDAG` under a partial assignment `ρ`. -/
private def restrictStep [DecidableEq V] {N s : ℕ} {φ : CNF V} {recs : Fin N → CNF V}
    (ρ : V → Option Bool) (u : Fin N) (st : SearchStep s φ recs u) :
    SearchStep s (φ.restrictBy ρ) (fun v => (recs v).restrictBy ρ) u :=
  if hdead : [] ∈ (recs u).restrictBy ρ then .dead hdead
  else match st with
    | .dead h' => absurd (CNF.mem_restrictBy.mpr ⟨[], h', by simp, rfl⟩) hdead
    | .sink c hc hkill =>
      have hnot : ∀ l ∈ c, ρ l.fst ≠ some l.snd := fun l hl hρ =>
        hdead (nil_mem_restrictBy_of_negate_unit (hkill l hl) hρ)
      .sink (c.filter fun l => decide (ρ l.fst = none))
        (CNF.mem_restrictBy.mpr ⟨c, hc, hnot, rfl⟩) fun l hl =>
          let ⟨hlc, hnone⟩ := List.mem_filter.mp hl
          negate_unit_mem_restrictBy (hkill l hlc) (of_decide_eq_true hnone)
    | .forget next hnext hw => .forget next hnext (unitWeakens_restrictBy hdead hw)
    | .newQuery J hJ yes no hy hn hyw hnw =>
      if hJsat : ∃ l ∈ J, ρ l.fst = some l.snd then
        .forget yes hy (unitWeakens_restrictBy_of_sat hdead hJsat hyw)
      else
        have hJ_not : ∀ l ∈ J, ρ l.fst ≠ some l.snd := by push Not at hJsat; exact hJsat
        let J' := J.filter fun l => decide (ρ l.fst = none)
        have hno_eq : CNF.restrictBy (J.map (fun l => [Std.Sat.Literal.negate l]) ++ recs u) ρ =
            J'.map (fun l => [Std.Sat.Literal.negate l]) ++ (recs u).restrictBy ρ := by
          simp only [CNF.restrictBy, List.filter_append, List.map_append]
          exact congrArg (· ++ (recs u).restrictBy ρ) (restrictBy_map_negate_singleton hJ_not)
        have hno_not :
            [] ∉ CNF.restrictBy (J.map (fun l => [Std.Sat.Literal.negate l]) ++ recs u) ρ := by
          rw [hno_eq]
          exact fun h => (List.mem_append.mp h).elim (by simp) hdead
        if hJ'nil : J' = [] then
          .forget no hn (by
            have hdrop : CNF.restrictBy (J.map (fun l => [Std.Sat.Literal.negate l]) ++ recs u) ρ =
                (recs u).restrictBy ρ := by simp [hno_eq, hJ'nil]
            exact hdrop ▸ unitWeakens_restrictBy hno_not hnw)
        else
          .newQuery J' ((List.length_filter_le _ _).trans hJ) yes no hy hn
            (unitWeakens_restrictBy_cons hdead hJ_not hJ'nil hyw)
            (hno_eq ▸ unitWeakens_restrictBy hno_not hnw)
    | .splitQuery J₁ J₂ _ _ hmem yes no hy hn hyw hnw =>
      if h1 : ∃ l ∈ J₁, ρ l.fst = some l.snd then
        .forget yes hy (unitWeakens_restrictBy_of_sat hdead h1 hyw)
      else if h2 : ∃ l ∈ J₂, ρ l.fst = some l.snd then
        .forget no hn (unitWeakens_restrictBy_of_sat hdead h2 hnw)
      else
        have h1n : ∀ l ∈ J₁, ρ l.fst ≠ some l.snd := by push Not at h1; exact h1
        have h2n : ∀ l ∈ J₂, ρ l.fst ≠ some l.snd := by push Not at h2; exact h2
        let J₁' := J₁.filter fun l => decide (ρ l.fst = none)
        let J₂' := J₂.filter fun l => decide (ρ l.fst = none)
        have hmem' : J₁' ++ J₂' ∈ (recs u).restrictBy ρ := by
          simpa [J₁', J₂', List.filter_append] using CNF.mem_restrictBy.mpr ⟨J₁ ++ J₂, hmem,
            fun l hl => (List.mem_append.mp hl).elim (h1n l) (h2n l), rfl⟩
        if h1nil : J₁' = [] then
          .forget no hn (unitWeakens_restrictBy_of_mem hdead h2n (by simpa [h1nil] using hmem') hnw)
        else if h2nil : J₂' = [] then
          .forget yes hy
            (unitWeakens_restrictBy_of_mem hdead h1n (by simpa [h2nil] using hmem') hyw)
        else
          .splitQuery J₁' J₂' (List.length_pos_iff.mpr h1nil) (List.length_pos_iff.mpr h2nil)
            hmem' yes no hy hn (unitWeakens_restrictBy_cons hdead h1n h1nil hyw)
            (unitWeakens_restrictBy_cons hdead h2n h2nil hnw)

/-- Restricting a `SearchDAG s φ` by a partial assignment `ρ : V → Option Bool` yields a
`SearchDAG s (φ.restrictBy ρ)` of the same allocated `size`, converting vertices whose record is
killed by `ρ` (`[] ∈ (B.recs u).restrictBy ρ`) into `dead` vertices and restricting every
surviving vertex's record to `(B.recs u).restrictBy ρ`. -/
def restrictBy [DecidableEq V] {s : ℕ} {φ : CNF V} (B : SearchDAG s φ)
    (ρ : V → Option Bool) : SearchDAG s (φ.restrictBy ρ) where
  size := B.size
  size_pos := B.size_pos
  recs u := (B.recs u).restrictBy ρ
  root_eq := by simp [B.root_eq, CNF.restrictBy]
  clause_length_le u _ hc :=
    let ⟨d, hd, _, hfl⟩ := CNF.mem_restrictBy.mp hc
    hfl ▸ (List.length_filter_le _ _).trans (B.clause_length_le u d hd)
  step u := restrictStep ρ u (B.step u)

@[simp] theorem restrictBy_size [DecidableEq V] {s : ℕ} {φ : CNF V} (B : SearchDAG s φ)
    (ρ : V → Option Bool) : (B.restrictBy ρ).size = B.size := by
  rfl

@[simp] theorem restrictBy_recs [DecidableEq V] {s : ℕ} {φ : CNF V} (B : SearchDAG s φ)
    (ρ : V → Option Bool) (u : Fin (B.restrictBy ρ).size) :
    (B.restrictBy ρ).recs u = (B.recs ⟨u.val, B.restrictBy_size ρ ▸ u.isLt⟩).restrictBy ρ := by
  rfl

/-! ### Size-preserving equivalence between `SearchDAG 1` and `CNF.RefutableInSize` -/

private theorem isProof_drop [DecidableEq V] {φ : CNF V} :
    ∀ (u : ℕ) {ls : List (Clause V)}, φ.IsProof ls → φ.IsProof (ls.drop u)
  | 0, _, h => by simpa using h
  | _ + 1, _, .nil => by simpa using CNF.IsProof.nil
  | u + 1, _, .mem htail _ => by simpa using isProof_drop u htail
  | u + 1, _, .resolvent _ htail _ _ _ _ => by simpa using isProof_drop u htail

private theorem isProof_getElem [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    {u : ℕ} (hu : u < ls.length) (h : φ.IsProof ls) :
    ls[u] ∈ φ ∨ ∃ (j₁ j₂ : Fin ls.length) (v : V), u < j₁.val ∧ u < j₂.val ∧
      (v, true) ∈ ls[j₁.val] ∧ (v, false) ∈ ls[j₂.val] ∧
      ls[u] = ls[j₁.val].resolvent ls[j₂.val] v := by
  have hd : φ.IsProof (ls[u] :: ls.drop (u + 1)) := by
    have := isProof_drop u h
    rwa [List.drop_eq_getElem_cons hu] at this
  generalize heq : ls[u] :: ls.drop (u + 1) = ds at hd
  cases hd with
  | nil => cases heq
  | mem _ hc => exact Or.inl ((List.cons.inj heq).left ▸ hc)
  | @resolvent _ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ =>
    obtain ⟨hhead, rfl⟩ := List.cons.inj heq
    obtain ⟨i₁, hi₁, hc₁⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨i₂, hi₂, hc₂⟩ := List.mem_iff_getElem.mp h₂
    have hj₁ : u + 1 + i₁ < ls.length := by simp only [List.length_drop] at hi₁; omega
    have hj₂ : u + 1 + i₂ < ls.length := by simp only [List.length_drop] at hi₂; omega
    have hc₁' : ls[u + 1 + i₁] = c₁ := by simpa [List.getElem_drop] using hc₁
    have hc₂' : ls[u + 1 + i₂] = c₂ := by simpa [List.getElem_drop] using hc₂
    exact Or.inr ⟨⟨u + 1 + i₁, hj₁⟩, ⟨u + 1 + i₂, hj₂⟩, v,
      by dsimp; omega, by dsimp; omega,
      hc₁'.symm ▸ hv₁, hc₂'.symm ▸ hv₂, by simpa [hc₁', hc₂'] using hhead⟩

/-- Branch weakening for a single premise `c` of a resolution step on variable `v` when querying
`[(v, true)]`: every negated literal `[l.negate]` with `l ∈ c` is either `[(v, !b)]` (if
`l = (v, b)`) or belongs to `parent.map (fun l => [l.negate])`. -/
private theorem unitWeakens_of_resolvent_branch {c parent : Clause V} {v : V} (b : Bool)
    (hsub : ∀ l ∈ c, l ≠ (v, b) → l ∈ parent) :
    CNF.UnitWeakens ([(v, !b)] :: parent.map fun l => [Std.Sat.Literal.negate l])
      (c.map fun l => [Std.Sat.Literal.negate l]) := fun _ hc => by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
  by_cases hlv : l = (v, b)
  · subst hlv
    exact ⟨[(v, !b)], List.mem_cons_self, fun m hm =>
      Or.inl (by rw [List.mem_singleton.mp hm]; cases b <;> simp [Std.Sat.Literal.negate])⟩
  · exact ⟨[Std.Sat.Literal.negate l],
      List.mem_cons_of_mem _ (List.mem_map_of_mem (hsub l hl hlv)),
      fun m hm => Or.inl (List.mem_singleton.mp hm ▸ List.mem_cons_self)⟩

/-- Convert a resolution refutation `ls` (`[] ∈ ls`) into a `SearchDAG 1 φ` of exact vertex count
`ls.length` [DantchevGalesiMartin2019, §2.1]. -/
theorem exists_ofCNFIsProof [DecidableEq V] {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls)
    (hnil : [] ∈ ls) : ∃ B : SearchDAG 1 φ, B.size = ls.length := by
  have hpos : 0 < ls.length := List.length_pos_iff.mpr (List.ne_nil_of_mem hnil)
  let recAt (u : Fin ls.length) : CNF V :=
    if u.val = 0 then [] else ls[u.val].map fun l => [Std.Sat.Literal.negate l]
  have hclause : ∀ u, ∀ c ∈ recAt u, c.length ≤ 1 := fun u c hc => by
    by_cases h0 : u.val = 0
    · simp [recAt, h0] at hc
    · simp only [recAt, h0, ↓reduceIte, List.mem_map] at hc
      obtain ⟨_, -, rfl⟩ := hc
      simp
  have hbuild : ∀ (u : Fin ls.length),
      recAt u = ls[u.val].map (fun l => [Std.Sat.Literal.negate l]) →
      Nonempty (SearchStep 1 φ recAt u) := fun u hrec => by
    rcases isProof_getElem u.isLt h with hc | ⟨j₁, j₂, v, hj₁, hj₂, -, -, hres⟩
    · exact ⟨.sink ls[u.val] hc fun l hl => hrec ▸ List.mem_map_of_mem hl⟩
    · have h0' : j₁.val ≠ 0 := by omega
      have h0'' : j₂.val ≠ 0 := by omega
      have hr₁ : recAt j₁ = ls[j₁.val].map fun l => [Std.Sat.Literal.negate l] := by
        simp [recAt, h0']
      have hr₂ : recAt j₂ = ls[j₂.val].map fun l => [Std.Sat.Literal.negate l] := by
        simp [recAt, h0'']
      have hy_w := unitWeakens_of_resolvent_branch (c := ls[j₂.val]) (parent := ls[u.val]) false
        fun l hl hne => hres ▸ Clause.mem_resolvent.mpr (Or.inr ⟨hl, hne⟩)
      have hn_w := unitWeakens_of_resolvent_branch (c := ls[j₁.val]) (parent := ls[u.val]) true
        fun l hl hne => hres ▸ Clause.mem_resolvent.mpr (Or.inl ⟨hl, hne⟩)
      exact ⟨.newQuery [(v, true)] (by simp) j₂ j₁ (Fin.lt_def.mpr hj₂) (Fin.lt_def.mpr hj₁)
        (by simpa [hrec, hr₂] using hy_w)
        (by simpa [Std.Sat.Literal.negate, hrec, hr₁] using hn_w)⟩
  have hstep : ∀ u : Fin ls.length, Nonempty (SearchStep 1 φ recAt u) := fun u => by
    by_cases h0 : u.val = 0
    · by_cases h0_eq : ls[0] = []
      · exact hbuild u (by simp [recAt, h0, h0_eq])
      · obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hnil
        have hpos_idx : 0 < idx := Nat.pos_of_ne_zero fun hz => h0_eq (hz ▸ hidx_eq)
        exact ⟨.forget ⟨idx, hidx_lt⟩ (Fin.lt_def.mpr (by change u.val < idx; omega)) fun c hc => by
          simp [recAt, hpos_idx.ne', hidx_eq] at hc⟩
    · exact hbuild u (by simp [recAt, h0])
  exact ⟨⟨ls.length, hpos, recAt, by simp [recAt], hclause,
    fun u => Classical.choice (hstep u)⟩, rfl⟩

/-- Any ordinary resolution refutation of `φ` of size at most `N` yields a `SearchDAG 1 φ` of
vertex count at most `N` [DantchevGalesiMartin2019, §2.1]. -/
theorem _root_.Cslib.Logic.PL.CNF.RefutableInSize.exists_searchDAG [DecidableEq V] {φ : CNF V}
    {N : ℕ} (h : φ.RefutableInSize N) : ∃ B : SearchDAG 1 φ, B.size ≤ N := by
  obtain ⟨ls, hproof, hnil, hlen⟩ := h
  obtain ⟨B, hsz⟩ := exists_ofCNFIsProof hproof hnil
  exact ⟨B, hsz ▸ hlen⟩

private def Consistent1CNF (Φ : CNF V) : Prop :=
  [] ∉ Φ ∧ ∀ l : Literal V, [l] ∈ Φ → [Std.Sat.Literal.negate l] ∉ Φ

private theorem consistent1CNF_of_unitWeakens {Φ Ψ : CNF V} (hΦ : Consistent1CNF Φ)
    (hlenΦ : ∀ c ∈ Φ, c.length ≤ 1) (hlenΨ : ∀ c ∈ Ψ, c.length ≤ 1)
    (hw : CNF.UnitWeakens Φ Ψ) : Consistent1CNF Ψ ∧ ∀ c ∈ Ψ, c ∈ Φ := by
  have hsub : ∀ c ∈ Ψ, c ∈ Φ := fun c hc => by
    obtain ⟨c', hc', hcw⟩ := hw c hc
    cases c' with
    | nil => exact (hΦ.left hc').elim
    | cons m tl =>
      obtain rfl : tl = [] := List.length_eq_zero_iff.mp (by simpa using hlenΦ _ hc')
      have hm : m ∈ c :=
        (hcw m List.mem_cons_self).elim id fun hneg => (hΦ.right m hc' hneg).elim
      cases c with
      | nil => cases hm
      | cons k tl₂ =>
        obtain rfl : tl₂ = [] := List.length_eq_zero_iff.mp (by simpa using hlenΨ _ hc)
        exact List.mem_singleton.mp hm ▸ hc'
  exact ⟨⟨fun h => hΦ.left (hsub [] h),
    fun l hl hneg => hΦ.right l (hsub [l] hl) (hsub _ hneg)⟩, hsub⟩

/-- Adjoining a fresh unit clause `[a]` (whose negation `[a.negate]` is absent from `Φ`) preserves
`Consistent1CNF` and width `≤ 1`. -/
private theorem consistent1CNF_cons {Φ : CNF V} (hΦ : Consistent1CNF Φ) {a : Literal V}
    (hnot : [Std.Sat.Literal.negate a] ∉ Φ) : Consistent1CNF ([a] :: Φ) := by
  refine ⟨fun h => (List.mem_cons.mp h).elim (by simp) hΦ.left, fun m hm hmneg => ?_⟩
  rcases List.mem_cons.mp hm with hma | hm
  · obtain rfl : m = a := by simpa using hma
    refine (List.mem_cons.mp hmneg).elim (fun h => negate_ne_self m (by simpa using h)) hnot
  · refine (List.mem_cons.mp hmneg).elim (fun h => ?_) (hΦ.right m hm)
    exact hnot (eq_negate_iff.mp (by simpa using h) ▸ hm)

/-- Resolve two branch clauses `cYes` (falsified under `[l] :: Φ`) and `cNo` (falsified under
`[l.negate] :: Φ`) into a single derived clause falsified under `Φ`, ordering the two premises
once according to the polarity `l.snd`. -/
private theorem exists_resolvent_of_query_branches [DecidableEq V] {φ Φ : CNF V}
    {ls : List (Clause V)} (hproof : φ.IsProof ls) (l : Literal V)
    {cYes cNo : Clause V} (hcYes : cYes ∈ ls) (hcNo : cNo ∈ ls)
    (hYes : ∀ m ∈ cYes, [Std.Sat.Literal.negate m] ∈ [l] :: Φ)
    (hNo : ∀ m ∈ cNo, [Std.Sat.Literal.negate m] ∈ [Std.Sat.Literal.negate l] :: Φ) :
    ∃ ls' : List (Clause V), φ.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧
      (∀ c ∈ ls, c ∈ ls') ∧ ∃ c ∈ ls', ∀ m ∈ c, [Std.Sat.Literal.negate m] ∈ Φ := by
  have hdrop : ∀ {a m : Literal V}, [Std.Sat.Literal.negate m] ∈ [a] :: Φ →
      m ≠ Std.Sat.Literal.negate a → [Std.Sat.Literal.negate m] ∈ Φ := fun hm hne =>
    (List.mem_cons.mp hm).elim (fun h => (hne (eq_negate_iff.mp (by simpa using h))).elim) id
  have hkeep : ∀ {c : Clause V} {a : Literal V},
      (∀ m ∈ c, [Std.Sat.Literal.negate m] ∈ [a] :: Φ) → Std.Sat.Literal.negate a ∉ c →
      ∀ m ∈ c, [Std.Sat.Literal.negate m] ∈ Φ := fun hall hnot m hm =>
    hdrop (hall m hm) fun heq => hnot (heq ▸ hm)
  by_cases hl₁ : Std.Sat.Literal.negate l ∈ cYes
  · by_cases hl₂ : l ∈ cNo
    · have hres : ∀ {cPos cNeg : Clause V}, cPos ∈ ls → cNeg ∈ ls →
          (l.fst, true) ∈ cPos → (l.fst, false) ∈ cNeg →
          (∀ m ∈ cPos, [Std.Sat.Literal.negate m] ∈ [(l.fst, false)] :: Φ) →
          (∀ m ∈ cNeg, [Std.Sat.Literal.negate m] ∈ [(l.fst, true)] :: Φ) →
          ∃ ls', φ.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧ (∀ c ∈ ls, c ∈ ls') ∧
            ∃ c ∈ ls', ∀ m ∈ c, [Std.Sat.Literal.negate m] ∈ Φ :=
        fun {cPos cNeg} hp hn htp hfn hkp hkn => by
          refine ⟨cPos.resolvent cNeg l.fst :: ls, hproof.resolvent l.fst hp hn htp hfn, le_rfl,
            fun _ => List.mem_cons_of_mem _, cPos.resolvent cNeg l.fst, List.mem_cons_self,
            fun m hm => ?_⟩
          rcases Clause.mem_resolvent.mp hm with ⟨hmp, hne⟩ | ⟨hmn, hne⟩
          · exact hdrop (hkp m hmp) (by simpa [Std.Sat.Literal.negate] using hne)
          · exact hdrop (hkn m hmn) (by simpa [Std.Sat.Literal.negate] using hne)
      obtain ⟨v, b⟩ := l
      cases b
      · exact hres hcYes hcNo (by simpa [Std.Sat.Literal.negate] using hl₁) hl₂ hYes
          (by simpa [Std.Sat.Literal.negate] using hNo)
      · exact hres hcNo hcYes hl₂ (by simpa [Std.Sat.Literal.negate] using hl₁)
          (by simpa [Std.Sat.Literal.negate] using hNo) hYes
    · exact ⟨ls, hproof, Nat.le_succ _, fun _ => id, cNo, hcNo,
        hkeep hNo (by rwa [Cslib.Logic.PL.negate_negate])⟩
  · exact ⟨ls, hproof, Nat.le_succ _, fun _ => id, cYes, hcYes, hkeep hYes hl₁⟩

/-- Single backward-induction vertex step for `SearchDAG.toCNFRefutableInSize`. -/
private theorem toCNF_vertex_step [DecidableEq V] {φ : CNF V} (B : SearchDAG 1 φ)
    (u₀ : Fin B.size) {ls : List (Clause V)} (hproof : φ.IsProof ls)
    (hchild : ∀ {v : Fin B.size}, u₀ < v → Consistent1CNF (B.recs v) →
      ∃ c ∈ ls, ∀ l ∈ c, [Std.Sat.Literal.negate l] ∈ B.recs v) :
    ∃ ls' : List (Clause V), φ.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧
      (∀ c ∈ ls, c ∈ ls') ∧ (Consistent1CNF (B.recs u₀) →
        ∃ c ∈ ls', ∀ l ∈ c, [Std.Sat.Literal.negate l] ∈ B.recs u₀) := by
  by_cases hcon : Consistent1CNF (B.recs u₀)
  swap
  · exact ⟨ls, hproof, Nat.le_succ _, fun _ => id, fun h => (hcon h).elim⟩
  have hfollow : ∀ {Φ : CNF V} {v : Fin B.size}, u₀ < v → (∀ c ∈ Φ, c ∈ B.recs u₀) →
      CNF.UnitWeakens Φ (B.recs v) → ∃ c ∈ ls, ∀ m ∈ c, [Std.Sat.Literal.negate m] ∈ B.recs u₀ :=
    fun {Φ _} hlt hsub hw => by
      have hconΦ : Consistent1CNF Φ :=
        ⟨fun h => hcon.left (hsub [] h), fun m hm hn => hcon.right m (hsub _ hm) (hsub _ hn)⟩
      obtain ⟨hcon', hsub'⟩ := consistent1CNF_of_unitWeakens hconΦ
        (fun c hc => B.clause_length_le u₀ c (hsub c hc)) (B.clause_length_le _) hw
      obtain ⟨c, hc, hcl⟩ := hchild hlt hcon'
      exact ⟨c, hc, fun m hm => hsub _ (hsub' _ (hcl m hm))⟩
  have hbranch : ∀ {a : Literal V} {v : Fin B.size}, u₀ < v →
      [Std.Sat.Literal.negate a] ∉ B.recs u₀ → CNF.UnitWeakens ([a] :: B.recs u₀) (B.recs v) →
      ∃ c ∈ ls, ∀ m ∈ c, [Std.Sat.Literal.negate m] ∈ [a] :: B.recs u₀ :=
    fun hlt hnot hw => by
      obtain ⟨hcon', hsub'⟩ := consistent1CNF_of_unitWeakens (consistent1CNF_cons hcon hnot)
        (fun c hc => (List.mem_cons.mp hc).elim (fun h => by simp [h]) (B.clause_length_le u₀ c))
        (B.clause_length_le _) hw
      obtain ⟨c, hc, hcl⟩ := hchild hlt hcon'
      exact ⟨c, hc, fun m hm => hsub' _ (hcl m hm)⟩
  cases B.step u₀ with
  | dead hdead => exact (hcon.left hdead).elim
  | sink c hc hkill =>
    exact ⟨c :: ls, hproof.mem hc, le_rfl, fun _ => List.mem_cons_of_mem _,
      fun _ => ⟨c, List.mem_cons_self, hkill⟩⟩
  | forget _ hnext hw =>
    exact ⟨ls, hproof, Nat.le_succ _, fun _ => id, fun _ => hfollow hnext (fun _ => id) hw⟩
  | newQuery J hJ _ no hy hn hyw hnw =>
    cases J with
    | nil =>
      exact ⟨ls, hproof, Nat.le_succ _, fun _ => id,
        fun _ => hfollow hn (fun _ => id) (by simpa using hnw)⟩
    | cons l tl =>
      obtain rfl : tl = [] := List.length_eq_zero_iff.mp (by simpa using hJ)
      have hnw' : CNF.UnitWeakens ([Std.Sat.Literal.negate l] :: B.recs u₀) (B.recs no) := by
        simpa using hnw
      by_cases hl_in : [l] ∈ B.recs u₀
      · exact ⟨ls, hproof, Nat.le_succ _, fun _ => id, fun _ =>
          hfollow hy (fun _ hc => (List.mem_cons.mp hc).elim (fun h => h ▸ hl_in) id) hyw⟩
      · by_cases hlneg_in : [Std.Sat.Literal.negate l] ∈ B.recs u₀
        · exact ⟨ls, hproof, Nat.le_succ _, fun _ => id, fun _ =>
            hfollow hn (fun _ hc => (List.mem_cons.mp hc).elim (fun h => h ▸ hlneg_in) id) hnw'⟩
        · obtain ⟨c₁, hc₁, hcl₁⟩ := hbranch hy hlneg_in hyw
          obtain ⟨c₂, hc₂, hcl₂⟩ := hbranch hn (by rwa [negate_negate]) hnw'
          obtain ⟨ls', hp', hlen', hsub', hex'⟩ :=
            exists_resolvent_of_query_branches hproof l hc₁ hc₂ hcl₁ hcl₂
          exact ⟨ls', hp', hlen', hsub', fun _ => hex'⟩
  | splitQuery J₁ J₂ hJ₁ hJ₂ hmem =>
    have := B.clause_length_le u₀ _ hmem; rw [List.length_append] at this; omega

/-- Any branching `1`-program (`SearchDAG 1 φ`) converts into a syntactic ordinary resolution
refutation of `φ` with at most `B.size` lines [DantchevGalesiMartin2019, §2.1]. -/
theorem toCNFRefutableInSize [DecidableEq V] {φ : CNF V} (B : SearchDAG 1 φ) :
    φ.RefutableInSize B.size := by
  have hbuild : ∀ d ≤ B.size, ∃ ls : List (Clause V), φ.IsProof ls ∧ ls.length ≤ d ∧
      ∀ u : Fin B.size, B.size - d ≤ u.val → Consistent1CNF (B.recs u) →
        ∃ c ∈ ls, ∀ l ∈ c, [Std.Sat.Literal.negate l] ∈ B.recs u := fun d hd => by
    induction d with
    | zero => exact ⟨[], .nil, le_rfl, fun u hu _ => by omega⟩
    | succ d ih =>
      obtain ⟨ls, hproof, hlen, hmem⟩ := ih (Nat.le_of_succ_le hd)
      let u₀ : Fin B.size := ⟨B.size - (d + 1), by omega⟩
      obtain ⟨ls', hp', hlen', hsub', hu₀⟩ := toCNF_vertex_step B u₀ hproof fun {v} hv =>
        hmem v (by have := Fin.lt_def.mp hv; dsimp only [u₀] at this; omega)
      refine ⟨ls', hp', hlen'.trans (Nat.succ_le_succ hlen), fun u hu hconu => ?_⟩
      by_cases heq : u.val = B.size - (d + 1)
      · obtain rfl : u = u₀ := Fin.ext heq
        exact hu₀ hconu
      · obtain ⟨c, hc, hcl⟩ := hmem u (by omega) hconu
        exact ⟨c, hsub' c hc, hcl⟩
  obtain ⟨ls, hproof, hlen, hmem⟩ := hbuild B.size le_rfl
  obtain ⟨c, hc, hcl⟩ :=
    hmem ⟨0, B.size_pos⟩ (by omega) (by simp [Consistent1CNF, B.root_eq])
  obtain rfl : c = [] := by
    cases c with
    | nil => rfl
    | cons l _ => simpa [B.root_eq] using hcl l List.mem_cons_self
  exact ⟨ls, hproof, hc, hlen⟩

/-- Size-preserving equivalence between ordinary resolution refutations (`CNF.RefutableInSize`)
and branching `1`-programs (`SearchDAG 1 φ`) [DantchevGalesiMartin2019, §2.1]. -/
theorem _root_.Cslib.Logic.PL.CNF.refutableInSize_iff_exists_searchDAG [DecidableEq V]
    {φ : CNF V} {N : ℕ} : φ.RefutableInSize N ↔ ∃ B : SearchDAG 1 φ, B.size ≤ N :=
  ⟨CNF.RefutableInSize.exists_searchDAG,
    fun ⟨B, hB⟩ => let ⟨ls, hp, hnil, hlen⟩ := B.toCNFRefutableInSize;
      ⟨ls, hp, hnil, hlen.trans hB⟩⟩

end SearchDAG

/-! ### Fixed-size syntactic tautology removal on `SearchDAG` -/

/-- A clause is a syntactic tautology if it contains both a literal and its negation. -/
@[expose] def Clause.IsTautology (c : Clause V) : Prop :=
  ∃ l ∈ c, Std.Sat.Literal.negate l ∈ c

instance [DecidableEq V] (c : Clause V) : Decidable (Clause.IsTautology c) :=
  inferInstanceAs (Decidable (∃ l ∈ c, Std.Sat.Literal.negate l ∈ c))

/-- No singleton clause `[l]` is a syntactic tautology. -/
theorem Clause.not_isTautology_singleton (l : Literal V) : ¬ Clause.IsTautology [l] := by
  rintro ⟨m, hm, hneg⟩
  rw [List.mem_singleton] at hm hneg
  exact negate_ne_self l (hm ▸ hneg)

/-- The empty clause `[]` is not a syntactic tautology. -/
theorem Clause.not_isTautology_nil : ¬ Clause.IsTautology ([] : Clause V) := by
  rintro ⟨_, ⟨⟩, -⟩

/-- If `J₁ ++ J₂` is not a tautology, then neither `J₁` nor `J₂` is a tautology. -/
theorem Clause.not_isTautology_append {J₁ J₂ : Clause V}
    (h : ¬ Clause.IsTautology (J₁ ++ J₂)) :
    ¬ Clause.IsTautology J₁ ∧ ¬ Clause.IsTautology J₂ :=
  ⟨fun ⟨l, h1, h2⟩ => h ⟨l, List.mem_append_left _ h1, List.mem_append_left _ h2⟩,
    fun ⟨l, h1, h2⟩ => h ⟨l, List.mem_append_right _ h1, List.mem_append_right _ h2⟩⟩

/-- Drop all syntactically tautological clauses from a CNF record. -/
@[expose] def stripTautRec [DecidableEq V] (Φ : CNF V) : CNF V :=
  Φ.filter fun c => decide (¬ Clause.IsTautology c)

@[simp] private theorem mem_stripTautRec [DecidableEq V] {Φ : CNF V} {c : Clause V} :
    c ∈ stripTautRec Φ ↔ c ∈ Φ ∧ ¬ Clause.IsTautology c := by
  simp [stripTautRec]

private theorem nil_mem_stripTautRec [DecidableEq V] {Φ : CNF V} :
    ([] : Clause V) ∈ stripTautRec Φ ↔ ([] : Clause V) ∈ Φ := by
  simp [Clause.not_isTautology_nil]

private theorem singleton_mem_stripTautRec [DecidableEq V] {Φ : CNF V} {l : Literal V} :
    [l] ∈ stripTautRec Φ ↔ [l] ∈ Φ := by
  simp [Clause.not_isTautology_singleton]

/-- Unit-aware weakening from a tautological clause `c'` to a non-tautological clause `c` factors
through a unit clause `[u] ∈ Φ`. -/
private theorem exists_unit_of_isTautology {Φ : CNF V} {c c' : Clause V}
    (htaut : Clause.IsTautology c') (hc : ¬ Clause.IsTautology c)
    (hsub : ∀ l ∈ c', l ∈ c ∨ [Std.Sat.Literal.negate l] ∈ Φ) :
    ∃ u : Literal V, [u] ∈ Φ ∧ (u ∈ c ∨ [Std.Sat.Literal.negate u] ∈ Φ) := by
  classical
  obtain ⟨w, hw, hwneg⟩ := htaut
  by_cases hwc : w ∈ c
  · have hwnot : Std.Sat.Literal.negate w ∉ c := fun h => hc ⟨w, hwc, h⟩
    refine ⟨w, (hsub _ hwneg).elim (fun h => (hwnot h).elim) fun h => by simpa using h, Or.inl hwc⟩
  · have hwneg_mem : [Std.Sat.Literal.negate w] ∈ Φ :=
      (hsub w hw).elim (fun h => (hwc h).elim) id
    refine ⟨Std.Sat.Literal.negate w, hwneg_mem, ?_⟩
    exact (hsub _ hwneg).imp_right fun h => by simpa using h

/-- `CNF.UnitWeakens` is preserved by `stripTautRec`. -/
private theorem unitWeakens_stripTautRec [DecidableEq V] {Φ Ψ : CNF V}
    (hw : CNF.UnitWeakens Φ Ψ) : CNF.UnitWeakens (stripTautRec Φ) (stripTautRec Ψ) := fun c hc => by
  obtain ⟨hcΨ, hc_nt⟩ := mem_stripTautRec.mp hc
  obtain ⟨c', hc'Φ, hsub⟩ := hw c hcΨ
  by_cases hc't : Clause.IsTautology c'
  · obtain ⟨u, hu_mem, hu_sub⟩ := exists_unit_of_isTautology hc't hc_nt hsub
    exact ⟨[u], singleton_mem_stripTautRec.mpr hu_mem, fun l hl =>
      List.mem_singleton.mp hl ▸ hu_sub.imp_right singleton_mem_stripTautRec.mpr⟩
  · exact ⟨c', mem_stripTautRec.mpr ⟨hc'Φ, hc't⟩, fun l hl =>
      (hsub l hl).imp_right singleton_mem_stripTautRec.mpr⟩

/-- When `J` is tautological, `stripTautRec (J :: Φ) = stripTautRec Φ`, so any branch edge from
`J :: Φ` collapses to a `forget` edge from `stripTautRec Φ`. -/
private theorem unitWeakens_stripTautRec_of_taut [DecidableEq V] {Φ Ψ : CNF V} {J : Clause V}
    (hJt : Clause.IsTautology J) (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (stripTautRec Φ) (stripTautRec Ψ) := by
  have hdrop : stripTautRec (J :: Φ) = stripTautRec Φ := by simp [stripTautRec, hJt]
  exact hdrop ▸ unitWeakens_stripTautRec hw

/-- When `J` is non-tautological, `stripTautRec (J :: Φ) = J :: stripTautRec Φ`. -/
private theorem unitWeakens_stripTautRec_cons [DecidableEq V] {Φ Ψ : CNF V} {J : Clause V}
    (hJt : ¬ Clause.IsTautology J) (hw : CNF.UnitWeakens (J :: Φ) Ψ) :
    CNF.UnitWeakens (J :: stripTautRec Φ) (stripTautRec Ψ) := by
  have heq : stripTautRec (J :: Φ) = J :: stripTautRec Φ := by simp [stripTautRec, hJt]
  exact heq ▸ unitWeakens_stripTautRec hw

/-- In a `splitQuery` whose combined clause `J₁ ++ J₂` contains a complementary pair `w ∈ J₁` and
`w.negate ∈ J₂`, the `no` branch edge from `J₂ :: Φ` weakens to the `newQuery J₁` `no` branch. -/
private theorem unitWeakens_stripTautRec_cross [DecidableEq V] {Φ Ψ : CNF V} {J₁ J₂ : Clause V}
    {w : Literal V} (hw1 : w ∈ J₁) (hw2 : Std.Sat.Literal.negate w ∈ J₂)
    (hw : CNF.UnitWeakens (J₂ :: Φ) Ψ) :
    CNF.UnitWeakens (J₁.map (fun l => [Std.Sat.Literal.negate l]) ++ stripTautRec Φ)
      (stripTautRec Ψ) := fun c hc => by
  obtain ⟨hc_no, hc_nt⟩ := mem_stripTautRec.mp hc
  obtain ⟨c', hc', hsub⟩ := hw c hc_no
  have hto : ∀ {l : Literal V}, [l] ∈ J₂ :: Φ →
      [l] ∈ J₁.map (fun x => [Std.Sat.Literal.negate x]) ++ stripTautRec Φ := fun {l} hl =>
    (List.mem_cons.mp hl).elim
      (fun hJ => by
        have hwl : Std.Sat.Literal.negate w = l := List.mem_singleton.mp (hJ ▸ hw2)
        exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw1, by rw [hwl]⟩))
      (fun hu => List.mem_append_right _ (singleton_mem_stripTautRec.mpr hu))
  by_cases hc't : Clause.IsTautology c'
  · obtain ⟨x, hx_mem, hx_sub⟩ := exists_unit_of_isTautology hc't hc_nt hsub
    exact ⟨[x], hto hx_mem, fun l hl => List.mem_singleton.mp hl ▸ hx_sub.imp_right hto⟩
  · rcases List.mem_cons.mp hc' with rfl | hc'u
    · refine ⟨[Std.Sat.Literal.negate w], List.mem_append_left _ (List.mem_map_of_mem hw1),
        fun l hl => ?_⟩
      rw [List.mem_singleton.mp hl]
      exact (hsub _ hw2).imp_right fun hu => hto (by simpa using hu)
    · exact ⟨c', List.mem_append_right _ (mem_stripTautRec.mpr ⟨hc'u, hc't⟩),
        fun l hl => (hsub l hl).imp_right hto⟩

/-- Removing tautological clauses from every vertex record of a `SearchDAG s φ` yields a valid
`SearchDAG s φ` of the exact same `size` with tautology-free records. -/
noncomputable def SearchDAG.stripTautologies [DecidableEq V] {s : ℕ} {φ : CNF V}
    (B : SearchDAG s φ) : SearchDAG s φ where
  size := B.size
  size_pos := B.size_pos
  recs u := stripTautRec (B.recs u)
  root_eq := by simp [B.root_eq, stripTautRec]
  clause_length_le u c hc := B.clause_length_le u c (mem_stripTautRec.mp hc).left
  step u := match B.step u with
    | .dead hdead => .dead (nil_mem_stripTautRec.mpr hdead)
    | .sink c hc hkill => .sink c hc fun l hl => singleton_mem_stripTautRec.mpr (hkill l hl)
    | .forget next hnext hw => .forget next hnext (unitWeakens_stripTautRec hw)
    | .newQuery J hJ yes no hy hn hyw hnw =>
      if hJt : Clause.IsTautology J then
        .forget yes hy (unitWeakens_stripTautRec_of_taut hJt hyw)
      else
        .newQuery J hJ yes no hy hn (unitWeakens_stripTautRec_cons hJt hyw) (by
          have hno : stripTautRec (J.map (fun l => [Std.Sat.Literal.negate l]) ++ B.recs u) =
              J.map (fun l => [Std.Sat.Literal.negate l]) ++ stripTautRec (B.recs u) := by
            simp only [stripTautRec, List.filter_append]
            refine congrArg (· ++ stripTautRec (B.recs u)) (List.filter_eq_self.mpr fun d hd => ?_)
            obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd
            exact decide_eq_true (Clause.not_isTautology_singleton _)
          exact hno ▸ unitWeakens_stripTautRec hnw)
    | .splitQuery J₁ J₂ hJ₁ hJ₂ hmem yes no hy hn hyw hnw =>
      if hmem_t : Clause.IsTautology (J₁ ++ J₂) then
        if h1 : Clause.IsTautology J₁ then
          .forget yes hy (unitWeakens_stripTautRec_of_taut h1 hyw)
        else if h2 : Clause.IsTautology J₂ then
          .forget no hn (unitWeakens_stripTautRec_of_taut h2 hnw)
        else
          have hex : ∃ w ∈ J₁, Std.Sat.Literal.negate w ∈ J₂ := by
            obtain ⟨w, hw, hwn⟩ := hmem_t
            rcases List.mem_append.mp hw with hw1 | hw2 <;>
              rcases List.mem_append.mp hwn with hn1 | hn2
            · exact (h1 ⟨w, hw1, hn1⟩).elim
            · exact ⟨w, hw1, hn2⟩
            · exact ⟨Std.Sat.Literal.negate w, hn1, by simpa using hw2⟩
            · exact (h2 ⟨w, hw2, hn2⟩).elim
          have hlen1 : J₁.length ≤ s :=
            (Nat.le_add_right _ J₂.length).trans
              (List.length_append ▸ B.clause_length_le u _ hmem)
          .newQuery J₁ hlen1 yes no hy hn (unitWeakens_stripTautRec_cons h1 hyw)
            (unitWeakens_stripTautRec_cross hex.choose_spec.left hex.choose_spec.right hnw)
      else
        let ⟨h1, h2⟩ := Clause.not_isTautology_append hmem_t
        .splitQuery J₁ J₂ hJ₁ hJ₂ (mem_stripTautRec.mpr ⟨hmem, hmem_t⟩) yes no hy hn
          (unitWeakens_stripTautRec_cons h1 hyw) (unitWeakens_stripTautRec_cons h2 hnw)

@[simp] theorem SearchDAG.stripTautologies_size [DecidableEq V] {s : ℕ} {φ : CNF V}
    (B : SearchDAG s φ) : B.stripTautologies.size = B.size := by
  rfl

@[simp] theorem SearchDAG.stripTautologies_recs [DecidableEq V] {s : ℕ} {φ : CNF V}
    (B : SearchDAG s φ) (u : Fin B.stripTautologies.size) :
    B.stripTautologies.recs u =
      stripTautRec (B.recs ⟨u.val, B.stripTautologies_size ▸ u.isLt⟩) := by
  rfl

/-- No record clause in `B.stripTautologies` is a syntactic tautology. -/
theorem SearchDAG.not_isTautology_mem_stripTautologies [DecidableEq V] {s : ℕ} {φ : CNF V}
    (B : SearchDAG s φ) (u : Fin B.stripTautologies.size) {c : Clause V}
    (hc : c ∈ B.stripTautologies.recs u) : ¬ Clause.IsTautology c :=
  (mem_stripTautRec.mp hc).right

end Cslib.Logic.PL
