/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.TermRewriting.TermGraph
import CslibFrontier.Foundations.TermRewriting.Position

/-!
# One-sided matching on shared first-order terms

Starting at the two designated vertices, take the same argument position on
both sides as long as it exists. A function on the pattern side must meet
the same symbol. Every occurrence of a variable must meet the same *term*,
which may be represented by different vertices. Comparing two target terms
requires one more synchronized descent.

This is the path form of [DworkKanellakisMitchell1984], §5. It keeps target
variables rigid, so even a name shared by the pattern and the target requires
no renaming. `Valid.matches_iff` proves the criterion for actual substitution.

## Main definitions

* `TermGraph.Aligned` follows corresponding slots in lockstep.
* `TermGraph.Valid.Matches` asks for one substitution on the pattern alone.

## Main results

* `TermGraph.Valid.term_eq_iff_agree` characterizes syntactic equality by paths.
* `TermGraph.Valid.matches_iff` tests matching by comparing labels and target terms.
* `TermGraph.Valid.matches_iff_homogeneous` proves DKM Lemma 1 for a ground target.

## References

* [*On the Sequential Nature of Unification*][DworkKanellakisMitchell1984], pp. 39–40 and 46–48.
-/

public section

namespace Cslib.TermRewriting.TermGraph

open FirstOrder Relation

variable {S : Type*} [Inhabited S] (G : TermGraph S)

/-- One move to corresponding arguments. -/
@[expose] def Step (p q : ℕ × ℕ) : Prop :=
  p.1 < G.rows.length ∧ p.2 < G.rows.length ∧
    ∃ i < G.arity p.1, i < G.arity p.2 ∧ q = (G.child p.1 i, G.child p.2 i)

/-- On vertices, the least correspondence relation containing the pair `(x, y)`. -/
@[expose] def Aligned (x y u v : ℕ) : Prop :=
  ReflTransGen G.Step (x, y) (u, v)

/-- Equality of labels, including arity. A variable and a constant are distinct. -/
@[expose] def SameHead (x y : ℕ) : Prop :=
  (G.row x).isVar = (G.row y).isVar ∧ (G.row x).name = (G.row y).name ∧ G.arity x = G.arity y

/-- Syntactic comparison by position, with variables treated as rigid names. -/
@[expose] def Agree (x y : ℕ) : Prop :=
  ∀ u < G.rows.length, ∀ v < G.rows.length, G.Aligned x y u v → G.SameHead u v

/-- Match corresponding functions and require a consistent image for each pattern vertex. -/
@[expose] def Consistent : Prop :=
  ∀ x < G.rows.length, ∀ y < G.rows.length, G.Aligned G.lhs G.rhs x y →
    ((G.row x).isVar = false → G.SameHead x y) ∧
      ∀ z < G.rows.length, G.Aligned G.lhs G.rhs x z → G.Agree y z

variable {G} {x y u v : ℕ}

/-- Substitution acts only on the pattern and fixes all but finitely many variables. -/
@[expose] def Valid.Matches (h : G.Valid) : Prop :=
  ∃ σ : S → Term S, Set.Finite {a | σ a ≠ .var a} ∧ (h.term G.lhs).subst σ = h.term G.rhs

/-- Following corresponding arguments visits descendants on each side. -/
theorem Aligned.paths (a : G.Aligned x y u v) :
    ReflTransGen G.Edge x u ∧ ReflTransGen G.Edge y v := by
  constructor
  · exact ReflTransGen.lift Prod.fst (p := G.Edge) (fun _ _ e => by
      obtain ⟨hx, _, i, hi, _, rfl⟩ := e
      exact ⟨hx, i, hi, rfl⟩) _ _ a
  · exact ReflTransGen.lift Prod.snd (p := G.Edge) (fun _ _ e => by
      obtain ⟨_, hy, i, _, hi, rfl⟩ := e
      exact ⟨hy, i, hi, rfl⟩) _ _ a

namespace Valid

omit [Inhabited S] in
private theorem app_eq_iff (m n : ℕ) (f g : S) (a b : ℕ → Term S) :
    Language.Term.func (L := language S) (l := m) f (fun i => a i) =
      .func (l := n) g (fun i => b i) ↔ f = g ∧ m = n ∧ ∀ i < m, a i = b i := by
  constructor
  · intro he
    obtain ⟨rfl, rfl, ht⟩ := Language.Term.func.inj he
    exact ⟨rfl, rfl, fun i hi => congrFun (eq_of_heq ht) ⟨i, hi⟩⟩
  · rintro ⟨rfl, rfl, hab⟩
    exact congrArg (Language.Term.func f) (funext fun i => hab i i.isLt)

variable (h : G.Valid)

private theorem subst_app (hx : x < G.rows.length) (hy : y < G.rows.length)
    (fx : (G.row x).isVar = false) (fy : (G.row y).isVar = false) (σ τ : S → Term S) :
    (h.term x).subst σ = (h.term y).subst τ ↔ G.SameHead x y ∧
      ∀ i < G.arity x, (h.term (G.child x i)).subst σ = (h.term (G.child y i)).subst τ := by
  rw [h.term_eq hx, h.term_eq hy]
  simp only [SameHead, fx, fy, Bool.false_eq_true, ↓reduceIte, Language.Term.subst, true_and]
  exact (app_eq_iff _ _ _ _ (fun i => (h.term (G.child x i)).subst σ)
    (fun i => (h.term (G.child y i)).subst τ)).trans and_assoc.symm

private theorem func_of_slot (h : G.Valid) (hx : x < G.rows.length) {i : ℕ} (hi : i < G.arity x) :
    (G.row x).isVar = false := by
  apply Bool.eq_false_iff.mpr
  intro hv
  rw [h.leaf x hx hv] at hi
  exact Nat.not_lt_zero _ hi

/-- Any two substitutions equating the selected terms equate all aligned subterms. -/
private theorem subst_eq_of_aligned {σ τ : S → Term S}
    (he : (h.term x).subst σ = (h.term y).subst τ) (a : G.Aligned x y u v) :
    (h.term u).subst σ = (h.term v).subst τ := by
  suffices ∀ p, ReflTransGen G.Step (x, y) p →
      (h.term p.1).subst σ = (h.term p.2).subst τ from this (u, v) a
  intro p hp
  induction hp with
  | refl => exact he
  | tail _ e ih =>
    obtain ⟨hx, hy, i, hi, hj, rfl⟩ := e
    exact ((h.subst_app hx hy (h.func_of_slot hx hi) (h.func_of_slot hy hj) σ τ).mp ih).2 i hi

private theorem match_app (hx : x < G.rows.length) (hy : y < G.rows.length)
    (fx : (G.row x).isVar = false) (σ : S → Term S) :
    (h.term x).subst σ = h.term y ↔ G.SameHead x y ∧
      ∀ i < G.arity x, (h.term (G.child x i)).subst σ = h.term (G.child y i) := by
  cases fy : (G.row y).isVar with
  | false => simpa only [subst_var] using h.subst_app hx hy fx fy σ Language.Term.var
  | true =>
    rw [h.term_eq hx, h.term_eq hy]
    simp [fx, fy, SameHead, Language.Term.subst]

-- A single synchronized descent suffices once the substitution is known.
private theorem subst_eq_iff (hx : x < G.rows.length) (hy : y < G.rows.length) (σ : S → Term S) :
    (h.term x).subst σ = h.term y ↔
      ∀ u < G.rows.length, ∀ v < G.rows.length, G.Aligned x y u v →
        if (G.row u).isVar then σ (G.row u).name = h.term v else G.SameHead u v := by
  constructor
  · intro e u hu v hv a
    have eq : (h.term u).subst σ = h.term v := by
      rw [← subst_var (h.term v)]
      exact h.subst_eq_of_aligned (by rwa [subst_var] : (h.term x).subst σ =
        (h.term y).subst Language.Term.var) a
    cases f : (G.row u).isVar
    · exact ((h.match_app hu hv f σ).mp eq).1
    · rwa [h.term_eq hu, ite_eq_left f, Language.Term.subst] at eq
  · induction x, hx using h.induction generalizing y with
    | step x hx ih =>
      intro H
      have head := H x hx y hy .refl
      cases f : (G.row x).isVar with
      | true =>
        rw [h.term_eq hx, ite_eq_left f, Language.Term.subst]
        rwa [ite_eq_left f] at head
      | false =>
        rw [ite_eq_right (by simp [f])] at head
        refine (h.match_app hx hy f σ).mpr ⟨head, fun i hi => ?_⟩
        have hj : i < G.arity y := head.2.2 ▸ hi
        exact ih i hi (h.closed y hy i hj) fun u hu v hv a =>
          H u hu v hv (.head ⟨hx, hy, i, hi, hj, rfl⟩ a)

/-- Two subterms are equal exactly when the labels along all common paths agree. -/
theorem term_eq_iff_agree (hx : x < G.rows.length) (hy : y < G.rows.length) :
    h.term x = h.term y ↔ G.Agree x y := by
  rw [← subst_var (h.term x), h.subst_eq_iff hx hy]
  apply forall_congr' fun u => forall_congr' fun hu => forall_congr' fun v =>
    forall_congr' fun hv => forall_congr' fun _ => ?_
  cases fu : (G.row u).isVar with
  | false => rfl
  | true =>
    rw [h.term_eq hv]
    cases fv : (G.row v).isVar with
    | false => simp [SameHead, fu, fv]
    | true => simp [SameHead, fu, fv, h.leaf u hu fu, h.leaf v hv fv]

/-- The path criterion for matching. The variable test compares unfolded terms,
even when the two target vertices are distinct. -/
theorem matches_iff : h.Matches ↔ G.Consistent := by
  classical
  constructor
  · rintro ⟨σ, _, e⟩ x hx y hy a
    refine ⟨fun fx => ?_, fun z hz b => ?_⟩
    · have head := (h.subst_eq_iff h.left h.right σ).mp e x hx y hy a
      simpa [fx] using head
    · have align (w) (p : G.Aligned G.lhs G.rhs x w) : (h.term x).subst σ = h.term w := by
        rw [← subst_var (h.term w)]
        exact h.subst_eq_of_aligned (by rwa [subst_var] : (h.term G.lhs).subst σ =
          (h.term G.rhs).subst Language.Term.var) p
      exact (h.term_eq_iff_agree hy hz).mp ((align y a).symm.trans (align z b))
  · intro H
    -- Choose a target for each pattern variable encountered, leaving all others fixed.
    let hit (a : S) (y : ℕ) := y < G.rows.length ∧ ∃ x < G.rows.length,
      (G.row x).isVar ∧ (G.row x).name = a ∧ G.Aligned G.lhs G.rhs x y
    let σ (a : S) : Term S := if p : ∃ y, hit a y then h.term p.choose else .var a
    refine ⟨σ, ?_, (h.subst_eq_iff h.left h.right σ).mpr ?_⟩
    · refine ((Set.finite_lt_nat G.rows.length).image fun x => (G.row x).name).subset ?_
      intro a ha
      by_cases p : ∃ y, hit a y
      · obtain ⟨_, _, x, hx, _, e, _⟩ := p
        exact ⟨x, hx, e⟩
      · exact False.elim (ha (dite_eq_right p))
    · intro x hx y hy a
      split
      next fx =>
        have p : ∃ z, hit (G.row x).name z := ⟨y, hy, x, hx, fx, rfl, a⟩
        obtain ⟨hz, w, hw, fw, eq, b⟩ := p.choose_spec
        obtain rfl := h.unique w hw x hx fw fx eq
        unfold σ
        rw [dite_eq_left p]
        exact (h.term_eq_iff_agree hz hy).mpr ((H _ hw _ hz b).2 y hy a)
      next fx => exact (H x hx y hy a).1 (Bool.eq_false_iff.mpr fx)

/-- Lemma 1 of [DworkKanellakisMitchell1984], p. 47. With a ground target, let `R`
be alignment from the selected pair and `S` the equivalence it generates. Matching
holds exactly when propagating `S` to corresponding children gives a homogeneous
relation `T`. The path criterion in `matches_iff` avoids computing all of `S`. -/
theorem matches_iff_homogeneous
    (ground : ∀ z, ReflTransGen G.Edge G.rhs z → (G.row z).isVar = false) :
    h.Matches ↔
      ∀ x < G.rows.length, ∀ y < G.rows.length, EqvGen (G.Aligned G.lhs G.rhs) x y →
        ∀ u < G.rows.length, ∀ v < G.rows.length, G.Aligned x y u v →
          (G.row u).isVar = false → (G.row v).isVar = false → G.SameHead u v := by
  constructor
  · rintro ⟨σ, _, e⟩ x _ y _ s u hu v hv a fu fv
    have fix : (h.term G.rhs).subst σ = h.term G.rhs := by
      rw [h.subst_eq_iff h.right h.right]
      intro i hi j hj r
      rw [ite_eq_right (by simp [ground i r.paths.1])]
      exact (h.term_eq_iff_agree h.right h.right).mp rfl i hi j hj r
    let val i := (h.term i).subst σ
    have same : G.Aligned G.lhs G.rhs ≤ (Setoid.ker val).r :=
      fun _ _ r => h.subst_eq_of_aligned (e.trans fix.symm) r
    have xy : val x = val y := eqvGen_le same x y s
    exact ((h.subst_app hu hv fu fv σ σ).mp (h.subst_eq_of_aligned xy a)).1
  · intro hom
    rw [h.matches_iff]
    intro x hx y hy a
    constructor
    · exact fun fx => hom x hx y hy (.rel _ _ a) x hx y hy .refl fx (ground y a.paths.2)
    · intro z hz b u hu v hv r
      have yz : EqvGen (G.Aligned G.lhs G.rhs) y z :=
        .trans _ x _ (.symm _ _ (.rel _ _ a)) (.rel _ _ b)
      exact hom y hy z hz yz u hu v hv r (ground u (a.paths.2.trans r.paths.1))
        (ground v (b.paths.2.trans r.paths.2))

end Valid
end Cslib.TermRewriting.TermGraph
