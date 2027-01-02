/-
Copyright (c) 2027 Dave Golland. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dave Golland
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ColorRefinement
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RootedTreeGluing
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Abel

/-!
# Tree homomorphism counts and color refinement

## Main results

* `Cslib.ForMathlib.SimpleGraph.treeHomCounts_eq_iff_colorHistogram_eq`: tree homomorphism
  counts characterize indistinguishability by color refinement.

The proof works on the disjoint union of the two targets. Gluing source trees at their roots
multiplies their rooted homomorphism counts, and adding a new root takes the sum over neighbors.
The resulting algebra contains indicators of its color classes, so its evaluation coloring is
equitable. In the other direction an equitable coloring gives color-preserving bijections of
the neighborhoods of like-colored vertices. Transport along the parent edges of a source tree
then preserves the number of homomorphisms with a prescribed root image.

## References

* [Holger Dell, Martin Grohe, and Gaurav Rattan, *Lovász Meets Weisfeiler and Leman*]
  [DellGroheRattan2018], Theorem 1(i) iff (ii) and Section 3.1.
-/

public section

open scoped BigOperators

namespace Cslib.ForMathlib.SimpleGraph

open _root_.SimpleGraph

variable {I W : Type*} {V : I → Type*}

private abbrev RootHom {A B : Type*} (T : SimpleGraph A) (r : A) (G : SimpleGraph B) (v : B) :=
  {f : T →g G // f r = v}

private theorem card_rootHom_source_iso {A A' B : Type*} {T : SimpleGraph A}
    {T' : SimpleGraph A'} (e : T ≃g T') (r : A) (G : SimpleGraph B) (v : B) :
    Nat.card (RootHom T' (e r) G v) = Nat.card (RootHom T r G v) := by
  apply (Nat.card_congr ((RelIso.relHomCongr e (RelIso.refl G.Adj)).subtypeEquiv fun f => ?_)).symm
  change f r = v ↔ f (e.symm (e r)) = v
  rw [RelIso.symm_apply_apply]

/-- The common root and the other vertices, tagged by their original tree. -/
private abbrev RootUnionVertex (r : (i : I) → V i) := Option (Σ j, {x : V j // x ≠ r j})

open scoped Classical in
private noncomputable def rootInjection (r : (i : I) → V i) (i : I) :
    V i ↪ RootUnionVertex r :=
  (Equiv.optionSubtypeNe (r i)).symm.toEmbedding.trans
    ((Function.Embedding.sigmaMk (β := fun j => {x : V j // x ≠ r j}) i).optionMap)

private theorem rootInjection_root (r : (i : I) → V i) (i : I) :
    rootInjection r i (r i) = none := by
  classical
  simp [rootInjection]

private theorem rootInjection_of_ne (r : (i : I) → V i) (i : I) {x : V i} (hx : x ≠ r i) :
    rootInjection r i x = some ⟨i, ⟨x, hx⟩⟩ := by
  classical
  simp [rootInjection, Equiv.optionSubtypeNe_symm_of_ne hx]

private noncomputable def rootUnion (T : (i : I) → SimpleGraph (V i))
    (r : (i : I) → V i) : SimpleGraph (RootUnionVertex r) :=
  ⨆ i, (T i).map (rootInjection r i)

private noncomputable def rootUnionIn (T : (i : I) → SimpleGraph (V i))
    (r : (i : I) → V i) (i : I) : T i →g rootUnion T r where
  toFun := rootInjection r i
  map_rel' h := iSup_adj.mpr ⟨i, (map_adj _ _ _ _).mpr ⟨_, _, h, rfl, rfl⟩⟩

private noncomputable def rootUnionHomEquiv (T : (i : I) → SimpleGraph (V i))
    (r : (i : I) → V i) (G : SimpleGraph W) (v : W) :
    {f : rootUnion T r →g G // f none = v} ≃ ((i : I) → {f : T i →g G // f (r i) = v}) where
  toFun f i := ⟨f.val.comp (rootUnionIn T r i), by
    change f.val (rootInjection r i (r i)) = v
    rw [rootInjection_root, f.property]⟩
  invFun fs := by
    let f : RootUnionVertex r → W
      | none => v
      | some ⟨j, x⟩ => (fs j).val x
    have h (i : I) (x : V i) : f (rootInjection r i x) = (fs i).val x := by
      by_cases hx : x = r i
      · subst x
        rw [rootInjection_root, (fs i).property]
      · rw [rootInjection_of_ne r i hx]
    refine ⟨⟨f, ?_⟩, rfl⟩
    intro a b hab
    rcases iSup_adj.mp hab with ⟨i, hi⟩
    rcases (map_adj (rootInjection r i) (T i) a b).mp hi with ⟨x, y, hxy, rfl, rfl⟩
    rw [h, h]
    exact (fs i).val.map_adj hxy
  left_inv f := by
    apply Subtype.ext
    ext (a | ⟨i, x⟩)
    · exact f.property.symm
    · change f.val (rootInjection r i x.val) = f.val (some ⟨i, x⟩)
      rw [rootInjection_of_ne r i x.property]
  right_inv fs := by
    funext i
    apply Subtype.ext
    ext x
    change (match rootInjection r i x with
      | none => v
      | some ⟨j, y⟩ => (fs j).val y) = (fs i).val x
    by_cases hx : x = r i
    · subst x
      rw [rootInjection_root, (fs i).property]
    · rw [rootInjection_of_ne r i hx]

private theorem rootUnion_isTree (T : (i : I) → SimpleGraph (V i))
    (r : (i : I) → V i) (hT : ∀ i, (T i).IsTree) : (rootUnion T r).IsTree := by
  let p : RootUnionVertex r → RootUnionVertex r
    | none => none
    | some ⟨j, x⟩ => rootInjection r j ((hT j).parent (r j) x)
  let depth : RootUnionVertex r → ℕ
    | none => 0
    | some ⟨j, x⟩ => ((hT j).pathTo (r j) x).length
  have depth_image (i : I) (x : V i) :
      depth (rootInjection r i x) = ((hT i).pathTo (r i) x).length := by
    by_cases hx : x = r i
    · subst x
      simp [rootInjection_root, depth]
    · rw [rootInjection_of_ne r i hx]
  have pd (x) (hx : x ≠ none) : depth (p x) < depth x := by
    rcases x with _ | ⟨i, x⟩
    · exact (hx rfl).elim
    · change depth (rootInjection r i ((hT i).parent (r i) x)) < _
      rw [depth_image]
      exact Nat.lt_of_succ_le ((hT i).length_pathTo_parent (r i) x.property).le
  have p_image (i : I) {x : V i} (hx : x ≠ r i) :
      p (rootInjection r i x) = rootInjection r i ((hT i).parent (r i) x) := by
    rw [rootInjection_of_ne r i hx]
  have image_ne_none (i : I) {x : V i} (hx : x ≠ r i) : rootInjection r i x ≠ none := by
    rw [rootInjection_of_ne r i hx]
    exact Option.some_ne_none _
  have heq : rootUnion T r = parentGraph p := by
    ext a b
    rw [parentGraph_adj_of_rank (r := none) rfl pd]
    constructor
    · intro hab
      rcases iSup_adj.mp hab with ⟨i, hi⟩
      rcases (map_adj (rootInjection r i) (T i) a b).mp hi with ⟨x, y, hxy, rfl, rfl⟩
      rcases ((hT i).adj_iff_parent (r i)).mp hxy with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · exact Or.inl ⟨image_ne_none i hx, p_image i hx⟩
      · exact Or.inr ⟨image_ne_none i hy, p_image i hy⟩
    · have hedge (a) (ha : a ≠ none) : (rootUnion T r).Adj a (p a) := by
        rcases a with _ | ⟨i, x⟩
        · exact (ha rfl).elim
        · change (rootUnion T r).Adj (some ⟨i, x⟩) (rootInjection r i ((hT i).parent (r i) x))
          rw [← rootInjection_of_ne r i x.property]
          exact (rootUnionIn T r i).map_adj ((hT i).adj_parent (r i) x.property)
      rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
      · exact hedge a ha
      · exact (hedge b hb).symm
  rw [heq]
  exact parentGraph_isTree_of_rank rfl pd

private theorem exists_isTree_card_hom_root_eq_prod [Fintype I] [∀ i, Finite (V i)]
    (T : (i : I) → SimpleGraph (V i)) (r : (i : I) → V i) (hT : ∀ i, (T i).IsTree) :
    ∃ (n : ℕ) (S : SimpleGraph (Fin n)) (s : Fin n), S.IsTree ∧
      ∀ (G : SimpleGraph W) (v : W), Nat.card (RootHom S s G v) =
        ∏ i, Nat.card (RootHom (T i) (r i) G v) := by
  classical
  let U := RootUnionVertex r
  let := Fintype.ofFinite U
  let e := Fintype.equivFin U
  let φ := SimpleGraph.Iso.map e (rootUnion T r)
  refine ⟨_, _, φ none, φ.isTree_iff.mp (rootUnion_isTree T r hT), fun G v => ?_⟩
  rw [card_rootHom_source_iso φ, Nat.card_congr (rootUnionHomEquiv T r G v), Nat.card_pi]

section Prepend

variable {A : Type*} (T : SimpleGraph A) (r : A)

private abbrev prependIndex (A : Type*) : Option A ≃ Option (Σ _ : Unit, A) :=
  (Equiv.optionCongr (Equiv.uniqueSigma (fun _ : Unit => A))).symm

private abbrev prepend : SimpleGraph (Option A) :=
  (glueTrees (fun _ : Unit => T) (fun _ => r)).comap (prependIndex A)

private theorem prepend_isTree (hT : T.IsTree) : (prepend T r).IsTree :=
  (SimpleGraph.Iso.comap (prependIndex A) _).isTree_iff.mpr
    (glueTrees_isTree (fun _ : Unit => T) (fun _ => r) (fun _ => hT))

private theorem prepend_some_adj {a b : A} : (prepend T r).Adj (some a) (some b) ↔ T.Adj a b := by
  change (∃ _ : (default : Unit) = default, T.Adj a b) ↔ _
  simp only [exists_true_left]

private def prependIn : T →g prepend T r := ⟨some, fun h => (prepend_some_adj T r).mpr h⟩

private def prependRootHomEquiv (G : SimpleGraph W) (v : W) :
    RootHom (prepend T r) none G v ≃ (Σ u : G.neighborSet v, RootHom T r G u) where
  toFun f := ⟨⟨f.val (some r), by
    change G.Adj v (f.val (some r))
    simpa only [f.property] using f.val.map_adj
      (show (prepend T r).Adj none (some r) from rfl)⟩,
    f.val.comp (prependIn T r), rfl⟩
  invFun := fun ⟨u, f⟩ => ⟨⟨fun a => a.elim v f.val, by
    intro a b h
    rcases a with _ | a <;> rcases b with _ | b
    · exact False.elim h
    · change b = r at h
      change G.Adj v (f.val b)
      rw [h, f.property]
      exact u.property
    · change a = r at h
      change G.Adj (f.val a) v
      rw [h, f.property]
      exact G.adj_symm u.property
    · exact f.val.map_adj ((prepend_some_adj T r).mp h)⟩, rfl⟩
  left_inv f := by
    apply Subtype.ext
    ext (a | a)
    · exact f.property.symm
    · rfl
  right_inv := by
    rintro ⟨⟨u, hu⟩, ⟨f, hf⟩⟩
    cases hf
    rfl

end Prepend

private theorem card_hom_eq_sum (G : SimpleGraph W) [Fintype W]
    {A : Type*} [Finite A] (T : SimpleGraph A) (r : A) :
    Nat.card (T →g G) = ∑ v, Nat.card (RootHom T r G v) := by
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : T →g G => f r))]

private theorem card_rootHom_of_embedding {A B C : Type*} {T : SimpleGraph A}
    {G : SimpleGraph B} {H : SimpleGraph C} (e : G ↪g H)
    (closed : ∀ v w, H.Reachable (e v) w → w ∈ Set.range e)
    (hT : T.IsTree) (r : A) (v : B) :
    Nat.card (RootHom T r H (e v)) = Nat.card (RootHom T r G v) := by
  classical
  have stay (f : RootHom T r H (e v)) (a : A) : f.val a ∈ Set.range e := by
    apply closed v
    simpa only [f.property] using (hT.connected.preconnected r a).map f.val
  let cut (f : RootHom T r H (e v)) (a : A) := (stay f a).choose
  have hcut (f : RootHom T r H (e v)) (a : A) : e (cut f a) = f.val a :=
    (stay f a).choose_spec
  refine Nat.card_congr {
    toFun f := ⟨⟨cut f, fun {a b} hab => e.map_adj_iff.mp (by
      rw [hcut, hcut]
      exact f.val.map_adj hab)⟩, e.injective ((hcut f r).trans f.property)⟩
    invFun f := ⟨e.toHom.comp f.val, congrArg e f.property⟩
    left_inv f := by
      apply Subtype.ext
      ext a
      exact hcut f a
    right_inv f := by
      apply Subtype.ext
      ext a
      exact e.injective (hcut _ a) }

private theorem card_rootHom_sum_inl {A B C : Type*} {T : SimpleGraph A}
    (hT : T.IsTree) (r : A) (G : SimpleGraph B) (H : SimpleGraph C) (v : B) :
    Nat.card (RootHom T r (G ⊕g H) (.inl v)) = Nat.card (RootHom T r G v) := by
  apply card_rootHom_of_embedding Embedding.sumInl _ hT
  rintro v (w | w) hw
  · exact ⟨w, rfl⟩
  · exact (not_reachable_sum_inl_inr _ _ hw).elim

private theorem card_rootHom_sum_inr {A B C : Type*} {T : SimpleGraph A}
    (hT : T.IsTree) (r : A) (G : SimpleGraph B) (H : SimpleGraph C) (v : C) :
    Nat.card (RootHom T r (G ⊕g H) (.inr v)) = Nat.card (RootHom T r H v) := by
  apply card_rootHom_of_embedding Embedding.sumInr _ hT
  rintro v (w | w) hw
  · exact (not_reachable_sum_inl_inr _ _ hw.symm).elim
  · exact ⟨w, rfl⟩

private theorem exists_equitableNeighbors {B C : Type*} (G : SimpleGraph B)
    [G.LocallyFinite] {χ : B → C} (hχ : G.IsEquitable χ) {v w : B} (h : χ v = χ w) :
    ∃ e : G.neighborSet v ≃ G.neighborSet w, ∀ x, χ (e x) = χ x := by
  have hmap (a : B) :
      (Finset.univ : Finset (G.neighborSet a)).val.map (χ ∘ Subtype.val) =
        (G.neighborFinset a).val.map χ := by
    have hn : (Finset.univ : Finset (G.neighborSet a)).map (Function.Embedding.subtype _) =
        G.neighborFinset a := by
      ext b
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.subtype_apply,
        G.mem_neighborFinset]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property, fun hb => ⟨⟨b, hb⟩, rfl⟩⟩
    simpa only [Finset.map_val, Multiset.map_map, Function.comp_def,
      Function.Embedding.subtype_apply] using congrArg (fun s : Finset B => s.val.map χ) hn
  exact Cslib.ForMathlib.Equiv.exists_apply_eq_iff_map_univ_eq.mpr
    ((hmap v).trans ((isEquitable_iff.mp hχ h).trans (hmap w).symm))

private noncomputable def equitableNeighbors {B C : Type*} (G : SimpleGraph B)
    [G.LocallyFinite] {χ : B → C} (hχ : G.IsEquitable χ) {v w : B} (h : χ v = χ w) :
    {e : G.neighborSet v ≃ G.neighborSet w // ∀ x, χ (e x) = χ x} :=
  ⟨(exists_equitableNeighbors G hχ h).choose, (exists_equitableNeighbors G hχ h).choose_spec⟩

private theorem card_rootHom_le_of_equitable {A B C : Type*} [Finite A] [Finite B]
    {T : SimpleGraph A} (hT : T.IsTree) (r : A) {G : SimpleGraph B} [G.LocallyFinite]
    {χ : B → C} (hχ : G.IsEquitable χ) {v w : B} (hvw : χ v = χ w) :
    Nat.card (RootHom T r G v) ≤ Nat.card (RootHom T r G w) := by
  classical
  let rank (a : A) := (hT.pathTo r a).length
  have lower (a : A) (ha : a ≠ r) : rank (hT.parent r a) < rank a :=
    Nat.lt_of_succ_le (hT.length_pathTo_parent r ha).le
  let assign (f : RootHom T r G v) (a : A) : {x : B // χ x = χ (f.val a)} :=
    (measure rank).wf.fix (C := fun a => {x : B // χ x = χ (f.val a)}) (fun a rec =>
      if ha : a = r then ⟨w, by rw [ha, f.property, hvw]⟩
      else
        let p := rec (hT.parent r a) (lower a ha)
        let e := equitableNeighbors G hχ p.property.symm
        let b : G.neighborSet (f.val (hT.parent r a)) :=
          ⟨f.val a, f.val.map_adj (hT.adj_parent r ha).symm⟩
        ⟨(e.val b).val, e.property b⟩) a
  have at_root (f : RootHom T r G v) : (assign f r).val = w := by
    dsimp only [assign]
    rw [WellFounded.fix_eq, dite_eq_left rfl]
  have at_child (f : RootHom T r G v) (a : A) (ha : a ≠ r) :
      assign f a =
        let p := assign f (hT.parent r a)
        let e := equitableNeighbors G hχ p.property.symm
        let b : G.neighborSet (f.val (hT.parent r a)) :=
          ⟨f.val a, f.val.map_adj (hT.adj_parent r ha).symm⟩
        ⟨(e.val b).val, e.property b⟩ := by
    conv_lhs =>
      dsimp only [assign]
      rw [WellFounded.fix_eq, dite_eq_right ha]
  have edge (f : RootHom T r G v) {a : A} (ha : a ≠ r) :
      G.Adj (assign f (hT.parent r a)).val (assign f a).val := by
    rw [at_child f a ha]
    exact ((equitableNeighbors G hχ _).val _).property
  let lift (f : RootHom T r G v) : RootHom T r G w :=
    ⟨⟨fun a => (assign f a).val, fun {a b} hab => by
      rcases (hT.adj_iff_parent r).mp hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact (edge f ha).symm
      · exact edge f hb⟩, at_root f⟩
  have same_in (x x' y y' : B) (hx : x = x') (hy : y = y')
      (h : χ x = χ y) (h' : χ x' = χ y')
      (b : G.neighborSet x) (b' : G.neighborSet x')
      (he : ((equitableNeighbors G hχ h).val b).val =
        ((equitableNeighbors G hχ h').val b').val) : b.val = b'.val := by
    subst x' y'
    exact congrArg Subtype.val ((equitableNeighbors G hχ h).val.injective (Subtype.ext he))
  apply Nat.card_le_card_of_injective lift
  intro f g hfg
  have himg (a : A) : (assign f a).val = (assign g a).val :=
    congrArg (fun k : RootHom T r G w => k.val a) hfg
  apply Subtype.ext
  ext a
  induction a using (measure rank).wf.induction with
  | h a ih =>
    by_cases ha : a = r
    · subst a
      exact f.property.trans g.property.symm
    · have he := himg a
      rw [at_child f a ha, at_child g a ha] at he
      exact same_in _ _ _ _ (ih _ (lower a ha)) (himg (hT.parent r a)) _ _ _ _ he

private noncomputable def profile {B : Type*} (G : SimpleGraph B)
    {n : ℕ} (T : SimpleGraph (Fin n)) (r : Fin n) (v : B) : ℚ :=
  Nat.card (RootHom T r G v)

private def profiles {B : Type*} (G : SimpleGraph B) : Set (B → ℚ) :=
  {f | ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (r : Fin n), T.IsTree ∧ profile G T r = f}

private theorem profiles_mul_mem {B : Type*} (G : SimpleGraph B)
    {f g : B → ℚ} (hf : f ∈ profiles G) (hg : g ∈ profiles G) : f * g ∈ profiles G := by
  obtain ⟨n, T, r, hT, rfl⟩ := hf
  obtain ⟨m, U, s, hU, rfl⟩ := hg
  let Z : Bool → Type
    | true => Fin n
    | false => Fin m
  let R : (b : Bool) → SimpleGraph (Z b)
    | true => T
    | false => U
  let roots : (b : Bool) → Z b
    | true => r
    | false => s
  let (b : Bool) : Finite (Z b) := by cases b <;> exact inferInstanceAs (Finite (Fin _))
  have hR (b : Bool) : (R b).IsTree := by cases b <;> assumption
  obtain ⟨k, S, t, hS, hs⟩ := exists_isTree_card_hom_root_eq_prod (W := B) R roots hR
  refine ⟨k, S, t, hS, funext fun v => ?_⟩
  simp only [profile, Pi.mul_apply, hs G v, Fintype.prod_bool, R, roots, Nat.cast_mul]

private theorem profiles_one_mem {B : Type*} (G : SimpleGraph B) : 1 ∈ profiles G := by
  let T := pathGraph 1
  refine ⟨1, T, 0, isTree_pathGraph_add_one 0, funext fun v => ?_⟩
  have : Nonempty (RootHom T 0 G v) :=
    ⟨⟨⟨fun _ => v, fun h => (h.ne (Subsingleton.elim _ _)).elim⟩, rfl⟩⟩
  have : Subsingleton (RootHom T 0 G v) := ⟨fun f g => by
    apply Subtype.ext
    ext a
    rw [Subsingleton.elim a (0 : Fin 1), f.property, g.property]⟩
  simp only [profile, Nat.card_unique, Nat.cast_one, Pi.one_apply]

private def profileMonoid {B : Type*} (G : SimpleGraph B) : Submonoid (B → ℚ) where
  carrier := profiles G
  one_mem' := profiles_one_mem G
  mul_mem' := profiles_mul_mem G

private def profileAlgebra {B : Type*} (G : SimpleGraph B) : Subalgebra ℚ (B → ℚ) :=
  Algebra.adjoin ℚ (profiles G)

private theorem mem_profileAlgebra {B : Type*} (G : SimpleGraph B) (f : B → ℚ) :
    f ∈ profileAlgebra G ↔ f ∈ Submodule.span ℚ (profiles G) := by
  change f ∈ (Algebra.adjoin ℚ (profiles G)).toSubmodule ↔ _
  rw [Algebra.adjoin_eq_span, ← show (profileMonoid G : Set (B → ℚ)) = profiles G from rfl,
    Submonoid.closure_eq]

private def neighborOperator {B : Type*} (G : SimpleGraph B) [G.LocallyFinite] :
    (B → ℚ) →ₗ[ℚ] (B → ℚ) where
  toFun f v := ∑ u : G.neighborSet v, f u
  map_add' f g := by
    funext v
    exact Finset.sum_add_distrib
  map_smul' c f := by
    funext v
    change (∑ u : G.neighborSet v, c * f u) = c * ∑ u : G.neighborSet v, f u
    rw [Finset.mul_sum]

private theorem neighborOperator_mem {B : Type*} [Finite B] (G : SimpleGraph B) [G.LocallyFinite]
    {f : B → ℚ} (hf : f ∈ profileAlgebra G) : neighborOperator G f ∈ profileAlgebra G := by
  classical
  rw [mem_profileAlgebra] at hf ⊢
  apply (show Submodule.span ℚ (profiles G) ≤
    (Submodule.span ℚ (profiles G)).comap (neighborOperator G) from Submodule.span_le.mpr ?_) hf
  rintro _ ⟨n, T, r, hT, rfl⟩
  apply Submodule.subset_span
  let e := Fintype.equivFin (Option (Fin n))
  let φ := SimpleGraph.Iso.map e (prepend T r)
  refine ⟨_, _, φ none, φ.isTree_iff.mp (prepend_isTree T r hT), funext fun v => ?_⟩
  change (Nat.card (RootHom _ (φ none) G v) : ℚ) =
    ∑ u : G.neighborSet v, (Nat.card (RootHom T r G u) : ℚ)
  rw [card_rootHom_source_iso φ, Nat.card_congr (prependRootHomEquiv T r G v),
    Nat.card_sigma, Nat.cast_sum]

private def evalColor {B : Type*} (S : Subalgebra ℚ (B → ℚ)) (v : B) (f : S) : ℚ := f.val v

private theorem classIndicator_mem {B : Type*} [Finite B] (S : Subalgebra ℚ (B → ℚ))
    [DecidableEq (S → ℚ)] (v : B) :
    (fun x => if evalColor S x = evalColor S v then (1 : ℚ) else 0) ∈ S := by
  classical
  let := Fintype.ofFinite B
  let other := Finset.univ.filter (fun x => evalColor S x ≠ evalColor S v)
  have separate (y : other) : ∃ f : S, f.val v ≠ f.val y := by
    by_contra! h
    exact (Finset.mem_filter.mp y.property).2 (funext h).symm
  choose f hf using separate
  let factor (y : other) : B → ℚ :=
    (f y - algebraMap ℚ (B → ℚ) ((f y).val y)) *
      algebraMap ℚ (B → ℚ) (((f y).val v - (f y).val y)⁻¹)
  have hmem (y : other) : factor y ∈ S :=
    S.mul_mem (S.sub_mem (f y).property (S.algebraMap_mem _)) (S.algebraMap_mem _)
  have he : (fun x => if evalColor S x = evalColor S v then (1 : ℚ) else 0) =
      ∏ y : other, factor y := by
    funext x
    rw [Finset.prod_apply]
    by_cases hx : evalColor S x = evalColor S v
    · rw [ite_eq_left hx]
      symm
      apply Finset.prod_eq_one
      intro y _
      change ((f y).val x - (f y).val y) * ((f y).val v - (f y).val y)⁻¹ = 1
      have hxy : (f y).val x = (f y).val v := congrFun hx (f y)
      rw [hxy, mul_inv_cancel₀ (sub_ne_zero.mpr (hf y))]
    · rw [ite_eq_right hx]
      let i : other := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      symm
      apply Finset.prod_eq_zero (i := i) (Finset.mem_univ _)
      change ((f i).val x - (f i).val x) * ((f i).val v - (f i).val i)⁻¹ = 0
      rw [sub_self, zero_mul]
  rw [he]
  exact S.prod_mem fun y _ => hmem y

private theorem equitable_evalColor {B : Type*} [Finite B] (G : SimpleGraph B)
    [G.LocallyFinite] : G.IsEquitable (evalColor (profileAlgebra G)) := by
  classical
  let S := profileAlgebra G
  let ψ := evalColor S
  change G.IsEquitable ψ
  apply isEquitable_iff_card_filter.mpr
  intro x y hxy c
  by_cases hc : ∃ z, ψ z = c
  · obtain ⟨z, rfl⟩ := hc
    let f (u : B) : ℚ := if ψ u = ψ z then 1 else 0
    have hf : f ∈ S := classIndicator_mem S z
    have he := congrFun hxy ⟨neighborOperator G f, neighborOperator_mem G hf⟩
    have h (u : B) :
        neighborOperator G f u = (((G.neighborFinset u).filter (ψ · = ψ z)).card : ℚ) := by
      change (∑ w : G.neighborSet u, f w) = _
      exact (Finset.sum_subtype (G.neighborFinset u) (G.mem_neighborFinset u) f).symm.trans
        (Finset.sum_boole _ _)
    change neighborOperator G f x = neighborOperator G f y at he
    rw [h, h, Nat.cast_inj] at he
    exact he
  · have h (u : B) : (G.neighborFinset u).filter (ψ · = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun z _ hz => hc ⟨z, hz⟩
    rw [h, h]

section Histogram

variable {B C : Type*} [Fintype B] [Fintype C]

private def leftVertices : Multiset (B ⊕ C) := (Finset.univ : Finset B).val.map Sum.inl

private def rightVertices : Multiset (B ⊕ C) := (Finset.univ : Finset C).val.map Sum.inr

private def sumDifference : ((B ⊕ C) → ℚ) →ₗ[ℚ] ℚ where
  toFun f := (∑ v : B, f (.inl v)) - ∑ w : C, f (.inr w)
  map_add' f g := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    change (∑ v : B, c * f (.inl v)) - (∑ w : C, c * f (.inr w)) = c * _
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]

private theorem sumDifference_profile (G : SimpleGraph B) (H : SimpleGraph C)
    {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree) (r : Fin n) :
    sumDifference (profile (G ⊕g H) T r) =
      (Nat.card (T →g G) : ℚ) - (Nat.card (T →g H) : ℚ) := by
  change (∑ v : B, profile (G ⊕g H) T r (.inl v)) -
    (∑ w : C, profile (G ⊕g H) T r (.inr w)) = _
  rw [card_hom_eq_sum G T r, card_hom_eq_sum H T r, Nat.cast_sum, Nat.cast_sum]
  simp only [profile, card_rootHom_sum_inl hT, card_rootHom_sum_inr hT]

private theorem histogram_evalColor_eq {S : Subalgebra ℚ ((B ⊕ C) → ℚ)}
    (h : ∀ f ∈ S, sumDifference f = 0) :
    leftVertices.map (evalColor S) = rightVertices.map (evalColor S) := by
  classical
  let ψ := evalColor S
  apply Multiset.ext.mpr
  intro c
  simp only [leftVertices, rightVertices, Multiset.map_map, Multiset.count_map,
    Function.comp_apply, ← Finset.filter_val, ← Finset.card_def, eq_comm (a := c)]
  by_cases hc : ∃ z, ψ z = c
  · obtain ⟨z, rfl⟩ := hc
    let f (u : B ⊕ C) : ℚ := if ψ u = ψ z then 1 else 0
    have he := h f (classIndicator_mem S z)
    change (∑ v : B, f (.inl v)) - ∑ w : C, f (.inr w) = 0 at he
    simp only [f, Finset.sum_boole, sub_eq_zero, Nat.cast_inj] at he
    exact he
  · have hl : (Finset.univ : Finset B).filter (fun v => ψ (.inl v) = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun v _ hv => hc ⟨.inl v, hv⟩
    have hr : (Finset.univ : Finset C).filter (fun w => ψ (.inr w) = c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun w _ hw => hc ⟨.inr w, hw⟩
    rw [hl, hr, Finset.card_empty, Finset.card_empty]

/-- Dell–Grohe–Rattan, *Lovász Meets Weisfeiler and Leman* (ICALP 2018), Theorem 1(i) iff
1(ii): finite simple graphs have equal homomorphism counts from every finite tree exactly when
constant-initialized color refinement gives them equal color histograms in every round.
The source uses neighbor-only colors; its round colors and the retained colors here determine
one another on both graphs (see §3.1). The targets may have different orders or be empty. -/
theorem treeHomCounts_eq_iff_colorHistogram_eq
    (G : SimpleGraph B) (H : SimpleGraph C) [G.LocallyFinite] [H.LocallyFinite] :
    (∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree → Nat.card (T →g G) = Nat.card (T →g H)) ↔
      ∀ k, G.colorHistogram (fun _ => ()) k = H.colorHistogram (fun _ => ()) k := by
  classical
  let K := G ⊕g H
  let N := Fintype.card B + Fintype.card C
  let χ := K.refinementColoring (fun _ => ()) N
  have stable_ker : Setoid.ker χ = Setoid.ker (K.stableColoring (fun _ => ())) :=
    ker_stableColoring (by rw [Fintype.card_sum])
  have hl : leftVertices.map χ = G.colorHistogram (fun _ => ()) N := by
    rw [G.colorHistogram_eq]
    simp only [χ, leftVertices, K, Multiset.map_map, Function.comp_def, refinementColoring_sum_inl]
  have hr : rightVertices.map χ = H.colorHistogram (fun _ => ()) N := by
    rw [H.colorHistogram_eq]
    simp only [χ, rightVertices, K, Multiset.map_map, Function.comp_def, refinementColoring_sum_inr]
  rw [forall_colorHistogram_eq_iff, ← hl, ← hr]
  constructor
  · intro hhom
    have hz : ∀ f ∈ profileAlgebra K, sumDifference f = 0 := by
      intro f hf
      apply (show Submodule.span ℚ (profiles K) ≤ (sumDifference (B := B) (C := C)).ker from
        Submodule.span_le.mpr ?_) ((mem_profileAlgebra K f).mp hf)
      rintro _ ⟨n, T, r, hT, rfl⟩
      change sumDifference (profile K T r) = 0
      rw [sumDifference_profile G H hT r, hhom n T hT, sub_self]
    have hle : Setoid.ker (evalColor (profileAlgebra K)) ≤ Setoid.ker χ :=
      ((equitable_evalColor K).ker_le_ker_stableColoring (fun _ _ _ => rfl)).trans
        stable_ker.symm.le
    exact Multiset.map_eq_map_of_ker_le hle (histogram_evalColor_eq hz)
  · intro hhist n T hT
    obtain ⟨r⟩ := hT.connected.nonempty
    let f v := Nat.card (RootHom T r K v)
    have he : K.IsEquitable χ := (isEquitable_congr_ker stable_ker).mpr isEquitable_stableColoring
    have heq : Setoid.ker χ ≤ Setoid.ker f :=
      fun _ _ h => le_antisymm
        (card_rootHom_le_of_equitable hT r he h)
        (card_rootHom_le_of_equitable hT r he h.symm)
    have h := congrArg Multiset.sum (Multiset.map_eq_map_of_ker_le heq hhist)
    rw [card_hom_eq_sum G T r, card_hom_eq_sum H T r]
    simpa only [leftVertices, rightVertices, Multiset.map_map, ← Finset.sum_eq_multiset_sum,
      Function.comp_def, f, K, card_rootHom_sum_inl hT, card_rootHom_sum_inr hT] using h

end Histogram

end Cslib.ForMathlib.SimpleGraph
