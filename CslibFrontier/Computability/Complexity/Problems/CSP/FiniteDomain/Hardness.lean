/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Basic
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Hardness.Core
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Hardness.PPInterp
public import CslibFrontier.Computability.Complexity.Problems.CSP.FiniteDomain.Reduction
import CslibFrontier.Computability.Complexity.Problems.CSP.SelfDualThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

/-!
# Algebraic NP-Hardness for Finite-Domain CSPs via Primitive-Positive Interpretations

This module establishes the four core algebraic hardness theorems for finite-domain exact-arity
CSPs (`Cslib.Complexity.ExactCSPSAT`) in native `Cslib.Complexity.PolyTimeReducible` and
`Cslib.Complexity.NPComplete`:

## Source mapping

1. **Core retractions (`exists_core_retraction`):**
   Formalizes [BartoKrokhinWillard2017], Section 3.2, p. 9 (Theorem 16 and the core paragraph
   immediately following it) and [Bodirsky2026], Section 2.4, Proposition 2.7 (digraph core via
   minimum-image endomorphism; extended to relational structures in Section 17.1, arXiv v3 HTML):
   every constraint language over a finite domain `D` admits an idempotent endomorphism `r : D → D`
   whose range is a core and whose restricted CSP has the exact same satisfiable instances as the
   original language.
2. **Primitive-positive interpretation reductions (`polyTimeReducible_of_ppInterp`):**
   Formalizes [BartoKrokhinWillard2017], Section 3.1, p. 8 (Definition 14 and Theorem 15;
   log-space for nonempty relations in Section 3, p. 7) and [Bodirsky2026], Section 17.2,
   Definition 17.6 and Theorem 19.1 (arXiv v3 HTML) in native multi-tape Turing machine
   `PolyTimeReducible` under `encCSP encSrc encNat` → `encCSP encRel encNat` (also allowing empty
   relations under `[Nonempty Rel]`), factoring through `dim`-block coordinate expansion
   (`polyTimeReducible_to_ppInterpLift`) followed by `polyTimeReducible_of_ppDefEq` from
   `FiniteDomain.Reduction`. `[Nonempty Rel]` supplies the exact-arity reject target.
3. **Subpower-quotient pp-interpretability (`exists_ppInterp_of_hom_sub_pow`):**
   Formalizes [Bodirsky2026], Section 38.2, Theorem 38.10 (arXiv v3 HTML; via Section 17.2,
   Definition 17.6 and Section 21.2, Theorem 22.5, together with [Chen2006CSP], Theorem 3.13,
   arXiv v1, pp. 9–10; cf. [BartoKrokhinWillard2017], Section 4.2, Theorem 32, p. 14 for Inv–Pol):
   a surjective homomorphism from a nonempty invariant subpower `S ⊆ D^dim` whose kernel and
   relation preimages are preserved by all positive-arity polymorphisms induces a `PPInterp` via
   `exists_ppDefEq_of_polymorphisms`. Assumes `hne` (nonempty source relations) matching `PPDefEq`
   without a falsity constant `⊥`.
4. **NP-completeness from a projection quotient on a core (`npComplete_of_proj_quotient_on_core`):**
   Formalizes [BartoKrokhinWillard2017], Section 3.2 (Theorem 17, p. 9), Section 3.4
   (Corollary 20, p. 10), and Section 4.4 (Corollary 42, p. 18), and [Bodirsky2026], Section 17.1
   (Corollary 17.5), Section 17.2 (Theorem 19.1 / Corollary 19.2), Section 38.2 (Theorem 38.10),
   and Section 42.3 (Theorem 42.14 / Corollaries 42.15–42.16), arXiv v3 HTML (reducing from
   `SelfDualThreeSAT.npComplete`, [Chen2006CSP], Lemma 5.2, arXiv v1, p. 18): if a finite
   constraint language has a core endomorphic image whose constant expansion admits a surjective
   subpower quotient onto `Bool` on which every positive-arity polymorphism acts as a projection,
   then `ExactCSPSAT D arity sem` is native `NPComplete`.

## Main results

* `Cslib.Complexity.FinCSP.exists_core_retraction`: existence of an idempotent core retraction
  preserving `ExactCSPSAT`.
* `Cslib.Complexity.FinCSP.polyTimeReducible_of_ppInterp`: primitive-positive interpretations yield
  native polynomial-time reductions.
* `Cslib.Complexity.FinCSP.exists_ppInterp_of_hom_sub_pow`: invariant subpower quotients yield
  primitive-positive interpretations.
* `Cslib.Complexity.FinCSP.npComplete_of_proj_quotient_on_core`: projection quotients on the
  constant expansion of a finite core imply native `NPComplete`.
-/

namespace Cslib.Complexity.FinCSP

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

public section

/-- **Existence of a core retraction** ([BartoKrokhinWillard2017], Section 3.2, p. 9, Theorem 16
and the core paragraph immediately following it; [Bodirsky2026], Section 2.4, Proposition 2.7,
extended to relational structures in Section 17.1, arXiv v3 HTML): every constraint language over a
finite domain `D` admits an idempotent unary polymorphism `r : D → D` whose image is a core and has
the exact same `ExactCSPSAT` decision problem. -/
theorem exists_core_retraction {D : Type*} [Finite D] {Rel : Type}
    (arity : Rel → ℕ) (sem : Rel → List D → Bool) :
    ∃ r : D → D,
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)) ∧
      (∀ x : D, r (r x) = r x) ∧
      IsCore arity (restrictSem sem (Set.range r)) ∧
      ExactCSPSAT (Set.range r) arity (restrictSem sem (Set.range r)) =
        ExactCSPSAT D arity sem := by
  obtain ⟨r, hr, hidem, hcore⟩ := exists_idempotent_core_endomorphism arity sem
  exact ⟨r, hr, hidem, hcore, exactCSPSAT_restrictSem_eq_of_endomorphism arity sem hr⟩

/-- **Primitive-positive interpretation reduction** ([BartoKrokhinWillard2017], Section 3.1,
Definition 14 and Theorem 15, p. 8; [Bodirsky2026], Section 17.2, Definition 17.6 and
Theorem 19.1, arXiv v3 HTML): if a finite source language `(srcArity, srcSem)` over `E` admits an
equality-allowing primitive-positive interpretation `PPInterp` in `(arity, sem)` over `D` with
nonempty target alphabet `[Nonempty Rel]`, then `ExactCSPSAT E srcArity srcSem` is native
polynomial-time many-one reducible to `ExactCSPSAT D arity sem`. -/
theorem polyTimeReducible_of_ppInterp {D E : Type*} {Src Rel : Type}
    [Finite Src] [Nonempty Rel]
    (encSrc : Src ↪ List Bool) (encRel : Rel ↪ List Bool)
    {srcArity : Src → ℕ} {srcSem : Src → List E → Bool}
    {arity : Rel → ℕ} {sem : Rel → List D → Bool}
    (I : PPInterp srcArity srcSem arity sem) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encRel encNat)
      (ExactCSPSAT E srcArity srcSem) (ExactCSPSAT D arity sem) :=
  (polyTimeReducible_to_ppInterpLift encSrc I.dimPos I.dom I.coord I.surj srcArity srcSem).trans <|
    polyTimeReducible_of_ppDefEq (encSilentOption encSrc) encRel
      (ppInterpLiftArity I.dim srcArity) (ppInterpLiftSem I.dom I.coord srcArity srcSem)
      arity sem fun
      | none => (relation_ppInterpLiftSem_none I.dom I.coord srcArity srcSem).symm ▸ I.domDef
      | some r =>
        (relation_ppInterpLiftSem_some I.dom I.coord srcArity srcSem r).symm ▸ I.relDef r

/-- **Subpower-quotient primitive-positive interpretability** ([Bodirsky2026], Section 38.2,
Theorem 38.10, arXiv v3 HTML, via Section 17.2, Definition 17.6 and Section 21.2, Theorem 22.5;
[Chen2006CSP], Theorem 3.13, arXiv v1, pp. 9–10; cf. [BartoKrokhinWillard2017], Section 4.2,
Theorem 32, p. 14): a surjective map `h : S → E` from a nonempty invariant subpower `S ⊆ D^dim`
(`0 < dim`) whose kernel and nonempty source-relation preimages are preserved by all positive-arity
polymorphisms of `(arity, sem)` yields a `PPInterp`. -/
theorem exists_ppInterp_of_hom_sub_pow {D E : Type*} [Finite D] {Src Rel : Type*}
    (srcArity : Src → ℕ) (srcSem : Src → List E → Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {dim : ℕ} (hdim : 0 < dim) (S : Set (Fin dim → D)) (hSne : S.Nonempty)
    (hS : ∀ (k : ℕ), 0 < k → ∀ f : (Fin k → D) → D,
      CSP.HasPolymorphism arity sem f → IsPolymorphism f S)
    (h : S → E) (hsurj : Function.Surjective h)
    (hker : ∀ (k : ℕ) (hk : 0 < k) (f : (Fin k → D) → D)
      (hf : CSP.HasPolymorphism arity sem f) (xs ys : Fin k → S),
      (∀ j : Fin k, h (xs j) = h (ys j)) →
      h (applySubpow f (hS k hk f hf) xs) = h (applySubpow f (hS k hk f hf) ys))
    (hne : ∀ r : Src, (CSP.relation srcArity srcSem r).Nonempty)
    (hrel : ∀ r : Src, ∀ (k : ℕ) (hk : 0 < k) (f : (Fin k → D) → D)
      (hf : CSP.HasPolymorphism arity sem f) (xs : Fin k → Fin (srcArity r) → S),
      (∀ j : Fin k, (fun i : Fin (srcArity r) ↦ h (xs j i)) ∈ CSP.relation srcArity srcSem r) →
      (fun i : Fin (srcArity r) ↦
        h (applySubpow f (hS k hk f hf) (fun j ↦ xs j i))) ∈
          CSP.relation srcArity srcSem r) :
    Nonempty (PPInterp srcArity srcSem arity sem) := by
  obtain ⟨domDef⟩ := exists_ppDefEq_of_polymorphisms arity sem S hSne hS
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨eqDef⟩ := exists_ppDefEq_of_polymorphisms arity sem
    (relPreimage S h {p : Fin 2 → E | p 0 = p 1})
    (nonempty_relPreimage hsurj ⟨fun _ ↦ h ⟨s₀, hs₀⟩, rfl⟩)
    (fun k hk f hf ↦ isPolymorphism_relPreimage (hS k hk f hf) fun xs hxs ↦
      hker k hk f hf (fun j ↦ xs j 0) (fun j ↦ xs j 1) hxs)
  let relDef (r : Src) := Classical.choice <| exists_ppDefEq_of_polymorphisms arity sem
    (relPreimage S h (CSP.relation srcArity srcSem r))
    (nonempty_relPreimage hsurj (hne r))
    (fun k hk f hf ↦ isPolymorphism_relPreimage (hS k hk f hf) (hrel r k hk f hf))
  exact ⟨⟨dim, hdim, S, h, hsurj, domDef, eqDef, relDef⟩⟩

/-- A core with a surjective map `h : S → Bool` from a `dim`-power subset `S` has positive
dimension `0 < dim`, nonempty `S`, and a nonempty relation alphabet `Rel`. -/
private theorem proj_quotient_pos_dim_and_nonempty_rel {D Rel : Type*}
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hcore : IsCore arity sem)
    {dim : ℕ} (S : Set (Fin dim → D)) (h : S → Bool) (hsurj : Function.Surjective h) :
    0 < dim ∧ S.Nonempty ∧ Nonempty Rel := by
  obtain ⟨x, hx⟩ := hsurj true
  obtain ⟨y, hy⟩ := hsurj false
  have hne : x.val ≠ y.val := fun hxy ↦
    Bool.noConfusion (hx.symm.trans ((congrArg h (Subtype.ext hxy)).trans hy))
  have hdim : 0 < dim := by
    by_contra h0
    exact hne (funext fun i ↦ False.elim (h0 (Nat.zero_lt_of_lt i.isLt)))
  refine ⟨hdim, ⟨x.val, x.property⟩, ?_⟩
  by_contra hrel
  have hinj : Function.Injective (fun _ : D ↦ x.val ⟨0, hdim⟩) :=
    (hcore (fun _ ↦ x.val ⟨0, hdim⟩) (fun R ↦ (hrel ⟨R⟩).elim)).1
  exact hne (funext fun _ ↦ hinj rfl)

/-- Transport a projection-quotient witness on the constant expansion of `(arity, sem)` across a
domain equivalence `e : D₁ ≃ D₂` (in particular, from `Set.range r : Type u` to `Fin n : Type`). -/
private theorem proj_quotient_transport {D₁ D₂ Rel : Type*}
    [DecidableEq D₁] [DecidableEq D₂] (e : D₁ ≃ D₂)
    (arity : Rel → ℕ) (sem : Rel → List D₁ → Bool)
    {dim : ℕ} (S : Set (Fin dim → D₁))
    (hS : ∀ (m : ℕ), 0 < m → ∀ f : (Fin m → D₁) → D₁,
      CSP.HasPolymorphism (arityWithConsts arity) (semWithConsts sem) f →
      IsPolymorphism f S)
    (h : S → Bool) (hsurj : Function.Surjective h)
    (hdict : ∀ (m : ℕ) (hm : 0 < m) (f : (Fin m → D₁) → D₁)
      (hf : CSP.HasPolymorphism (arityWithConsts arity) (semWithConsts sem) f),
      ∃ idx : Fin m, ∀ xs : Fin m → S,
        h (applySubpow f (hS m hm f hf) xs) = h (xs idx)) :
    ∃ (S' : Set (Fin dim → D₂))
      (hS' : ∀ (m : ℕ), 0 < m → ∀ f : (Fin m → D₂) → D₂,
        CSP.HasPolymorphism (arityWithConsts arity) (semWithConsts (transportSem e sem)) f →
        IsPolymorphism f S')
      (h' : S' → Bool),
      Function.Surjective h' ∧
      ∀ (m : ℕ) (hm : 0 < m) (f : (Fin m → D₂) → D₂)
        (hf : CSP.HasPolymorphism (arityWithConsts arity)
          (semWithConsts (transportSem e sem)) f),
        ∃ idx : Fin m, ∀ xs : Fin m → S',
          h' (applySubpow f (hS' m hm f hf) xs) = h' (xs idx) := by
  let S' : Set (Fin dim → D₂) := {x | e.symm ∘ x ∈ S}
  have hS' : ∀ (m : ℕ), 0 < m → ∀ f : (Fin m → D₂) → D₂,
      CSP.HasPolymorphism (arityWithConsts arity) (semWithConsts (transportSem e sem)) f →
      IsPolymorphism f S' := by
    intro m hm f hf mat hmat
    have hf₁ := hasPolymorphism_withConsts_of_transportSem e arity sem hf
    have hmem := hS m hm _ hf₁ (fun j ↦ e.symm ∘ mat j) hmat
    simpa only [S', Set.mem_ofPred_eq, Function.comp_def, Equiv.apply_symm_apply] using hmem
  let h' : S' → Bool := fun x ↦ h ⟨e.symm ∘ x.val, x.property⟩
  refine ⟨S', hS', h', fun b ↦ ?_, fun m hm f hf ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj b
    have hx' : e ∘ x.val ∈ S' := by
      simpa only [S', Set.mem_ofPred_eq, Function.comp_def, Equiv.symm_apply_apply] using x.property
    refine ⟨⟨e ∘ x.val, hx'⟩, ?_⟩
    simpa only [h', Function.comp_def, Equiv.symm_apply_apply] using hx
  · have hf₁ := hasPolymorphism_withConsts_of_transportSem e arity sem hf
    obtain ⟨idx, hidx⟩ := hdict m hm _ hf₁
    refine ⟨idx, fun xs ↦ ?_⟩
    have heq : (⟨e.symm ∘ (applySubpow f (hS' m hm f hf) xs).val,
        (applySubpow f (hS' m hm f hf) xs).property⟩ : S) =
        applySubpow (fun x : Fin m → D₁ ↦ e.symm (f (fun j ↦ e (x j))))
          (hS m hm _ hf₁) (fun j ↦ ⟨e.symm ∘ (xs j).val, (xs j).property⟩) := by
      apply Subtype.ext
      funext i
      simp only [applySubpow, Function.comp_apply, Equiv.apply_symm_apply]
    exact (congrArg h heq).trans (hidx (fun j ↦ ⟨e.symm ∘ (xs j).val, (xs j).property⟩))

/-- A projection quotient onto `Bool` on the constant expansion of a finite language yields a
primitive-positive interpretation of `SelfDualThreeSAT`. -/
private theorem ppInterp_selfDualThreeSAT_of_proj_quotient {D Rel : Type*}
    [Finite D] [DecidableEq D]
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    {dim : ℕ} (hdim : 0 < dim) (S : Set (Fin dim → D))
    (hS : ∀ (m : ℕ), 0 < m → ∀ f : (Fin m → D) → D,
      CSP.HasPolymorphism (arityWithConsts arity) (semWithConsts sem) f →
      IsPolymorphism f S)
    (h : S → Bool) (hsurj : Function.Surjective h)
    (hdict : ∀ (m : ℕ) (hm : 0 < m) (f : (Fin m → D) → D)
      (hf : CSP.HasPolymorphism (arityWithConsts arity) (semWithConsts sem) f),
      ∃ idx : Fin m, ∀ xs : Fin m → S,
        h (applySubpow f (hS m hm f hf) xs) = h (xs idx)) :
    Nonempty (PPInterp SelfDualThreeSAT.arity SelfDualThreeSAT.sem
      (arityWithConsts arity) (semWithConsts sem)) := by
  obtain ⟨s₀, _⟩ := hsurj true
  refine exists_ppInterp_of_hom_sub_pow SelfDualThreeSAT.arity SelfDualThreeSAT.sem
    (arityWithConsts arity) (semWithConsts sem) hdim S ⟨s₀.val, s₀.property⟩ hS h hsurj
    (fun m hm f hf xs ys hxy ↦ ?_)
    SelfDualThreeSAT.relation_nonempty
    (fun r m hm f hf xs hxs ↦ ?_)
  · obtain ⟨idx, hidx⟩ := hdict m hm f hf
    rw [hidx xs, hidx ys, hxy idx]
  · obtain ⟨idx, hidx⟩ := hdict m hm f hf
    simpa only [hidx] using hxs idx

/-- **Algebraic NP-completeness from a projection quotient on a core**
([BartoKrokhinWillard2017], Section 3.2, Theorem 17, p. 9; Section 3.4, Corollary 20, p. 10;
Section 4.4, Corollary 42, p. 18; [Bodirsky2026], Section 17.1, Corollary 17.5; Section 17.2,
Theorem 19.1 / Corollary 19.2; Section 38.2, Theorem 38.10; Section 42.3, Theorem 42.14 /
Corollaries 42.15–42.16, arXiv v3 HTML; reducing from `SelfDualThreeSAT.npComplete`,
[Chen2006CSP], Lemma 5.2, arXiv v1, p. 18):
if a fixed finite constraint language over a finite domain `D` has a core endomorphic image whose
constant expansion admits a surjective subpower quotient onto `Bool` on which every positive-arity
polymorphism acts as a projection, then `ExactCSPSAT D arity sem` is native `NPComplete`. -/
theorem npComplete_of_proj_quotient_on_core {D : Type*} [Finite D]
    {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List D → Bool)
    (hproj : ∃ (r : D → D),
      CSP.HasPolymorphism arity sem (fun x : Fin 1 → D ↦ r (x 0)) ∧
      IsCore arity (restrictSem sem (Set.range r)) ∧
      ∃ (dim : ℕ) (S : Set (Fin dim → Set.range r))
        (hS : ∀ (m : ℕ), 0 < m → ∀ f : (Fin m → Set.range r) → Set.range r,
          CSP.HasPolymorphism (arityWithConsts arity)
            (@semWithConsts (Set.range r) Rel (Classical.decEq _)
              (restrictSem sem (Set.range r))) f →
          IsPolymorphism f S)
        (h : S → Bool),
        Function.Surjective h ∧
        ∀ (m : ℕ) (hm : 0 < m) (f : (Fin m → Set.range r) → Set.range r)
          (hf : CSP.HasPolymorphism (arityWithConsts arity)
            (@semWithConsts (Set.range r) Rel (Classical.decEq _)
              (restrictSem sem (Set.range r))) f),
          ∃ idx : Fin m, ∀ xs : Fin m → S,
            h (applySubpow f (hS m hm f hf) xs) = h (xs idx)) :
    NPComplete (encCSP encRel encNat) (ExactCSPSAT D arity sem) := by
  obtain ⟨r, hr, hcore, dim, S, hS, h, hsurj, hdict⟩ := hproj
  obtain ⟨hdim, _, hRel⟩ :=
    proj_quotient_pos_dim_and_nonempty_rel arity (restrictSem sem (Set.range r)) hcore S h hsurj
  have : Nonempty Rel := hRel
  let : Fintype (Set.range r) := Fintype.ofFinite (Set.range r)
  let : DecidableEq (Set.range r) := Classical.decEq _
  let e : Set.range r ≃ Fin (Fintype.card (Set.range r)) := Fintype.equivFin (Set.range r)
  let semFin := transportSem e (restrictSem sem (Set.range r))
  obtain ⟨S', hS', h', hsurj', hdict'⟩ :=
    proj_quotient_transport e arity (restrictSem sem (Set.range r)) S hS h hsurj hdict
  obtain ⟨I⟩ := ppInterp_selfDualThreeSAT_of_proj_quotient arity semFin hdim S' hS' h' hsurj' hdict'
  have hcoreFin : IsCore arity semFin :=
    (isCore_transportSem_iff e arity (restrictSem sem (Set.range r))).mpr hcore
  have hred1 :=
    polyTimeReducible_of_ppInterp SelfDualThreeSAT.encSign
      (encSum encRel (encFinEnum (Fin (Fintype.card (Set.range r))))) I
  have hred2 :=
    polyTimeReducible_core_with_constants encRel
      (encFinEnum (Fin (Fintype.card (Set.range r)))) arity semFin hcoreFin
  have heq : ExactCSPSAT (Fin (Fintype.card (Set.range r))) arity semFin =
      ExactCSPSAT D arity sem :=
    (exactCSPSAT_transportSem e arity (restrictSem sem (Set.range r))).trans
      (exactCSPSAT_restrictSem_eq_of_endomorphism arity sem hr)
  exact ⟨exactCSPSAT_mem_NP encRel arity sem,
    SelfDualThreeSAT.npComplete.2.trans (heq ▸ hred1.trans hred2)⟩

end

end Cslib.Complexity.FinCSP
