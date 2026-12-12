/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CslibFrontier.Foundations.AlgebraicGeometry.AlgebraicSard
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Separation.Regular

/-!
# Diagonal-Monic Common Zeros, Rónyai–Babai–Ganapathy, Milnor–Thom, and Warren Bounds

Multivariate polynomial zero-pattern, real algebraic connected-component, and
strict sign-pattern upper bounds:

* `MvPolynomial.card_commonZeros_diagMonic_le`: tight `D ^ n` common-zero bound for diagonal-monic
  systems `X_j ^ D - r_j` over any field `K`.
* `MvPolynomial.card_zeroPatterns_mvPoly_le`: all-domain polynomial zero-pattern bound
  `≤ (n + m * d).choose n` after Rónyai–Babai–Ganapathy (*J. Amer. Math. Soc.* 2001).
* `MvPolynomial.card_components_mvPolyZero_le`: elementary real algebraic connected-component
  bound `≤ (2 * d + 1) ^ n` after Petrovskii–Oleinik–Milnor–Thom (*Proc. AMS* 1964), via
  Šura-Bura clopen separation and a coercive polynomial penalty reducing to
  `card_commonZeros_diagMonic_le` (using only pure polynomial-induction
  `MvPolynomial.hasStrictFDerivAt_eval`, without Sard).
* `MvPolynomial.card_strictSignPatterns_mvPoly_le` and
  `MvPolynomial.card_strictSignPatterns_mvPoly_closed_le`: zero-log real polynomial
  strict sign-pattern bounds after H. E. Warren (*Trans. AMS* 1968), via regular constant shifts
  (`MvPolynomial.exists_regular_shift`), finite-graph Mayer–Vietoris double-tube wall-splitting,
  and `card_components_mvPolyZero_le`.

## Scope

**REFEREE WATCH:** AI-agent assisted formalization, NOT human peer review; human mathematician
referee review REQUIRED before external citation; internal literature locators not verified
offline.
-/

public section

namespace MvPolynomial

open Finset
open scoped BigOperators

/-! ### Section 1: Diagonal-monic common-zero bound -/

private lemma diagMonic_decomp {K : Type*} [Field K] {n D : ℕ}
    (r : Fin n → MvPolynomial (Fin n) K) (hr : ∀ j, (r j).totalDegree < D)
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : ∀ j : Fin n, X j ^ D - r j ∈ I)
    (W : Submodule K (MvPolynomial (Fin n) K))
    (hW : ∀ α : Fin n →₀ ℕ, (∀ j : Fin n, α j < D) → monomial α (1 : K) ∈ W) :
    ∀ M : ℕ, ∀ f : MvPolynomial (Fin n) K, f.totalDegree ≤ M →
      ∃ q ∈ I, ∃ h ∈ W, f = q + h := by
  classical
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro f hf
    have hmon : ∀ α : Fin n →₀ ℕ, (α.sum fun _ k => k) ≤ M →
        ∃ q ∈ I, ∃ h ∈ W, monomial α (1 : K) = q + h := by
      intro α hα
      by_cases hlt : ∀ j : Fin n, α j < D
      · exact ⟨0, I.zero_mem, monomial α 1, hW α hlt, by simp⟩
      · push Not at hlt
        obtain ⟨j, hj⟩ := hlt
        set β : Fin n →₀ ℕ := α - Finsupp.single j D
        have hβα : β + Finsupp.single j D = α := by
          ext i
          simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hij : j = i
          · subst hij; simp only [ite_true]; omega
          · simp [hij]
        have hsum_add : (β.sum fun _ k => k) + D = α.sum fun _ k => k := by
          have h1 : (β + Finsupp.single j D).sum (fun _ k => k) =
              (β.sum fun _ k => k) + (Finsupp.single j D).sum (fun _ k => k) :=
            Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
          rw [hβα, Finsupp.sum_single_index rfl] at h1
          exact h1.symm
        have hX : monomial α (1 : K) = monomial β (1 : K) * X j ^ D := by
          rw [X_pow_eq_monomial, monomial_mul_monomial, mul_one, hβα]
        have hdeg : (monomial β (1 : K) * r j).totalDegree < M := by
          calc (monomial β (1 : K) * r j).totalDegree
              ≤ (monomial β (1 : K)).totalDegree + (r j).totalDegree :=
                totalDegree_mul _ _
            _ ≤ (β.sum fun _ k => k) + (r j).totalDegree :=
                Nat.add_le_add_right (totalDegree_monomial_le β (1 : K)) _
            _ < (β.sum fun _ k => k) + D := Nat.add_lt_add_left (hr j) _
            _ = α.sum fun _ k => k := hsum_add
            _ ≤ M := hα
        obtain ⟨q', hq', h', hh', hdecomp⟩ :=
          ih _ hdeg (monomial β (1 : K) * r j) le_rfl
        refine ⟨monomial β (1 : K) * (X j ^ D - r j) + q',
          I.add_mem (I.mul_mem_left _ (hI j)) hq', h', hh', ?_⟩
        rw [hX]
        calc monomial β (1 : K) * X j ^ D
            = monomial β (1 : K) * (X j ^ D - r j) + monomial β (1 : K) * r j := by ring
          _ = monomial β (1 : K) * (X j ^ D - r j) + (q' + h') := by rw [hdecomp]
          _ = (monomial β (1 : K) * (X j ^ D - r j) + q') + h' := by ring
    have hsum_mem : ∀ s : Finset (Fin n →₀ ℕ),
        (∀ α ∈ s, (α.sum fun _ k => k) ≤ M) →
        ∃ q ∈ I, ∃ h ∈ W, ∑ α ∈ s, monomial α (f.coeff α) = q + h := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, I.zero_mem, 0, W.zero_mem, by simp⟩
      | @insert a s has ihs =>
        intro hs
        obtain ⟨q₁, hq₁, h₁, hh₁, heq₁⟩ :=
          hmon a (hs a (Finset.mem_insert_self a s))
        obtain ⟨q₂, hq₂, h₂, hh₂, heq₂⟩ :=
          ihs fun α hα => hs α (Finset.mem_insert_of_mem hα)
        have ha_smul : monomial a (f.coeff a) = f.coeff a • monomial a (1 : K) := by
          rw [smul_monomial, smul_eq_mul, mul_one]
        have hq1_smul : f.coeff a • q₁ ∈ I := by
          rw [smul_eq_C_mul]
          exact I.mul_mem_left _ hq₁
        refine ⟨f.coeff a • q₁ + q₂, I.add_mem hq1_smul hq₂,
          f.coeff a • h₁ + h₂, W.add_mem (W.smul_mem _ hh₁) hh₂, ?_⟩
        rw [Finset.sum_insert has, ha_smul, heq₁, heq₂, smul_add]
        abel
    rw [f.as_sum]
    refine hsum_mem f.support fun α hα => ?_
    exact (le_totalDegree hα).trans hf

/-- **1. Tight all-field diagonal-monic common-zero bound** (holds over every field `K`,
finite or infinite, without algebraic-closure or Bézout machinery). -/
theorem card_commonZeros_diagMonic_le {K : Type*} [Field K] {n D : ℕ} (hD : 1 ≤ D)
    (r : Fin n → MvPolynomial (Fin n) K) (hr : ∀ j, (r j).totalDegree < D)
    (Z : Finset (Fin n → K))
    (hZ : ∀ z ∈ Z, ∀ j : Fin n, eval z (X j ^ D - r j) = 0) :
    #Z ≤ D ^ n := by
  classical
  by_cases hZ0 : Z = ∅
  · subst hZ0
    exact (Nat.zero_le 1).trans (Nat.one_le_pow n D hD)
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span (Set.range fun j : Fin n => X j ^ D - r j)
  let bFun : (Fin n → Fin D) → MvPolynomial (Fin n) K :=
    fun f => monomial (Finsupp.equivFunOnFinite.symm fun j => (f j).val) (1 : K)
  let W : Submodule K (MvPolynomial (Fin n) K) := Submodule.span K (Set.range bFun)
  have hI_mem : ∀ j : Fin n, X j ^ D - r j ∈ I := fun j => Ideal.subset_span ⟨j, rfl⟩
  have hW_mem : ∀ α : Fin n →₀ ℕ, (∀ j : Fin n, α j < D) → monomial α (1 : K) ∈ W := by
    intro α hα
    refine Submodule.subset_span ⟨fun j => ⟨α j, hα j⟩, ?_⟩
    simp only [bFun]
    congr 1
    ext j
    simp
  have hI_vanish : ∀ q ∈ I, ∀ z ∈ Z, eval z q = 0 := by
    intro q hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨j, rfl⟩ z hz
      exact hZ z hz j
    · intro z _
      simp
    · intro x y _ _ hx hy z hz
      rw [map_add, hx z hz, hy z hz, add_zero]
    · intro a x _ hx z hz
      rw [smul_eq_mul, map_mul, hx z hz, mul_zero]
  have hcoord : ∀ z w : Fin n → K, z ≠ w → ∃ j : Fin n, z j ≠ w j := by
    intro z w hne
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  have hlagrange : ∀ z ∈ Z, ∃ h ∈ W, ∀ u ∈ Z, eval u h = if u = z then 1 else 0 := by
    intro z hz
    let p : MvPolynomial (Fin n) K :=
      ∏ w ∈ Z.erase z,
        if hne : z ≠ w then
          let j := (hcoord z w hne).choose
          C ((z j - w j)⁻¹) * (X j - C (w j))
        else 1
    obtain ⟨q, hq, h, hh, hp⟩ :=
      diagMonic_decomp r hr I hI_mem W hW_mem p.totalDegree p le_rfl
    refine ⟨h, hh, fun u hu => ?_⟩
    have heval : eval u h = eval u p := by
      have := congrArg (eval u) hp
      rw [map_add, hI_vanish q hq u hu, zero_add] at this
      exact this.symm
    rw [heval]
    by_cases huz : u = z
    · subst huz
      rw [ite_eq_left rfl, map_prod]
      refine Finset.prod_eq_one fun w hw => ?_
      have hne : u ≠ w := (Finset.ne_of_mem_erase hw).symm
      rw [dite_eq_left hne, map_mul, eval_C, map_sub, eval_X, eval_C]
      have hdiff : u (hcoord u w hne).choose - w (hcoord u w hne).choose ≠ 0 :=
        sub_ne_zero.mpr (hcoord u w hne).choose_spec
      exact inv_mul_cancel₀ hdiff
    · rw [ite_eq_right huz, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨huz, hu⟩) ?_
      have hne : z ≠ u := Ne.symm huz
      rw [dite_eq_left hne, map_mul, eval_C, map_sub, eval_X, eval_C, sub_self, mul_zero]
  let hfun : {z // z ∈ Z} → W := fun z => ⟨(hlagrange z.val z.property).choose,
    (hlagrange z.val z.property).choose_spec.1⟩
  have hfun_eval : ∀ z : {z // z ∈ Z}, ∀ u ∈ Z,
      eval u (hfun z).val = if u = z.val then 1 else 0 :=
    fun z => (hlagrange z.val z.property).choose_spec.2
  have hli : LinearIndependent K hfun := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hval : (∑ z : {z // z ∈ Z}, c z • (hfun z).val) = 0 := by
      have := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this
    have hev := congrArg (eval u.val) hval
    rw [map_sum, map_zero] at hev
    have hterm : ∀ z : {z // z ∈ Z},
        eval u.val (c z • (hfun z).val) = if z = u then c z else 0 := by
      intro z
      rw [smul_eq_C_mul, map_mul, eval_C, hfun_eval z u.val u.property]
      by_cases hzu : z = u
      · subst hzu; simp
      · have hne : u.val ≠ z.val := fun h => hzu (Subtype.ext h.symm)
        simp [hzu, hne]
    simp_rw [hterm] at hev
    simpa using hev
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range bFun)
  have hfinrank : Module.finrank K W ≤ Fintype.card (Fin n → Fin D) :=
    (finrank_span_le_card (Set.range bFun)).trans (by
      rw [Set.toFinset_range]
      exact Finset.card_image_le)
  calc #Z = Fintype.card {z // z ∈ Z} := (Fintype.card_coe Z).symm
    _ ≤ Module.finrank K W := hli.fintype_card_le_finrank
    _ ≤ Fintype.card (Fin n → Fin D) := hfinrank
    _ = D ^ n := by simp

/-! ### Section 2: Rónyai–Babai–Ganapathy all-domain zero-pattern bound -/

private lemma card_boundedSum_le (n M : ℕ) :
    Fintype.card {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} ≤ (n + M).choose n := by
  classical
  let Φ : {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} → Sym (Option (Fin n)) M :=
    fun α =>
      ⟨(∑ j : Fin n, Multiset.replicate (α.val j).val (some j)) +
          Multiset.replicate (M - ∑ j : Fin n, (α.val j).val) none, by
        simp only [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
        exact Nat.add_sub_of_le α.property⟩
  have hΦ_inj : Function.Injective Φ := by
    intro α β hEq
    have hval : (Φ α : Multiset (Option (Fin n))) = (Φ β : Multiset (Option (Fin n))) :=
      congrArg Subtype.val hEq
    refine Subtype.ext (funext fun j => Fin.ext ?_)
    have hcnt := congrArg (Multiset.count (some j)) hval
    simpa [Φ, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate] using hcnt
  calc Fintype.card {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M}
      ≤ Fintype.card (Sym (Option (Fin n)) M) := Fintype.card_le_of_injective Φ hΦ_inj
    _ = (Fintype.card (Option (Fin n)) + M - 1).choose M := Sym.card_sym_eq_choose M
    _ = (n + M).choose n := by
        simp only [Fintype.card_option, Fintype.card_fin, add_right_comm, Nat.add_sub_cancel]
        exact Nat.choose_symm_add.symm

private lemma card_zeroPatterns_mvPoly_field_le {F : Type*} [Field F] {n m d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) F) (hd : ∀ i, (P i).totalDegree ≤ d)
    (𝒮 : Finset (Finset (Fin m)))
    (h𝒮 : ∀ S ∈ 𝒮, ∃ x : Fin n → F, ∀ i : Fin m, i ∈ S ↔ eval x (P i) = 0) :
    #𝒮 ≤ (n + m * d).choose n := by
  classical
  let M : ℕ := m * d
  let bFun : {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} → MvPolynomial (Fin n) F :=
    fun α => monomial (Finsupp.equivFunOnFinite.symm fun j => (α.val j).val) (1 : F)
  let V : Submodule F (MvPolynomial (Fin n) F) := Submodule.span F (Set.range bFun)
  have hmem_V : ∀ g : MvPolynomial (Fin n) F, g.totalDegree ≤ M → g ∈ V := by
    intro g hg
    rw [g.as_sum]
    refine Submodule.sum_mem V fun α hα => ?_
    have hsum : (∑ j : Fin n, α j) ≤ M := by
      have h1 : (α.sum fun _ k => k) ≤ M := (le_totalDegree hα).trans hg
      have h2 : (α.sum fun _ k => k) = ∑ j : Fin n, α j := by
        rw [Finsupp.sum_fintype]
        intro _; rfl
      omega
    have hsmul : monomial α (g.coeff α) = g.coeff α • monomial α (1 : F) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    refine V.smul_mem _ (Submodule.subset_span ?_)
    have hlt : ∀ j : Fin n, α j < M + 1 := fun j =>
      Nat.lt_succ_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        hsum)
    refine ⟨⟨fun j => ⟨α j, hlt j⟩, hsum⟩, ?_⟩
    simp only [bFun]
    congr 1
    ext j
    simp
  let L : List (Finset (Fin m)) := 𝒮.toList.mergeSort (fun A B => decide (#B ≤ #A))
  have hperm : L.Perm 𝒮.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList 𝒮)
  have hlen : L.length = #𝒮 := by
    rw [hperm.length_eq, Finset.length_toList]
  have hpair : L.Pairwise (fun A B => #B ≤ #A) := by
    have hpw := List.pairwise_mergeSort
      (le := fun A B : Finset (Fin m) => decide (#B ≤ #A))
      (l := 𝒮.toList)
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; by_cases h : #b ≤ #a <;> simp [h]; omega)
    exact hpw.imp fun h => by simpa only [decide_eq_true_eq] using h
  have hmem_𝒮 : ∀ t : Fin L.length, L[t] ∈ 𝒮 := by
    intro t
    exact Finset.mem_toList.mp (hperm.subset (List.getElem_mem t.isLt))
  let a : Fin L.length → (Fin n → F) := fun t => (h𝒮 L[t] (hmem_𝒮 t)).choose
  have ha : ∀ t : Fin L.length, ∀ i : Fin m, i ∈ L[t] ↔ eval (a t) (P i) = 0 :=
    fun t => (h𝒮 L[t] (hmem_𝒮 t)).choose_spec
  let g : Fin L.length → MvPolynomial (Fin n) F := fun t => ∏ i ∈ Finset.univ \ L[t], P i
  have hg_mem : ∀ t : Fin L.length, g t ∈ V := by
    intro t
    refine hmem_V (g t) ?_
    exact (totalDegree_finsetProd_le_card_mul fun i _ => hd i).trans <|
      (Nat.mul_le_mul_right d (Finset.card_le_card (Finset.subset_univ _))).trans (by simp [M])
  have hdiag : ∀ t : Fin L.length, eval (a t) (g t) ≠ 0 := by
    intro t
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Finset.mem_sdiff] at hi
    exact mt (ha t i).mpr hi.2
  have hupper : ∀ s t : Fin L.length, s < t → eval (a s) (g t) = 0 := by
    intro s t hst
    have hcard_le : #L[t] ≤ #L[s] :=
      (List.pairwise_iff_getElem.mp hpair) s.val t.val s.isLt t.isLt hst
    have hne : L[s] ≠ L[t] := by
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnodup) heq
      exact absurd (congrArg Fin.val this) (Nat.ne_of_lt hst)
    have hnsub : ¬ (L[s] ⊆ L[t]) := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub hcard_le)
    obtain ⟨i₀, hi₀s, hi₀t⟩ := Finset.not_subset.mp hnsub
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀t⟩) ?_
    exact (ha s i₀).mp hi₀s
  let gV : Fin L.length → V := fun t => ⟨g t, hg_mem t⟩
  have hli : LinearIndependent F gV := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hsupp : (Finset.univ.filter fun t : Fin L.length => c t ≠ 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      intro t
      by_contra hct
      have ht : t ∈ Finset.univ.filter (fun t : Fin L.length => c t ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ t, hct⟩
      rw [hempty] at ht
      exact Finset.notMem_empty t ht
    let s : Fin L.length := (Finset.univ.filter fun t : Fin L.length => c t ≠ 0).min' hsupp
    have hs_ne : c s ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hsupp)).2
    have hval : (∑ t : Fin L.length, c t • g t) = 0 := by
      have := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, Submodule.coe_smul] using this
    have hev := congrArg (eval (a s)) hval
    rw [map_sum, map_zero] at hev
    have hterm : ∀ t : Fin L.length,
        eval (a s) (c t • g t) = if t = s then c s * eval (a s) (g s) else 0 := by
      intro t
      rw [smul_eq_C_mul, map_mul, eval_C]
      rcases lt_trichotomy t s with hlt | rfl | hgt
      · have hct : c t = 0 := by
          by_contra hct
          have ht : t ∈ Finset.univ.filter (fun t : Fin L.length => c t ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ t, hct⟩
          exact absurd (Finset.min'_le _ t ht) (not_le.mpr hlt)
        simp [ne_of_lt hlt, hct]
      · simp
      · simp [ne_of_gt hgt, hupper s t hgt]
    simp_rw [hterm] at hev
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ s)] at hev
    exact mul_ne_zero hs_ne (hdiag s) hev
  have : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range bFun)
  have hfinrank : Module.finrank F V ≤
      Fintype.card {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} :=
    (finrank_span_le_card (Set.range bFun)).trans (by
      rw [Set.toFinset_range]
      exact Finset.card_image_le)
  calc #𝒮 = L.length := hlen.symm
    _ = Fintype.card (Fin L.length) := (Fintype.card_fin _).symm
    _ ≤ Module.finrank F V := hli.fintype_card_le_finrank
    _ ≤ Fintype.card {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} := hfinrank
    _ ≤ (n + M).choose n := card_boundedSum_le n M

/-- **2. Rónyai–Babai–Ganapathy all-domain polynomial zero-pattern bound**
(*J. Amer. Math. Soc.* 2001): over any integral domain `K`, `m` polynomials in `n` variables of
total degree at most `d` realize at most `(n + m * d).choose n` zero-patterns. -/
theorem card_zeroPatterns_mvPoly_le {K : Type*} [CommRing K] [IsDomain K] {n m d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) K) (hd : ∀ i, (P i).totalDegree ≤ d)
    (𝒮 : Finset (Finset (Fin m)))
    (h𝒮 : ∀ S ∈ 𝒮, ∃ x : Fin n → K, ∀ i : Fin m, i ∈ S ↔ eval x (P i) = 0) :
    #𝒮 ≤ (n + m * d).choose n := by
  let F := FractionRing K
  let ι : K →+* F := algebraMap K F
  have hinj : Function.Injective ι := IsFractionRing.injective K F
  refine card_zeroPatterns_mvPoly_field_le (fun i => MvPolynomial.map ι (P i))
    (fun i => (totalDegree_map_le ι (P i)).trans (hd i)) 𝒮 ?_
  intro S hS
  obtain ⟨x, hx⟩ := h𝒮 S hS
  refine ⟨ι ∘ x, fun i => ?_⟩
  have hcomp : eval (ι ∘ x) (MvPolynomial.map ι (P i)) = ι (eval x (P i)) := by
    rw [eval_map]
    exact (hom_eval₂ (P i) (RingHom.id K) ι x).symm
  rw [hcomp, hx i]
  exact ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩

/-! ### Section 3: Elementary Petrovskii–Oleinik–Milnor–Thom component bound -/

-- Note: Section 3 calls only the pure polynomial-induction lemma
-- `MvPolynomial.hasStrictFDerivAt_eval` (not the algebraic Sard theorem), preserving the
-- Sard-free proof of `card_components_mvPolyZero_le`.
private lemma hasDerivAt_eval_add_smul {n : ℕ} (x v : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => eval (x + t • v) P)
      (∑ j : Fin n, eval x (pderiv j P) * v j) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp := (hasStrictFDerivAt_eval P x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa only [Function.comp_def, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] using hcomp

private lemma pderiv_sum_pow_even {n : ℕ} (p : ℕ) (j : Fin n) :
    pderiv j (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℝ) ^ (2 * p)) =
      C (2 * p : ℝ) * X j ^ (2 * p - 1) := by
  rw [map_sum]
  refine (Finset.sum_eq_single j ?_ ?_).trans ?_
  · intro i _ hij
    rw [pderiv_pow, pderiv_X_of_ne hij, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
  · rw [pderiv_pow, pderiv_X_self, mul_one]
    have hC : ((2 * p : ℕ) : MvPolynomial (Fin n) ℝ) = C (2 * p : ℝ) := by
      simp [map_mul, map_ofNat]
    rw [hC]

private lemma isCompact_sum_pow_le {n p : ℕ} (hp : 1 ≤ p) {R : ℝ} (hR : 1 ≤ R) :
    IsCompact {x : Fin n → ℝ | ∑ j : Fin n, x j ^ (2 * p) ≤ R} := by
  have hcont : Continuous fun x : Fin n → ℝ => ∑ j : Fin n, x j ^ (2 * p) :=
    continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).pow (2 * p)
  have hclosed : IsClosed {x : Fin n → ℝ | ∑ j : Fin n, x j ^ (2 * p) ≤ R} :=
    isClosed_le hcont continuous_const
  have hsub : {x : Fin n → ℝ | ∑ j : Fin n, x j ^ (2 * p) ≤ R} ⊆
      Set.pi Set.univ fun _ : Fin n => Set.Icc (-(R + 1)) (R + 1) := by
    intro x hx j _
    have hnonneg : ∀ i : Fin n, 0 ≤ x i ^ (2 * p) := fun i => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg (x i)) p
    have hterm : x j ^ (2 * p) ≤ R :=
      (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)).trans hx
    have habs : |x j| ≤ R + 1 := by
      by_cases h1 : |x j| ≤ 1
      · linarith
      · push Not at h1
        have hpow : |x j| ≤ |x j| ^ (2 * p) := by
          calc |x j| = |x j| ^ 1 := (pow_one _).symm
            _ ≤ |x j| ^ (2 * p) := pow_le_pow_right₀ (le_of_lt h1) (by omega)
        have heven : |x j| ^ (2 * p) = x j ^ (2 * p) :=
          (even_two_mul p).pow_abs (x j)
        linarith
    exact abs_le.mp habs
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- **3. Elementary Petrovskii–Oleinik–Milnor–Thom real algebraic component bound**
(*Proc. AMS* 1964): a real algebraic variety defined by polynomials of total degree at most `d` in
`ℝ^n` has at most `(2 * d + 1) ^ n` connected components. Proved without Sard, Morse, Bézout, or
homology via Šura-Bura clopen separation and a coercive penalty reducing to
`card_commonZeros_diagMonic_le`. -/
theorem card_components_mvPolyZero_le {n d k : ℕ}
    (h : Fin k → MvPolynomial (Fin n) ℝ) (hd : ∀ r, (h r).totalDegree ≤ d)
    (A : Finset (Fin n → ℝ)) (hV : ∀ a ∈ A, ∀ r, eval a (h r) = 0)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      b ∉ connectedComponentIn {x : Fin n → ℝ | ∀ r, eval x (h r) = 0} a) :
    #A ≤ (2 * d + 1) ^ n := by
  classical
  by_cases hA0 : A = ∅
  · subst hA0; simp
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨a₀, ha₀⟩ := Finset.ne_empty_iff_nonempty.mp hA0
    have hsub : A ⊆ {a₀} := fun a _ => Finset.mem_singleton.mpr (Subsingleton.elim a a₀)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hT_pos : 1 ≤ #A := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hA0)
  let T : ℕ := #A
  let e : Fin T ≃ {a // a ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let a : Fin T → (Fin n → ℝ) := fun t => (e t).val
  have ha_mem : ∀ t : Fin T, a t ∈ A := fun t => (e t).property
  have ha_inj : Function.Injective a := fun s t hst => e.injective (Subtype.ext hst)
  let p : ℕ := d + 1
  let D : ℕ := 2 * d + 1
  have hp_pos : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le d)
  have hD_pos : 1 ≤ D := by omega
  have h2p_eq : 2 * p - 1 = D := by omega
  let Φ : (Fin n → ℝ) → ℝ := fun x => ∑ j : Fin n, x j ^ (2 * p)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).pow (2 * p)
  have hΦ_nonneg : ∀ x, 0 ≤ Φ x := fun x =>
    Finset.sum_nonneg fun j _ => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg (x j)) p
  let R : ℝ := 1 + ∑ t : Fin T, Φ (a t)
  have hR_ge_one : 1 ≤ R := by
    have : 0 ≤ ∑ t : Fin T, Φ (a t) := Finset.sum_nonneg fun t _ => hΦ_nonneg (a t)
    linarith
  have hΦ_lt_R : ∀ t : Fin T, Φ (a t) < R := by
    intro t
    have hle : Φ (a t) ≤ ∑ s : Fin T, Φ (a s) :=
      Finset.single_le_sum (fun s _ => hΦ_nonneg (a s)) (Finset.mem_univ t)
    linarith
  let B_R : Set (Fin n → ℝ) := {x | Φ x ≤ R}
  have hBR_compact : IsCompact B_R := isCompact_sum_pow_le hp_pos hR_ge_one
  let V : Set (Fin n → ℝ) := {x | ∀ r : Fin k, eval x (h r) = 0}
  have hV_closed : IsClosed V := by
    have : V = ⋂ r : Fin k, {x : Fin n → ℝ | eval x (h r) = 0} := by
      ext x; simp [V]
    rw [this]
    exact isClosed_iInter fun r => isClosed_eq (continuous_eval (h r)) continuous_const
  let K : Set (Fin n → ℝ) := V ∩ B_R
  have hK_compact : IsCompact K := hBR_compact.inter_left hV_closed
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let aK : Fin T → K := fun t => ⟨a t, hV (a t) (ha_mem t), le_of_lt (hΦ_lt_R t)⟩
  have hsepK : ∀ s t : Fin T, s ≠ t → aK t ∉ connectedComponent (aK s) := by
    intro s t hst hmem
    have hconn : IsConnected (Subtype.val '' connectedComponent (aK s)) :=
      isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
    have hsubV : Subtype.val '' connectedComponent (aK s) ⊆ V := by
      rintro _ ⟨y, _, rfl⟩
      exact y.property.1
    have hsub_cc : Subtype.val '' connectedComponent (aK s) ⊆ connectedComponentIn V (a s) :=
      hconn.isPreconnected.subset_connectedComponentIn ⟨aK s, mem_connectedComponent, rfl⟩ hsubV
    have hat_mem : a t ∈ connectedComponentIn V (a s) := hsub_cc ⟨aK t, hmem, rfl⟩
    exact hsep (a s) (ha_mem s) (a t) (ha_mem t) (fun heq => hst (ha_inj heq)) hat_mem
  -- Step 4: Šura-Bura clopen separation in compact Hausdorff space `K`.
  have hclopen_pair : ∀ t s : Fin T, t ≠ s →
      ∃ Z : Set K, IsClopen Z ∧ aK t ∈ Z ∧ aK s ∉ Z := by
    intro t s hts
    have hnot := hsepK t s hts
    rw [connectedComponent_eq_iInter_isClopen (aK t), Set.mem_iInter] at hnot
    push Not at hnot
    obtain ⟨⟨Z, hZc, hZt⟩, hZs⟩ := hnot
    exact ⟨Z, hZc, hZt, hZs⟩
  let W : Fin T → Set K := fun t =>
    ⋂ s ∈ (Finset.univ.erase t),
      if hts : t ≠ s then (hclopen_pair t s hts).choose else Set.univ
  have hW_clopen : ∀ t : Fin T, IsClopen (W t) := by
    intro t
    refine ⟨?_, ?_⟩
    · refine isClosed_biInter fun s _ => ?_
      by_cases hts : t ≠ s
      · rw [dite_eq_left hts]; exact (hclopen_pair t s hts).choose_spec.1.1
      · rw [dite_eq_right hts]; exact isClosed_univ
    · refine isOpen_biInter_finset fun s _ => ?_
      by_cases hts : t ≠ s
      · rw [dite_eq_left hts]; exact (hclopen_pair t s hts).choose_spec.1.2
      · rw [dite_eq_right hts]; exact isOpen_univ
  have hW_self : ∀ t : Fin T, aK t ∈ W t := by
    intro t
    refine Set.mem_iInter₂.mpr fun s hs => ?_
    have hts : t ≠ s := (Finset.ne_of_mem_erase hs).symm
    rw [dite_eq_left hts]
    exact (hclopen_pair t s hts).choose_spec.2.1
  have hW_ne : ∀ t s : Fin T, t ≠ s → aK s ∉ W t := by
    intro t s hts hmem
    have := Set.mem_iInter₂.mp hmem s (Finset.mem_erase.mpr ⟨hts.symm, Finset.mem_univ s⟩)
    rw [dite_eq_left hts] at this
    exact (hclopen_pair t s hts).choose_spec.2.2 this
  let Ehat : Fin (T + 1) → Set K := fun u =>
    if hu : u.val < T then
      W ⟨u.val, hu⟩ \ ⋃ s ∈ (Finset.univ.filter fun s : Fin T => s.val < u.val), W s
    else
      Set.univ \ ⋃ s : Fin T, W s
  have hEhat_closed : ∀ u : Fin (T + 1), IsClosed (Ehat u) := by
    intro u
    by_cases hu : u.val < T
    · simp only [Ehat, dite_eq_left hu]
      refine (hW_clopen _).1.sdiff ?_
      exact isOpen_biUnion fun s _ => (hW_clopen s).2
    · simp only [Ehat, dite_eq_right hu]
      exact isClosed_univ.sdiff (isOpen_iUnion fun s => (hW_clopen s).2)
  have hEhat_aK : ∀ t : Fin T, aK t ∈ Ehat t.castSucc := by
    intro t
    have ht : t.castSucc.val < T := t.isLt
    simp only [Ehat, dite_eq_left ht, Fin.val_castSucc, Fin.eta]
    refine ⟨hW_self t, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro s hs hmem
    exact hW_ne s t (fun h => by subst h; omega) hmem
  have hEhat_disj : ∀ u v : Fin (T + 1), u ≠ v → Disjoint (Ehat u) (Ehat v) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    rcases lt_or_gt_of_ne (mt Fin.ext huv) with hlt | hgt
    · have hu : u.val < T := by omega
      simp only [Ehat, dite_eq_left hu] at hxu
      by_cases hv : v.val < T
      · simp only [Ehat, dite_eq_left hv] at hxv
        exact hxv.2 (Set.mem_iUnion₂.mpr ⟨⟨u.val, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxu.1⟩)
      · simp only [Ehat, dite_eq_right hv] at hxv
        exact hxv.2 (Set.mem_iUnion.mpr ⟨⟨u.val, hu⟩, hxu.1⟩)
    · have hv : v.val < T := by omega
      simp only [Ehat, dite_eq_left hv] at hxv
      by_cases hu : u.val < T
      · simp only [Ehat, dite_eq_left hu] at hxu
        exact hxu.2 (Set.mem_iUnion₂.mpr ⟨⟨v.val, hv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hxv.1⟩)
      · simp only [Ehat, dite_eq_right hu] at hxu
        exact hxu.2 (Set.mem_iUnion.mpr ⟨⟨v.val, hv⟩, hxv.1⟩)
  have hEhat_cover : ∀ x : K, ∃ u : Fin (T + 1), x ∈ Ehat u := by
    intro x
    by_cases hex : (Finset.univ.filter fun s : Fin T => x ∈ W s).Nonempty
    · let s₀ : Fin T := (Finset.univ.filter fun s : Fin T => x ∈ W s).min' hex
      have hs₀ : x ∈ W s₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hex)).2
      refine ⟨s₀.castSucc, ?_⟩
      simp only [Ehat, dite_eq_left s₀.isLt, Fin.val_castSucc, Fin.eta]
      refine ⟨hs₀, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
      intro s hslt hxs
      have hle : s₀ ≤ s := Finset.min'_le _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs⟩)
      exact absurd hslt (not_lt.mpr hle)
    · refine ⟨Fin.last T, ?_⟩
      have hnot : ¬ (Fin.last T).val < T := by simp
      simp only [Ehat, dite_eq_right hnot]
      refine ⟨Set.mem_univ x, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro s hxs
      exact hex ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs⟩⟩
  let E : Fin (T + 1) → Set (Fin n → ℝ) := fun u => Subtype.val '' Ehat u
  have hE_compact : ∀ u : Fin (T + 1), IsCompact (E u) := fun u =>
    (hEhat_closed u).isCompact.image continuous_subtypeVal
  have hE_a : ∀ t : Fin T, a t ∈ E t.castSucc := fun t => ⟨aK t, hEhat_aK t, rfl⟩
  have hE_disj : ∀ u v : Fin (T + 1), u ≠ v → Disjoint (E u) (E v) := by
    intro u v huv
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hxy' : x = y := Subtype.ext hxy.symm
    subst hxy'
    exact Set.disjoint_left.mp (hEhat_disj u v huv) hx hy
  have hE_cover : ∀ x ∈ K, ∃ u : Fin (T + 1), x ∈ E u := by
    intro x hx
    obtain ⟨u, hu⟩ := hEhat_cover ⟨x, hx⟩
    exact ⟨u, ⟨x, hx⟩, hu, rfl⟩
  -- Step 5: Positive metric separation. Note that when `P = ∅` (e.g. `T = 1` with `E_1 = ∅`,
  -- so `E_0 = K = V ∩ B_R`), we set `ρ := 1`. Even when `V ⊄ B_R` makes `F_0` nonempty,
  -- `F_t ∩ V = ∅` still holds unconditionally for every `t : Fin T` because `F_t ⊆ B_R`.
  let P : Finset (Fin (T + 1) × Fin (T + 1)) :=
    Finset.univ.filter fun uv => uv.1 ≠ uv.2 ∧ (E uv.1).Nonempty ∧ (E uv.2).Nonempty
  have hpair_dist : ∀ uv ∈ P, ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E uv.1, ∀ y ∈ E uv.2, δ ≤ dist x y := by
    intro uv huv
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    have hprod_ne : (E uv.1 ×ˢ E uv.2).Nonempty := huv.2.1.prod huv.2.2
    have hprod_comp : IsCompact (E uv.1 ×ˢ E uv.2) :=
      (hE_compact uv.1).prod (hE_compact uv.2)
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
      hprod_comp.exists_isMinOn hprod_ne (continuous_fst.dist continuous_snd).continuousOn
    have hne : x₀ ≠ y₀ := fun h =>
      Set.disjoint_left.mp (hE_disj uv.1 uv.2 huv.1) hx₀ (h ▸ hy₀)
    refine ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy => ?_⟩
    exact hmin (Set.mk_mem_prod hx hy)
  let dPair : Fin (T + 1) × Fin (T + 1) → ℝ := fun uv =>
    if huv : uv ∈ P then (hpair_dist uv huv).choose else 1
  let ρ : ℝ := if hP : P.Nonempty then min 1 ((P.inf' hP dPair) / 3) else 1
  have hρ_pos : 0 < ρ := by
    by_cases hP : P.Nonempty
    · simp only [ρ, dite_eq_left hP]
      refine lt_min zero_lt_one ?_
      have hinf_pos : 0 < P.inf' hP dPair := by
        rw [Finset.lt_inf'_iff]
        intro uv huv
        simp only [dPair, dite_eq_left huv]
        exact (hpair_dist uv huv).choose_spec.1
      linarith
    · simp only [ρ, dite_eq_right hP]; exact zero_lt_one
  have hρ_sep : ∀ u v : Fin (T + 1), u ≠ v → ∀ x ∈ E u, ∀ y ∈ E v, 3 * ρ ≤ dist x y := by
    intro u v huv x hx y hy
    have hmem : (u, v) ∈ P := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huv, ⟨x, hx⟩, ⟨y, hy⟩⟩
    have hP : P.Nonempty := ⟨(u, v), hmem⟩
    have hle1 : ρ ≤ (P.inf' hP dPair) / 3 := by
      simp only [ρ, dite_eq_left hP]
      exact min_le_right _ _
    have hle2 : P.inf' hP dPair ≤ dPair (u, v) := Finset.inf'_le dPair hmem
    have hle3 : dPair (u, v) ≤ dist x y := by
      simp only [dPair, dite_eq_left hmem]
      exact (hpair_dist (u, v) hmem).choose_spec.2 x hx y hy
    linarith
  -- Step 6: Closed/open tubular neighborhoods and boundary shells `U t`, `O t`, `F t`.
  let U : Fin T → Set (Fin n → ℝ) := fun t =>
    {x ∈ B_R | Metric.infDist x (E t.castSucc) ≤ ρ}
  let O : Fin T → Set (Fin n → ℝ) := fun t =>
    {x | Φ x < R ∧ Metric.infDist x (E t.castSucc) < ρ}
  let F : Fin T → Set (Fin n → ℝ) := fun t =>
    {x ∈ B_R | Metric.infDist x (E t.castSucc) = ρ}
  have hU_compact : ∀ t : Fin T, IsCompact (U t) := fun t =>
    hBR_compact.inter_right (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
  have hF_compact : ∀ t : Fin T, IsCompact (F t) := fun t =>
    hBR_compact.inter_right (isClosed_eq (Metric.continuous_infDist_pt _) continuous_const)
  have hO_open : ∀ t : Fin T, IsOpen (O t) := fun t =>
    (isOpen_lt hΦ_cont continuous_const).inter
      (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  have hO_sub_U : ∀ t : Fin T, O t ⊆ U t := fun t _ hx => ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have ha_mem_O : ∀ t : Fin T, a t ∈ O t := fun t =>
    ⟨hΦ_lt_R t, by rw [Metric.infDist_zero_of_mem (hE_a t)]; exact hρ_pos⟩
  have hU_disj : ∀ s t : Fin T, s ≠ t → Disjoint (U s) (U t) := by
    intro s t hst
    rw [Set.disjoint_left]
    intro x hxs hxt
    obtain ⟨ys, hys, hds⟩ := (hE_compact s.castSucc).exists_infDist_eq_dist ⟨a s, hE_a s⟩ x
    obtain ⟨yt, hyt, hdt⟩ := (hE_compact t.castSucc).exists_infDist_eq_dist ⟨a t, hE_a t⟩ x
    have hne : s.castSucc ≠ t.castSucc := fun h => hst (Fin.castSucc_injective T h)
    have hsep_st := hρ_sep s.castSucc t.castSucc hne ys hys yt hyt
    have htri : dist ys yt ≤ dist ys x + dist x yt := dist_triangle ys x yt
    rw [dist_comm ys x] at htri
    linarith [hxs.2, hxt.2]
  have hF_disj_V : ∀ t : Fin T, Disjoint (F t) V := by
    intro t
    rw [Set.disjoint_left]
    intro x hxF hxV
    obtain ⟨u, hxu⟩ := hE_cover x ⟨hxV, hxF.1⟩
    by_cases hut : u = t.castSucc
    · subst hut
      have h0 : Metric.infDist x (E t.castSucc) = 0 := Metric.infDist_zero_of_mem hxu
      linarith [hxF.2]
    · obtain ⟨yt, hyt, hdt⟩ := (hE_compact t.castSucc).exists_infDist_eq_dist ⟨a t, hE_a t⟩ x
      have hsep_tu := hρ_sep t.castSucc u (Ne.symm hut) yt hyt x hxu
      rw [dist_comm yt x] at hsep_tu
      linarith [hxF.2]
  -- Step 7: Coercive penalty `L = μ ∑ h_r² + ∑ X_j^{2p}`.
  let H : (Fin n → ℝ) → ℝ := fun x => ∑ r : Fin k, eval x (h r) ^ 2
  have hH_cont : Continuous H :=
    continuous_finsetSum Finset.univ fun r _ => (continuous_eval (h r)).pow 2
  have hH_nonneg : ∀ x, 0 ≤ H x := fun x => Finset.sum_nonneg fun r _ => sq_nonneg _
  have hH_pos_on_F : ∀ t : Fin T, ∀ x ∈ F t, 0 < H x := by
    intro t x hxF
    have hnotV : ¬ ∀ r : Fin k, eval x (h r) = 0 := Set.disjoint_left.mp (hF_disj_V t) hxF
    push Not at hnotV
    obtain ⟨r₀, hr₀⟩ := hnotV
    have hpos : 0 < eval x (h r₀) ^ 2 := sq_pos_of_ne_zero hr₀
    have hle : eval x (h r₀) ^ 2 ≤ H x :=
      Finset.single_le_sum (fun r _ => sq_nonneg (eval x (h r))) (Finset.mem_univ r₀)
    linarith
  have hα_ex : ∀ t : Fin T, (F t).Nonempty → ∃ α : ℝ, 0 < α ∧ ∀ x ∈ F t, α ≤ H x := by
    intro t hFt
    obtain ⟨x₀, hx₀, hmin⟩ := (hF_compact t).exists_isMinOn hFt hH_cont.continuousOn
    exact ⟨H x₀, hH_pos_on_F t x₀ hx₀, fun x hx => hmin hx⟩
  let μ : ℝ := 1 + ∑ t : Fin T, if hFt : (F t).Nonempty then R / (hα_ex t hFt).choose else 0
  have hμ_pos : 0 < μ := by
    have hsum : 0 ≤ ∑ t : Fin T,
        if hFt : (F t).Nonempty then R / (hα_ex t hFt).choose else 0 := by
      refine Finset.sum_nonneg fun t _ => ?_
      by_cases hFt : (F t).Nonempty
      · rw [dite_eq_left hFt]
        exact div_nonneg (by linarith) (le_of_lt (hα_ex t hFt).choose_spec.1)
      · rw [dite_eq_right hFt]
    linarith
  have hμH_gt_R : ∀ t : Fin T, ∀ x ∈ F t, R < μ * H x := by
    intro t x hxF
    have hFt : (F t).Nonempty := ⟨x, hxF⟩
    set α := (hα_ex t hFt).choose
    have hα_pos : 0 < α := (hα_ex t hFt).choose_spec.1
    have hα_le : α ≤ H x := (hα_ex t hFt).choose_spec.2 x hxF
    have hterm_nonneg : ∀ s : Fin T,
        0 ≤ if hFs : (F s).Nonempty then R / (hα_ex s hFs).choose else 0 := by
      intro s
      by_cases hFs : (F s).Nonempty
      · rw [dite_eq_left hFs]
        exact div_nonneg (by linarith) (le_of_lt (hα_ex s hFs).choose_spec.1)
      · rw [dite_eq_right hFs]
    have hRdiv_le : R / α ≤ ∑ s : Fin T,
        if hFs : (F s).Nonempty then R / (hα_ex s hFs).choose else 0 := by
      have := Finset.single_le_sum (fun s _ => hterm_nonneg s) (Finset.mem_univ t)
      rwa [dite_eq_left hFt] at this
    have hμ_gt : R / α < μ := by linarith
    have hH_pos : 0 < H x := lt_of_lt_of_le hα_pos hα_le
    calc R = (R / α) * α := by field_simp
      _ ≤ (R / α) * H x :=
          mul_le_mul_of_nonneg_left hα_le (div_nonneg (by linarith) (le_of_lt hα_pos))
      _ < μ * H x := mul_lt_mul_of_pos_right hμ_gt hH_pos
  let L : MvPolynomial (Fin n) ℝ :=
    C μ * (∑ r : Fin k, h r ^ 2) + ∑ j : Fin n, X j ^ (2 * p)
  have heval_L : ∀ x : Fin n → ℝ, eval x L = μ * H x + Φ x := by
    intro x
    simp [L, H, Φ, map_add, map_mul, eval_C, map_sum, map_pow, eval_X]
  -- Step 8: Interior minimizer `xstar t ∈ O t` on each `U t`.
  have hmin_ex : ∀ t : Fin T, ∃ x ∈ O t, IsMinOn (fun y => eval y L) (U t) x := by
    intro t
    have hUt_ne : (U t).Nonempty := ⟨a t, hO_sub_U t (ha_mem_O t)⟩
    obtain ⟨x, hxU, hxmin⟩ :=
      (hU_compact t).exists_isMinOn hUt_ne (continuous_eval L).continuousOn
    have haL : eval (a t) L < R := by
      rw [heval_L]
      have hHa : H (a t) = 0 := Finset.sum_eq_zero fun r _ => by
        rw [hV (a t) (ha_mem t) r, zero_pow two_ne_zero]
      rw [hHa, mul_zero, zero_add]
      exact hΦ_lt_R t
    have hxL_lt : eval x L < R := lt_of_le_of_lt (hxmin (hO_sub_U t (ha_mem_O t))) haL
    refine ⟨x, ⟨?_, ?_⟩, hxmin⟩
    · by_contra hge
      push Not at hge
      have hgeL : R ≤ eval x L := by
        rw [heval_L]
        have : 0 ≤ μ * H x := mul_nonneg (le_of_lt hμ_pos) (hH_nonneg x)
        linarith
      linarith
    · by_contra hge
      push Not at hge
      have heq : Metric.infDist x (E t.castSucc) = ρ := le_antisymm hxU.2 hge
      have hxF : x ∈ F t := ⟨hxU.1, heq⟩
      have hgtR : R < eval x L := by
        rw [heval_L]
        have := hμH_gt_R t x hxF
        linarith [hΦ_nonneg x]
      linarith
  let xstar : Fin T → (Fin n → ℝ) := fun t => (hmin_ex t).choose
  have hxstar_O : ∀ t : Fin T, xstar t ∈ O t := fun t => (hmin_ex t).choose_spec.1
  have hxstar_min : ∀ t : Fin T, IsMinOn (fun y => eval y L) (U t) (xstar t) :=
    fun t => (hmin_ex t).choose_spec.2
  -- Step 9: First-order optimality reduces directly to `card_commonZeros_diagMonic_le`.
  let rPen : Fin n → MvPolynomial (Fin n) ℝ := fun j =>
    -(C (μ / (p : ℝ)) * ∑ r : Fin k, h r * pderiv j (h r))
  have hrPen_deg : ∀ j : Fin n, (rPen j).totalDegree < D := by
    intro j
    have hsum_deg : (∑ r : Fin k, h r * pderiv j (h r)).totalDegree ≤ 2 * d := by
      refine totalDegree_finsetSum_le fun r _ => ?_
      calc (h r * pderiv j (h r)).totalDegree
          ≤ (h r).totalDegree + (pderiv j (h r)).totalDegree := totalDegree_mul _ _
        _ ≤ d + d :=
            Nat.add_le_add (hd r)
              ((Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le (h r) j).trans
                ((Nat.sub_le _ _).trans (hd r)))
        _ = 2 * d := by omega
    have hle : (rPen j).totalDegree ≤ 2 * d := by
      simp only [rPen, totalDegree_neg]
      exact (totalDegree_mul _ _).trans (by simp [hsum_deg])
    omega
  have hpderiv_L : ∀ j : Fin n,
      C ((2 * p : ℝ)⁻¹) * pderiv j L = X j ^ D - rPen j := by
    intro j
    have hL_deriv : pderiv j L =
        C μ * (∑ r : Fin k, C (2 : ℝ) * h r * pderiv j (h r)) +
          C (2 * p : ℝ) * X j ^ D := by
      dsimp only [L]
      rw [map_add, pderiv_C_mul, map_sum, pderiv_sum_pow_even p j, h2p_eq]
      congr 2
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pderiv_pow]
      simp [map_ofNat]
    rw [hL_deriv, mul_add]
    have h2p_ne : (2 * p : ℝ) ≠ 0 := by positivity
    have hlead : C ((2 * p : ℝ)⁻¹) * (C (2 * p : ℝ) * X j ^ D) = X j ^ D := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2p_ne, map_one, one_mul]
    rw [hlead]
    have hrem : C ((2 * p : ℝ)⁻¹) *
        (C μ * ∑ r : Fin k, C (2 : ℝ) * h r * pderiv j (h r)) = -rPen j := by
      simp only [rPen, neg_neg]
      have hfactor : (∑ r : Fin k, C (2 : ℝ) * h r * pderiv j (h r)) =
          C (2 : ℝ) * ∑ r : Fin k, h r * pderiv j (h r) := by
        sum_ring
      rw [hfactor]
      have hcoeff : (C ((2 * p : ℝ)⁻¹) : MvPolynomial (Fin n) ℝ) * (C μ * C (2 : ℝ)) =
          C (μ / (p : ℝ)) := by
        rw [← map_mul, ← map_mul]
        congr 1
        have hp_ne : (p : ℝ) ≠ 0 := by positivity
        field_simp
      calc C ((2 * p : ℝ)⁻¹) * (C μ * (C (2 : ℝ) * ∑ r : Fin k, h r * pderiv j (h r)))
          = (C ((2 * p : ℝ)⁻¹) * (C μ * C (2 : ℝ))) * ∑ r : Fin k, h r * pderiv j (h r) := by
            ring
        _ = C (μ / (p : ℝ)) * ∑ r : Fin k, h r * pderiv j (h r) := by rw [hcoeff]
    rw [hrem]
    ring
  have hxstar_zero : ∀ t : Fin T, ∀ j : Fin n, eval (xstar t) (X j ^ D - rPen j) = 0 := by
    intro t j
    have hloc : IsLocalMin (fun u : ℝ => eval (xstar t + u • Pi.single j (1 : ℝ)) L) 0 := by
      have hcont_line : Continuous (fun u : ℝ => xstar t + u • Pi.single j (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : {u : ℝ | xstar t + u • Pi.single j (1 : ℝ) ∈ O t} ∈ nhds (0 : ℝ) := by
        refine (hO_open t).preimage hcont_line |>.mem_nhds ?_
        simpa using hxstar_O t
      filter_upwards [hnhds] with u hu
      have h0 : xstar t + (0 : ℝ) • Pi.single j (1 : ℝ) = xstar t := by simp
      rw [h0]
      exact hxstar_min t (hO_sub_U t hu)
    have hderiv := hasDerivAt_eval_add_smul (xstar t) (Pi.single j (1 : ℝ)) L
    have hzero := hloc.hasDerivAt_eq_zero hderiv
    have hsingle :
        (∑ i : Fin n, eval (xstar t) (pderiv i L) * (Pi.single j (1 : ℝ) : Fin n → ℝ) i) =
        eval (xstar t) (pderiv j L) := by
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · simp
    rw [hsingle] at hzero
    rw [← hpderiv_L j, map_mul, hzero, mul_zero]
  have hxstar_inj : Function.Injective xstar := by
    intro s t hst
    by_contra hne
    have hsU : xstar s ∈ U s := hO_sub_U s (hxstar_O s)
    have htU : xstar s ∈ U t := hst ▸ hO_sub_U t (hxstar_O t)
    exact Set.disjoint_left.mp (hU_disj s t hne) hsU htU
  let Z : Finset (Fin n → ℝ) := Finset.univ.image xstar
  have hZ_card : #Z = T := by
    rw [Finset.card_image_of_injective _ hxstar_inj, Finset.card_univ, Fintype.card_fin]
  have hZ_bound : #Z ≤ D ^ n := by
    refine card_commonZeros_diagMonic_le hD_pos rPen hrPen_deg Z ?_
    intro z hz j
    rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
    exact hxstar_zero t j
  simpa only [T, D, hZ_card] using hZ_bound

/-! ### Section 4A: Finite-graph `b₀` Mayer–Vietoris and double-tube wall split -/

private def CompSeparated {X : Type*} [TopologicalSpace X] (Y : Set X) (F : Finset X) : Prop :=
  (∀ x ∈ F, x ∈ Y) ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → b ∉ connectedComponentIn Y a

private def CompBound {X : Type*} [TopologicalSpace X] (Y : Set X) (c : ℕ) : Prop :=
  ∀ F : Finset X, CompSeparated Y F → #F ≤ c

private lemma mem_connectedComponentIn_symm {X : Type*} [TopologicalSpace X] {Y : Set X}
    {a b : X} (ha : a ∈ Y) (hb : b ∈ connectedComponentIn Y a) :
    a ∈ connectedComponentIn Y b := by
  have heq : connectedComponentIn Y a = connectedComponentIn Y b := connectedComponentIn_eq hb
  rw [← heq]
  exact mem_connectedComponentIn ha

private lemma compSeparated_insert {X : Type*} [TopologicalSpace X] [DecidableEq X]
    {Y : Set X} {F : Finset X}
    (hF : CompSeparated Y F) {z : X} (hzY : z ∈ Y)
    (hz : ∀ a ∈ F, z ∉ connectedComponentIn Y a) :
    CompSeparated Y (insert z F) := by
  refine ⟨fun x hx => ?_, fun a ha b hb hab hmem => ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact hzY
    · exact hF.1 x hxF
  · rcases Finset.mem_insert.mp ha with rfl | haF
    · rcases Finset.mem_insert.mp hb with rfl | hbF
      · exact hab rfl
      · exact hz b hbF (mem_connectedComponentIn_symm hzY hmem)
    · rcases Finset.mem_insert.mp hb with rfl | hbF
      · exact hz a haF hmem
      · exact hF.2 a haF b hbF hab hmem

private lemma compBound_exists_max {X : Type*} [TopologicalSpace X] {Y : Set X} {c : ℕ}
    (hY : CompBound Y c) :
    ∃ F : Finset X, CompSeparated Y F ∧ #F ≤ c ∧
      ∀ z ∈ Y, ∃ e ∈ F, z ∈ connectedComponentIn Y e := by
  classical
  let S : Finset ℕ := (Finset.range (c + 1)).filter fun k =>
    ∃ F : Finset X, CompSeparated Y F ∧ #F = k
  have hS_ne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ c), ∅, ?_, rfl⟩⟩
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
  let m : ℕ := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨hm_lt, F, hF_sep, hF_card⟩ := Finset.mem_filter.mp hm_mem
  refine ⟨F, hF_sep, hY F hF_sep, fun z hzY => ?_⟩
  by_contra hnone
  push Not at hnone
  have hz_not : z ∉ F := fun hzF => hnone z hzF (mem_connectedComponentIn hzY)
  have hins_sep : CompSeparated Y (insert z F) := compSeparated_insert hF_sep hzY hnone
  have hins_card : #(insert z F) = m + 1 := by
    rw [Finset.card_insert_of_notMem hz_not, hF_card]
  have hm1_le : m + 1 ≤ c := hins_card ▸ hY (insert z F) hins_sep
  have hm1_mem : m + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm1_le), insert z F, hins_sep, hins_card⟩
  have := Finset.le_max' S (m + 1) hm1_mem
  omega

private lemma compSeparated_extend {X : Type*} [TopologicalSpace X] {Y : Set X}
    (F E : Finset X) (hF : CompSeparated Y F) (hE : ∀ e ∈ E, e ∈ Y) :
    ∃ F' : Finset X, F ⊆ F' ∧ CompSeparated Y F' ∧
      ∀ e ∈ E, ∃ a ∈ F', e ∈ connectedComponentIn Y a := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨F, Finset.Subset.rfl, hF, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert e E heE ih =>
    obtain ⟨F', hFF', hF'_sep, hF'_cov⟩ :=
      ih fun x hx => hE x (Finset.mem_insert_of_mem hx)
    by_cases hex : ∃ a ∈ F', e ∈ connectedComponentIn Y a
    · refine ⟨F', hFF', hF'_sep, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact hex
      · exact hF'_cov x hxE
    · push Not at hex
      have heY : e ∈ Y := hE e (Finset.mem_insert_self e E)
      refine ⟨insert e F', hFF'.trans (Finset.subset_insert e F'),
        compSeparated_insert hF'_sep heY hex, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact ⟨x, Finset.mem_insert_self x F', mem_connectedComponentIn heY⟩
      · obtain ⟨a, ha, hmem⟩ := hF'_cov x hxE
        exact ⟨a, Finset.mem_insert_of_mem ha, hmem⟩

private lemma card_le_card_eqvGen_add_length {V : Type*} [Fintype V]
    (L : List (V × V))
    [Fintype (Quotient (Relation.EqvGen.setoid fun x y => (x, y) ∈ L))] :
    Fintype.card V ≤ Fintype.card (Quotient (Relation.EqvGen.setoid fun x y => (x, y) ∈ L)) +
      L.length := by
  classical
  have hmain : ∀ (M : List (V × V)),
      ∀ (instM : Fintype (Quotient (Relation.EqvGen.setoid fun x y => (x, y) ∈ M))),
      Fintype.card V ≤
        @Fintype.card (Quotient (Relation.EqvGen.setoid fun x y => (x, y) ∈ M)) instM +
          M.length := by
    intro M
    induction M with
    | nil =>
      intro instM
      simp only [List.length_nil, add_zero]
      let s := Relation.EqvGen.setoid fun x y : V => (x, y) ∈ ([] : List (V × V))
      have hinj : Function.Injective (Quotient.mk s) := by
        intro x y hxy
        have hrel : Relation.EqvGen (fun a b : V => (a, b) ∈ ([] : List (V × V))) x y :=
          Quotient.exact hxy
        clear hxy
        induction hrel with
        | rel _ _ h => exact absurd h List.not_mem_nil
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hle : Fintype.card V ≤ @Fintype.card (Quotient s) instM :=
        @Fintype.card_le_of_injective V (Quotient s) _ instM (Quotient.mk s) hinj
      exact hle
    | cons e L' ih =>
      intro instM
      rcases e with ⟨u, v⟩
      let s' := Relation.EqvGen.setoid fun x y : V => (x, y) ∈ L'
      let s := Relation.EqvGen.setoid fun x y : V => (x, y) ∈ (u, v) :: L'
      have hmono : ∀ x y : V, Relation.EqvGen (fun a b => (a, b) ∈ L') x y →
          Relation.EqvGen (fun a b => (a, b) ∈ (u, v) :: L') x y := by
        intro x y h
        induction h with
        | rel a b hab => exact Relation.EqvGen.rel a b (List.mem_cons_of_mem _ hab)
        | refl a => exact Relation.EqvGen.refl a
        | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      let f : Quotient s' → Quotient s :=
        Quotient.lift (Quotient.mk s) fun x y hxy => Quotient.sound (hmono x y hxy)
      have hcard_step : Fintype.card (Quotient s') ≤ @Fintype.card (Quotient s) instM + 1 := by
        let qU : Quotient s' := Quotient.mk s' u
        let qV : Quotient s' := Quotient.mk s' v
        have hR : ∀ x y : V,
            Relation.EqvGen (fun a b => (a, b) ∈ (u, v) :: L') x y →
            Quotient.mk s' x = Quotient.mk s' y ∨
              (Quotient.mk s' x = qU ∧ Quotient.mk s' y = qV) ∨
              (Quotient.mk s' x = qV ∧ Quotient.mk s' y = qU) := by
          intro x y hxy
          induction hxy with
          | rel a b hab =>
            rcases List.mem_cons.mp hab with hEq | hL'
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl (Quotient.sound (Relation.EqvGen.rel a b hL'))
          | refl a => exact Or.inl rfl
          | symm a b _ ih =>
            rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl h1.symm
            · exact Or.inr (Or.inr ⟨h2, h1⟩)
            · exact Or.inr (Or.inl ⟨h2, h1⟩)
          | trans a b c _ _ ih1 ih2 =>
            rcases ih1 with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rcases ih2 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl (h1.trans h3)
            · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
            · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
            · exact Or.inr (Or.inl ⟨h1, h3.symm.trans h2⟩)
            · exact Or.inr (Or.inl ⟨h1, h4⟩)
            · exact Or.inl (h1.trans h4.symm)
            · exact Or.inr (Or.inr ⟨h1, h3.symm.trans h2⟩)
            · exact Or.inl (h1.trans h4.symm)
            · exact Or.inr (Or.inr ⟨h1, h4⟩)
        have hinj_sub : Function.Injective fun c : {c : Quotient s' // c ≠ qV} => f c.val := by
          intro c₁ c₂ hEq
          obtain ⟨x, hx⟩ := Quotient.exists_rep c₁.val
          obtain ⟨y, hy⟩ := Quotient.exists_rep c₂.val
          have hfx : f c₁.val = Quotient.mk s x := by rw [← hx]; rfl
          have hfy : f c₂.val = Quotient.mk s y := by rw [← hy]; rfl
          have hEq' : Quotient.mk s x = Quotient.mk s y := hfx.symm.trans (hEq.trans hfy)
          have hrel := hR x y (Quotient.exact hEq')
          rw [hx, hy] at hrel
          rcases hrel with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Subtype.ext h1
          · exact absurd h2 c₂.property
          · exact absurd h1 c₁.property
        have hcard_sub :
            Fintype.card {c : Quotient s' // c ≠ qV} = Fintype.card (Quotient s') - 1 := by
          have h := Fintype.card_subtype_compl (fun c : Quotient s' => c = qV)
          have h1 : Fintype.card {c : Quotient s' // c = qV} = 1 := by simp
          rw [h1] at h
          exact h
        have hle : Fintype.card {c : Quotient s' // c ≠ qV} ≤ @Fintype.card (Quotient s) instM :=
          @Fintype.card_le_of_injective _ (Quotient s) _ instM _ hinj_sub
        have hpos : 1 ≤ Fintype.card (Quotient s') := Fintype.card_pos_iff.mpr ⟨qV⟩
        omega
      simp only [List.length_cons]
      have hih := ih (inferInstance : Fintype (Quotient s'))
      change Fintype.card V ≤ Fintype.card (Quotient s') + L'.length at hih
      change Fintype.card V ≤ @Fintype.card (Quotient s) instM + (L'.length + 1)
      omega
  exact hmain L _

private lemma mayerVietoris_compBound {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {cU cAB : ℕ}
    (hU : CompBound (A ∪ B) cU) (hAB : CompBound (A ∩ B) cAB)
    (FA FB : Finset X) (hFA : CompSeparated A FA) (hFB : CompSeparated B FB) :
    #FA + #FB ≤ cU + cAB := by
  classical
  obtain ⟨FAB, hFAB_sep, hFAB_card, hFAB_cov⟩ := compBound_exists_max hAB
  obtain ⟨FA', hFA_sub, hFA'_sep, hFA'_cov⟩ :=
    compSeparated_extend FA FAB hFA fun e he => (hFAB_sep.1 e he).1
  obtain ⟨FB', hFB_sub, hFB'_sep, hFB'_cov⟩ :=
    compSeparated_extend FB FAB hFB fun e he => (hFAB_sep.1 e he).2
  let V := {a // a ∈ FA'} ⊕ {b // b ∈ FB'}
  let aOf : {e // e ∈ FAB} → {a // a ∈ FA'} := fun e =>
    ⟨(hFA'_cov e.val e.property).choose, (hFA'_cov e.val e.property).choose_spec.1⟩
  let bOf : {e // e ∈ FAB} → {b // b ∈ FB'} := fun e =>
    ⟨(hFB'_cov e.val e.property).choose, (hFB'_cov e.val e.property).choose_spec.1⟩
  have haOf_mem : ∀ e : {e // e ∈ FAB}, e.val ∈ connectedComponentIn A (aOf e).val :=
    fun e => (hFA'_cov e.val e.property).choose_spec.2
  have hbOf_mem : ∀ e : {e // e ∈ FAB}, e.val ∈ connectedComponentIn B (bOf e).val :=
    fun e => (hFB'_cov e.val e.property).choose_spec.2
  have haOf_uniq : ∀ (e : {e // e ∈ FAB}) (a : {a // a ∈ FA'}),
      e.val ∈ connectedComponentIn A a.val → aOf e = a := by
    intro e a ha
    by_contra hne
    have hval_ne : (aOf e).val ≠ a.val := fun h => hne (Subtype.ext h)
    have hcc : connectedComponentIn A (aOf e).val = connectedComponentIn A a.val :=
      (connectedComponentIn_eq (haOf_mem e)).trans (connectedComponentIn_eq ha).symm
    have hmem : (aOf e).val ∈ connectedComponentIn A a.val := by
      rw [← hcc]
      exact mem_connectedComponentIn (hFA'_sep.1 _ (aOf e).property)
    exact hFA'_sep.2 a.val a.property (aOf e).val (aOf e).property hval_ne.symm hmem
  have hbOf_uniq : ∀ (e : {e // e ∈ FAB}) (b : {b // b ∈ FB'}),
      e.val ∈ connectedComponentIn B b.val → bOf e = b := by
    intro e b hb
    by_contra hne
    have hval_ne : (bOf e).val ≠ b.val := fun h => hne (Subtype.ext h)
    have hcc : connectedComponentIn B (bOf e).val = connectedComponentIn B b.val :=
      (connectedComponentIn_eq (hbOf_mem e)).trans (connectedComponentIn_eq hb).symm
    have hmem : (bOf e).val ∈ connectedComponentIn B b.val := by
      rw [← hcc]
      exact mem_connectedComponentIn (hFB'_sep.1 _ (bOf e).property)
    exact hFB'_sep.2 b.val b.property (bOf e).val (bOf e).property hval_ne.symm hmem
  let L : List (V × V) :=
    FAB.attach.toList.map fun e => (Sum.inl (aOf e), Sum.inr (bOf e))
  have hL_len : L.length = #FAB := by
    simp [L]
  let sV : Setoid V := Relation.EqvGen.setoid fun x y => (x, y) ∈ L
  let Q := Quotient sV
  have hedge : ∀ e : {e // e ∈ FAB},
      Quotient.mk sV (Sum.inl (aOf e)) = Quotient.mk sV (Sum.inr (bOf e)) := by
    intro e
    refine Quotient.sound (Relation.EqvGen.rel _ _ ?_)
    simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
    exact ⟨e, rfl⟩
  let Ω : Q → Set X := fun C =>
    (⋃ a : {a // a ∈ FA'}, if Quotient.mk sV (Sum.inl a) = C then
      connectedComponentIn A a.val else ∅) ∪
    (⋃ b : {b // b ∈ FB'}, if Quotient.mk sV (Sum.inr b) = C then
      connectedComponentIn B b.val else ∅)
  have hΩ_sub : ∀ C : Q, Ω C ⊆ A ∪ B := by
    intro C x hx
    rcases hx with hxA | hxB
    · rcases Set.mem_iUnion.mp hxA with ⟨a, ha⟩
      by_cases hC : Quotient.mk sV (Sum.inl a) = C
      · rw [ite_eq_left hC] at ha
        exact Or.inl (connectedComponentIn_subset A a.val ha)
      · rw [ite_eq_right hC] at ha; exact absurd ha (Set.notMem_empty _)
    · rcases Set.mem_iUnion.mp hxB with ⟨b, hb⟩
      by_cases hC : Quotient.mk sV (Sum.inr b) = C
      · rw [ite_eq_left hC] at hb
        exact Or.inr (connectedComponentIn_subset B b.val hb)
      · rw [ite_eq_right hC] at hb; exact absurd hb (Set.notMem_empty _)
  have hΩ_ne : ∀ C : Q, (Ω C).Nonempty := by
    intro C
    obtain ⟨v, hv⟩ := Quotient.exists_rep C
    rcases v with a | b
    · refine ⟨a.val, Or.inl (Set.mem_iUnion.mpr ⟨a, ?_⟩)⟩
      rw [ite_eq_left hv]
      exact mem_connectedComponentIn (hFA'_sep.1 a.val a.property)
    · refine ⟨b.val, Or.inr (Set.mem_iUnion.mpr ⟨b, ?_⟩)⟩
      rw [ite_eq_left hv]
      exact mem_connectedComponentIn (hFB'_sep.1 b.val b.property)
  have hΩ_open : ∀ C : Q, IsOpen (Ω C) := by
    intro C
    refine (isOpen_iUnion fun a => ?_).union (isOpen_iUnion fun b => ?_)
    · by_cases hC : Quotient.mk sV (Sum.inl a) = C
      · rw [ite_eq_left hC]; exact hA.connectedComponentIn
      · rw [ite_eq_right hC]; exact isOpen_empty
    · by_cases hC : Quotient.mk sV (Sum.inr b) = C
      · rw [ite_eq_left hC]; exact hB.connectedComponentIn
      · rw [ite_eq_right hC]; exact isOpen_empty
  have hΩ_disj : ∀ C₁ C₂ : Q, C₁ ≠ C₂ → Disjoint (Ω C₁) (Ω C₂) := by
    intro C₁ C₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hAB_link : ∀ (a : {a // a ∈ FA'}) (b : {b // b ∈ FB'}),
        z ∈ connectedComponentIn A a.val → z ∈ connectedComponentIn B b.val →
        Quotient.mk sV (Sum.inl a) = Quotient.mk sV (Sum.inr b) := by
      intro a b hza hzb
      have hzAB : z ∈ A ∩ B :=
        ⟨connectedComponentIn_subset A a.val hza, connectedComponentIn_subset B b.val hzb⟩
      obtain ⟨e, heFAB, hze⟩ := hFAB_cov z hzAB
      have hzeA : z ∈ connectedComponentIn A e :=
        connectedComponentIn_mono e Set.inter_subset_left hze
      have hzeB : z ∈ connectedComponentIn B e :=
        connectedComponentIn_mono e Set.inter_subset_right hze
      have hea : e ∈ connectedComponentIn A a.val := by
        rw [connectedComponentIn_eq hza, ← connectedComponentIn_eq hzeA]
        exact mem_connectedComponentIn (hFAB_sep.1 e heFAB).1
      have heb : e ∈ connectedComponentIn B b.val := by
        rw [connectedComponentIn_eq hzb, ← connectedComponentIn_eq hzeB]
        exact mem_connectedComponentIn (hFAB_sep.1 e heFAB).2
      have ha_eq := haOf_uniq ⟨e, heFAB⟩ a hea
      have hb_eq := hbOf_uniq ⟨e, heFAB⟩ b heb
      rw [← ha_eq, ← hb_eq]
      exact hedge ⟨e, heFAB⟩
    have hAA_eq : ∀ (a₁ a₂ : {a // a ∈ FA'}),
        z ∈ connectedComponentIn A a₁.val → z ∈ connectedComponentIn A a₂.val → a₁ = a₂ := by
      intro a₁ a₂ h1 h2
      by_contra h12
      have hcc : connectedComponentIn A a₁.val = connectedComponentIn A a₂.val :=
        (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
      have hmem : a₂.val ∈ connectedComponentIn A a₁.val := by
        rw [hcc]
        exact mem_connectedComponentIn (hFA'_sep.1 a₂.val a₂.property)
      exact hFA'_sep.2 a₁.val a₁.property a₂.val a₂.property
        (fun h => h12 (Subtype.ext h)) hmem
    have hBB_eq : ∀ (b₁ b₂ : {b // b ∈ FB'}),
        z ∈ connectedComponentIn B b₁.val → z ∈ connectedComponentIn B b₂.val → b₁ = b₂ := by
      intro b₁ b₂ h1 h2
      by_contra h12
      have hcc : connectedComponentIn B b₁.val = connectedComponentIn B b₂.val :=
        (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
      have hmem : b₂.val ∈ connectedComponentIn B b₁.val := by
        rw [hcc]
        exact mem_connectedComponentIn (hFB'_sep.1 b₂.val b₂.property)
      exact hFB'_sep.2 b₁.val b₁.property b₂.val b₂.property
        (fun h => h12 (Subtype.ext h)) hmem
    rcases hz₁ with hz₁A | hz₁B <;> rcases hz₂ with hz₂A | hz₂B
    · rcases Set.mem_iUnion.mp hz₁A with ⟨a₁, ha₁⟩
      rcases Set.mem_iUnion.mp hz₂A with ⟨a₂, ha₂⟩
      by_cases h1 : Quotient.mk sV (Sum.inl a₁) = C₁
      · by_cases h2 : Quotient.mk sV (Sum.inl a₂) = C₂
        · rw [ite_eq_left h1] at ha₁; rw [ite_eq_left h2] at ha₂
          have haeq := hAA_eq a₁ a₂ ha₁ ha₂
          exact hne (h1.symm.trans (by rw [haeq]; exact h2))
        · rw [ite_eq_right h2] at ha₂; exact absurd ha₂ (Set.notMem_empty _)
      · rw [ite_eq_right h1] at ha₁; exact absurd ha₁ (Set.notMem_empty _)
    · rcases Set.mem_iUnion.mp hz₁A with ⟨a₁, ha₁⟩
      rcases Set.mem_iUnion.mp hz₂B with ⟨b₂, hb₂⟩
      by_cases h1 : Quotient.mk sV (Sum.inl a₁) = C₁
      · by_cases h2 : Quotient.mk sV (Sum.inr b₂) = C₂
        · rw [ite_eq_left h1] at ha₁; rw [ite_eq_left h2] at hb₂
          exact hne (h1.symm.trans ((hAB_link a₁ b₂ ha₁ hb₂).trans h2))
        · rw [ite_eq_right h2] at hb₂; exact absurd hb₂ (Set.notMem_empty _)
      · rw [ite_eq_right h1] at ha₁; exact absurd ha₁ (Set.notMem_empty _)
    · rcases Set.mem_iUnion.mp hz₁B with ⟨b₁, hb₁⟩
      rcases Set.mem_iUnion.mp hz₂A with ⟨a₂, ha₂⟩
      by_cases h1 : Quotient.mk sV (Sum.inr b₁) = C₁
      · by_cases h2 : Quotient.mk sV (Sum.inl a₂) = C₂
        · rw [ite_eq_left h1] at hb₁; rw [ite_eq_left h2] at ha₂
          exact hne (h1.symm.trans ((hAB_link a₂ b₁ ha₂ hb₁).symm.trans h2))
        · rw [ite_eq_right h2] at ha₂; exact absurd ha₂ (Set.notMem_empty _)
      · rw [ite_eq_right h1] at hb₁; exact absurd hb₁ (Set.notMem_empty _)
    · rcases Set.mem_iUnion.mp hz₁B with ⟨b₁, hb₁⟩
      rcases Set.mem_iUnion.mp hz₂B with ⟨b₂, hb₂⟩
      by_cases h1 : Quotient.mk sV (Sum.inr b₁) = C₁
      · by_cases h2 : Quotient.mk sV (Sum.inr b₂) = C₂
        · rw [ite_eq_left h1] at hb₁; rw [ite_eq_left h2] at hb₂
          have hbeq := hBB_eq b₁ b₂ hb₁ hb₂
          exact hne (h1.symm.trans (by rw [hbeq]; exact h2))
        · rw [ite_eq_right h2] at hb₂; exact absurd hb₂ (Set.notMem_empty _)
      · rw [ite_eq_right h1] at hb₁; exact absurd hb₁ (Set.notMem_empty _)
  have hΩ_compl_open : ∀ C : Q, IsOpen ((A ∪ B) \ Ω C) := by
    intro C
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨hxU, hxnot⟩
    rcases hxU with hxA | hxB
    · refine ⟨connectedComponentIn A x, ?_, hA.connectedComponentIn,
        mem_connectedComponentIn hxA⟩
      intro z hz
      refine ⟨Or.inl (connectedComponentIn_subset A x hz), fun hzΩ => hxnot ?_⟩
      rcases hzΩ with hzA | hzB
      · rcases Set.mem_iUnion.mp hzA with ⟨a, ha⟩
        by_cases hC : Quotient.mk sV (Sum.inl a) = C
        · rw [ite_eq_left hC] at ha
          refine Or.inl (Set.mem_iUnion.mpr ⟨a, ?_⟩)
          rw [ite_eq_left hC, connectedComponentIn_eq ha, ← connectedComponentIn_eq hz]
          exact mem_connectedComponentIn hxA
        · rw [ite_eq_right hC] at ha; exact absurd ha (Set.notMem_empty _)
      · rcases Set.mem_iUnion.mp hzB with ⟨b, hb⟩
        by_cases hC : Quotient.mk sV (Sum.inr b) = C
        · rw [ite_eq_left hC] at hb
          have hzAB : z ∈ A ∩ B :=
            ⟨connectedComponentIn_subset A x hz, connectedComponentIn_subset B b.val hb⟩
          obtain ⟨e, heFAB, hze⟩ := hFAB_cov z hzAB
          have hzeA : z ∈ connectedComponentIn A e :=
            connectedComponentIn_mono e Set.inter_subset_left hze
          have hzeB : z ∈ connectedComponentIn B e :=
            connectedComponentIn_mono e Set.inter_subset_right hze
          have heb : e ∈ connectedComponentIn B b.val := by
            rw [connectedComponentIn_eq hb, ← connectedComponentIn_eq hzeB]
            exact mem_connectedComponentIn (hFAB_sep.1 e heFAB).2
          have hbeq := hbOf_uniq ⟨e, heFAB⟩ b heb
          have hqA : Quotient.mk sV (Sum.inl (aOf ⟨e, heFAB⟩)) = C :=
            (hedge ⟨e, heFAB⟩).trans (by rw [hbeq]; exact hC)
          refine Or.inl (Set.mem_iUnion.mpr ⟨aOf ⟨e, heFAB⟩, ?_⟩)
          rw [ite_eq_left hqA, connectedComponentIn_eq (haOf_mem ⟨e, heFAB⟩),
            connectedComponentIn_eq hzeA, ← connectedComponentIn_eq hz]
          exact mem_connectedComponentIn hxA
        · rw [ite_eq_right hC] at hb; exact absurd hb (Set.notMem_empty _)
    · refine ⟨connectedComponentIn B x, ?_, hB.connectedComponentIn,
        mem_connectedComponentIn hxB⟩
      intro z hz
      refine ⟨Or.inr (connectedComponentIn_subset B x hz), fun hzΩ => hxnot ?_⟩
      rcases hzΩ with hzA | hzB
      · rcases Set.mem_iUnion.mp hzA with ⟨a, ha⟩
        by_cases hC : Quotient.mk sV (Sum.inl a) = C
        · rw [ite_eq_left hC] at ha
          have hzAB : z ∈ A ∩ B :=
            ⟨connectedComponentIn_subset A a.val ha, connectedComponentIn_subset B x hz⟩
          obtain ⟨e, heFAB, hze⟩ := hFAB_cov z hzAB
          have hzeA : z ∈ connectedComponentIn A e :=
            connectedComponentIn_mono e Set.inter_subset_left hze
          have hzeB : z ∈ connectedComponentIn B e :=
            connectedComponentIn_mono e Set.inter_subset_right hze
          have hea : e ∈ connectedComponentIn A a.val := by
            rw [connectedComponentIn_eq ha, ← connectedComponentIn_eq hzeA]
            exact mem_connectedComponentIn (hFAB_sep.1 e heFAB).1
          have haeq := haOf_uniq ⟨e, heFAB⟩ a hea
          have hqB : Quotient.mk sV (Sum.inr (bOf ⟨e, heFAB⟩)) = C :=
            (hedge ⟨e, heFAB⟩).symm.trans (by rw [haeq]; exact hC)
          refine Or.inr (Set.mem_iUnion.mpr ⟨bOf ⟨e, heFAB⟩, ?_⟩)
          rw [ite_eq_left hqB, connectedComponentIn_eq (hbOf_mem ⟨e, heFAB⟩),
            connectedComponentIn_eq hzeB, ← connectedComponentIn_eq hz]
          exact mem_connectedComponentIn hxB
        · rw [ite_eq_right hC] at ha; exact absurd ha (Set.notMem_empty _)
      · rcases Set.mem_iUnion.mp hzB with ⟨b, hb⟩
        by_cases hC : Quotient.mk sV (Sum.inr b) = C
        · rw [ite_eq_left hC] at hb
          refine Or.inr (Set.mem_iUnion.mpr ⟨b, ?_⟩)
          rw [ite_eq_left hC, connectedComponentIn_eq hb, ← connectedComponentIn_eq hz]
          exact mem_connectedComponentIn hxB
        · rw [ite_eq_right hC] at hb; exact absurd hb (Set.notMem_empty _)
  let pick : Q → X := fun C => (hΩ_ne C).choose
  have hpick_mem : ∀ C : Q, pick C ∈ Ω C := fun C => (hΩ_ne C).choose_spec
  have hpick_inj : Function.Injective pick := by
    intro C₁ C₂ hEq
    by_contra hne
    exact Set.disjoint_left.mp (hΩ_disj C₁ C₂ hne) (hpick_mem C₁) (hEq ▸ hpick_mem C₂)
  have hpick_sep : CompSeparated (A ∪ B) (Finset.univ.image pick) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy hconn => ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨C, _, rfl⟩
      exact hΩ_sub C (hpick_mem C)
    · rcases Finset.mem_image.mp hx with ⟨C₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨C₂, _, rfl⟩
      have hCne : C₁ ≠ C₂ := fun h => hxy (by rw [h])
      have hcc_sub : connectedComponentIn (A ∪ B) (pick C₁) ⊆ Ω C₁ := by
        have hpc : IsPreconnected (connectedComponentIn (A ∪ B) (pick C₁)) :=
          isPreconnected_connectedComponentIn
        have hcov : connectedComponentIn (A ∪ B) (pick C₁) ⊆ Ω C₁ ∪ ((A ∪ B) \ Ω C₁) := by
          intro z hz
          by_cases h : z ∈ Ω C₁
          · exact Or.inl h
          · exact Or.inr ⟨connectedComponentIn_subset _ _ hz, h⟩
        have hdisj : (connectedComponentIn (A ∪ B) (pick C₁) ∩ (Ω C₁ ∩ ((A ∪ B) \ Ω C₁))).Nonempty →
            False := by
          rintro ⟨z, _, hz1, _, hz2⟩
          exact hz2 hz1
        have hnot_right : ¬ (connectedComponentIn (A ∪ B) (pick C₁) ∩ ((A ∪ B) \ Ω C₁)).Nonempty :=
          fun hne_r => hdisj (hpc (Ω C₁) ((A ∪ B) \ Ω C₁) (hΩ_open C₁) (hΩ_compl_open C₁)
            hcov ⟨pick C₁, mem_connectedComponentIn (hΩ_sub C₁ (hpick_mem C₁)), hpick_mem C₁⟩
            hne_r)
        intro z hz
        by_contra hznot
        exact hnot_right ⟨z, hz, connectedComponentIn_subset _ _ hz, hznot⟩
      exact Set.disjoint_left.mp (hΩ_disj C₁ C₂ hCne) (hcc_sub hconn) (hpick_mem C₂)
  have hQ_le : Fintype.card Q ≤ cU := by
    have := hU (Finset.univ.image pick) hpick_sep
    rwa [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ] at this
  have hV_bound := card_le_card_eqvGen_add_length L
  have hV_card : Fintype.card V = #FA' + #FB' := by
    simp [V]
  have hFA_le : #FA ≤ #FA' := Finset.card_le_card hFA_sub
  have hFB_le : #FB ≤ #FB' := Finset.card_le_card hFB_sub
  change Fintype.card V ≤ Fintype.card Q + L.length at hV_bound
  omega

private lemma doubleTube_compBound {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hU : IsOpen U) {h : X → ℝ} (hh : Continuous h) {τ εp εm : ℝ}
    (hτ : 0 < τ) (hτεp : τ < εp) (hτεm : τ < εm) {c0 cp cm : ℕ}
    (hc0 : CompBound U c0)
    (hcp : CompBound {x ∈ U | |h x - εp| < τ} cp)
    (hcm : CompBound {x ∈ U | |-h x - εm| < τ} cm) :
    CompBound {x ∈ U | εp - τ < h x ∨ h x < -(εm - τ)} (c0 + cp + cm) := by
  classical
  let Ap : Set X := {x ∈ U | εp - τ < h x}
  let Bp : Set X := {x ∈ U | h x < εp + τ}
  let Am : Set X := {x ∈ U | h x < -(εm - τ)}
  let M : Set X := {x ∈ Bp | -(εm + τ) < h x}
  have hAp_open : IsOpen Ap := hU.inter (isOpen_lt continuous_const hh)
  have hBp_open : IsOpen Bp := hU.inter (isOpen_lt hh continuous_const)
  have hAm_open : IsOpen Am := hU.inter (isOpen_lt hh continuous_const)
  have hM_open : IsOpen M := hBp_open.inter (isOpen_lt continuous_const hh)
  have hAB_union : Ap ∪ Bp = U := by
    ext x; constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hxU
      by_cases hgt : εp - τ < h x
      · exact Or.inl ⟨hxU, hgt⟩
      · exact Or.inr ⟨hxU, by linarith⟩
  have hAB_inter : Ap ∩ Bp = {x ∈ U | |h x - εp| < τ} := by
    ext x
    simp only [Ap, Bp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨⟨hxU, h1⟩, ⟨_, h2⟩⟩; exact ⟨hxU, by linarith, by linarith⟩
    · rintro ⟨hxU, h1, h2⟩; exact ⟨⟨hxU, by linarith⟩, ⟨hxU, by linarith⟩⟩
  have hAM_union : Am ∪ M = Bp := by
    ext x; constructor
    · rintro (⟨hxU, hlt⟩ | ⟨hxB, _⟩)
      · exact ⟨hxU, by linarith⟩
      · exact hxB
    · intro hxB
      by_cases hlt : h x < -(εm - τ)
      · exact Or.inl ⟨hxB.1, hlt⟩
      · exact Or.inr ⟨hxB, by linarith⟩
  have hAM_inter : Am ∩ M = {x ∈ U | |-h x - εm| < τ} := by
    ext x
    simp only [Am, M, Bp, Set.mem_inter_iff, Set.mem_ofPred_eq, abs_lt]
    constructor
    · rintro ⟨⟨hxU, h1⟩, ⟨_, h2⟩⟩; exact ⟨hxU, by linarith, by linarith⟩
    · rintro ⟨hxU, h1, h2⟩; exact ⟨⟨hxU, by linarith⟩, ⟨⟨hxU, by linarith⟩, by linarith⟩⟩
  have hBp_bound : CompBound Bp (c0 + cp) := by
    intro FB hFB
    have h := mayerVietoris_compBound hAp_open hBp_open (hAB_union.symm ▸ hc0)
      (hAB_inter.symm ▸ hcp) ∅ FB
      ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
      hFB
    simpa using h
  obtain ⟨FBp, hFBp_sep, _, hFBp_cov⟩ := compBound_exists_max hBp_bound
  have hBp_exact : CompBound Bp #FBp := by
    intro G hG
    let gMap : {x // x ∈ G} → {e // e ∈ FBp} := fun x =>
      ⟨(hFBp_cov x.val (hG.1 x.val x.property)).choose,
        (hFBp_cov x.val (hG.1 x.val x.property)).choose_spec.1⟩
    have hgMap_inj : Function.Injective gMap := by
      intro x y hxy
      by_contra hne
      have hx := (hFBp_cov x.val (hG.1 x.val x.property)).choose_spec.2
      have hy := (hFBp_cov y.val (hG.1 y.val y.property)).choose_spec.2
      have heeq : (gMap x).val = (gMap y).val := congrArg Subtype.val hxy
      change x.val ∈ connectedComponentIn Bp (gMap x).val at hx
      change y.val ∈ connectedComponentIn Bp (gMap y).val at hy
      rw [← heeq] at hy
      have hcc : connectedComponentIn Bp (gMap x).val = connectedComponentIn Bp x.val :=
        connectedComponentIn_eq hx
      rw [hcc] at hy
      exact hG.2 x.val x.property y.val y.property (fun h => hne (Subtype.ext h)) hy
    calc #G = Fintype.card {x // x ∈ G} := (Fintype.card_coe G).symm
      _ ≤ Fintype.card {e // e ∈ FBp} := Fintype.card_le_of_injective gMap hgMap_inj
      _ = #FBp := Fintype.card_coe FBp
  intro F hF
  let Fp : Finset X := F.filter fun x => εp - τ < h x
  let Fm : Finset X := F.filter fun x => h x < -(εm - τ)
  have hF_split : #F = #Fp + #Fm := by
    have hunion : Fp ∪ Fm = F := by
      ext x
      simp only [Fp, Fm, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases (hF.1 x hx).2 with hpos | hneg
        · exact Or.inl ⟨hx, hpos⟩
        · exact Or.inr ⟨hx, hneg⟩
    have hdisj : Disjoint Fp Fm := by
      rw [Finset.disjoint_left]
      intro x hxp hxm
      simp only [Fp, Fm, Finset.mem_filter] at hxp hxm
      linarith
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hFp_sep : CompSeparated Ap Fp := by
    refine ⟨fun x hx => ?_, fun a ha b hb hab hmem => ?_⟩
    · simp only [Fp, Finset.mem_filter] at hx
      exact ⟨(hF.1 x hx.1).1, hx.2⟩
    · simp only [Fp, Finset.mem_filter] at ha hb
      have hsub : Ap ⊆ {x ∈ U | εp - τ < h x ∨ h x < -(εm - τ)} := fun z hz =>
        ⟨hz.1, Or.inl hz.2⟩
      exact hF.2 a ha.1 b hb.1 hab (connectedComponentIn_mono a hsub hmem)
  have hFm_sep : CompSeparated Am Fm := by
    refine ⟨fun x hx => ?_, fun a ha b hb hab hmem => ?_⟩
    · simp only [Fm, Finset.mem_filter] at hx
      exact ⟨(hF.1 x hx.1).1, hx.2⟩
    · simp only [Fm, Finset.mem_filter] at ha hb
      have hsub : Am ⊆ {x ∈ U | εp - τ < h x ∨ h x < -(εm - τ)} := fun z hz =>
        ⟨hz.1, Or.inr hz.2⟩
      exact hF.2 a ha.1 b hb.1 hab (connectedComponentIn_mono a hsub hmem)
  have h1 := mayerVietoris_compBound hAp_open hBp_open (hAB_union.symm ▸ hc0)
    (hAB_inter.symm ▸ hcp) Fp FBp hFp_sep hFBp_sep
  have h2 := mayerVietoris_compBound hAm_open hM_open (hAM_union.symm ▸ hBp_exact)
    (hAM_inter.symm ▸ hcm) Fm ∅ hFm_sep
    ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
  simp only [Finset.card_empty, add_zero] at h2
  omega

/-! ### Section 4B: Locally connected ball, linear surjectivity, and first-order descent -/

private lemma convex_closedBall_sq {n : ℕ} (R : ℝ) :
    Convex ℝ {x : Fin n → ℝ | ∑ j : Fin n, x j ^ 2 ≤ R} := by
  intro x hx y hy a b ha hb hab
  change ∑ j : Fin n, (a * x j + b * y j) ^ 2 ≤ R
  have hterm : ∀ j : Fin n, (a * x j + b * y j) ^ 2 ≤ a * x j ^ 2 + b * y j ^ 2 := by
    intro j
    have hsq : 0 ≤ a * b * (x j - y j) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : a * x j ^ 2 + b * y j ^ 2 - (a * x j + b * y j) ^ 2 =
        a * b * (x j - y j) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; ring
    linarith
  calc ∑ j : Fin n, (a * x j + b * y j) ^ 2
      ≤ ∑ j : Fin n, (a * x j ^ 2 + b * y j ^ 2) := Finset.sum_le_sum fun j _ => hterm j
    _ = a * (∑ j : Fin n, x j ^ 2) + b * (∑ j : Fin n, y j ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = R := by rw [← add_mul, hab, one_mul]

private lemma locallyConnectedSpace_closedBall_sq {n : ℕ} (R : ℝ) :
    LocallyConnectedSpace {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} :=
  letI : LocallyPathConnectedSpace {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} :=
    (convex_closedBall_sq R).locallyPathConnectedSpace
  inferInstance

private lemma exists_dot_eq_of_linearIndependent {n : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → Fin n → ℝ)
    (hli : ∀ c : ι → ℝ, (∀ j : Fin n, ∑ a : ι, c a * w a j = 0) → ∀ a : ι, c a = 0)
    (rhs : ι → ℝ) :
    ∃ v : Fin n → ℝ, ∀ a : ι, ∑ j : Fin n, w a j * v j = rhs a := by
  let M : Matrix ι (Fin n) ℝ := Matrix.of w
  have hinj : Function.Injective M.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    funext a
    refine hli c (fun j => ?_) a
    have hj := congrFun hc j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, M, Pi.zero_apply] at hj
    have hcomm : (∑ b : ι, c b * w b j) = ∑ b : ι, w b j * c b :=
      Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hcomm]
    exact hj
  have hrankT : M.transpose.rank = Fintype.card ι := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  have hrank : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Module.finrank ℝ (ι → ℝ) := by
    rw [Matrix.finrank_range_mulVecLin, ← Matrix.rank_transpose M, hrankT, Module.finrank_pi]
  have htop : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrank
  have hmem : rhs ∈ LinearMap.range M.mulVecLin := by rw [htop]; trivial
  obtain ⟨v, hv⟩ := hmem
  refine ⟨v, fun a => ?_⟩
  have ha := congrFun hv a
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M] using ha

private lemma compBound_variety_inter_ball {n d k : ℕ}
    (h : Fin k → MvPolynomial (Fin n) ℝ) (hd : ∀ r, (h r).totalDegree ≤ d)
    {R : ℝ} (hR : 1 ≤ R) :
    let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
    let V : Set (Fin n → ℝ) := {x | ∀ r : Fin k, eval x (h r) = 0}
    CompBound (V ∩ BX) (2 * (2 * max d 2 + 1) ^ n) := by
  classical
  intro BX V F hF
  have hX_compact : IsCompact BX := by
    simpa [BX] using isCompact_sum_pow_le (n := n) (p := 1) le_rfl hR
  have hV_closed : IsClosed V := by
    have : V = ⋂ r : Fin k, {x : Fin n → ℝ | eval x (h r) = 0} := by ext x; simp [V]
    rw [this]
    exact isClosed_iInter fun r => isClosed_eq (continuous_eval (h r)) continuous_const
  have hVX_compact : IsCompact (V ∩ BX) := hX_compact.inter_left hV_closed
  have : CompactSpace (V ∩ BX : Set (Fin n → ℝ)) := isCompact_iff_compactSpace.mp hVX_compact
  let bdryB : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 = R}
  let F₁ : Finset (Fin n → ℝ) :=
    F.filter fun a => Disjoint (connectedComponentIn (V ∩ BX) a) bdryB
  let F₂ : Finset (Fin n → ℝ) :=
    F.filter fun a => ¬ Disjoint (connectedComponentIn (V ∩ BX) a) bdryB
  have hF_split : #F = #F₁ + #F₂ := by
    have hunion : F₁ ∪ F₂ = F := by
      ext a
      simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Bound `#F₁ ≤ (2 * d + 1) ^ n ≤ (2 * max d 2 + 1) ^ n`.
  have hF₁_bound : #F₁ ≤ (2 * max d 2 + 1) ^ n := by
    have hF₁_V : ∀ a ∈ F₁, ∀ r : Fin k, eval a (h r) = 0 := fun a ha =>
      (hF.1 a (Finset.mem_filter.mp ha).1).1
    have hF₁_sep : ∀ a ∈ F₁, ∀ b ∈ F₁, a ≠ b → b ∉ connectedComponentIn V a := by
      intro a ha b hb hab hmemV
      have haF : a ∈ F := (Finset.mem_filter.mp ha).1
      have hbF : b ∈ F := (Finset.mem_filter.mp hb).1
      have haDisj : Disjoint (connectedComponentIn (V ∩ BX) a) bdryB := (Finset.mem_filter.mp ha).2
      let aY : (V ∩ BX : Set (Fin n → ℝ)) := ⟨a, hF.1 a haF⟩
      let BY : Set (V ∩ BX : Set (Fin n → ℝ)) := {y | y.val ∈ bdryB}
      have hBY_compact : IsCompact BY := by
        have hcont : Continuous fun y : (V ∩ BX : Set (Fin n → ℝ)) => ∑ j : Fin n, y.val j ^ 2 :=
          continuous_finsetSum Finset.univ fun j _ =>
            ((continuous_apply j).comp continuous_subtypeVal).pow 2
        exact (isClosed_eq hcont continuous_const).isCompact
      let ιC := {W : Set (V ∩ BX : Set (Fin n → ℝ)) // IsClopen W ∧ aY ∈ W}
      have : Nonempty ιC := ⟨⟨Set.univ, isClopen_univ, Set.mem_univ _⟩⟩
      have hdir : Directed (· ⊇ ·) (fun W : ιC => W.val) := fun W₁ W₂ =>
        ⟨⟨W₁.val ∩ W₂.val, W₁.property.1.inter W₂.property.1, W₁.property.2, W₂.property.2⟩,
          Set.inter_subset_left, Set.inter_subset_right⟩
      have hdisj_iInter : Disjoint BY (⋂ W : ιC, W.val) := by
        rw [← connectedComponent_eq_iInter_isClopen aY, Set.disjoint_left]
        intro y hyB hyC
        have hconn_img : IsConnected (Subtype.val '' connectedComponent aY) :=
          isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn
        have hsub_VX : Subtype.val '' connectedComponent aY ⊆ V ∩ BX := by
          rintro _ ⟨z, _, rfl⟩; exact z.property
        have hsub_cc : Subtype.val '' connectedComponent aY ⊆ connectedComponentIn (V ∩ BX) a :=
          hconn_img.isPreconnected.subset_connectedComponentIn
            ⟨aY, mem_connectedComponent, rfl⟩ hsub_VX
        exact Set.disjoint_left.mp haDisj (hsub_cc ⟨y, hyC, rfl⟩) hyB
      obtain ⟨⟨W, hW_clopen, haW⟩, hdisjW⟩ :=
        hBY_compact.elim_directed_family_closed (fun W : ιC => W.val)
          (fun W => W.property.1.isClosed) hdisj_iInter hdir
      let W' : Set (Fin n → ℝ) := Subtype.val '' W
      have hW'_compact : IsCompact W' := hW_clopen.isClosed.isCompact.image continuous_subtypeVal
      have hO2_open : IsOpen W'ᶜ := hW'_compact.isClosed.isOpen_compl
      obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hW_clopen.isOpen
      have hBR_int_open : IsOpen {x : Fin n → ℝ | ∑ j : Fin n, x j ^ 2 < R} :=
        isOpen_lt (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).pow 2)
          continuous_const
      let O₁ : Set (Fin n → ℝ) := O ∩ {x : Fin n → ℝ | ∑ j : Fin n, x j ^ 2 < R}
      have hO₁_open : IsOpen O₁ := hO_open.inter hBR_int_open
      have hW'_eq : W' = V ∩ O₁ := by
        ext x
        constructor
        · rintro ⟨y, hyW, rfl⟩
          have hyO : y.val ∈ O := by rw [← hO_eq] at hyW; exact hyW
          have hnotB : y ∉ BY := fun hB => Set.disjoint_left.mp hdisjW hB hyW
          have hlt : ∑ j : Fin n, y.val j ^ 2 < R := lt_of_le_of_ne y.property.2 hnotB
          exact ⟨y.property.1, hyO, hlt⟩
        · rintro ⟨hxV, hxO, hxlt⟩
          have hxX : x ∈ BX := show ∑ j : Fin n, x j ^ 2 ≤ R from le_of_lt hxlt
          have hmemW : (⟨x, hxV, hxX⟩ : (V ∩ BX : Set (Fin n → ℝ))) ∈ W := by
            rw [← hO_eq]; exact hxO
          exact ⟨⟨x, hxV, hxX⟩, hmemW, rfl⟩
      have hcc_sub : connectedComponentIn V a ⊆ W' := by
        have hpc : IsPreconnected (connectedComponentIn V a) := isPreconnected_connectedComponentIn
        have hcov : connectedComponentIn V a ⊆ O₁ ∪ W'ᶜ := fun z hz => by
          by_cases h : z ∈ W'
          · exact Or.inl ((Set.ext_iff.mp hW'_eq z).mp h).2
          · exact Or.inr h
        have haO1 : a ∈ O₁ := ((Set.ext_iff.mp hW'_eq a).mp ⟨aY, haW, rfl⟩).2
        have hnot_r : ¬ (connectedComponentIn V a ∩ W'ᶜ).Nonempty := by
          intro hne_r
          obtain ⟨z, hzcc, hz1, hz2⟩ :=
            hpc O₁ W'ᶜ hO₁_open hO2_open hcov
              ⟨a, mem_connectedComponentIn (hF.1 a haF).1, haO1⟩ hne_r
          exact hz2 ((Set.ext_iff.mp hW'_eq z).mpr ⟨connectedComponentIn_subset V a hzcc, hz1⟩)
        intro z hz
        by_contra hznot
        exact hnot_r ⟨z, hz, hznot⟩
      have hW'_sub : W' ⊆ V ∩ BX := by rintro _ ⟨y, _, rfl⟩; exact y.property
      have hcc_in_VX : connectedComponentIn V a ⊆ V ∩ BX := hcc_sub.trans hW'_sub
      have hb_VX : b ∈ connectedComponentIn (V ∩ BX) a :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hF.1 a haF).1) hcc_in_VX hmemV
      exact hF.2 a haF b hbF hab hb_VX
    have hcard := card_components_mvPolyZero_le h hd F₁ hF₁_V hF₁_sep
    exact hcard.trans (Nat.pow_le_pow_left (by omega) n)
  -- Bound `#F₂ ≤ (2 * max d 2 + 1) ^ n` using `V ∩ bdryB`.
  have hF₂_bound : #F₂ ≤ (2 * max d 2 + 1) ^ n := by
    have hz_ex : ∀ a ∈ F₂, ∃ z : Fin n → ℝ, z ∈ connectedComponentIn (V ∩ BX) a ∧ z ∈ bdryB := by
      intro a ha
      have hnd := (Finset.mem_filter.mp ha).2
      rw [Set.not_disjoint_iff] at hnd
      exact hnd
    let zMap : {a // a ∈ F₂} → (Fin n → ℝ) := fun a => (hz_ex a.val a.property).choose
    have hz_cc : ∀ a : {a // a ∈ F₂}, zMap a ∈ connectedComponentIn (V ∩ BX) a.val :=
      fun a => (hz_ex a.val a.property).choose_spec.1
    have hz_B : ∀ a : {a // a ∈ F₂}, zMap a ∈ bdryB :=
      fun a => (hz_ex a.val a.property).choose_spec.2
    have hz_inj : Function.Injective zMap := by
      intro a b hEq
      by_contra hne
      have haF : a.val ∈ F := (Finset.mem_filter.mp a.property).1
      have hbF : b.val ∈ F := (Finset.mem_filter.mp b.property).1
      have hza := hz_cc a
      have hzb := hz_cc b
      rw [← hEq] at hzb
      have hcc : connectedComponentIn (V ∩ BX) a.val = connectedComponentIn (V ∩ BX) b.val :=
        (connectedComponentIn_eq hza).trans (connectedComponentIn_eq hzb).symm
      have hb_in : b.val ∈ connectedComponentIn (V ∩ BX) a.val := by
        rw [hcc]; exact mem_connectedComponentIn (hF.1 b.val hbF)
      exact hF.2 a.val haF b.val hbF (fun h => hne (Subtype.ext h)) hb_in
    let hExt : Fin (k + 1) → MvPolynomial (Fin n) ℝ := fun r =>
      if hr : r.val < k then h ⟨r.val, hr⟩ else (∑ j : Fin n, X j ^ 2) - C R
    have hhExt_deg : ∀ r : Fin (k + 1), (hExt r).totalDegree ≤ max d 2 := by
      intro r
      by_cases hr : r.val < k
      · simp only [hExt, dite_eq_left hr]
        exact (hd _).trans (le_max_left d 2)
      · simp only [hExt, dite_eq_right hr]
        have hsum_deg : (∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ 2).totalDegree ≤ 2 := by
          refine totalDegree_finsetSum_le fun j _ => ?_
          rw [totalDegree_X_pow]
        have hsub_deg :
            ((∑ j : Fin n, (X j : MvPolynomial (Fin n) ℝ) ^ 2) - C R).totalDegree ≤ 2 :=
          (totalDegree_sub _ _).trans (max_le hsum_deg (by simp))
        exact hsub_deg.trans (le_max_right d 2)
    have hVext_eq : {x : Fin n → ℝ | ∀ r : Fin (k + 1), eval x (hExt r) = 0} = V ∩ bdryB := by
      ext x
      constructor
      · intro hx
        refine ⟨fun r => ?_, ?_⟩
        · have hr := hx r.castSucc
          simp only [hExt, dite_eq_left r.isLt, Fin.val_castSucc, Fin.eta] at hr
          exact hr
        · have hlast := hx (Fin.last k)
          have hnot : ¬ (Fin.last k).val < k := by simp
          simp only [hExt, dite_eq_right hnot, map_sub, map_sum, map_pow, eval_X, eval_C] at hlast
          change ∑ j : Fin n, x j ^ 2 = R
          linarith
      · rintro ⟨hxV, hxB⟩ r
        by_cases hr : r.val < k
        · simp only [hExt, dite_eq_left hr]
          exact hxV ⟨r.val, hr⟩
        · simp only [hExt, dite_eq_right hr, map_sub, map_sum, map_pow, eval_X, eval_C]
          have hsq : ∑ j : Fin n, x j ^ 2 = R := hxB
          linarith
    let Z : Finset (Fin n → ℝ) := Finset.univ.image zMap
    have hZ_card : #Z = #F₂ := by
      rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_coe]
    have hZ_V : ∀ z ∈ Z, ∀ r : Fin (k + 1), eval z (hExt r) = 0 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
      have hmem : zMap a ∈ V ∩ bdryB :=
        ⟨(connectedComponentIn_subset _ _ (hz_cc a)).1, hz_B a⟩
      exact (Set.ext_iff.mp hVext_eq (zMap a)).mpr hmem
    have hZ_sep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
        z₂ ∉ connectedComponentIn
          {x : Fin n → ℝ | ∀ r : Fin (k + 1), eval x (hExt r) = 0} z₁ := by
      intro z₁ hz₁ z₂ hz₂ hne hconn
      rcases Finset.mem_image.mp hz₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨b, _, rfl⟩
      have hab : a.val ≠ b.val := fun h => hne (by rw [Subtype.ext h])
      rw [hVext_eq] at hconn
      have hsub_VX : V ∩ bdryB ⊆ V ∩ BX := fun x ⟨hxV, hxB⟩ => ⟨hxV, le_of_eq hxB⟩
      have hconn_VX : zMap b ∈ connectedComponentIn (V ∩ BX) (zMap a) :=
        connectedComponentIn_mono (zMap a) hsub_VX hconn
      have hcc_ab : connectedComponentIn (V ∩ BX) a.val = connectedComponentIn (V ∩ BX) b.val :=
        (connectedComponentIn_eq (hz_cc a)).trans
          ((connectedComponentIn_eq hconn_VX).trans (connectedComponentIn_eq (hz_cc b)).symm)
      have haF : a.val ∈ F := (Finset.mem_filter.mp a.property).1
      have hbF : b.val ∈ F := (Finset.mem_filter.mp b.property).1
      have hb_in : b.val ∈ connectedComponentIn (V ∩ BX) a.val := by
        rw [hcc_ab]; exact mem_connectedComponentIn (hF.1 b.val hbF)
      exact hF.2 a.val haF b.val hbF hab hb_in
    have hcard := card_components_mvPolyZero_le hExt hhExt_deg Z hZ_V hZ_sep
    exact hZ_card ▸ hcard
  omega

private lemma exists_pos_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' 0) (hneg : f' < 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : ℝ, 0 < u → u ≤ t → f u < f 0 := by
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hmem : Set.Iio (0 : ℝ) ∈ nhds f' := Iio_mem_nhds hneg
  have hev := htend.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  refine ⟨r / 2, by linarith, fun u hu0 hur => ?_⟩
  have hdist : dist u 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]; linarith
  have hslope : u⁻¹ * (f u - f 0) < 0 := by
    simpa [smul_eq_mul] using hr hdist (ne_of_gt hu0)
  have hsub : f u - f 0 < 0 := by
    have := mul_lt_mul_of_pos_left hslope hu0
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hu0), one_mul] at this
    exact this
  linarith

/-! ### Section 4C: Zero-log Warren sign-pattern theorems -/

private lemma pascal_warren_sum (β : ℕ → ℕ) (ℓ c : ℕ) :
    (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (c + j)) +
      2 * (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (c + 1 + j)) =
    ∑ j ∈ Finset.range (ℓ + 2), 2 ^ j * (ℓ + 1).choose j * β (c + j) := by
  have hsplit_rhs :
      (∑ j ∈ Finset.range (ℓ + 2), 2 ^ j * (ℓ + 1).choose j * β (c + j)) =
      β c + ∑ j ∈ Finset.range (ℓ + 1),
        2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsplit_lhs1 :
      (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (c + j)) =
      β c + ∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose (j + 1) * β (c + (j + 1)) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hsplit_rhs2 :
      (∑ j ∈ Finset.range (ℓ + 1),
        2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1))) =
      (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1))) +
        2 ^ (ℓ + 1) * 1 * β (c + (ℓ + 1)) := by
    rw [Finset.sum_range_succ]
    simp
  have hsplit_lhs2 :
      2 * (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (c + 1 + j)) =
      (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose j * β (c + (j + 1))) +
        2 ^ (ℓ + 1) * 1 * β (c + (ℓ + 1)) := by
    have hidx : ∀ j, c + 1 + j = c + (j + 1) := fun j => by omega
    rw [Finset.sum_range_succ]
    sum_ring [hidx, Nat.choose_self, pow_succ']
  rw [hsplit_rhs, hsplit_rhs2, hsplit_lhs1, hsplit_lhs2]
  have hmid :
      (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose (j + 1) * β (c + (j + 1))) +
        (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose j * β (c + (j + 1))) =
      ∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1)) := by
    sum_ring [Nat.choose_succ_succ]
  omega

private def maxAbsPoly {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin m)) (s : Fin m → Bool) (x : Fin n → ℝ) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun r => |eval x (hPoly r (s r))| else 0

private lemma continuous_maxAbsPoly {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin m)) (s : Fin m → Bool) :
    Continuous (maxAbsPoly hPoly S s) := by
  by_cases hS : S.Nonempty
  · rw [show maxAbsPoly hPoly S s = fun x => S.sup' hS fun r => |eval x (hPoly r (s r))| from
      funext fun _ => dite_eq_left hS]
    exact Continuous.finset_sup'_apply hS fun r _ => (continuous_eval (hPoly r (s r))).abs
  · rw [show maxAbsPoly hPoly S s = fun _ => 0 from funext fun _ => dite_eq_right hS]
    exact continuous_const

private def critInt {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (S : Finset (Fin m)) (s : Fin m → Bool) : Set (Fin n → ℝ) :=
  {x ∈ X | ∃ lam : Fin m → ℝ, (∃ r ∈ S, |lam r| = 1) ∧ (∀ r ∈ S, |lam r| ≤ 1) ∧
    (∀ r ∉ S, lam r = 0) ∧
    ∀ j : Fin n, ∑ r ∈ S, lam r * eval x (pderiv j (hPoly r (s r))) = 0}

private def critBdry {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (R : ℝ) (S : Finset (Fin m)) (s : Fin m → Bool) :
    Set (Fin n → ℝ) :=
  {x ∈ X | ∑ j : Fin n, x j ^ 2 = R ∧ ∃ lam : Fin m → ℝ, ∃ μ : ℝ,
    ((∃ r ∈ S, |lam r| = 1) ∨ |μ| = 1) ∧ (∀ r ∈ S, |lam r| ≤ 1) ∧ |μ| ≤ 1 ∧
    (∀ r ∉ S, lam r = 0) ∧
    ∀ j : Fin n, (∑ r ∈ S, lam r * eval x (pderiv j (hPoly r (s r)))) + 2 * μ * x j = 0}

private lemma isCompact_critInt {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) (S : Finset (Fin m)) (s : Fin m → Bool) :
    IsCompact (critInt hPoly X S s) := by
  let Qlam : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1
  have hprod_comp : IsCompact (X ×ˢ Qlam) :=
    hX.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  let Kpair : Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
    {p ∈ X ×ˢ Qlam |
      (∃ r ∈ S, |p.2 r| = 1) ∧ (∀ r ∉ S, p.2 r = 0) ∧
      ∀ j : Fin n, ∑ r ∈ S, p.2 r * eval p.1 (pderiv j (hPoly r (s r))) = 0}
  have hKpair_closed : IsClosed Kpair := by
    have h1 : IsClosed (X ×ˢ Qlam) := hprod_comp.isClosed
    have h2 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) | ∃ r ∈ S, |p.2 r| = 1} := by
      have : {p : (Fin n → ℝ) × (Fin m → ℝ) | ∃ r ∈ S, |p.2 r| = 1} =
          ⋃ r ∈ S, {p | |p.2 r| = 1} := by ext p; simp
      rw [this]
      exact S.finite_toSet.isClosed_biUnion fun r _ =>
        isClosed_eq ((continuous_apply r).comp continuous_snd).abs continuous_const
    have h3 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) | ∀ r ∉ S, p.2 r = 0} := by
      have : {p : (Fin n → ℝ) × (Fin m → ℝ) | ∀ r ∉ S, p.2 r = 0} =
          ⋂ r ∈ (Finset.univ \ S), {p | p.2 r = 0} := by ext p; simp
      rw [this]
      exact isClosed_biInter fun r _ =>
        isClosed_eq ((continuous_apply r).comp continuous_snd) continuous_const
    have h4 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) |
        ∀ j : Fin n, ∑ r ∈ S, p.2 r * eval p.1 (pderiv j (hPoly r (s r))) = 0} := by
      have : {p : (Fin n → ℝ) × (Fin m → ℝ) |
          ∀ j : Fin n, ∑ r ∈ S, p.2 r * eval p.1 (pderiv j (hPoly r (s r))) = 0} =
          ⋂ j : Fin n, {p | ∑ r ∈ S, p.2 r * eval p.1 (pderiv j (hPoly r (s r))) = 0} := by
        ext p; simp
      rw [this]
      refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum S fun r _ =>
        ((continuous_apply r).comp continuous_snd).mul
          ((continuous_eval (pderiv j (hPoly r (s r)))).comp continuous_fst)
    exact h1.inter (h2.inter (h3.inter h4))
  have hKpair_comp : IsCompact Kpair :=
    hprod_comp.of_isClosed_subset hKpair_closed fun _ hp => hp.1
  have himg : Prod.fst '' Kpair = critInt hPoly X S s := by
    ext x
    constructor
    · rintro ⟨⟨x', lam⟩, ⟨⟨hxX, hlamQ⟩, hr1, hnot, hgrad⟩, rfl⟩
      exact ⟨hxX, lam, hr1, fun r _ => abs_le.mpr (hlamQ r (Set.mem_univ r)), hnot, hgrad⟩
    · rintro ⟨hxX, lam, hr1, hlam_b, hnot, hgrad⟩
      refine ⟨(x, lam), ⟨⟨hxX, fun r _ => ?_⟩, hr1, hnot, hgrad⟩, rfl⟩
      change lam r ∈ Set.Icc (-1 : ℝ) 1
      by_cases hr : r ∈ S
      · exact abs_le.mp (hlam_b r hr)
      · rw [hnot r hr]; norm_num
  rw [← himg]
  exact hKpair_comp.image continuous_fst

private lemma isCompact_critBdry {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) (R : ℝ) (S : Finset (Fin m)) (s : Fin m → Bool) :
    IsCompact (critBdry hPoly X R S s) := by
  let Qlam : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1
  let Qμ : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hprod_comp : IsCompact (X ×ˢ (Qlam ×ˢ Qμ)) :=
    hX.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc)
  let Ktrip : Set ((Fin n → ℝ) × (Fin m → ℝ) × ℝ) :=
    {p ∈ X ×ˢ (Qlam ×ˢ Qμ) |
      (∑ j : Fin n, p.1 j ^ 2 = R) ∧ ((∃ r ∈ S, |p.2.1 r| = 1) ∨ |p.2.2| = 1) ∧
      (∀ r ∉ S, p.2.1 r = 0) ∧
      ∀ j : Fin n,
        (∑ r ∈ S, p.2.1 r * eval p.1 (pderiv j (hPoly r (s r)))) + 2 * p.2.2 * p.1 j = 0}
  have hKtrip_closed : IsClosed Ktrip := by
    have h2 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∑ j : Fin n, p.1 j ^ 2 = R} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp continuous_fst).pow 2) continuous_const
    have h3 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ |
        (∃ r ∈ S, |p.2.1 r| = 1) ∨ |p.2.2| = 1} := by
      have h3a : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∃ r ∈ S, |p.2.1 r| = 1} := by
        rw [show {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∃ r ∈ S, |p.2.1 r| = 1} =
            ⋃ r ∈ S, {p | |p.2.1 r| = 1} by ext p; simp]
        exact S.finite_toSet.isClosed_biUnion fun r _ =>
          isClosed_eq ((continuous_apply r).comp (continuous_fst.comp continuous_snd)).abs
            continuous_const
      exact h3a.union (isClosed_eq (continuous_snd.comp continuous_snd).abs continuous_const)
    have h4 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∀ r ∉ S, p.2.1 r = 0} := by
      rw [show {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∀ r ∉ S, p.2.1 r = 0} =
          ⋂ r ∈ (Finset.univ \ S), {p | p.2.1 r = 0} by ext p; simp]
      exact isClosed_biInter fun r _ =>
        isClosed_eq ((continuous_apply r).comp (continuous_fst.comp continuous_snd))
          continuous_const
    have h5 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ |
        ∀ j : Fin n, (∑ r ∈ S, p.2.1 r * eval p.1 (pderiv j (hPoly r (s r)))) +
          2 * p.2.2 * p.1 j = 0} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
      exact (continuous_finsetSum S fun r _ =>
          ((continuous_apply r).comp (continuous_fst.comp continuous_snd)).mul
            ((continuous_eval (pderiv j (hPoly r (s r)))).comp continuous_fst)).add
        ((continuous_const.mul (continuous_snd.comp continuous_snd)).mul
          ((continuous_apply j).comp continuous_fst))
    exact hprod_comp.isClosed.inter (h2.inter (h3.inter (h4.inter h5)))
  have hKtrip_comp : IsCompact Ktrip :=
    hprod_comp.of_isClosed_subset hKtrip_closed fun _ hp => hp.1
  have himg : Prod.fst '' Ktrip = critBdry hPoly X R S s := by
    ext x
    constructor
    · rintro ⟨⟨x', lam, μ⟩, ⟨⟨hxX, hlamQ, hμQ⟩, hsq, hor1, hnot, hgrad⟩, rfl⟩
      exact ⟨hxX, hsq, lam, μ, hor1,
        fun r _ => abs_le.mpr (hlamQ r (Set.mem_univ r)), abs_le.mpr hμQ, hnot, hgrad⟩
    · rintro ⟨hxX, hsq, lam, μ, hor1, hlam_b, hμ_b, hnot, hgrad⟩
      refine ⟨(x, lam, μ), ⟨⟨hxX, fun r _ => ?_, abs_le.mp hμ_b⟩, hsq, hor1, hnot, hgrad⟩, rfl⟩
      by_cases hr : r ∈ S
      · exact abs_le.mp (hlam_b r hr)
      · change lam r ∈ Set.Icc (-1 : ℝ) 1; rw [hnot r hr]; norm_num
  rw [← himg]
  exact hKtrip_comp.image continuous_fst

private lemma exists_good_tube_width {n m : ℕ}
    (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ)
    (hT1 : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      (∑ j : Fin n, x j ^ 2 ≤ R) → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0)
    (hT2 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s →
      ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0)
    (hT3 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R S s →
      ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0) :
    let X : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
    ∃ τ : ℝ, 0 < τ ∧ τ < δ / 8 ∧
      (∀ (S : Finset (Fin m)), #S = n + 1 → ∀ s : Fin m → Bool,
        ∀ x ∈ X, τ ≤ maxAbsPoly hPoly S s x) ∧
      (∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ s : Fin m → Bool,
        (∀ x ∈ critInt hPoly X S s, τ ≤ maxAbsPoly hPoly S s x) ∧
        (∀ x ∈ critBdry hPoly X R S s, τ ≤ maxAbsPoly hPoly S s x)) := by
  classical
  intro X
  have hX_compact : IsCompact X := by
    simpa [X] using isCompact_sum_pow_le (n := n) (p := 1) le_rfl hR
  have hpos_on : ∀ (S : Finset (Fin m)) (s : Fin m → Bool) (K : Set (Fin n → ℝ)),
      IsCompact K → (∀ x ∈ K, 0 < maxAbsPoly hPoly S s x) →
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, t ≤ maxAbsPoly hPoly S s x := by
    intro S s K hKc hKpos
    by_cases hKne : K.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ :=
        hKc.exists_isMinOn hKne (continuous_maxAbsPoly hPoly S s).continuousOn
      exact ⟨maxAbsPoly hPoly S s x₀, hKpos x₀ hx₀, fun x hx => hmin hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun _ hx => absurd (hKne ▸ hx) (Set.notMem_empty _)⟩
  have h1 : ∀ idx : {S : Finset (Fin m) // #S = n + 1} × (Fin m → Bool),
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ X, t ≤ maxAbsPoly hPoly idx.1.val idx.2 x := by
    rintro ⟨⟨S, hS⟩, s⟩
    refine hpos_on S s X hX_compact fun x hx => ?_
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hrS, hrne⟩ := hT1 S hS s x hx
    simp only [maxAbsPoly, dite_eq_left hSne]
    exact lt_of_lt_of_le (abs_pos.mpr hrne)
      (Finset.le_sup' (fun r => |eval x (hPoly r (s r))|) hrS)
  have h2 : ∀ idx : {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ n} × (Fin m → Bool),
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ critInt hPoly X idx.1.val idx.2,
        t ≤ maxAbsPoly hPoly idx.1.val idx.2 x := by
    rintro ⟨⟨S, hS1, hSn⟩, s⟩
    refine hpos_on S s (critInt hPoly X S s) (isCompact_critInt hPoly hX_compact S s) fun x hx => ?_
    have hSne : S.Nonempty := Finset.card_pos.mp hS1
    obtain ⟨r, hrS, hrne⟩ := hT2 S hS1 hSn s x hx
    simp only [maxAbsPoly, dite_eq_left hSne]
    exact lt_of_lt_of_le (abs_pos.mpr hrne)
      (Finset.le_sup' (fun r => |eval x (hPoly r (s r))|) hrS)
  have h3 : ∀ idx : {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ n} × (Fin m → Bool),
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ critBdry hPoly X R idx.1.val idx.2,
        t ≤ maxAbsPoly hPoly idx.1.val idx.2 x := by
    rintro ⟨⟨S, hS1, hSn⟩, s⟩
    refine hpos_on S s (critBdry hPoly X R S s)
      (isCompact_critBdry hPoly hX_compact R S s) fun x hx => ?_
    have hSne : S.Nonempty := Finset.card_pos.mp hS1
    obtain ⟨r, hrS, hrne⟩ := hT3 S hS1 hSn s x hx
    simp only [maxAbsPoly, dite_eq_left hSne]
    exact lt_of_lt_of_le (abs_pos.mpr hrne)
      (Finset.le_sup' (fun r => |eval x (hPoly r (s r))|) hrS)
  let Tset : Finset ℝ :=
    insert (δ / 16)
      ((Finset.univ.image fun idx => (h1 idx).choose) ∪
       (Finset.univ.image fun idx => (h2 idx).choose) ∪
       (Finset.univ.image fun idx => (h3 idx).choose))
  have hTset_ne : Tset.Nonempty := Finset.insert_nonempty _ _
  let τ : ℝ := Tset.inf' hTset_ne id
  have hτ_pos : 0 < τ := by
    rw [Finset.lt_inf'_iff]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · dsimp only [id]; linarith
    · rcases Finset.mem_union.mp ht' with ht12 | ht3
      · rcases Finset.mem_union.mp ht12 with ht1 | ht2
        · rcases Finset.mem_image.mp ht1 with ⟨idx, _, rfl⟩; exact (h1 idx).choose_spec.1
        · rcases Finset.mem_image.mp ht2 with ⟨idx, _, rfl⟩; exact (h2 idx).choose_spec.1
      · rcases Finset.mem_image.mp ht3 with ⟨idx, _, rfl⟩; exact (h3 idx).choose_spec.1
  have hτ_lt : τ < δ / 8 := by
    have hle : τ ≤ δ / 16 := Finset.inf'_le id (Finset.mem_insert_self _ _)
    linarith
  refine ⟨τ, hτ_pos, hτ_lt, fun S hS s x hx => ?_,
    fun S hS1 hSn s => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · have hle : τ ≤ (h1 (⟨S, hS⟩, s)).choose :=
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    exact hle.trans ((h1 (⟨S, hS⟩, s)).choose_spec.2 x hx)
  · have hle : τ ≤ (h2 (⟨S, hS1, hSn⟩, s)).choose :=
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    exact hle.trans ((h2 (⟨S, hS1, hSn⟩, s)).choose_spec.2 x hx)
  · have hle : τ ≤ (h3 (⟨S, hS1, hSn⟩, s)).choose :=
      Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    exact hle.trans ((h3 (⟨S, hS1, hSn⟩, s)).choose_spec.2 x hx)

private lemma compBound_tube_base {n m d : ℕ}
    (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (hh_deg : ∀ r b, (hPoly r b).totalDegree ≤ d)
    {R τ : ℝ} (hR : 1 ≤ R) (hτ_pos : 0 < τ)
    (hτ1 : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ s : Fin m → Bool,
      ∀ x : Fin n → ℝ, (∑ j : Fin n, x j ^ 2 ≤ R) → τ ≤ maxAbsPoly hPoly S s x)
    (hτ23 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ s : Fin m → Bool,
      (∀ x ∈ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s, τ ≤ maxAbsPoly hPoly S s x) ∧
      (∀ x ∈ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R S s,
        τ ≤ maxAbsPoly hPoly S s x))
    (S : Finset (Fin m)) (s : Fin m → Bool) :
    let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
    let β : ℕ → ℕ := fun k =>
      if k = 0 then 1 else if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0
    CompBound ({x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ}) (β #S) := by
  classical
  intro BX β
  have hX_compact : IsCompact BX := by
    simpa [BX] using isCompact_sum_pow_le (n := n) (p := 1) le_rfl hR
  have : LocallyConnectedSpace BX := locallyConnectedSpace_closedBall_sq R
  let Ttube : Set BX := {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ}
  have hTtube_open : IsOpen Ttube := by
    have : Ttube = ⋂ r ∈ S, {x : BX | |eval x.val (hPoly r (s r))| < τ} := by
      ext x; simp [Ttube]
    rw [this]
    exact isOpen_biInter_finset fun r _ =>
      isOpen_lt ((continuous_eval (hPoly r (s r))).comp continuous_subtypeVal).abs continuous_const
  by_cases hS0 : #S = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hSe
    simp only [Finset.card_empty, β, ite_true]
    intro F hF
    have hX_conn : IsPreconnected (Set.univ : Set BX) := by
      have himg : Subtype.val '' (Set.univ : Set BX) = BX := by ext z; simp
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
      exact (convex_closedBall_sq R).isPreconnected
    by_cases hFe : F = ∅
    · subst hFe; simp
    · obtain ⟨a₀, ha₀⟩ := Finset.ne_empty_iff_nonempty.mp hFe
      have hsub : F ⊆ {a₀} := fun b hb => by
        rw [Finset.mem_singleton]
        by_contra hne
        have hTuniv : Ttube = Set.univ := by ext x; simp [Ttube]
        have hmem : b ∈ connectedComponentIn Ttube a₀ := by
          rw [hTuniv]
          exact hX_conn.subset_connectedComponentIn
            (Set.mem_univ a₀) Set.Subset.rfl (Set.mem_univ b)
        exact hF.2 a₀ ha₀ b hb (Ne.symm hne) hmem
      exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hSn : #S ≤ n
    · have hS1 : 1 ≤ #S := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp hS1
      have hβS : β #S = 2 * (2 * max d 2 + 1) ^ n := by simp [β, hS0, hSn]
      rw [hβS]
      -- First-order descent: every connected component of `Ttube` meets `V_{S, s} ∩ BX`.
      have hmeet : ∀ y ∈ Ttube,
          ∃ xstar : BX, xstar ∈ connectedComponentIn Ttube y ∧
            ∀ r ∈ S, eval xstar.val (hPoly r (s r)) = 0 := by
        intro y hyT
        let Ey : Set (Fin n → ℝ) := Subtype.val '' connectedComponentIn Ttube y
        have hEy_sub_X : Ey ⊆ BX := by rintro _ ⟨z, _, rfl⟩; exact z.property
        have hcl_sub_X : closure Ey ⊆ BX := closure_minimal hEy_sub_X hX_compact.isClosed
        have hcl_comp : IsCompact (closure Ey) :=
          hX_compact.of_isClosed_subset isClosed_closure hcl_sub_X
        have hcl_ne : (closure Ey).Nonempty :=
          ⟨y.val, subset_closure ⟨y, mem_connectedComponentIn hyT, rfl⟩⟩
        obtain ⟨x0, hx0_cl, hx0_min⟩ :=
          hcl_comp.exists_isMinOn hcl_ne (continuous_maxAbsPoly hPoly S s).continuousOn
        have hx0_X : x0 ∈ BX := hcl_sub_X hx0_cl
        have hx0_lt_τ : maxAbsPoly hPoly S s x0 < τ := by
          have hy_mem : y.val ∈ closure Ey :=
            subset_closure ⟨y, mem_connectedComponentIn hyT, rfl⟩
          have hy_lt : maxAbsPoly hPoly S s y.val < τ := by
            simp only [maxAbsPoly, dite_eq_left hSne]
            rw [Finset.sup'_lt_iff]
            exact fun r hr => hyT r hr
          exact lt_of_le_of_lt (hx0_min hy_mem) hy_lt
        let xstar : BX := ⟨x0, hx0_X⟩
        have hxstar_T : xstar ∈ Ttube := fun r hr => by
          have hle : |eval x0 (hPoly r (s r))| ≤ maxAbsPoly hPoly S s x0 := by
            simp only [maxAbsPoly, dite_eq_left hSne]
            exact Finset.le_sup' (fun r => |eval x0 (hPoly r (s r))|) hr
          exact lt_of_le_of_lt hle hx0_lt_τ
        have hxstar_cc : xstar ∈ connectedComponentIn Ttube y := by
          have hN_open : IsOpen (connectedComponentIn Ttube xstar) :=
            hTtube_open.connectedComponentIn
          obtain ⟨ON, hON_open, hON_eq⟩ := isOpen_induced_iff.mp hN_open
          have hx0_ON : x0 ∈ ON := by
            have : xstar ∈ Subtype.val ⁻¹' ON := hON_eq.symm ▸ mem_connectedComponentIn hxstar_T
            exact this
          obtain ⟨w, hwON, hwEy⟩ := mem_closure_iff.mp hx0_cl ON hON_open hx0_ON
          rcases hwEy with ⟨wX, hwX_cc, rfl⟩
          have hwX_N : wX ∈ connectedComponentIn Ttube xstar := hON_eq ▸ hwON
          have hcc_eq : connectedComponentIn Ttube y = connectedComponentIn Ttube xstar :=
            (connectedComponentIn_eq hwX_cc).trans (connectedComponentIn_eq hwX_N).symm
          rw [hcc_eq]
          exact mem_connectedComponentIn hxstar_T
        refine ⟨xstar, hxstar_cc, ?_⟩
        set c : ℝ := maxAbsPoly hPoly S s x0
        have hc_nonneg : 0 ≤ c := by
          have ⟨r0, hr0⟩ := hSne
          simp only [c, maxAbsPoly, dite_eq_left hSne]
          exact le_trans (abs_nonneg _)
            (Finset.le_sup' (fun r => |eval x0 (hPoly r (s r))|) hr0)
        have hc_eq0 : c = 0 := by
          by_contra hc_ne
          have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne)
          have hnot_Cint : x0 ∉ critInt hPoly BX S s := fun hmem => by
            linarith [(hτ23 S hS1 hSn s).1 x0 hmem]
          have hnot_Cbdry : x0 ∉ critBdry hPoly BX R S s := fun hmem => by
            linarith [(hτ23 S hS1 hSn s).2 x0 hmem]
          have hv_ex : ∃ v : Fin n → ℝ,
              (∀ r ∈ S, ∑ j : Fin n, eval x0 (pderiv j (hPoly r (s r))) * v j =
                -eval x0 (hPoly r (s r))) ∧
              (∑ j : Fin n, x0 j ^ 2 = R → ∑ j : Fin n, 2 * x0 j * v j = -1) := by
            by_cases hbdry : ∑ j : Fin n, x0 j ^ 2 = R
            · let ιv := {r // r ∈ S} ⊕ Unit
              let w : ιv → Fin n → ℝ := fun a j => match a with
                | Sum.inl r => eval x0 (pderiv j (hPoly r.val (s r.val)))
                | Sum.inr _ => 2 * x0 j
              let rhs : ιv → ℝ := fun a => match a with
                | Sum.inl r => -eval x0 (hPoly r.val (s r.val))
                | Sum.inr _ => -1
              have hli : ∀ coeff : ιv → ℝ, (∀ j : Fin n, ∑ a : ιv, coeff a * w a j = 0) →
                  ∀ a : ιv, coeff a = 0 := by
                intro coeff hlin
                by_contra hne
                push Not at hne
                obtain ⟨a0, ha0⟩ := hne
                let Lmax : ℝ := Finset.univ.sup' ⟨a0, Finset.mem_univ a0⟩ fun a : ιv => |coeff a|
                have hLmax_pos : 0 < Lmax :=
                  lt_of_lt_of_le (abs_pos.mpr ha0)
                    (Finset.le_sup' (fun a : ιv => |coeff a|) (Finset.mem_univ a0))
                obtain ⟨a1, _, ha1_eq⟩ := Finset.exists_mem_eq_sup'
                  (⟨a0, Finset.mem_univ a0⟩ : (Finset.univ : Finset ιv).Nonempty)
                  (fun a : ιv => |coeff a|)
                let lam : Fin m → ℝ := fun r =>
                  if hr : r ∈ S then coeff (Sum.inl ⟨r, hr⟩) / Lmax else 0
                let μ : ℝ := coeff (Sum.inr ()) / Lmax
                have hlam_le : ∀ r ∈ S, |lam r| ≤ 1 := fun r hr => by
                  simp only [lam, dite_eq_left hr, abs_div, abs_of_pos hLmax_pos]
                  rw [div_le_one hLmax_pos]
                  exact Finset.le_sup' (fun a : ιv => |coeff a|)
                    (Finset.mem_univ (Sum.inl ⟨r, hr⟩))
                have hμ_le : |μ| ≤ 1 := by
                  simp only [μ, abs_div, abs_of_pos hLmax_pos]
                  rw [div_le_one hLmax_pos]
                  exact Finset.le_sup' (fun a : ιv => |coeff a|) (Finset.mem_univ (Sum.inr ()))
                have hor1 : (∃ r ∈ S, |lam r| = 1) ∨ |μ| = 1 := by
                  rcases a1 with r1 | ⟨⟩
                  · refine Or.inl ⟨r1.val, r1.property, ?_⟩
                    simp only [lam, dite_eq_left r1.property, abs_div, abs_of_pos hLmax_pos]
                    rw [← ha1_eq, div_self (ne_of_gt hLmax_pos)]
                  · refine Or.inr ?_
                    simp only [μ, abs_div, abs_of_pos hLmax_pos]
                    rw [← ha1_eq, div_self (ne_of_gt hLmax_pos)]
                have hgrad0 : ∀ j : Fin n,
                    (∑ r ∈ S, lam r * eval x0 (pderiv j (hPoly r (s r)))) +
                      2 * μ * x0 j = 0 := by
                  intro j
                  have hj := hlin j
                  dsimp only [ιv] at hj
                  rw [Fintype.sum_sum_type] at hj
                  have hunit : (∑ a₂ : Unit, coeff (Sum.inr a₂) * w (Sum.inr a₂) j) =
                      coeff (Sum.inr ()) * w (Sum.inr ()) j :=
                    Fintype.sum_unique fun a₂ : Unit => coeff (Sum.inr a₂) * w (Sum.inr a₂) j
                  rw [hunit] at hj
                  rw [← Finset.sum_coe_sort S]
                  have hd (r : {r // r ∈ S}) : lam r.val = coeff (Sum.inl r) / Lmax :=
                    dite_eq_left r.property
                  have heq : (∑ r : {r // r ∈ S}, lam r.val *
                        eval x0 (pderiv j (hPoly r.val (s r.val)))) + 2 * μ * x0 j =
                      ((∑ r : {r // r ∈ S}, coeff (Sum.inl r) * w (Sum.inl r) j) +
                        coeff (Sum.inr ()) * w (Sum.inr ()) j) * Lmax⁻¹ := by
                    sum_ring [hd, μ, w, div_eq_mul_inv]
                  rw [heq, hj, zero_mul]
                exact hnot_Cbdry ⟨hx0_X, hbdry, lam, μ, hor1, hlam_le, hμ_le,
                  fun r hr => dite_eq_right hr, hgrad0⟩
              obtain ⟨v, hv⟩ := exists_dot_eq_of_linearIndependent w hli rhs
              exact ⟨v, fun r hr => hv (Sum.inl ⟨r, hr⟩), fun _ => hv (Sum.inr ())⟩
            · let w : {r // r ∈ S} → Fin n → ℝ := fun r j =>
                eval x0 (pderiv j (hPoly r.val (s r.val)))
              let rhs : {r // r ∈ S} → ℝ := fun r => -eval x0 (hPoly r.val (s r.val))
              have hli : ∀ coeff : {r // r ∈ S} → ℝ,
                  (∀ j : Fin n, ∑ r : {r // r ∈ S}, coeff r * w r j = 0) →
                  ∀ r : {r // r ∈ S}, coeff r = 0 := by
                intro coeff hlin
                by_contra hne
                push Not at hne
                obtain ⟨r0, hr0⟩ := hne
                let Lmax : ℝ := Finset.univ.sup' ⟨r0, Finset.mem_univ r0⟩
                  fun r : {r // r ∈ S} => |coeff r|
                have hLmax_pos : 0 < Lmax :=
                  lt_of_lt_of_le (abs_pos.mpr hr0)
                    (Finset.le_sup' (fun r : {r // r ∈ S} => |coeff r|) (Finset.mem_univ r0))
                obtain ⟨r1, _, hr1_eq⟩ := Finset.exists_mem_eq_sup'
                  (⟨r0, Finset.mem_univ r0⟩ : (Finset.univ : Finset {r // r ∈ S}).Nonempty)
                  (fun r : {r // r ∈ S} => |coeff r|)
                let lam : Fin m → ℝ := fun r =>
                  if hr : r ∈ S then coeff ⟨r, hr⟩ / Lmax else 0
                have hlam_r1 : |lam r1.val| = 1 := by
                  simp only [lam, dite_eq_left r1.property, abs_div, abs_of_pos hLmax_pos]
                  rw [← hr1_eq, div_self (ne_of_gt hLmax_pos)]
                have hlam_le : ∀ r ∈ S, |lam r| ≤ 1 := fun r hr => by
                  simp only [lam, dite_eq_left hr, abs_div, abs_of_pos hLmax_pos]
                  rw [div_le_one hLmax_pos]
                  exact Finset.le_sup' (fun r' : {r // r ∈ S} => |coeff r'|)
                    (Finset.mem_univ ⟨r, hr⟩)
                have hgrad0 : ∀ j : Fin n,
                    ∑ r ∈ S, lam r * eval x0 (pderiv j (hPoly r (s r))) = 0 := by
                  intro j
                  have hj := hlin j
                  rw [← Finset.sum_coe_sort S]
                  have hd (r : {r // r ∈ S}) : lam r.val = coeff r / Lmax :=
                    dite_eq_left r.property
                  have heq : (∑ r : {r // r ∈ S}, lam r.val *
                        eval x0 (pderiv j (hPoly r.val (s r.val)))) =
                      (∑ r : {r // r ∈ S}, coeff r * w r j) * Lmax⁻¹ := by
                    sum_ring [hd, w, div_eq_mul_inv]
                  rw [heq, hj, zero_mul]
                exact hnot_Cint ⟨hx0_X, lam, ⟨r1.val, r1.property, hlam_r1⟩, hlam_le,
                  fun r hr => dite_eq_right hr, hgrad0⟩
              obtain ⟨v, hv⟩ := exists_dot_eq_of_linearIndependent w hli rhs
              exact ⟨v, fun r hr => hv ⟨r, hr⟩, fun h => absurd h hbdry⟩
          obtain ⟨v, hv_h, hv_bdry⟩ := hv_ex
          have ht1_ex : ∃ t1 : ℝ, 0 < t1 ∧ ∀ u ∈ Set.Icc 0 t1, x0 + u • v ∈ BX := by
            by_cases hbdry : ∑ j : Fin n, x0 j ^ 2 = R
            · let Vnorm : ℝ := ∑ j : Fin n, v j ^ 2
              have hVn0 : 0 ≤ Vnorm := Finset.sum_nonneg fun j _ => sq_nonneg _
              refine ⟨(1 + Vnorm)⁻¹, by positivity, fun u ⟨hu0, hu1⟩ => ?_⟩
              change ∑ j : Fin n, (x0 j + u * v j) ^ 2 ≤ R
              have hexp : (∑ j : Fin n, (x0 j + u * v j) ^ 2) =
                  (∑ j : Fin n, x0 j ^ 2) + u * (∑ j : Fin n, 2 * x0 j * v j) +
                    u ^ 2 * Vnorm := by
                sum_ring [Vnorm]
              rw [hexp, hbdry, hv_bdry hbdry]
              have huVn : u * Vnorm ≤ 1 := by
                have hle : u * (1 + Vnorm) ≤ 1 := by
                  calc u * (1 + Vnorm) ≤ (1 + Vnorm)⁻¹ * (1 + Vnorm) :=
                        mul_le_mul_of_nonneg_right hu1 (by linarith)
                    _ = 1 := inv_mul_cancel₀ (by linarith)
                nlinarith
              nlinarith
            · have hlt : ∑ j : Fin n, x0 j ^ 2 < R := lt_of_le_of_ne hx0_X hbdry
              have hcont : Continuous fun u : ℝ => ∑ j : Fin n, (x0 + u • v) j ^ 2 := by
                refine continuous_finsetSum Finset.univ fun j _ => ?_
                have hfun : (fun u : ℝ => (x0 + u • v) j ^ 2) =
                    fun u : ℝ => (x0 j + u * v j) ^ 2 := by
                  ext u; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [hfun]
                exact (continuous_const.add (continuous_id.mul continuous_const)).pow 2
              have hnhds : {u : ℝ | ∑ j : Fin n, (x0 + u • v) j ^ 2 < R} ∈ nhds (0 : ℝ) :=
                (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hlt)
              obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hnhds
              refine ⟨r / 2, by linarith, fun u ⟨hu0, hur⟩ => ?_⟩
              exact show ∑ j : Fin n, (x0 + u • v) j ^ 2 ≤ R from le_of_lt (hr (by
                rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu0]; linarith))
          have ht2_ex : ∃ t2 : ℝ, 0 < t2 ∧ ∀ u ∈ Set.Icc 0 t2,
              ∀ r ∈ S, |eval (x0 + u • v) (hPoly r (s r))| < τ := by
            have hcont : Continuous fun u : ℝ => maxAbsPoly hPoly S s (x0 + u • v) :=
              (continuous_maxAbsPoly hPoly S s).comp
                (continuous_const.add (continuous_id.smul continuous_const))
            have hnhds : {u : ℝ | maxAbsPoly hPoly S s (x0 + u • v) < τ} ∈ nhds (0 : ℝ) :=
              (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hx0_lt_τ)
            obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hnhds
            refine ⟨r / 2, by linarith, fun u ⟨hu0, hur⟩ r' hr' => ?_⟩
            have hlt : maxAbsPoly hPoly S s (x0 + u • v) < τ := hr (by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu0]; linarith)
            have hle : |eval (x0 + u • v) (hPoly r' (s r'))| ≤
                maxAbsPoly hPoly S s (x0 + u • v) := by
              simp only [maxAbsPoly, dite_eq_left hSne]
              exact Finset.le_sup' (fun r => |eval (x0 + u • v) (hPoly r (s r))|) hr'
            exact lt_of_le_of_lt hle hlt
          have ht3_ex : ∀ r ∈ S, ∃ tr : ℝ, 0 < tr ∧ ∀ u : ℝ, 0 < u → u ≤ tr →
              |eval (x0 + u • v) (hPoly r (s r))| < c := by
            intro r hr
            have hle_c : |eval x0 (hPoly r (s r))| ≤ c := by
              simp only [c, maxAbsPoly, dite_eq_left hSne]
              exact Finset.le_sup' (fun r' => |eval x0 (hPoly r' (s r'))|) hr
            by_cases hlt_c : |eval x0 (hPoly r (s r))| < c
            · have hcont : Continuous fun u : ℝ => |eval (x0 + u • v) (hPoly r (s r))| :=
                (continuous_eval (hPoly r (s r))).comp
                  (continuous_const.add (continuous_id.smul continuous_const)) |>.abs
              have hnhds : {u : ℝ | |eval (x0 + u • v) (hPoly r (s r))| < c} ∈ nhds (0 : ℝ) :=
                (isOpen_lt hcont continuous_const).mem_nhds (by simpa using hlt_c)
              obtain ⟨r0, hr0_pos, hr0⟩ := Metric.mem_nhds_iff.mp hnhds
              refine ⟨r0 / 2, by linarith, fun u hu0 hur => hr0 ?_⟩
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu0]; linarith
            · have heq_c : |eval x0 (hPoly r (s r))| = c := le_antisymm hle_c (not_lt.mp hlt_c)
              have hderiv_r : HasDerivAt (fun u : ℝ => eval (x0 + u • v) (hPoly r (s r)))
                  (-eval x0 (hPoly r (s r))) 0 := by
                rw [← hv_h r hr]
                exact hasDerivAt_eval_add_smul x0 v (hPoly r (s r))
              have hderiv_sq : HasDerivAt (fun u : ℝ => eval (x0 + u • v) (hPoly r (s r)) ^ 2)
                  (-2 * c ^ 2) 0 := by
                have hsq := hderiv_r.pow 2
                have hval : eval (x0 + (0 : ℝ) • v) (hPoly r (s r)) = eval x0 (hPoly r (s r)) := by
                  simp
                have hsqc : eval x0 (hPoly r (s r)) ^ 2 = c ^ 2 := by rw [← sq_abs, heq_c]
                have hmul : (2 : ℝ) * eval (x0 + (0 : ℝ) • v) (hPoly r (s r)) ^ (2 - 1) *
                    (-eval x0 (hPoly r (s r))) = -2 * c ^ 2 := by
                  rw [hval, pow_one]; nlinarith
                have hfun : ((fun u : ℝ => eval (x0 + u • v) (hPoly r (s r))) ^ 2) =
                    fun u : ℝ => eval (x0 + u • v) (hPoly r (s r)) ^ 2 := rfl
                rw [← hfun, ← hmul]
                exact hsq
              obtain ⟨tr, htr_pos, htr⟩ :=
                exists_pos_lt_of_hasDerivAt_neg hderiv_sq (by nlinarith)
              refine ⟨tr, htr_pos, fun u hu0 hur => ?_⟩
              have hsq_lt := htr u hu0 hur
              simp only [zero_smul, add_zero] at hsq_lt
              have hsq_c : eval x0 (hPoly r (s r)) ^ 2 = c ^ 2 := by rw [← sq_abs, heq_c]
              rw [hsq_c] at hsq_lt
              nlinarith [sq_abs (eval (x0 + u • v) (hPoly r (s r))),
                abs_nonneg (eval (x0 + u • v) (hPoly r (s r)))]
          obtain ⟨t1, ht1_pos, ht1⟩ := ht1_ex
          obtain ⟨t2, ht2_pos, ht2⟩ := ht2_ex
          let t3 : ℝ := S.inf' hSne fun r => if hr : r ∈ S then (ht3_ex r hr).choose else 1
          have ht3_pos : 0 < t3 := by
            rw [Finset.lt_inf'_iff]
            intro r hr
            simp only [dite_eq_left hr]
            exact (ht3_ex r hr).choose_spec.1
          let t : ℝ := min t1 (min t2 t3)
          have ht_pos : 0 < t := lt_min ht1_pos (lt_min ht2_pos ht3_pos)
          have ht_le1 : t ≤ t1 := min_le_left _ _
          have ht_le2 : t ≤ t2 := (min_le_right _ _).trans (min_le_left _ _)
          have ht_le3 : t ≤ t3 := (min_le_right _ _).trans (min_le_right _ _)
          let seg : Set.Icc (0 : ℝ) t → BX := fun u =>
            ⟨x0 + u.val • v, ht1 u.val ⟨u.property.1, u.property.2.trans ht_le1⟩⟩
          have hseg_cont : Continuous seg :=
            (continuous_const.add (continuous_subtypeVal.smul continuous_const)).subtype_mk _
          have : ConnectedSpace (Set.Icc (0 : ℝ) t) :=
            isConnected_iff_connectedSpace.mp (isConnected_Icc (le_of_lt ht_pos))
          have hseg_conn : IsConnected (seg '' Set.univ) :=
            isConnected_univ.image seg hseg_cont.continuousOn
          have hseg_sub : seg '' Set.univ ⊆ Ttube := by
            rintro _ ⟨u, _, rfl⟩ r hr
            exact ht2 u.val ⟨u.property.1, u.property.2.trans ht_le2⟩ r hr
          have h0_mem : xstar ∈ seg '' Set.univ := by
            refine ⟨⟨0, le_rfl, le_of_lt ht_pos⟩, Set.mem_univ _, Subtype.ext ?_⟩
            simp [seg, xstar]
          have hseg_cc : seg '' Set.univ ⊆ connectedComponentIn Ttube xstar :=
            hseg_conn.isPreconnected.subset_connectedComponentIn h0_mem hseg_sub
          have hxt_cc : seg ⟨t, le_of_lt ht_pos, le_rfl⟩ ∈ connectedComponentIn Ttube y := by
            rw [connectedComponentIn_eq hxstar_cc]
            exact hseg_cc ⟨⟨t, le_of_lt ht_pos, le_rfl⟩, Set.mem_univ _, rfl⟩
          have hxt_cl : x0 + t • v ∈ closure Ey :=
            subset_closure ⟨seg ⟨t, le_of_lt ht_pos, le_rfl⟩, hxt_cc, rfl⟩
          have hxt_lt : maxAbsPoly hPoly S s (x0 + t • v) < c := by
            simp only [maxAbsPoly, dite_eq_left hSne]
            rw [Finset.sup'_lt_iff]
            intro r hr
            have ht_ler : t ≤ (ht3_ex r hr).choose := by
              have := Finset.inf'_le
                (fun r' => if hr' : r' ∈ S then (ht3_ex r' hr').choose else 1) hr
              rw [dite_eq_left hr] at this
              exact ht_le3.trans this
            exact (ht3_ex r hr).choose_spec.2 t ht_pos ht_ler
          exact not_lt_of_ge (hx0_min hxt_cl) hxt_lt
        intro r hr
        have hle : |eval x0 (hPoly r (s r))| ≤ c := by
          simp only [c, maxAbsPoly, dite_eq_left hSne]
          exact Finset.le_sup' (fun r' => |eval x0 (hPoly r' (s r'))|) hr
        rw [hc_eq0] at hle
        exact abs_nonpos_iff.mp hle
      intro F hF
      let eS : Fin #S ≃ {r // r ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let hS_poly : Fin #S → MvPolynomial (Fin n) ℝ := fun i => hPoly (eS i).val (s (eS i).val)
      let VS : Set (Fin n → ℝ) := {x | ∀ i : Fin #S, eval x (hS_poly i) = 0}
      have hVS_iff : ∀ x, x ∈ VS ↔ ∀ r ∈ S, eval x (hPoly r (s r)) = 0 := by
        intro x; constructor
        · intro hx r hr
          have := hx (eS.symm ⟨r, hr⟩)
          simpa [hS_poly] using this
        · intro hx i; exact hx (eS i).val (eS i).property
      let rep : {y // y ∈ F} → (Fin n → ℝ) := fun y =>
        (hmeet y.val (hF.1 y.val y.property)).choose.val
      have hrep_cc : ∀ y : {y // y ∈ F},
          (hmeet y.val (hF.1 y.val y.property)).choose ∈ connectedComponentIn Ttube y.val :=
        fun y => (hmeet y.val (hF.1 y.val y.property)).choose_spec.1
      have hrep_VX : ∀ y : {y // y ∈ F}, rep y ∈ VS ∩ BX := fun y =>
        ⟨(hVS_iff _).mpr (hmeet y.val (hF.1 y.val y.property)).choose_spec.2,
          (hmeet y.val (hF.1 y.val y.property)).choose.property⟩
      have hrep_sep_pair : ∀ y₁ y₂ : {y // y ∈ F}, y₁ ≠ y₂ →
          rep y₂ ∉ connectedComponentIn (VS ∩ BX) (rep y₁) := by
        intro y₁ y₂ hne hconn
        let C : Set BX := Subtype.val ⁻¹' connectedComponentIn (VS ∩ BX) (rep y₁)
        have hC_img : Subtype.val '' C = connectedComponentIn (VS ∩ BX) (rep y₁) := by
          ext z; constructor
          · rintro ⟨w, hw, rfl⟩; exact hw
          · intro hz
            exact ⟨⟨z, (connectedComponentIn_subset (VS ∩ BX) (rep y₁) hz).2⟩, hz, rfl⟩
        have hC_pre : IsPreconnected C :=
          Topology.IsInducing.subtypeVal.isPreconnected_image.mp
            (hC_img ▸ isPreconnected_connectedComponentIn)
        have hC_sub_T : C ⊆ Ttube := fun w hw r hr => by
          have hwV := (hVS_iff w.val).mp (connectedComponentIn_subset (VS ∩ BX) (rep y₁) hw).1 r hr
          rw [hwV, abs_zero]; exact hτ_pos
        let x₁ : BX := (hmeet y₁.val (hF.1 y₁.val y₁.property)).choose
        let x₂ : BX := (hmeet y₂.val (hF.1 y₂.val y₂.property)).choose
        have hx₁_C : x₁ ∈ C := mem_connectedComponentIn (hrep_VX y₁)
        have hx₂_C : x₂ ∈ C := hconn
        have hx₂_cc1 : x₂ ∈ connectedComponentIn Ttube x₁ :=
          hC_pre.subset_connectedComponentIn hx₁_C hC_sub_T hx₂_C
        have hcc_eq : connectedComponentIn Ttube y₁.val = connectedComponentIn Ttube y₂.val :=
          (connectedComponentIn_eq (hrep_cc y₁)).trans
            ((connectedComponentIn_eq hx₂_cc1).trans (connectedComponentIn_eq (hrep_cc y₂)).symm)
        have hy₂_in : y₂.val ∈ connectedComponentIn Ttube y₁.val := by
          rw [hcc_eq]; exact mem_connectedComponentIn (hF.1 y₂.val y₂.property)
        exact hF.2 y₁.val y₁.property y₂.val y₂.property (fun h => hne (Subtype.ext h)) hy₂_in
      have hrep_inj : Function.Injective rep := fun y₁ y₂ hEq => by
        by_contra hne
        exact hrep_sep_pair y₁ y₂ hne (hEq ▸ mem_connectedComponentIn (hrep_VX y₁))
      let Fimg : Finset (Fin n → ℝ) := Finset.univ.image rep
      have hFimg_sep : CompSeparated (VS ∩ BX) Fimg := by
        refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hne => ?_⟩
        · rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩; exact hrep_VX y
        · rcases Finset.mem_image.mp hz₁ with ⟨y₁, _, rfl⟩
          rcases Finset.mem_image.mp hz₂ with ⟨y₂, _, rfl⟩
          exact hrep_sep_pair y₁ y₂ (fun h => hne (by rw [h]))
      have hbound := compBound_variety_inter_ball hS_poly
        (fun i => hh_deg (eS i).val (s (eS i).val)) hR Fimg hFimg_sep
      have hcard : #Fimg = #F := by
        rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, Fintype.card_coe]
      exact hcard ▸ hbound
    · have hβ0 : β #S = 0 := by simp [β, hS0, hSn]
      rw [hβ0]
      intro F hF
      have hTempty : Ttube = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hxT
        have hge : n + 1 ≤ #S := by omega
        obtain ⟨S', hS'_sub, hS'_card⟩ := Finset.exists_subset_card_eq hge
        have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        have hge_τ := hτ1 S' hS'_card s x.val x.property
        have hlt_τ : maxAbsPoly hPoly S' s x.val < τ := by
          simp only [maxAbsPoly, dite_eq_left hS'_ne]
          rw [Finset.sup'_lt_iff]
          exact fun r hr => hxT r (hS'_sub hr)
        linarith
      have hFe : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
        have hmem : y ∈ Ttube := hF.1 y hy
        rw [hTempty] at hmem
        exact hmem
      simp [hFe]

private lemma compBound_warren_pascal {n m d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) ℝ)
    (εp εm : Fin m → ℝ) {R τ : ℝ} (hτ_pos : 0 < τ)
    (hτεp : ∀ i, τ < εp i) (hτεm : ∀ i, τ < εm i)
    (hbase : ∀ (S : Finset (Fin m)) (s : Fin m → Bool),
      let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
      let β : ℕ → ℕ := fun k =>
        if k = 0 then 1 else if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0
      CompBound ({x : BX | ∀ r ∈ S,
          |eval x.val (if s r then P r - C (εp r) else -P r - C (εm r))| < τ})
        (β #S)) :
    let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
    CompBound ({x : BX | ∀ i : Fin m,
        εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)})
      (1 + 2 * (2 * max d 2 + 1) ^ n * ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k) := by
  classical
  intro BX
  have : LocallyConnectedSpace BX := locallyConnectedSpace_closedBall_sq R
  let hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ := fun r b =>
    if b then P r - C (εp r) else -P r - C (εm r)
  let β : ℕ → ℕ := fun k =>
    if k = 0 then 1 else if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0
  let U : ℕ → Finset (Fin m) → (Fin m → Bool) → Set BX := fun ℓ S s =>
    {x : BX | (∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ) ∧
      ∀ i : Fin m, i.val < ℓ → εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)}
  have hU_open : ∀ ℓ S s, IsOpen (U ℓ S s) := by
    intro ℓ S s
    have h1 : IsOpen {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ} := by
      rw [show {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ} =
          ⋂ r ∈ S, {x : BX | |eval x.val (hPoly r (s r))| < τ} by ext x; simp]
      exact isOpen_biInter_finset fun r _ =>
        isOpen_lt ((continuous_eval (hPoly r (s r))).comp continuous_subtypeVal).abs
          continuous_const
    have h2 : IsOpen {x : BX | ∀ i : Fin m, i.val < ℓ →
        εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)} := by
      rw [show {x : BX | ∀ i : Fin m, i.val < ℓ →
            εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)} =
          ⋂ i ∈ (Finset.univ.filter fun i : Fin m => i.val < ℓ),
            ({x : BX | εp i - τ < eval x.val (P i)} ∪
              {x : BX | eval x.val (P i) < -(εm i - τ)}) by ext x; simp]
      exact isOpen_biInter_finset fun i _ =>
        (isOpen_lt continuous_const ((continuous_eval (P i)).comp continuous_subtypeVal)).union
          (isOpen_lt ((continuous_eval (P i)).comp continuous_subtypeVal) continuous_const)
    exact h1.inter h2
  have hU_bound : ∀ ℓ : ℕ, ℓ ≤ m → ∀ (S : Finset (Fin m)), (∀ i ∈ S, ℓ ≤ i.val) →
      ∀ s : Fin m → Bool,
      CompBound (U ℓ S s) (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (#S + j)) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _ S _ s
      have hU0 : U 0 S s = {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ} := by
        ext x; simp [U]
      have hsum0 : (∑ j ∈ Finset.range 1, 2 ^ j * Nat.choose 0 j * β (#S + j)) = β #S := by simp
      rw [hU0, hsum0]
      exact hbase S s
    | succ ℓ ih =>
      intro hℓm S hSge s
      let i0 : Fin m := ⟨ℓ, by omega⟩
      have hi0_not : i0 ∉ S := fun h => by
        have := hSge i0 h; simp only [i0] at this; omega
      have hSge' : ∀ i ∈ S, ℓ ≤ i.val := fun i hi => Nat.le_of_succ_le (hSge i hi)
      have hSins_ge : ∀ i ∈ insert i0 S, ℓ ≤ i.val := fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [i0]
        · exact hSge' i hiS
      have hSins_card : #(insert i0 S) = #S + 1 := Finset.card_insert_of_notMem hi0_not
      let sp : Fin m → Bool := Function.update s i0 true
      let sm : Fin m → Bool := Function.update s i0 false
      have hins_eq (b : Bool) :
          {x ∈ U ℓ S s | |eval x.val (hPoly i0 b)| < τ} =
            U ℓ (insert i0 S) (Function.update s i0 b) := by
        ext x
        simp only [U, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxS, hxlt⟩, hxi0⟩
          refine ⟨fun r hr => ?_, hxlt⟩
          rcases Finset.mem_insert.mp hr with rfl | hrS
          · simpa only [Function.update_self] using hxi0
          · rw [Function.update_of_ne (by rintro rfl; exact hi0_not hrS)]
            exact hxS r hrS
        · rintro ⟨hxins, hxlt⟩
          refine ⟨⟨fun r hr => ?_, hxlt⟩, ?_⟩
          · have := hxins r (Finset.mem_insert_of_mem hr)
            rwa [Function.update_of_ne (by rintro rfl; exact hi0_not hr)] at this
          · simpa only [Function.update_self] using hxins i0 (Finset.mem_insert_self i0 S)
      have hcp_eq : {x ∈ U ℓ S s | |eval x.val (P i0) - εp i0| < τ} =
          U ℓ (insert i0 S) sp := by
        simpa [hPoly, sp] using hins_eq true
      have hcm_eq : {x ∈ U ℓ S s | |-eval x.val (P i0) - εm i0| < τ} =
          U ℓ (insert i0 S) sm := by
        simpa [hPoly, sm] using hins_eq false
      have hnext_eq : {x ∈ U ℓ S s |
            εp i0 - τ < eval x.val (P i0) ∨ eval x.val (P i0) < -(εm i0 - τ)} =
          U (ℓ + 1) S s := by
        ext x
        simp only [U, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxS, hxlt⟩, hxi0⟩
          refine ⟨hxS, fun i hi => ?_⟩
          by_cases hlt : i.val < ℓ
          · exact hxlt i hlt
          · have hieq : i = i0 := Fin.ext (by simp only [i0]; omega)
            rw [hieq]; exact hxi0
        · rintro ⟨hxS, hxlt⟩
          exact ⟨⟨hxS, fun i hi => hxlt i (Nat.lt_succ_of_lt hi)⟩,
            hxlt i0 (by simp [i0])⟩
      have hstep := doubleTube_compBound (hU_open ℓ S s)
        ((continuous_eval (P i0)).comp continuous_subtypeVal) hτ_pos (hτεp i0) (hτεm i0)
        (ih (Nat.le_of_succ_le hℓm) S hSge' s)
        (hcp_eq.symm ▸ (hSins_card ▸ ih (Nat.le_of_succ_le hℓm) (insert i0 S) hSins_ge sp))
        (hcm_eq.symm ▸ (hSins_card ▸ ih (Nat.le_of_succ_le hℓm) (insert i0 S) hSins_ge sm))
      dsimp only [Function.comp_def] at hstep
      rw [hnext_eq] at hstep
      have hsum_eq :
          (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (#S + j)) +
            (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (#S + 1 + j)) +
            (∑ j ∈ Finset.range (ℓ + 1), 2 ^ j * ℓ.choose j * β (#S + 1 + j)) =
          ∑ j ∈ Finset.range (ℓ + 2), 2 ^ j * (ℓ + 1).choose j * β (#S + j) := by
        have := pascal_warren_sum β ℓ #S
        omega
      exact hsum_eq ▸ hstep
  have hraw := hU_bound m le_rfl ∅ (fun _ h => absurd h (Finset.notMem_empty _)) (fun _ => true)
  have hU_eq : U m ∅ (fun _ => true) =
      {x : BX | ∀ i : Fin m, εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)} := by
    ext x
    simp only [U, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h2⟩ i => h2 i i.isLt, fun h => ⟨fun _ hr => absurd hr (Finset.notMem_empty _),
      fun i _ => h i⟩⟩
  have hsum_eq :
      (∑ j ∈ Finset.range (m + 1), 2 ^ j * m.choose j * β (0 + j)) =
      1 + 2 * (2 * max d 2 + 1) ^ n * ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k := by
    rw [Finset.sum_range_succ', add_comm]
    have h0 : 2 ^ 0 * m.choose 0 * β (0 + 0) = 1 := by simp [β]
    rw [h0]
    congr 1
    have h1 : (∑ k ∈ Finset.range m, 2 ^ (k + 1) * m.choose (k + 1) * β (0 + (k + 1))) =
        ∑ k ∈ Icc 1 m, 2 ^ k * m.choose k *
          (if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; simp [β]
    rw [h1]
    have h2 : (∑ k ∈ Icc 1 m, 2 ^ k * m.choose k *
        (if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0)) =
        ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k * (2 * (2 * max d 2 + 1) ^ n) := by
      have hfilt : (Icc 1 m).filter (fun k => k ≤ n) = Icc 1 (min n m) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkn : k ≤ n <;> simp [hkn]
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simpa only [hU_eq, Finset.card_empty, hsum_eq] using hraw

/-- **4. Zero-log Warren real polynomial strict sign-pattern theorem**
(*Trans. AMS* 1968), exact truncated binomial form for all `n, m, d ≥ 1`, proved via regular
constant shifts (`MvPolynomial.exists_regular_shift`), double-tube Mayer–Vietoris induction, and
`card_components_mvPolyZero_le`. -/
theorem card_strictSignPatterns_mvPoly_le {n m d : ℕ} (_hn : 1 ≤ n) (hm : 1 ≤ m) (_hd₁ : 1 ≤ d)
    (P : Fin m → MvPolynomial (Fin n) ℝ) (hd : ∀ i, (P i).totalDegree ≤ d)
    (𝒮 : Finset (Fin m → Bool))
    (h𝒮 : ∀ σ ∈ 𝒮, ∃ x : Fin n → ℝ, ∀ i : Fin m,
      eval x (P i) ≠ 0 ∧ (σ i = true ↔ 0 < eval x (P i))) :
    #𝒮 ≤ 1 + 2 * (2 * max d 2 + 1) ^ n * ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k := by
  classical
  by_cases h𝒮0 : 𝒮 = ∅
  · subst h𝒮0; simp
  have h𝒮_ne : 𝒮.Nonempty := Finset.ne_empty_iff_nonempty.mp h𝒮0
  let aWit : {σ // σ ∈ 𝒮} → (Fin n → ℝ) := fun σ => (h𝒮 σ.val σ.property).choose
  have haWit : ∀ σ : {σ // σ ∈ 𝒮}, ∀ i : Fin m,
      eval (aWit σ) (P i) ≠ 0 ∧ (σ.val i = true ↔ 0 < eval (aWit σ) (P i)) :=
    fun σ => (h𝒮 σ.val σ.property).choose_spec
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ σ : {σ // σ ∈ 𝒮}, ∀ i : Fin m, δ ≤ |eval (aWit σ) (P i)| := by
    let Sprod : Finset ({σ // σ ∈ 𝒮} × Fin m) := Finset.univ
    have hprod_ne : Sprod.Nonempty :=
      Finset.univ_nonempty_iff.mpr
        ⟨(⟨h𝒮_ne.choose, h𝒮_ne.choose_spec⟩, ⟨0, by omega⟩)⟩
    let fAbs : {σ // σ ∈ 𝒮} × Fin m → ℝ := fun p => |eval (aWit p.1) (P p.2)|
    refine ⟨Sprod.inf' hprod_ne fAbs, ?_, fun σ i => ?_⟩
    · rw [Finset.lt_inf'_iff]; rintro ⟨σ, i⟩ _; exact abs_pos.mpr (haWit σ i).1
    · exact Finset.inf'_le fAbs (Finset.mem_univ (σ, i))
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  have hR₀_ex : ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2 < R₀ := by
    refine ⟨1 + ∑ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2, ?_, fun σ => ?_⟩
    · have : 0 ≤ ∑ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · have hle : (∑ j : Fin n, aWit σ j ^ 2) ≤ ∑ τ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit τ j ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ σ)
      linarith
  obtain ⟨R₀, hR₀_ge_one, haWit_R₀⟩ := hR₀_ex
  let ι := (Fin m × Bool) ⊕ Unit
  let e : ι ≃ Fin (2 * m + 1) := Fintype.equivFinOfCardEq (by simp [ι]; ring)
  let Q : Fin (2 * m + 1) → MvPolynomial (Fin n) ℝ := fun k =>
    match e.symm k with
    | .inl (r, true) => P r
    | .inl (r, false) => -P r
    | .inr () => ∑ j : Fin n, X j ^ 2
  let aBox : Fin (2 * m + 1) → ℝ := fun k => match e.symm k with | .inl _ => δ / 4 | .inr () => R₀
  let bBox : Fin (2 * m + 1) → ℝ := fun k =>
    match e.symm k with | .inl _ => 3 * δ / 8 | .inr () => R₀ + 1
  obtain ⟨shift, hshift_box, hreg⟩ := exists_regular_shift Q aBox bBox fun k => by
    dsimp only [aBox, bBox]; cases e.symm k <;> linarith
  let εp : Fin m → ℝ := fun r => shift (e (.inl (r, true)))
  let εm : Fin m → ℝ := fun r => shift (e (.inl (r, false)))
  let R : ℝ := shift (e (.inr ()))
  have hεp_box : ∀ r : Fin m, δ / 4 < εp r ∧ εp r < 3 * δ / 8 := fun r => by
    simpa only [εp, aBox, bBox, Equiv.symm_apply_apply] using hshift_box (e (.inl (r, true)))
  have hεm_box : ∀ r : Fin m, δ / 4 < εm r ∧ εm r < 3 * δ / 8 := fun r => by
    simpa only [εm, aBox, bBox, Equiv.symm_apply_apply] using hshift_box (e (.inl (r, false)))
  have hR_box : R₀ < R ∧ R < R₀ + 1 := by
    simpa only [R, aBox, bBox, Equiv.symm_apply_apply] using hshift_box (e (.inr ()))
  have hR_ge_one : 1 ≤ R := by linarith [hR₀_ge_one, hR_box.1]
  have haWit_R : ∀ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2 < R := fun σ =>
    lt_trans (haWit_R₀ σ) hR_box.1
  let Qshift : Fin (2 * m + 1) → MvPolynomial (Fin n) ℝ := fun k => Q k - C (shift k)
  let hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ := fun r b =>
    if b then P r - C (εp r) else -P r - C (εm r)
  have hQshift_inl : ∀ r b, Qshift (e (.inl (r, b))) = hPoly r b := fun r b => by
    cases b <;> simp [Qshift, Q, hPoly, εp, εm]
  have hQshift_inr : Qshift (e (.inr ())) = (∑ j : Fin n, X j ^ 2) - C R := by
    simp [Qshift, Q, R]
  have hpderiv_sph : ∀ j x, eval x (pderiv j (Qshift (e (.inr ())))) = 2 * x j := fun j x => by
    rw [hQshift_inr, map_sub, pderiv_C, sub_zero]
    have hpd := pderiv_sum_pow_even (n := n) 1 j
    simp only [Nat.cast_one, mul_one, show 2 - 1 = 1 from rfl, pow_one] at hpd
    rw [hpd, map_mul, eval_C, eval_X]
  have hhPoly_deg : ∀ r b, (hPoly r b).totalDegree ≤ d := fun r b => by
    cases b
    · exact (totalDegree_sub _ _).trans (max_le (by simpa using hd r) (by simp))
    · exact (totalDegree_sub _ _).trans (max_le (hd r) (by simp))
  let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  let idxS (S : Finset (Fin m)) (s : Fin m → Bool) : Finset (Fin (2 * m + 1)) :=
    S.image fun r => e (.inl (r, s r))
  let wOf (lam : Fin m → ℝ) (μ : ℝ) (k : Fin (2 * m + 1)) : ℝ :=
    match e.symm k with | .inl (r, _) => lam r | .inr () => μ
  have hreg_ortho : ∀ (I : Finset (Fin (2 * m + 1))) (x : Fin n → ℝ) (w : Fin (2 * m + 1) → ℝ),
      (∀ k ∈ I, eval x (Qshift k) = 0) →
      (∀ j : Fin n, ∑ k ∈ I, w k * eval x (pderiv j (Qshift k)) = 0) →
      ∀ k ∈ I, w k = 0 := by
    intro I x w hzero hgrad
    obtain ⟨v, hv⟩ := hreg I x hzero fun k => w k.val
    have hsum : ∑ k ∈ I, w k ^ 2 = 0 := by
      calc ∑ k ∈ I, w k ^ 2
          = ∑ k ∈ I, w k * ∑ j : Fin n, eval x (pderiv j (Qshift k)) * v j :=
            Finset.sum_congr rfl fun k hk => by
              have hstep := congrFun hv ⟨k, hk⟩
              rw [fderiv_tuple_apply (f := fun i : I => Qshift i.val)] at hstep
              rw [hstep, sq]
        _ = ∑ j : Fin n, (∑ k ∈ I, w k * eval x (pderiv j (Qshift k))) * v j := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hgrad j, zero_mul]
    intro k hk
    exact sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun i _ => sq_nonneg (w i)) hk).trans_eq hsum) (sq_nonneg _)
  have hT1 : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      (∑ j : Fin n, x j ^ 2 ≤ R) → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S hS s x _
    by_contra hall
    push Not at hall
    have hzero : ∀ k ∈ idxS S s, eval x (Qshift k) = 0 := by
      rintro _ hk
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      rw [hQshift_inl]; exact hall r hr
    have hle : Module.finrank ℝ (idxS S s → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) :=
      LinearMap.finrank_le_finrank_of_surjective
        (f := (fderiv ℝ (fun y : Fin n → ℝ => fun k : idxS S s => eval y (Qshift k)) x).toLinearMap)
        (hreg (idxS S s) x hzero)
    have hcard : #(idxS S s) = n + 1 := by
      rw [Finset.card_image_of_injective S fun _ _ h =>
        congrArg Prod.fst (Sum.inl.inj (e.injective h)), hS]
    simp only [Module.finrank_pi, Fintype.card_coe, hcard, Fintype.card_fin] at hle
    omega
  have hT2 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critInt hPoly BX S s → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S _ _ s x ⟨_, lam, ⟨r0, hr0S, hr0⟩, _, _, hgrad⟩
    by_contra hall
    push Not at hall
    have hzero : ∀ k ∈ idxS S s, eval x (Qshift k) = 0 := by
      rintro _ hk
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      rw [hQshift_inl]; exact hall r hr
    have hgradI : ∀ j : Fin n,
        ∑ k ∈ idxS S s, wOf lam 0 k * eval x (pderiv j (Qshift k)) = 0 := fun j => by
      rw [Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst (Sum.inl.inj (e.injective h))]
      simpa only [wOf, Equiv.symm_apply_apply, hQshift_inl] using hgrad j
    have h0 := hreg_ortho (idxS S s) x (wOf lam 0) hzero hgradI
      (e (.inl (r0, s r0))) (Finset.mem_image_of_mem _ hr0S)
    simp only [wOf, Equiv.symm_apply_apply] at h0
    rw [h0, abs_zero] at hr0
    norm_num at hr0
  have hT3 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critBdry hPoly BX R S s → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S _ _ s x ⟨_, hsq, lam, μ, hor1, _, _, _, hgrad⟩
    by_contra hall
    push Not at hall
    have hsph_not : e (.inr ()) ∉ idxS S s := by simp [idxS]
    have hzero : ∀ k ∈ insert (e (.inr ())) (idxS S s), eval x (Qshift k) = 0 := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkS
      · simp only [hQshift_inr, map_sub, map_sum, map_pow, eval_X, eval_C]
        linarith
      · rcases Finset.mem_image.mp hkS with ⟨r, hr, rfl⟩
        rw [hQshift_inl]; exact hall r hr
    have hgradI : ∀ j : Fin n,
        ∑ k ∈ insert (e (.inr ())) (idxS S s), wOf lam μ k * eval x (pderiv j (Qshift k)) = 0 :=
      fun j => by
        rw [Finset.sum_insert hsph_not,
          Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst (Sum.inl.inj (e.injective h)),
          hpderiv_sph]
        simp only [wOf, Equiv.symm_apply_apply, hQshift_inl]
        linarith [hgrad j]
    have h0 := hreg_ortho (insert (e (.inr ())) (idxS S s)) x (wOf lam μ) hzero hgradI
    rcases hor1 with ⟨r0, hr0S, hr0⟩ | hμ1
    · have hlr := h0 (e (.inl (r0, s r0)))
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr0S))
      simp only [wOf, Equiv.symm_apply_apply] at hlr
      rw [hlr, abs_zero] at hr0
      norm_num at hr0
    · have hμ0 := h0 (e (.inr ())) (Finset.mem_insert_self _ _)
      simp only [wOf, Equiv.symm_apply_apply] at hμ0
      rw [hμ0, abs_zero] at hμ1
      norm_num at hμ1
  obtain ⟨τ, hτ_pos, hτ_lt, hτ1, hτ23⟩ :=
    exists_good_tube_width hPoly hR_ge_one hδ_pos hT1 hT2 hT3
  have hbase_all := fun S s =>
    compBound_tube_base hPoly hhPoly_deg hR_ge_one hτ_pos hτ1 hτ23 S s
  have hUall_bound := compBound_warren_pascal (d := d) P εp εm (R := R) hτ_pos
    (fun i => by linarith [(hεp_box i).1]) (fun i => by linarith [(hεm_box i).1]) hbase_all
  let Uall : Set BX :=
    {x : BX | ∀ i : Fin m, εp i - τ < eval x.val (P i) ∨ eval x.val (P i) < -(εm i - τ)}
  let aX : {σ // σ ∈ 𝒮} → BX := fun σ => ⟨aWit σ, le_of_lt (haWit_R σ)⟩
  have haX_sign : ∀ σ : {σ // σ ∈ 𝒮}, ∀ i : Fin m,
      (σ.val i = true → 0 < eval (aWit σ) (P i)) ∧
      (σ.val i = false → eval (aWit σ) (P i) < 0) ∧
      (εp i - τ < eval (aWit σ) (P i) ∨ eval (aWit σ) (P i) < -(εm i - τ)) := by
    intro σ i
    have hδi := hδ_le σ i
    have hεpi := (hεp_box i).2
    have hεmi := (hεm_box i).2
    refine ⟨fun ht => (haWit σ i).2.mp ht, fun hf => ?_, ?_⟩
    · rcases lt_or_gt_of_ne (haWit σ i).1 with h | h
      · exact h
      · exact absurd ((haWit σ i).2.mpr h) (by simp [hf])
    · rcases lt_or_gt_of_ne (haWit σ i).1 with hneg | hpos
      · rw [abs_of_neg hneg] at hδi; exact Or.inr (by linarith)
      · rw [abs_of_pos hpos] at hδi; exact Or.inl (by linarith)
  have haX_mem : ∀ σ : {σ // σ ∈ 𝒮}, aX σ ∈ Uall := fun σ i => (haX_sign σ i).2.2
  have haX_sep : ∀ σ₁ σ₂ : {σ // σ ∈ 𝒮}, σ₁ ≠ σ₂ →
      aX σ₂ ∉ connectedComponentIn Uall (aX σ₁) := by
    intro σ₁ σ₂ hne hconn
    have hi_ex : ∃ i : Fin m, σ₁.val i ≠ σ₂.val i := by
      by_contra hall; push Not at hall; exact hne (Subtype.ext (funext hall))
    obtain ⟨i, hi⟩ := hi_ex
    let Opos : Set BX := {x : BX | 0 < eval x.val (P i)}
    let Oneg : Set BX := {x : BX | eval x.val (P i) < 0}
    have hOpos_open : IsOpen Opos :=
      isOpen_lt continuous_const ((continuous_eval (P i)).comp continuous_subtypeVal)
    have hOneg_open : IsOpen Oneg :=
      isOpen_lt ((continuous_eval (P i)).comp continuous_subtypeVal) continuous_const
    have hcov : connectedComponentIn Uall (aX σ₁) ⊆ Opos ∪ Oneg := fun x hx => by
      rcases connectedComponentIn_subset Uall (aX σ₁) hx i with hpos | hneg
      · exact Or.inl (show 0 < eval x.val (P i) by linarith [(hεp_box i).1])
      · exact Or.inr (show eval x.val (P i) < 0 by linarith [(hεm_box i).1])
    have h1_mem : aX σ₁ ∈ connectedComponentIn Uall (aX σ₁) := mem_connectedComponentIn (haX_mem σ₁)
    have hboth : (connectedComponentIn Uall (aX σ₁) ∩ Opos).Nonempty ∧
        (connectedComponentIn Uall (aX σ₁) ∩ Oneg).Nonempty := by
      cases h1 : σ₁.val i <;> cases h2 : σ₂.val i
      · exact absurd (h1.trans h2.symm) hi
      · exact ⟨⟨aX σ₂, hconn, (haX_sign σ₂ i).1 h2⟩, ⟨aX σ₁, h1_mem, (haX_sign σ₁ i).2.1 h1⟩⟩
      · exact ⟨⟨aX σ₁, h1_mem, (haX_sign σ₁ i).1 h1⟩, ⟨aX σ₂, hconn, (haX_sign σ₂ i).2.1 h2⟩⟩
      · exact absurd (h1.trans h2.symm) hi
    obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponentIn Opos Oneg
      hOpos_open hOneg_open hcov hboth.1 hboth.2
    exact not_lt_of_gt (show 0 < eval z.val (P i) from hz1) hz2
  have haX_inj : Function.Injective aX := fun σ₁ σ₂ hEq => by
    by_contra hne
    exact haX_sep σ₁ σ₂ hne (hEq ▸ mem_connectedComponentIn (haX_mem σ₁))
  let F𝒮 : Finset BX := Finset.univ.image aX
  have hF𝒮_sep : CompSeparated Uall F𝒮 := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨σ, _, rfl⟩; exact haX_mem σ
    · rcases Finset.mem_image.mp hx with ⟨σ₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨σ₂, _, rfl⟩
      exact haX_sep σ₁ σ₂ (fun h => hxy (by rw [h]))
  have hcard : #F𝒮 = #𝒮 := by
    rw [Finset.card_image_of_injective _ haX_inj, Finset.card_univ, Fintype.card_coe]
  exact hcard ▸ hUall_bound F𝒮 hF𝒮_sep

/-- **5. Closed-form zero-log Warren real polynomial strict sign-pattern bound**
(*Trans. AMS* 1968): for `1 ≤ n ≤ m` and `2 ≤ d`, the number of strict sign patterns is at most
`2 * (2 * e * (2 * d + 1) * m / n) ^ n`. -/
theorem card_strictSignPatterns_mvPoly_closed_le {n m d : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hd₂ : 2 ≤ d) (P : Fin m → MvPolynomial (Fin n) ℝ) (hd : ∀ i, (P i).totalDegree ≤ d)
    (𝒮 : Finset (Fin m → Bool))
    (h𝒮 : ∀ σ ∈ 𝒮, ∃ x : Fin n → ℝ, ∀ i : Fin m,
      eval x (P i) ≠ 0 ∧ (σ i = true ↔ 0 < eval x (P i))) :
    (#𝒮 : ℝ) ≤ 2 * (2 * Real.exp 1 * ((2 * d + 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) ^ n := by
  have hm : 1 ≤ m := le_trans hn hnm
  have hd₁ : 1 ≤ d := le_trans (by omega) hd₂
  have hbase := card_strictSignPatterns_mvPoly_le hn hm hd₁ P hd 𝒮 h𝒮
  rw [max_eq_left hd₂, min_eq_left hnm] at hbase
  have h1_le : 1 ≤ 2 * (2 * d + 1) ^ n := by
    have : 1 ≤ (2 * d + 1) ^ n := Nat.one_le_pow n (2 * d + 1) (by omega)
    omega
  have hsum_nat :
      1 + 2 * (2 * d + 1) ^ n * ∑ k ∈ Icc 1 n, 2 ^ k * m.choose k ≤
      2 * (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), 2 ^ k * m.choose k := by
    have hsplit : (∑ k ∈ Finset.range (n + 1), 2 ^ k * m.choose k) =
        1 + ∑ k ∈ Icc 1 n, 2 ^ k * m.choose k := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.choose_zero_right, mul_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hsplit, mul_add, mul_one]
    omega
  have hnat : #𝒮 ≤ 2 * (2 * d + 1) ^ n * ∑ k ∈ Finset.range (n + 1), 2 ^ k * m.choose k :=
    hbase.trans hsum_nat
  have hreal : (#𝒮 : ℝ) ≤
      2 * ((2 * d + 1 : ℕ) : ℝ) ^ n *
        ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (m.choose k : ℝ) := by
    exact_mod_cast hnat
  have hpow_sum :
      (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (m.choose k : ℝ)) ≤
        (2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkn) (Nat.cast_nonneg _)
  calc (#𝒮 : ℝ)
      ≤ 2 * ((2 * d + 1 : ℕ) : ℝ) ^ n *
          ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (m.choose k : ℝ) := hreal
    _ ≤ 2 * ((2 * d + 1 : ℕ) : ℝ) ^ n *
          ((2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), (m.choose k : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_sum (by positivity)
    _ ≤ 2 * ((2 * d + 1 : ℕ) : ℝ) ^ n *
          ((2 : ℝ) ^ n * (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Cslib.sum_choose_le_exp_one_mul_div_pow hnm) (by positivity))
          (by positivity)
    _ = 2 * (2 * Real.exp 1 * ((2 * d + 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) ^ n := by
        have hmul_pow :
            ((2 * d + 1 : ℕ) : ℝ) ^ n * ((2 : ℝ) ^ n * (Real.exp 1 * (m : ℝ) / (n : ℝ)) ^ n) =
            (2 * Real.exp 1 * ((2 * d + 1 : ℕ) : ℝ) * (m : ℝ) / (n : ℝ)) ^ n := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
        linarith

end MvPolynomial

end
