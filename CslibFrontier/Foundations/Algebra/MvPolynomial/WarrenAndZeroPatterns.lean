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
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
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
  `card_commonZeros_diagMonic_le`.
* `MvPolynomial.card_strictSignPatterns_mvPoly_le` and
  `MvPolynomial.card_strictSignPatterns_mvPoly_closed_le`: elementary zero-log real polynomial
  strict sign-pattern bounds after H. E. Warren (*Trans. AMS* 1968).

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
  let g : {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} → Fin n → Fin (n + M) :=
    fun α j =>
      ⟨j.val + ∑ i : Fin n with i ≤ j, (α.val i).val, by
        have hsum : (∑ i : Fin n with i ≤ j, (α.val i).val) ≤ ∑ i : Fin n, (α.val i).val :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        have hj : j.val < n := j.isLt
        have hα : (∑ i : Fin n, (α.val i).val) ≤ M := α.property
        omega⟩
  have hg_strict : ∀ α, StrictMono (g α) := by
    intro α j₁ j₂ hlt
    change (g α j₁).val < (g α j₂).val
    simp only [g]
    have hsub : (Finset.univ.filter fun i : Fin n => i ≤ j₁) ⊆
        (Finset.univ.filter fun i : Fin n => i ≤ j₂) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_trans hi (le_of_lt hlt)
    have hsum :
        (∑ i : Fin n with i ≤ j₁, (α.val i).val) ≤ ∑ i : Fin n with i ≤ j₂, (α.val i).val :=
      Finset.sum_le_sum_of_subset hsub
    have hj : j₁.val < j₂.val := hlt
    omega
  let Φ : {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M} →
      {T : Finset (Fin (n + M)) //
        T ∈ Finset.powersetCard n (Finset.univ : Finset (Fin (n + M)))} :=
    fun α =>
      ⟨Finset.univ.image (g α), by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ (hg_strict α).injective, Finset.card_univ,
          Fintype.card_fin]⟩
  have hΦ_inj : Function.Injective Φ := by
    intro α β hEq
    have himg : Finset.univ.image (g α) = Finset.univ.image (g β) := congrArg Subtype.val hEq
    have hg_eq : g α = g β := by
      have hrange : Set.range (g α) = Set.range (g β) := by
        ext x
        have := Finset.ext_iff.mp himg x
        simpa [Finset.mem_image, Set.mem_range] using this
      exact (StrictMono.range_inj_of_wellFoundedLT (hg_strict α) (hg_strict β)).mp hrange
    have hpref : ∀ j : Fin n,
        (∑ i : Fin n with i ≤ j, (α.val i).val) = ∑ i : Fin n with i ≤ j, (β.val i).val := by
      intro j
      have h := congrArg Fin.val (congrFun hg_eq j)
      simp only [g] at h
      omega
    apply Subtype.ext
    ext j
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hfilt : ∀ γ : Fin n → ℕ, (∑ i : Fin n with i ≤ j, γ i) = γ j := by
        intro γ
        refine Finset.sum_eq_single j ?_ ?_
        · intro i hi hij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have : i.val ≤ j.val := hi
          exact absurd (Fin.ext (by omega)) hij
        · intro hjmem
          exact absurd (by simp) hjmem
      have h := hpref j
      rw [hfilt (fun i => (α.val i).val), hfilt (fun i => (β.val i).val)] at h
      exact h
    · let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hsplit : ∀ γ : Fin n → ℕ,
          (∑ i : Fin n with i ≤ j, γ i) = (∑ i : Fin n with i ≤ j', γ i) + γ j := by
        intro γ
        have hset : (Finset.univ.filter fun i : Fin n => i ≤ j) =
            insert j (Finset.univ.filter fun i : Fin n => i ≤ j') := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
            Fin.ext_iff, j']
          omega
        have hnot : j ∉ (Finset.univ.filter fun i : Fin n => i ≤ j') := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j']
          omega
        rw [hset, Finset.sum_insert hnot, add_comm]
      have h1 := hpref j
      have h2 := hpref j'
      rw [hsplit (fun i => (α.val i).val), hsplit (fun i => (β.val i).val), h2] at h1
      omega
  calc Fintype.card {α : Fin n → Fin (M + 1) // ∑ j : Fin n, (α j).val ≤ M}
      ≤ Fintype.card
          {T : Finset (Fin (n + M)) //
            T ∈ Finset.powersetCard n (Finset.univ : Finset (Fin (n + M)))} :=
        Fintype.card_le_of_injective Φ hΦ_inj
    _ = #(Finset.powersetCard n (Finset.univ : Finset (Fin (n + M)))) := Fintype.card_coe _
    _ = (n + M).choose n := by simp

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
    calc (∏ i ∈ Finset.univ \ L[t], P i).totalDegree
        ≤ ∑ i ∈ Finset.univ \ L[t], (P i).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _i ∈ Finset.univ \ L[t], d := Finset.sum_le_sum fun i _ => hd i
      _ = #(Finset.univ \ L[t]) * d := by simp
      _ ≤ #(Finset.univ : Finset (Fin m)) * d :=
          Nat.mul_le_mul_right d (Finset.card_le_card (Finset.subset_univ _))
      _ = M := by simp [M]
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

private lemma hasDerivAt_eval_add_smul {n : ℕ} (x v : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ => eval (x + t • v) P)
      (∑ j : Fin n, eval x (pderiv j P) * v j) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ j : Fin n, eval x (pderiv j (C a)) * v j) = 0 := by
      simp
    have hfun : (fun t : ℝ => eval (x + t • v) (C a)) = fun _ => a := by
      ext t; simp
    rw [h0, hfun]
    exact hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    have hsum : (∑ j : Fin n, eval x (pderiv j (p + q)) * v j) =
        (∑ j : Fin n, eval x (pderiv j p) * v j) +
        (∑ j : Fin n, eval x (pderiv j q) * v j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_add, add_mul]
    rw [hsum]
    have hfun : (fun t : ℝ => eval (x + t • v) (p + q)) =
        (fun t : ℝ => eval (x + t • v) p + eval (x + t • v) q) := by
      ext t; exact map_add _ _ _
    rw [hfun]
    exact hp.add hq
  | mul_X p k hp =>
    have hxk : HasDerivAt (fun t : ℝ => x k + t * v k) (v k) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * v k) (v k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v k)
      exact h1.const_add (x k)
    have hmul := hp.mul hxk
    have hfun : (fun t : ℝ => eval (x + t • v) (p * X k)) =
        (fun t : ℝ => eval (x + t • v) p * (x k + t * v k)) := by
      ext t
      simp [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hderiv :
        (∑ j : Fin n, eval x (pderiv j p) * v j) * (x k + 0 * v k) +
          eval (x + (0 : ℝ) • v) p * v k =
        ∑ j : Fin n, eval x (pderiv j (p * X k)) * v j := by
      simp only [zero_mul, add_zero, zero_smul, Finset.sum_mul]
      have hsplit : (∑ j : Fin n, eval x (pderiv j (p * X k)) * v j) =
          (∑ j : Fin n, eval x (pderiv j p) * v j * x k) +
          (∑ j : Fin n, eval x p * (if j = k then 1 else 0) * v j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pderiv_mul, map_add, map_mul, map_mul, eval_X, pderiv_X]
        by_cases hjk : j = k
        · subst hjk; simp only [Pi.single_eq_same, map_one, ite_true]; ring
        · rw [Pi.single_eq_of_ne (Ne.symm hjk), map_zero, ite_eq_right hjk]
          ring
      rw [hsplit]
      congr 1
      have hsingle :
          (∑ j : Fin n, eval x p * (if j = k then 1 else 0) * v j) = eval x p * v k := by
        refine (Finset.sum_eq_single k ?_ ?_).trans (by simp)
        · intro j _ hjk
          simp [hjk]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      exact hsingle.symm
    rw [hfun, ← hderiv]
    exact hmul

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
              ((totalDegree_pderiv_le (h r) j).trans ((Nat.sub_le _ _).trans (hd r)))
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
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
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
    {U : Set X} (hU : IsOpen U) {h : X → ℝ} (hh : Continuous h) {τ ε : ℝ}
    (hτ : 0 < τ) (hτε : τ < ε) {c0 cp cm : ℕ}
    (hc0 : CompBound U c0)
    (hcp : CompBound {x ∈ U | |h x - ε| < τ} cp)
    (hcm : CompBound {x ∈ U | |-h x - ε| < τ} cm) :
    CompBound {x ∈ U | ε - τ < |h x|} (c0 + cp + cm) := by
  classical
  let Ap : Set X := {x ∈ U | ε - τ < h x}
  let Bp : Set X := {x ∈ U | h x < ε + τ}
  let Am : Set X := {x ∈ U | h x < -(ε - τ)}
  let M : Set X := {x ∈ Bp | -(ε + τ) < h x}
  have hAp_open : IsOpen Ap := hU.inter (isOpen_lt continuous_const hh)
  have hBp_open : IsOpen Bp := hU.inter (isOpen_lt hh continuous_const)
  have hAm_open : IsOpen Am := hU.inter (isOpen_lt hh continuous_const)
  have hM_open : IsOpen M := hBp_open.inter (isOpen_lt continuous_const hh)
  have hAB_union : Ap ∪ Bp = U := by
    ext x; constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hxU
      by_cases hgt : ε - τ < h x
      · exact Or.inl ⟨hxU, hgt⟩
      · exact Or.inr ⟨hxU, by linarith⟩
  have hAB_inter : Ap ∩ Bp = {x ∈ U | |h x - ε| < τ} := by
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
      by_cases hlt : h x < -(ε - τ)
      · exact Or.inl ⟨hxB.1, hlt⟩
      · exact Or.inr ⟨hxB, by linarith⟩
  have hAM_inter : Am ∩ M = {x ∈ U | |-h x - ε| < τ} := by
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
  let Fp : Finset X := F.filter fun x => ε - τ < h x
  let Fm : Finset X := F.filter fun x => h x < -(ε - τ)
  have hF_split : #F = #Fp + #Fm := by
    have hunion : Fp ∪ Fm = F := by
      ext x
      simp only [Fp, Fm, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hgt : ε - τ < |h x| := (hF.1 x hx).2
        rcases lt_abs.mp hgt with hpos | hneg
        · exact Or.inl ⟨hx, hpos⟩
        · exact Or.inr ⟨hx, by linarith⟩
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
      have hsub : Ap ⊆ {x ∈ U | ε - τ < |h x|} := fun z hz =>
        ⟨hz.1, lt_of_lt_of_le hz.2 (le_abs_self (h z))⟩
      exact hF.2 a ha.1 b hb.1 hab (connectedComponentIn_mono a hsub hmem)
  have hFm_sep : CompSeparated Am Fm := by
    refine ⟨fun x hx => ?_, fun a ha b hb hab hmem => ?_⟩
    · simp only [Fm, Finset.mem_filter] at hx
      exact ⟨(hF.1 x hx.1).1, hx.2⟩
    · simp only [Fm, Finset.mem_filter] at ha hb
      have hsub : Am ⊆ {x ∈ U | ε - τ < |h x|} := fun z hz =>
        ⟨hz.1, lt_of_lt_of_le (by linarith [hz.2]) (neg_le_abs (h z))⟩
      exact hF.2 a ha.1 b hb.1 hab (connectedComponentIn_mono a hsub hmem)
  have h1 := mayerVietoris_compBound hAp_open hBp_open (hAB_union.symm ▸ hc0)
    (hAB_inter.symm ▸ hcp) Fp FBp hFp_sep hFBp_sep
  have h2 := mayerVietoris_compBound hAm_open hM_open (hAM_union.symm ▸ hBp_exact)
    (hAM_inter.symm ▸ hcm) Fm ∅ hFm_sep
    ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
  simp only [Finset.card_empty, add_zero] at h2
  omega

/-! ### Section 4B: Lipschitz box closure and codimension-1 grid avoidance -/

private def Box {ι : Type*} (a b : ι → ℝ) : Set (ι → ℝ) :=
  {u | ∀ i, a i ≤ u i ∧ u i ≤ b i}

private def LipOn {ι : Type*} (B : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ u ∈ B, ∀ v ∈ B, ∀ δ : ℝ, 0 ≤ δ → (∀ i, |u i - v i| ≤ δ) → |f u - f v| ≤ L * δ

private def BoundedLipOn {ι : Type*} (B : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ B, |f u| ≤ M) ∧ ∃ L : ℝ, LipOn B f L

private lemma boundedLipOn_const {ι : Type*} {B : Set (ι → ℝ)} (c : ℝ) :
    BoundedLipOn B (fun _ => c) := by
  refine ⟨⟨|c|, abs_nonneg c, fun _ _ => le_rfl⟩, 0, le_rfl, fun _ _ _ _ _ _ _ => ?_⟩
  simp

private lemma boundedLipOn_coord {ι : Type*} {a b : ι → ℝ} (i : ι) :
    BoundedLipOn (Box a b) (fun u => u i) := by
  refine ⟨⟨max |a i| |b i|, le_trans (abs_nonneg _) (le_max_left _ _), fun u hu => ?_⟩,
    1, zero_le_one, fun u _ v _ δ _ hδ => ?_⟩
  · have h1 := (hu i).1
    have h2 := (hu i).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (a i), le_max_left |a i| |b i|]
    · linarith [le_abs_self (b i), le_max_right |a i| |b i|]
  · simpa using hδ i

private lemma boundedLipOn_add {ι : Type*} {B : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ}
    (hf : BoundedLipOn B f) (hg : BoundedLipOn B g) :
    BoundedLipOn B (fun u => f u + g u) := by
  rcases hf with ⟨⟨Mf, hMf, hbf⟩, Lf, hLf, hlipf⟩
  rcases hg with ⟨⟨Mg, hMg, hbg⟩, Lg, hLg, hlipg⟩
  refine ⟨⟨Mf + Mg, by linarith, fun u hu => ?_⟩,
    Lf + Lg, by linarith, fun u hu v hv δ hδ huv => ?_⟩
  · exact (abs_add_le (f u) (g u)).trans (add_le_add (hbf u hu) (hbg u hu))
  · have hsub : (f u + g u) - (f v + g v) = (f u - f v) + (g u - g v) := by ring
    rw [hsub]
    calc |(f u - f v) + (g u - g v)| ≤ |f u - f v| + |g u - g v| := abs_add_le _ _
      _ ≤ Lf * δ + Lg * δ := add_le_add (hlipf u hu v hv δ hδ huv) (hlipg u hu v hv δ hδ huv)
      _ = (Lf + Lg) * δ := by ring

private lemma boundedLipOn_neg {ι : Type*} {B : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hf : BoundedLipOn B f) :
    BoundedLipOn B (fun u => -f u) := by
  rcases hf with ⟨⟨Mf, hMf, hbf⟩, Lf, hLf, hlipf⟩
  refine ⟨⟨Mf, hMf, fun u hu => by simpa using hbf u hu⟩, Lf, hLf, fun u hu v hv δ hδ huv => ?_⟩
  have hsub : -f u - -f v = -(f u - f v) := by ring
  rw [hsub, abs_neg]
  exact hlipf u hu v hv δ hδ huv

private lemma boundedLipOn_sub {ι : Type*} {B : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ}
    (hf : BoundedLipOn B f) (hg : BoundedLipOn B g) :
    BoundedLipOn B (fun u => f u - g u) := by
  simpa [sub_eq_add_neg] using boundedLipOn_add hf (boundedLipOn_neg hg)

private lemma boundedLipOn_mul {ι : Type*} {B : Set (ι → ℝ)} {f g : (ι → ℝ) → ℝ}
    (hf : BoundedLipOn B f) (hg : BoundedLipOn B g) :
    BoundedLipOn B (fun u => f u * g u) := by
  rcases hf with ⟨⟨Mf, hMf, hbf⟩, Lf, hLf, hlipf⟩
  rcases hg with ⟨⟨Mg, hMg, hbg⟩, Lg, hLg, hlipg⟩
  refine ⟨⟨Mf * Mg, mul_nonneg hMf hMg, fun u hu => ?_⟩,
    Mf * Lg + Mg * Lf, by positivity, fun u hu v hv δ hδ huv => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hbf u hu) (hbg u hu) (abs_nonneg _) hMf
  · have hsplit : f u * g u - f v * g v = f u * (g u - g v) + (f u - f v) * g v := by ring
    rw [hsplit]
    calc |f u * (g u - g v) + (f u - f v) * g v|
        ≤ |f u * (g u - g v)| + |(f u - f v) * g v| := abs_add_le _ _
      _ = |f u| * |g u - g v| + |f u - f v| * |g v| := by rw [abs_mul, abs_mul]
      _ ≤ Mf * (Lg * δ) + (Lf * δ) * Mg :=
          add_le_add
            (mul_le_mul (hbf u hu) (hlipg u hu v hv δ hδ huv) (abs_nonneg _) hMf)
            (mul_le_mul (hlipf u hu v hv δ hδ huv) (hbg v hv) (abs_nonneg _) (mul_nonneg hLf hδ))
      _ = (Mf * Lg + Mg * Lf) * δ := by ring

private lemma boundedLipOn_sum {ι κ : Type*} {B : Set (ι → ℝ)}
    (s : Finset κ) (f : κ → (ι → ℝ) → ℝ) (hf : ∀ k ∈ s, BoundedLipOn B (f k)) :
    BoundedLipOn B (fun u => ∑ k ∈ s, f k u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedLipOn_const (0 : ℝ)
  | @insert a s has ih =>
    have hfun : (fun u => ∑ k ∈ insert a s, f k u) = fun u => f a u + ∑ k ∈ s, f k u := by
      ext u; exact Finset.sum_insert has
    rw [hfun]
    exact boundedLipOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma boundedLipOn_eval_mvPoly {ι : Type*} {n : ℕ} {B : Set (ι → ℝ)}
    (g : Fin n → (ι → ℝ) → ℝ) (hg : ∀ j, BoundedLipOn B (g j))
    (P : MvPolynomial (Fin n) ℝ) :
    BoundedLipOn B (fun u => eval (fun j => g j u) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [eval_C] using boundedLipOn_const (B := B) a
  | add p q hp hq =>
    have hfun : (fun u => eval (fun j => g j u) (p + q)) =
        fun u => eval (fun j => g j u) p + eval (fun j => g j u) q := by
      ext u; exact map_add _ _ _
    rw [hfun]
    exact boundedLipOn_add hp hq
  | mul_X p k hp =>
    have hfun : (fun u => eval (fun j => g j u) (p * X k)) =
        fun u => eval (fun j => g j u) p * g k u := by
      ext u; simp [map_mul, eval_X]
    rw [hfun]
    exact boundedLipOn_mul hp (hg k)

private lemma boundedLipOn_sqrt_max {ι : Type*} {B : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    {c : ℝ} (hc : 0 < c) (hf : BoundedLipOn B f) :
    BoundedLipOn B (fun u => Real.sqrt (max c (f u))) := by
  rcases hf with ⟨⟨Mf, hMf, hbf⟩, Lf, hLf, hlipf⟩
  refine ⟨⟨Real.sqrt (c + Mf), Real.sqrt_nonneg _, fun u hu => ?_⟩,
    Lf / (2 * Real.sqrt c), by positivity, fun u hu v hv δ hδ huv => ?_⟩
  · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    exact max_le (by linarith) (by linarith [le_abs_self (f u), hbf u hu])
  · set a := max c (f u)
    set b := max c (f v)
    have ha : c ≤ a := le_max_left c (f u)
    have hb : c ≤ b := le_max_left c (f v)
    have hsq_pos : 0 < Real.sqrt a + Real.sqrt b := by
      have : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
      linarith [Real.sqrt_le_sqrt ha, Real.sqrt_le_sqrt hb]
    have hdiff_sq : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
      nlinarith [Real.mul_self_sqrt (le_trans (le_of_lt hc) ha),
        Real.mul_self_sqrt (le_trans (le_of_lt hc) hb)]
    have hab_le : |a - b| ≤ |f u - f v| := by
      dsimp only [a, b]
      rw [abs_le]
      constructor
      · have h1 : f v ≤ max c (f u) + |f u - f v| := by
          linarith [le_max_right c (f u), neg_abs_le (f u - f v)]
        have h2 : c ≤ max c (f u) + |f u - f v| := by
          linarith [le_max_left c (f u), abs_nonneg (f u - f v)]
        linarith [max_le h2 h1]
      · have h1 : f u ≤ max c (f v) + |f u - f v| := by
          linarith [le_max_right c (f v), le_abs_self (f u - f v)]
        have h2 : c ≤ max c (f v) + |f u - f v| := by
          linarith [le_max_left c (f v), abs_nonneg (f u - f v)]
        linarith [max_le h2 h1]
    have hdenom : 2 * Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by
      linarith [Real.sqrt_le_sqrt ha, Real.sqrt_le_sqrt hb]
    have hsqrt_eq : |Real.sqrt a - Real.sqrt b| = |a - b| / (Real.sqrt a + Real.sqrt b) := by
      rw [eq_div_iff (ne_of_gt hsq_pos), ← abs_of_pos hsq_pos, ← abs_mul, hdiff_sq]
    rw [hsqrt_eq]
    calc |a - b| / (Real.sqrt a + Real.sqrt b)
        ≤ |a - b| / (2 * Real.sqrt c) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdenom
      _ ≤ |f u - f v| / (2 * Real.sqrt c) :=
          div_le_div_of_nonneg_right hab_le (by positivity)
      _ ≤ (Lf * δ) / (2 * Real.sqrt c) :=
          div_le_div_of_nonneg_right (hlipf u hu v hv δ hδ huv) (by positivity)
      _ = Lf / (2 * Real.sqrt c) * δ := by ring

private lemma grid_avoidance_codim1 {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (c w : κ → ℝ) (hw : ∀ q, 0 < w q)
    (hcard : Fintype.card κ = Fintype.card ι + 1)
    (Ψ : (ι → ℝ) → (κ → ℝ))
    (hΨ : ∀ q : κ, ∃ L : ℝ, LipOn (Box a b) (fun u => Ψ u q) L) :
    ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ Bad : Finset (κ → Fin K),
      (∀ t ∈ Bad, ∃ u ∈ Box a b, ∀ q : κ, Ψ u q = c q + ((t q).val : ℝ) * w q / (K : ℝ)) →
      #Bad ≤ C * K ^ Fintype.card ι := by
  classical
  have hκ_ne : (Finset.univ : Finset κ).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  let L : ℝ := ∑ q : κ, (hΨ q).choose
  have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun q _ => (hΨ q).choose_spec.1
  have hL_lip : ∀ q : κ, LipOn (Box a b) (fun u => Ψ u q) L := by
    intro q
    refine ⟨hL_nonneg, fun u hu v hv δ hδ huv => ?_⟩
    have hq := (hΨ q).choose_spec.2 u hu v hv δ hδ huv
    have hle : (hΨ q).choose ≤ L :=
      Finset.single_le_sum (fun r _ => (hΨ r).choose_spec.1) (Finset.mem_univ q)
    exact hq.trans (mul_le_mul_of_nonneg_right hle hδ)
  let W : ℝ := 1 + ∑ i : ι, (b i - a i)
  have hW_ge_one : 1 ≤ W := by
    have : 0 ≤ ∑ i : ι, (b i - a i) := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hab i)
    linarith
  have hba_le : ∀ i : ι, b i - a i ≤ W := by
    intro i
    have hle : b i - a i ≤ ∑ j : ι, (b j - a j) :=
      Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hab j)) (Finset.mem_univ i)
    linarith
  let wmin : ℝ := Finset.univ.inf' hκ_ne w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff hκ_ne).mpr fun q _ => hw q
  have hwmin_le : ∀ q : κ, wmin ≤ w q := fun q => Finset.inf'_le w (Finset.mem_univ q)
  let C₀ : ℕ := Nat.ceil (2 * L * W / wmin) + 1
  have hC₀_pos : 1 ≤ C₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hC₀_gt : 2 * L * W / wmin < (C₀ : ℝ) := by
    have h1 : 2 * L * W / wmin ≤ (Nat.ceil (2 * L * W / wmin) : ℝ) := Nat.le_ceil _
    have h2 : (C₀ : ℝ) = (Nat.ceil (2 * L * W / wmin) : ℝ) + 1 := by simp [C₀]
    linarith
  refine ⟨C₀ ^ Fintype.card ι, fun K hK Bad hBad => ?_⟩
  let M : ℕ := C₀ * K
  have hM_pos : 1 ≤ M := Nat.mul_pos hC₀_pos hK
  let cell : (ι → ℝ) → (ι → Fin M) := fun u i =>
    ⟨min (M - 1) (Nat.floor ((u i - a i) * (M : ℝ) / W)), by omega⟩
  have hcell_close : ∀ u ∈ Box a b, ∀ v ∈ Box a b, cell u = cell v →
      ∀ i : ι, |u i - v i| ≤ W / (M : ℝ) := by
    intro u hu v hv hEq i
    have hbounds : ∀ x ∈ Box a b,
        ((cell x i).val : ℝ) ≤ (x i - a i) * (M : ℝ) / W ∧
        (x i - a i) * (M : ℝ) / W ≤ ((cell x i).val : ℝ) + 1 := by
      intro x hx
      set y := (x i - a i) * (M : ℝ) / W with hy_def
      have hy0 : 0 ≤ y := by
        have : 0 ≤ x i - a i := sub_nonneg.mpr (hx i).1
        positivity
      have hyM : y ≤ (M : ℝ) := by
        have hxW : x i - a i ≤ W := (sub_le_sub_right (hx i).2 (a i)).trans (hba_le i)
        have hWpos : 0 < W := by linarith
        rw [div_le_iff₀ hWpos]
        have : (x i - a i) * (M : ℝ) ≤ W * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hxW (Nat.cast_nonneg M)
        linarith
      have hcell_val : (cell x i).val = min (M - 1) (Nat.floor y) := rfl
      by_cases hfl : Nat.floor y < M
      · have hmin_eq : (cell x i).val = Nat.floor y := hcell_val.trans (min_eq_right (by omega))
        rw [hmin_eq]
        exact ⟨Nat.floor_le hy0, le_of_lt (Nat.lt_floor_add_one y)⟩
      · have hmin_eq : (cell x i).val = M - 1 := hcell_val.trans (min_eq_left (by omega))
        rw [hmin_eq]
        have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
          rw [Nat.cast_sub hM_pos]; norm_num
        have hfl_ge : (M : ℝ) ≤ y := by
          have : M ≤ Nat.floor y := by omega
          exact (Nat.cast_le.mpr this).trans (Nat.floor_le hy0)
        constructor <;> linarith
    have hu_b := hbounds u hu
    have hv_b := hbounds v hv
    have hci : (cell u i).val = (cell v i).val := congrArg Fin.val (congrFun hEq i)
    rw [hci] at hu_b
    have hdiff : |(u i - v i) * (M : ℝ) / W| ≤ 1 := by
      have heq : (u i - v i) * (M : ℝ) / W =
          (u i - a i) * (M : ℝ) / W - (v i - a i) * (M : ℝ) / W := by ring
      rw [heq, abs_le]
      constructor <;> linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hWpos : 0 < W := by linarith
    rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos hWpos, div_le_one hWpos] at hdiff
    rw [le_div_iff₀ hMpos]
    exact hdiff
  let witness : {t // t ∈ Bad} → (ι → ℝ) := fun t => (hBad t.val t.property).choose
  have hwit_box : ∀ t : {t // t ∈ Bad}, witness t ∈ Box a b :=
    fun t => (hBad t.val t.property).choose_spec.1
  have hwit_eq : ∀ t : {t // t ∈ Bad}, ∀ q : κ,
      Ψ (witness t) q = c q + ((t.val q).val : ℝ) * w q / (K : ℝ) :=
    fun t => (hBad t.val t.property).choose_spec.2
  have hinj : Function.Injective fun t : {t // t ∈ Bad} => cell (witness t) := by
    intro t₁ t₂ hEq
    apply Subtype.ext
    ext q
    by_contra hne
    have hclose := hcell_close _ (hwit_box t₁) _ (hwit_box t₂) hEq
    have hlip := (hL_lip q).2 _ (hwit_box t₁) _ (hwit_box t₂) (W / (M : ℝ))
      (by positivity) hclose
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hC₀_rpos : (0 : ℝ) < (C₀ : ℝ) := Nat.cast_pos.mpr hC₀_pos
    have hupper : |Ψ (witness t₁) q - Ψ (witness t₂) q| < w q / (K : ℝ) := by
      have hLW : L * W / (C₀ : ℝ) < wmin / 2 := by
        rw [div_lt_iff₀ hC₀_rpos]
        have hmul := (div_lt_iff₀ hwmin_pos).mp hC₀_gt
        linarith
      have hMcast : (M : ℝ) = (C₀ : ℝ) * (K : ℝ) := by simp [M]
      calc |Ψ (witness t₁) q - Ψ (witness t₂) q|
          ≤ L * (W / (M : ℝ)) := hlip
        _ = (L * W / (C₀ : ℝ)) / (K : ℝ) := by rw [hMcast]; ring
        _ < (wmin / 2) / (K : ℝ) := div_lt_div_of_pos_right hLW hKpos
        _ < wmin / (K : ℝ) := div_lt_div_of_pos_right (by linarith) hKpos
        _ ≤ w q / (K : ℝ) := div_le_div_of_nonneg_right (hwmin_le q) (le_of_lt hKpos)
    have hdiff : Ψ (witness t₁) q - Ψ (witness t₂) q =
        (((t₁.val q).val : ℝ) - ((t₂.val q).val : ℝ)) * (w q / (K : ℝ)) := by
      rw [hwit_eq t₁ q, hwit_eq t₂ q]; ring
    have hge1 : (1 : ℝ) ≤ |((t₁.val q).val : ℝ) - ((t₂.val q).val : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((t₁.val q).val : ℝ) + 1 ≤ ((t₂.val q).val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : ((t₂.val q).val : ℝ) + 1 ≤ ((t₁.val q).val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hlower : w q / (K : ℝ) ≤ |Ψ (witness t₁) q - Ψ (witness t₂) q| := by
      rw [hdiff, abs_mul, abs_of_pos (div_pos (hw q) hKpos)]
      calc w q / (K : ℝ) = 1 * (w q / (K : ℝ)) := (one_mul _).symm
        _ ≤ |((t₁.val q).val : ℝ) - ((t₂.val q).val : ℝ)| * (w q / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hge1 (le_of_lt (div_pos (hw q) hKpos))
    linarith
  calc #Bad = Fintype.card {t // t ∈ Bad} := (Fintype.card_coe Bad).symm
    _ ≤ Fintype.card (ι → Fin M) := Fintype.card_le_of_injective _ hinj
    _ = M ^ Fintype.card ι := by simp
    _ = C₀ ^ Fintype.card ι * K ^ Fintype.card ι := by simp [M, mul_pow]

private lemma lift_grid_avoidance {Iall : Type*} [Fintype Iall]
    (J : Finset Iall) (hJ : 1 ≤ #J)
    (BadJ : ({q // q ∈ J} → ℝ) → Prop)
    (c w : Iall → ℝ)
    (hbound : ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ BadSub : Finset ({q // q ∈ J} → Fin K),
      (∀ tJ ∈ BadSub, BadJ fun q => c q.val + ((tJ q).val : ℝ) * w q.val / (K : ℝ)) →
      #BadSub ≤ C * K ^ (#J - 1)) :
    ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ BadAll : Finset (Iall → Fin K),
      (∀ t ∈ BadAll, BadJ fun q => c q.val + ((t q.val).val : ℝ) * w q.val / (K : ℝ)) →
      #BadAll ≤ C * K ^ (Fintype.card Iall - 1) := by
  classical
  obtain ⟨C, hC⟩ := hbound
  refine ⟨C, fun K hK BadAll hBadAll => ?_⟩
  let BadSub : Finset ({q // q ∈ J} → Fin K) := Finset.univ.filter fun tJ =>
    BadJ fun q => c q.val + ((tJ q).val : ℝ) * w q.val / (K : ℝ)
  let split : (Iall → Fin K) → ({q // q ∈ J} → Fin K) × ({q // q ∉ J} → Fin K) :=
    fun t => (fun q => t q.val, fun q => t q.val)
  have hsplit_inj : Function.Injective split := by
    intro t₁ t₂ hEq
    funext q
    by_cases hq : q ∈ J
    · exact congrFun (congrArg Prod.fst hEq) ⟨q, hq⟩
    · exact congrFun (congrArg Prod.snd hEq) ⟨q, hq⟩
  have hsub : BadAll.image split ⊆ BadSub ×ˢ (Finset.univ : Finset ({q // q ∉ J} → Fin K)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBadAll t ht⟩, Finset.mem_univ _⟩
  have hcompl_card : Fintype.card {q // q ∉ J} = Fintype.card Iall - #J := by
    have h := Fintype.card_subtype_compl (fun q : Iall => q ∈ J)
    rw [Fintype.card_coe] at h
    exact h
  have hJ_le : #J ≤ Fintype.card Iall := Finset.card_le_univ J
  have hexp : (#J - 1) + (Fintype.card Iall - #J) = Fintype.card Iall - 1 := by omega
  have hSub_le : #BadSub ≤ C * K ^ (#J - 1) :=
    hC K hK BadSub fun tJ htJ => (Finset.mem_filter.mp htJ).2
  calc #BadAll = #(BadAll.image split) := (Finset.card_image_of_injective _ hsplit_inj).symm
    _ ≤ #(BadSub ×ˢ (Finset.univ : Finset ({q // q ∉ J} → Fin K))) := Finset.card_le_card hsub
    _ = #BadSub * K ^ Fintype.card {q // q ∉ J} := by simp
    _ ≤ (C * K ^ (#J - 1)) * K ^ (Fintype.card Iall - #J) := by
        rw [hcompl_card]
        exact Nat.mul_le_mul_right _ hSub_le
    _ = C * K ^ (Fintype.card Iall - 1) := by rw [mul_assoc, ← pow_add, hexp]

/-! ### Section 4C: Parametric transversality via finite grid pigeonhole -/

private def boolSgn (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSgn_mul_self (b : Bool) : boolSgn b * boolSgn b = 1 := by
  cases b <;> simp [boolSgn]

private lemma abs_boolSgn (b : Bool) : |boolSgn b| = 1 := by
  cases b <;> simp [boolSgn]

private lemma card_paramSubset {n m : ℕ} (S : Finset (Fin m)) :
    #((S ×ˢ (Finset.univ : Finset (Fin n))).image
        (Sum.inl : Fin m × Fin n → (Fin m × Fin n) ⊕ Fin m) ∪
      S.image (Sum.inr : Fin m → (Fin m × Fin n) ⊕ Fin m)) = #S * n + #S := by
  have hdisj : Disjoint
      ((S ×ˢ (Finset.univ : Finset (Fin n))).image
        (Sum.inl : Fin m × Fin n → (Fin m × Fin n) ⊕ Fin m))
      (S.image (Sum.inr : Fin m → (Fin m × Fin n) ⊕ Fin m)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  simp

private lemma exists_good_perturbation {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P : Fin m → MvPolynomial (Fin n) ℝ)
    {R δ ηA Gmax : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hηA : 0 < ηA) (hGmax0 : 0 ≤ Gmax) :
    let Mμ : ℝ := (n : ℝ) * (Gmax + ηA) / (2 * Real.sqrt (R / (n : ℝ)))
    ∃ (α : Fin m × Fin n → ℝ) (ε : Fin m → ℝ),
      (∀ i j, |α (i, j)| ≤ ηA / 2) ∧
      (∀ i, δ / 4 ≤ ε i ∧ ε i ≤ 3 * δ / 8) ∧
      (∀ (S : Finset (Fin m)), #S = n + 1 → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
        (∀ k, |x k| ≤ Real.sqrt R) →
        ∃ r ∈ S, boolSgn (s r) * (eval x (P r) + ∑ j : Fin n, α (r, j) * x j) - ε r ≠ 0) ∧
      (∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool)
        (x : Fin n → ℝ) (lam : Fin m → ℝ),
        (∀ k, |x k| ≤ Real.sqrt R) →
        (∃ r ∈ S, |lam r| = 1) → (∀ r ∈ S, |lam r| ≤ 1) →
        (∀ r ∈ S, boolSgn (s r) * (eval x (P r) + ∑ j : Fin n, α (r, j) * x j) - ε r = 0) →
        ∃ j : Fin n,
          ∑ r ∈ S, lam r * (boolSgn (s r) * (eval x (pderiv j (P r)) + α (r, j))) ≠ 0) ∧
      (∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool)
        (x : Fin n → ℝ) (lam : Fin m → ℝ) (μ : ℝ),
        (∀ k, |x k| ≤ Real.sqrt R) → (∑ j : Fin n, x j ^ 2 = R) →
        (∃ r ∈ S, |lam r| = 1) → (∀ r ∈ S, |lam r| ≤ 1) → |μ| ≤ Mμ →
        (∀ r ∈ S, boolSgn (s r) * (eval x (P r) + ∑ j : Fin n, α (r, j) * x j) - ε r = 0) →
        ∃ j : Fin n,
          (∑ r ∈ S, lam r * (boolSgn (s r) * (eval x (pderiv j (P r)) + α (r, j)))) +
            2 * μ * x j ≠ 0) := by
  classical
  intro Mμ
  have hMμ_nonneg : 0 ≤ Mμ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hRn : 0 < R / (n : ℝ) := div_pos (by linarith) hn_pos
    have hsq : 0 < Real.sqrt (R / (n : ℝ)) := Real.sqrt_pos.mpr hRn
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (by linarith)
  let Iall := (Fin m × Fin n) ⊕ Fin m
  let cAll : Iall → ℝ := fun q => match q with
    | Sum.inl _ => -ηA / 2
    | Sum.inr _ => δ / 4
  let wAll : Iall → ℝ := fun q => match q with
    | Sum.inl _ => ηA
    | Sum.inr _ => δ / 8
  have hwAll_pos : ∀ q : Iall, 0 < wAll q := by
    rintro (_ | _) <;> dsimp only [wAll] <;> linarith
  let gridPt : ∀ (K : ℕ), (Iall → Fin K) → (Iall → ℝ) := fun K t q =>
    cAll q + ((t q).val : ℝ) * wAll q / (K : ℝ)
  have hgrid_α : ∀ (K : ℕ), 1 ≤ K → ∀ (t : Iall → Fin K) (i : Fin m) (j : Fin n),
      |gridPt K t (Sum.inl (i, j))| ≤ ηA / 2 := by
    intro K hK t i j
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have ht0 : (0 : ℝ) ≤ ((t (Sum.inl (i, j))).val : ℝ) := Nat.cast_nonneg _
    have htK : ((t (Sum.inl (i, j))).val : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (le_of_lt (t (Sum.inl (i, j))).isLt)
    have hfrac0 : 0 ≤ ((t (Sum.inl (i, j))).val : ℝ) * ηA / (K : ℝ) := by positivity
    have hfrac1 : ((t (Sum.inl (i, j))).val : ℝ) * ηA / (K : ℝ) ≤ ηA := by
      rw [div_le_iff₀ hKpos]
      nlinarith
    simp only [gridPt, cAll, wAll]
    rw [abs_le]
    constructor <;> linarith
  have hgrid_ε : ∀ (K : ℕ), 1 ≤ K → ∀ (t : Iall → Fin K) (i : Fin m),
      δ / 4 ≤ gridPt K t (Sum.inr i) ∧ gridPt K t (Sum.inr i) ≤ 3 * δ / 8 := by
    intro K hK t i
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have ht0 : (0 : ℝ) ≤ ((t (Sum.inr i)).val : ℝ) := Nat.cast_nonneg _
    have htK : ((t (Sum.inr i)).val : ℝ) ≤ (K : ℝ) :=
      Nat.cast_le.mpr (le_of_lt (t (Sum.inr i)).isLt)
    have hfrac0 : 0 ≤ ((t (Sum.inr i)).val : ℝ) * (δ / 8) / (K : ℝ) := by positivity
    have hfrac1 : ((t (Sum.inr i)).val : ℝ) * (δ / 8) / (K : ℝ) ≤ δ / 8 := by
      rw [div_le_iff₀ hKpos]
      nlinarith
    simp only [gridPt, cAll, wAll]
    constructor <;> linarith
  let evalH : (Iall → ℝ) → Fin m → Bool → (Fin n → ℝ) → ℝ := fun p r b x =>
    boolSgn b * (eval x (P r) + ∑ j : Fin n, p (Sum.inl (r, j)) * x j) - p (Sum.inr r)
  let evalGradH : (Iall → ℝ) → Fin m → Bool → Fin n → (Fin n → ℝ) → ℝ := fun p r b j x =>
    boolSgn b * (eval x (pderiv j (P r)) + p (Sum.inl (r, j)))
  let Jof : Finset (Fin m) → Finset Iall := fun S =>
    (S ×ˢ (Finset.univ : Finset (Fin n))).image Sum.inl ∪ S.image Sum.inr
  -- Family (T1): `n + 1` simultaneous zeros.
  let Idx1 := {S : Finset (Fin m) // #S = n + 1} × (Fin m → Bool)
  let Bad1 : Idx1 → (Iall → ℝ) → Prop := fun idx p =>
    (∀ i j, |p (Sum.inl (i, j))| ≤ ηA) ∧
    ∃ x : Fin n → ℝ, (∀ k, |x k| ≤ Real.sqrt R) ∧
      ∀ r ∈ idx.1.val, evalH p r (idx.2 r) x = 0
  have hT1 : ∀ idx : Idx1, ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ B : Finset (Iall → Fin K),
      (∀ t ∈ B, Bad1 idx (gridPt K t)) → #B ≤ C * K ^ (Fintype.card Iall - 1) := by
    intro ⟨⟨S, hS⟩, s⟩
    let J := Jof S
    have hJcard : #J = #S * n + #S := card_paramSubset S
    have hJpos : 1 ≤ #J := by omega
    let ι := Fin n ⊕ ({r // r ∈ S} × Fin n)
    have hcard_eq : Fintype.card {q // q ∈ J} = Fintype.card ι + 1 := by
      rw [Fintype.card_coe, hJcard]
      simp [ι, hS]
      ring
    let aBox : ι → ℝ := fun i => match i with
      | Sum.inl _ => -Real.sqrt R
      | Sum.inr _ => -ηA
    let bBox : ι → ℝ := fun i => match i with
      | Sum.inl _ => Real.sqrt R
      | Sum.inr _ => ηA
    have hab : ∀ i : ι, aBox i ≤ bBox i := by
      rintro (j | ⟨r, j⟩) <;> dsimp only [aBox, bBox]
      · linarith [Real.sqrt_nonneg R]
      · linarith
    have hmem_S_inl : ∀ (r : Fin m) (j : Fin n),
        (Sum.inl (r, j) : Iall) ∈ J → r ∈ S := by
      intro r j hmem
      simp only [J, Jof, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true] at hmem
      rcases hmem with ⟨⟨r', j'⟩, hr', hEq⟩ | ⟨r', _, hEq⟩
      · cases Sum.inl.inj hEq; exact hr'
      · exact absurd hEq (Sum.inr_ne_inl)
    have hmem_S_inr : ∀ (r : Fin m), (Sum.inr r : Iall) ∈ J → r ∈ S := by
      intro r hmem
      simp only [J, Jof, Finset.mem_union, Finset.mem_image] at hmem
      rcases hmem with ⟨_, _, hEq⟩ | ⟨r', hr', hEq⟩
      · exact absurd hEq (Sum.inl_ne_inr)
      · cases Sum.inr.inj hEq; exact hr'
    let Ψ : (ι → ℝ) → ({q // q ∈ J} → ℝ) := fun u q =>
      match q.val with
      | Sum.inl (r, j) =>
          if hr : r ∈ S then u (Sum.inr (⟨r, hr⟩, j)) else 0
      | Sum.inr r =>
          if hr : r ∈ S then
            boolSgn (s r) *
              (eval (fun k => u (Sum.inl k)) (P r) +
                ∑ j : Fin n, u (Sum.inr (⟨r, hr⟩, j)) * u (Sum.inl j))
          else 0
    have hΨ_lip : ∀ q : {q // q ∈ J}, ∃ L : ℝ, LipOn (Box aBox bBox) (fun u => Ψ u q) L := by
      rintro ⟨qval, hq⟩
      cases qval with
      | inl rj =>
        rcases rj with ⟨r, j⟩
        have hrS : r ∈ S := hmem_S_inl r j hq
        have hfun : (fun u => Ψ u ⟨Sum.inl (r, j), hq⟩) =
            fun u => u (Sum.inr (⟨r, hrS⟩, j)) := by
          ext u; simp [Ψ, hrS]
        rw [hfun]
        exact (boundedLipOn_coord _).2
      | inr r =>
        have hrS : r ∈ S := hmem_S_inr r hq
        have hfun : (fun u => Ψ u ⟨Sum.inr r, hq⟩) = fun u =>
            boolSgn (s r) *
              (eval (fun k => u (Sum.inl k)) (P r) +
                ∑ j : Fin n, u (Sum.inr (⟨r, hrS⟩, j)) * u (Sum.inl j)) := by
          ext u; simp [Ψ, hrS]
        rw [hfun]
        refine (boundedLipOn_mul (boundedLipOn_const _) (boundedLipOn_add ?_ ?_)).2
        · exact boundedLipOn_eval_mvPoly (fun k u => u (Sum.inl k))
            (fun k => boundedLipOn_coord _) (P r)
        · exact boundedLipOn_sum Finset.univ _ fun j _ =>
            boundedLipOn_mul (boundedLipOn_coord _) (boundedLipOn_coord _)
    let BadJ : ({q // q ∈ J} → ℝ) → Prop := fun pJ =>
      ∃ u ∈ Box aBox bBox, ∀ q : {q // q ∈ J}, Ψ u q = pJ q
    have hSub := grid_avoidance_codim1 aBox bBox hab (fun q : {q // q ∈ J} => cAll q.val)
      (fun q : {q // q ∈ J} => wAll q.val) (fun q => hwAll_pos q.val) hcard_eq Ψ hΨ_lip
    have hSub' : ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ BadSub : Finset ({q // q ∈ J} → Fin K),
        (∀ tJ ∈ BadSub, BadJ fun q => cAll q.val + ((tJ q).val : ℝ) * wAll q.val / (K : ℝ)) →
        #BadSub ≤ C * K ^ (#J - 1) := by
      obtain ⟨C, hC⟩ := hSub
      have hexp : Fintype.card ι = #J - 1 := by
        rw [Fintype.card_coe] at hcard_eq; omega
      exact ⟨C, fun K hK BadSub hBS => hexp ▸ hC K hK BadSub hBS⟩
    obtain ⟨C, hC⟩ := lift_grid_avoidance J hJpos BadJ cAll wAll hSub'
    refine ⟨C, fun K hK B hB => hC K hK B fun t ht => ?_⟩
    obtain ⟨hα_b, x, hx_b, hx_zero⟩ := hB t ht
    let u : ι → ℝ := fun i => match i with
      | Sum.inl j => x j
      | Sum.inr (r, j) => gridPt K t (Sum.inl (r.val, j))
    refine ⟨u, ?_, ?_⟩
    · rintro (j | ⟨r, j⟩)
      · exact abs_le.mp (hx_b j)
      · exact abs_le.mp (hα_b r.val j)
    · rintro ⟨qval, hq⟩
      cases qval with
      | inl rj =>
        rcases rj with ⟨r, j⟩
        have hrS : r ∈ S := hmem_S_inl r j hq
        simp [Ψ, hrS, u, gridPt]
      | inr r =>
        have hrS : r ∈ S := hmem_S_inr r hq
        have hz := hx_zero r hrS
        simp only [evalH] at hz
        have hEq : boolSgn (s r) *
            (eval x (P r) + ∑ j : Fin n, gridPt K t (Sum.inl (r, j)) * x j) =
            gridPt K t (Sum.inr r) := by linarith
        simpa [Ψ, hrS, u, gridPt] using hEq
  -- Family (T2): interior critical dependence (`1 ≤ #S ≤ n`).
  let Idx2 := {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ n} × (Fin m → Bool) × Fin m
  let Bad2 : Idx2 → (Iall → ℝ) → Prop := fun idx p =>
    idx.2.2 ∈ idx.1.val ∧ (∀ i j, |p (Sum.inl (i, j))| ≤ ηA) ∧
    ∃ (x : Fin n → ℝ) (lam : Fin m → ℝ),
      (∀ k, |x k| ≤ Real.sqrt R) ∧ lam idx.2.2 = 1 ∧ (∀ r ∈ idx.1.val, |lam r| ≤ 1) ∧
      (∀ r ∈ idx.1.val, evalH p r (idx.2.1 r) x = 0) ∧
      (∀ j : Fin n, ∑ r ∈ idx.1.val, lam r * evalGradH p r (idx.2.1 r) j x = 0)
  have hT2 : ∀ idx : Idx2, ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ B : Finset (Iall → Fin K),
      (∀ t ∈ B, Bad2 idx (gridPt K t)) → #B ≤ C * K ^ (Fintype.card Iall - 1) := by
    intro ⟨⟨S, hS1, hSn⟩, s, rstar⟩
    by_cases hrstar : rstar ∈ S
    · let S' : Finset (Fin m) := S.erase rstar
      have hS'_card : #S' = #S - 1 := Finset.card_erase_of_mem hrstar
      let J := Jof S
      have hJcard : #J = #S * n + #S := card_paramSubset S
      have hJpos : 1 ≤ #J := by omega
      let ι := Fin n ⊕ {r // r ∈ S'} ⊕ ({r // r ∈ S'} × Fin n)
      have hcard_eq : Fintype.card {q // q ∈ J} = Fintype.card ι + 1 := by
        rw [Fintype.card_coe, hJcard]
        simp only [ι, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
          hS'_card]
        have h1 : #S = (#S - 1) + 1 := by omega
        calc #S * n + #S = ((#S - 1) + 1) * n + ((#S - 1) + 1) := by rw [← h1]
          _ = n + ((#S - 1) + (#S - 1) * n) + 1 := by ring
      let aBox : ι → ℝ := fun i => match i with
        | Sum.inl _ => -Real.sqrt R
        | Sum.inr (Sum.inl _) => -1
        | Sum.inr (Sum.inr _) => -ηA
      let bBox : ι → ℝ := fun i => match i with
        | Sum.inl _ => Real.sqrt R
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr _) => ηA
      have hab : ∀ i : ι, aBox i ≤ bBox i := by
        rintro (j | r | ⟨r, j⟩) <;> dsimp only [aBox, bBox]
        · linarith [Real.sqrt_nonneg R]
        · linarith
        · linarith
      let αRec : (ι → ℝ) → Fin m → Fin n → ℝ := fun u r j =>
        if hr : r ∈ S' then u (Sum.inr (Sum.inr (⟨r, hr⟩, j)))
        else
          -(eval (fun k => u (Sum.inl k)) (pderiv j (P rstar))) -
            boolSgn (s rstar) *
              ∑ r' : {r // r ∈ S'},
                u (Sum.inr (Sum.inl r')) * boolSgn (s r'.val) *
                  (eval (fun k => u (Sum.inl k)) (pderiv j (P r'.val)) +
                    u (Sum.inr (Sum.inr (r', j))))
      have hαRec_lip : ∀ r j, BoundedLipOn (Box aBox bBox) (fun u => αRec u r j) := by
        intro r j
        by_cases hr : r ∈ S'
        · have hfun : (fun u => αRec u r j) = fun u => u (Sum.inr (Sum.inr (⟨r, hr⟩, j))) := by
            ext u; simp [αRec, hr]
          rw [hfun]
          exact boundedLipOn_coord _
        · have hfun : (fun u => αRec u r j) = fun u =>
              -(eval (fun k => u (Sum.inl k)) (pderiv j (P rstar))) -
                boolSgn (s rstar) *
                  ∑ r' : {r // r ∈ S'},
                    u (Sum.inr (Sum.inl r')) * boolSgn (s r'.val) *
                      (eval (fun k => u (Sum.inl k)) (pderiv j (P r'.val)) +
                        u (Sum.inr (Sum.inr (r', j)))) := by
            ext u; simp [αRec, hr]
          rw [hfun]
          refine boundedLipOn_sub (boundedLipOn_neg ?_)
            (boundedLipOn_mul (boundedLipOn_const _)
              (boundedLipOn_sum Finset.univ _ fun r' _ => ?_))
          · exact boundedLipOn_eval_mvPoly (fun k u => u (Sum.inl k))
              (fun k => boundedLipOn_coord _) _
          · exact boundedLipOn_mul
              (boundedLipOn_mul (boundedLipOn_coord _) (boundedLipOn_const _))
              (boundedLipOn_add
                (boundedLipOn_eval_mvPoly (fun k u => u (Sum.inl k))
                  (fun k => boundedLipOn_coord _) _)
                (boundedLipOn_coord _))
      let Ψ : (ι → ℝ) → ({q // q ∈ J} → ℝ) := fun u q =>
        match q.val with
        | Sum.inl (r, j) => αRec u r j
        | Sum.inr r =>
            boolSgn (s r) *
              (eval (fun k => u (Sum.inl k)) (P r) + ∑ j : Fin n, αRec u r j * u (Sum.inl j))
      have hΨ_lip : ∀ q : {q // q ∈ J}, ∃ L : ℝ, LipOn (Box aBox bBox) (fun u => Ψ u q) L := by
        intro q
        cases hq : q.val with
        | inl rj =>
          rcases rj with ⟨r, j⟩
          have hfun : (fun u => Ψ u q) = fun u => αRec u r j := by ext u; simp [Ψ, hq]
          rw [hfun]; exact (hαRec_lip r j).2
        | inr r =>
          have hfun : (fun u => Ψ u q) = fun u =>
              boolSgn (s r) *
                (eval (fun k => u (Sum.inl k)) (P r) +
                  ∑ j : Fin n, αRec u r j * u (Sum.inl j)) := by ext u; simp [Ψ, hq]
          rw [hfun]
          exact (boundedLipOn_mul (boundedLipOn_const _) (boundedLipOn_add
            (boundedLipOn_eval_mvPoly (fun k u => u (Sum.inl k))
              (fun k => boundedLipOn_coord _) _)
            (boundedLipOn_sum Finset.univ _ fun j _ =>
              boundedLipOn_mul (hαRec_lip r j) (boundedLipOn_coord _)))).2
      let BadJ : ({q // q ∈ J} → ℝ) → Prop := fun pJ =>
        ∃ u ∈ Box aBox bBox, ∀ q : {q // q ∈ J}, Ψ u q = pJ q
      have hSub := grid_avoidance_codim1 aBox bBox hab (fun q : {q // q ∈ J} => cAll q.val)
        (fun q : {q // q ∈ J} => wAll q.val) (fun q => hwAll_pos q.val) hcard_eq Ψ hΨ_lip
      have hSub' : ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ BadSub : Finset ({q // q ∈ J} → Fin K),
          (∀ tJ ∈ BadSub, BadJ fun q => cAll q.val + ((tJ q).val : ℝ) * wAll q.val / (K : ℝ)) →
          #BadSub ≤ C * K ^ (#J - 1) := by
        obtain ⟨C, hC⟩ := hSub
        have hexp : Fintype.card ι = #J - 1 := by rw [Fintype.card_coe] at hcard_eq; omega
        exact ⟨C, fun K hK BadSub hBS => hexp ▸ hC K hK BadSub hBS⟩
      obtain ⟨C, hC⟩ := lift_grid_avoidance J hJpos BadJ cAll wAll hSub'
      refine ⟨C, fun K hK B hB => hC K hK B fun t ht => ?_⟩
      obtain ⟨_, hα_b, x, lam, hx_b, hlam_star, hlam_b, hx_zero, hgrad⟩ := hB t ht
      let u : ι → ℝ := fun i => match i with
        | Sum.inl j => x j
        | Sum.inr (Sum.inl r) => lam r.val
        | Sum.inr (Sum.inr (r, j)) => gridPt K t (Sum.inl (r.val, j))
      have hα_eq : ∀ r ∈ S, ∀ j : Fin n, αRec u r j = gridPt K t (Sum.inl (r, j)) := by
        intro r hr j
        by_cases hr' : r ∈ S'
        · simp [αRec, hr', u]
        · have hreq : r = rstar := by
            by_contra hne
            exact hr' (Finset.mem_erase.mpr ⟨hne, hr⟩)
          subst hreq
          have hgj := hgrad j
          rw [← Finset.add_sum_erase _ _ hrstar, hlam_star, one_mul] at hgj
          simp only [evalGradH] at hgj
          have hsum_eq :
              (∑ r' : {r // r ∈ S'},
                u (Sum.inr (Sum.inl r')) * boolSgn (s r'.val) *
                  (eval (fun k => u (Sum.inl k)) (pderiv j (P r'.val)) +
                    u (Sum.inr (Sum.inr (r', j))))) =
              ∑ r' ∈ S', lam r' * (boolSgn (s r') *
                (eval x (pderiv j (P r')) + gridPt K t (Sum.inl (r', j)))) := by
            rw [← Finset.sum_coe_sort S']
            refine Finset.sum_congr rfl fun r' _ => ?_
            simp only [u]
            ring
          simp only [αRec, dite_eq_right hr', hsum_eq]
          have hsgn := boolSgn_mul_self (s r)
          have hmul := congrArg (fun z => boolSgn (s r) * z) hgj
          rw [mul_add, mul_zero] at hmul
          have hterm1 : boolSgn (s r) *
              (boolSgn (s r) * (eval x (pderiv j (P r)) + gridPt K t (Sum.inl (r, j)))) =
              eval x (pderiv j (P r)) + gridPt K t (Sum.inl (r, j)) := by
            rw [← mul_assoc, hsgn, one_mul]
          rw [hterm1] at hmul
          have hux : (fun k => u (Sum.inl k)) = x := rfl
          rw [hux]
          linarith
      refine ⟨u, ?_, fun q => ?_⟩
      · rintro (j | r | ⟨r, j⟩)
        · exact abs_le.mp (hx_b j)
        · exact abs_le.mp (hlam_b r.val (Finset.mem_of_mem_erase r.property))
        · exact abs_le.mp (hα_b r.val j)
      · cases hq : q.val with
        | inl rj =>
          rcases rj with ⟨r, j⟩
          have hrS : r ∈ S := by
            have hmem := hq ▸ q.property
            simp only [J, Jof, Finset.mem_union, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, and_true] at hmem
            rcases hmem with ⟨⟨r', j'⟩, hr', hEq⟩ | ⟨_, _, hEq⟩
            · cases Sum.inl.inj hEq; exact hr'
            · exact absurd hEq Sum.inr_ne_inl
          simpa [Ψ, hq, gridPt] using hα_eq r hrS j
        | inr r =>
          have hrS : r ∈ S := by
            have hmem := hq ▸ q.property
            simp only [J, Jof, Finset.mem_union, Finset.mem_image] at hmem
            rcases hmem with ⟨_, _, hEq⟩ | ⟨r', hr', hEq⟩
            · exact absurd hEq Sum.inl_ne_inr
            · cases Sum.inr.inj hEq; exact hr'
          have hz := hx_zero r hrS
          simp only [evalH] at hz
          have hsum_α : (∑ j : Fin n, αRec u r j * u (Sum.inl j)) =
              ∑ j : Fin n, gridPt K t (Sum.inl (r, j)) * x j :=
            Finset.sum_congr rfl fun j _ => by rw [hα_eq r hrS j]
          simp only [Ψ, hq, hsum_α]
          have hux : (fun k => u (Sum.inl k)) = x := rfl
          rw [hux]
          simp only [gridPt] at hz ⊢
          linarith
    · refine ⟨0, fun K _ B hB => ?_⟩
      have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => hrstar (hB t ht).1
      simp [hBe]
  -- Family (T3): boundary critical dependence (`1 ≤ #S ≤ n`).
  let Idx3 := {S : Finset (Fin m) // 1 ≤ #S ∧ #S ≤ n} × (Fin m → Bool) × Fin m × Fin n × Bool
  let Bad3 : Idx3 → (Iall → ℝ) → Prop := fun idx p =>
    idx.2.2.1 ∈ idx.1.val ∧ (∀ i j, |p (Sum.inl (i, j))| ≤ ηA) ∧
    ∃ (x : Fin n → ℝ) (lam : Fin m → ℝ) (μ : ℝ),
      (∀ k, |x k| ≤ Real.sqrt R) ∧ (∑ j : Fin n, x j ^ 2 = R) ∧
      Real.sqrt (R / (n : ℝ)) ≤ boolSgn idx.2.2.2.2 * x idx.2.2.2.1 ∧
      lam idx.2.2.1 = 1 ∧ (∀ r ∈ idx.1.val, |lam r| ≤ 1) ∧ |μ| ≤ Mμ ∧
      (∀ r ∈ idx.1.val, evalH p r (idx.2.1 r) x = 0) ∧
      (∀ j : Fin n,
        (∑ r ∈ idx.1.val, lam r * evalGradH p r (idx.2.1 r) j x) + 2 * μ * x j = 0)
  have hT3 : ∀ idx : Idx3, ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ B : Finset (Iall → Fin K),
      (∀ t ∈ B, Bad3 idx (gridPt K t)) → #B ≤ C * K ^ (Fintype.card Iall - 1) := by
    intro ⟨⟨S, hS1, hSn⟩, s, rstar, jstar, β⟩
    by_cases hrstar : rstar ∈ S
    · let S' : Finset (Fin m) := S.erase rstar
      let Jn : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase jstar
      have hS'_card : #S' = #S - 1 := Finset.card_erase_of_mem hrstar
      have hJn_card : #Jn = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ jstar), Finset.card_univ, Fintype.card_fin]
      let J := Jof S
      have hJcard : #J = #S * n + #S := card_paramSubset S
      have hJpos : 1 ≤ #J := by omega
      let ι := {j // j ∈ Jn} ⊕ {r // r ∈ S'} ⊕ Unit ⊕ ({r // r ∈ S'} × Fin n)
      have hcard_eq : Fintype.card {q // q ∈ J} = Fintype.card ι + 1 := by
        rw [Fintype.card_coe, hJcard]
        simp only [ι, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_coe, hJn_card, hS'_card]
        have h1 : #S = (#S - 1) + 1 := by omega
        have h2 : n = (n - 1) + 1 := by omega
        calc #S * n + #S = ((#S - 1) + 1) * n + ((#S - 1) + 1) := by rw [← h1]
          _ = n + (#S - 1) + (#S - 1) * n + 1 := by ring
          _ = ((n - 1) + 1) + (#S - 1) + (#S - 1) * n + 1 := by rw [← h2]
          _ = (n - 1) + ((#S - 1) + (1 + (#S - 1) * n)) + 1 := by ring
      let aBox : ι → ℝ := fun i => match i with
        | Sum.inl _ => -Real.sqrt R
        | Sum.inr (Sum.inl _) => -1
        | Sum.inr (Sum.inr (Sum.inl _)) => -Mμ
        | Sum.inr (Sum.inr (Sum.inr _)) => -ηA
      let bBox : ι → ℝ := fun i => match i with
        | Sum.inl _ => Real.sqrt R
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => Mμ
        | Sum.inr (Sum.inr (Sum.inr _)) => ηA
      have hab : ∀ i : ι, aBox i ≤ bBox i := by
        rintro (j | r | ⟨⟩ | ⟨r, j⟩) <;> dsimp only [aBox, bBox]
        · linarith [Real.sqrt_nonneg R]
        · linarith
        · linarith
        · linarith
      let xRec : (ι → ℝ) → Fin n → ℝ := fun u j =>
        if hj : j ∈ Jn then u (Sum.inl ⟨j, hj⟩)
        else boolSgn β *
          Real.sqrt (max (R / (n : ℝ)) (R - ∑ k : {k // k ∈ Jn}, u (Sum.inl k) * u (Sum.inl k)))
      have hxRec_lip : ∀ j : Fin n, BoundedLipOn (Box aBox bBox) (fun u => xRec u j) := by
        intro j
        by_cases hj : j ∈ Jn
        · have hfun : (fun u => xRec u j) = fun u => u (Sum.inl ⟨j, hj⟩) := by
            ext u; simp [xRec, hj]
          rw [hfun]; exact boundedLipOn_coord _
        · have hfun : (fun u => xRec u j) = fun u =>
              boolSgn β * Real.sqrt (max (R / (n : ℝ))
                (R - ∑ k : {k // k ∈ Jn}, u (Sum.inl k) * u (Sum.inl k))) := by
            ext u; simp [xRec, hj]
          rw [hfun]
          have hRn_pos : 0 < R / (n : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hn)
          refine boundedLipOn_mul (boundedLipOn_const _) (boundedLipOn_sqrt_max hRn_pos ?_)
          exact boundedLipOn_sub (boundedLipOn_const R)
            (boundedLipOn_sum Finset.univ _ fun k _ =>
              boundedLipOn_mul (boundedLipOn_coord _) (boundedLipOn_coord _))
      let αRec : (ι → ℝ) → Fin m → Fin n → ℝ := fun u r j =>
        if hr : r ∈ S' then u (Sum.inr (Sum.inr (Sum.inr (⟨r, hr⟩, j))))
        else
          -(eval (xRec u) (pderiv j (P rstar))) -
            boolSgn (s rstar) *
              ((∑ r' : {r // r ∈ S'},
                  u (Sum.inr (Sum.inl r')) * boolSgn (s r'.val) *
                    (eval (xRec u) (pderiv j (P r'.val)) +
                      u (Sum.inr (Sum.inr (Sum.inr (r', j)))))) +
                2 * u (Sum.inr (Sum.inr (Sum.inl ()))) * xRec u j)
      have hαRec_lip : ∀ r j, BoundedLipOn (Box aBox bBox) (fun u => αRec u r j) := by
        intro r j
        by_cases hr : r ∈ S'
        · have hfun : (fun u => αRec u r j) =
              fun u => u (Sum.inr (Sum.inr (Sum.inr (⟨r, hr⟩, j)))) := by
            ext u; simp [αRec, hr]
          rw [hfun]; exact boundedLipOn_coord _
        · have hfun : (fun u => αRec u r j) = fun u =>
              -(eval (xRec u) (pderiv j (P rstar))) -
                boolSgn (s rstar) *
                  ((∑ r' : {r // r ∈ S'},
                      u (Sum.inr (Sum.inl r')) * boolSgn (s r'.val) *
                        (eval (xRec u) (pderiv j (P r'.val)) +
                          u (Sum.inr (Sum.inr (Sum.inr (r', j)))))) +
                    2 * u (Sum.inr (Sum.inr (Sum.inl ()))) * xRec u j) := by
            ext u; simp [αRec, hr]
          rw [hfun]
          refine boundedLipOn_sub (boundedLipOn_neg ?_)
            (boundedLipOn_mul (boundedLipOn_const _) (boundedLipOn_add ?_ ?_))
          · exact boundedLipOn_eval_mvPoly (fun k u => xRec u k) hxRec_lip _
          · exact boundedLipOn_sum Finset.univ _ fun r' _ =>
              boundedLipOn_mul
                (boundedLipOn_mul (boundedLipOn_coord _) (boundedLipOn_const _))
                (boundedLipOn_add
                  (boundedLipOn_eval_mvPoly (fun k u => xRec u k) hxRec_lip _)
                  (boundedLipOn_coord _))
          · exact boundedLipOn_mul
              (boundedLipOn_mul (boundedLipOn_const 2) (boundedLipOn_coord _))
              (hxRec_lip j)
      let Ψ : (ι → ℝ) → ({q // q ∈ J} → ℝ) := fun u q =>
        match q.val with
        | Sum.inl (r, j) => αRec u r j
        | Sum.inr r =>
            boolSgn (s r) *
              (eval (xRec u) (P r) + ∑ j : Fin n, αRec u r j * xRec u j)
      have hΨ_lip : ∀ q : {q // q ∈ J}, ∃ L : ℝ, LipOn (Box aBox bBox) (fun u => Ψ u q) L := by
        intro q
        cases hq : q.val with
        | inl rj =>
          rcases rj with ⟨r, j⟩
          have hfun : (fun u => Ψ u q) = fun u => αRec u r j := by ext u; simp [Ψ, hq]
          rw [hfun]; exact (hαRec_lip r j).2
        | inr r =>
          have hfun : (fun u => Ψ u q) = fun u =>
              boolSgn (s r) *
                (eval (xRec u) (P r) + ∑ j : Fin n, αRec u r j * xRec u j) := by
            ext u; simp [Ψ, hq]
          rw [hfun]
          exact (boundedLipOn_mul (boundedLipOn_const _) (boundedLipOn_add
            (boundedLipOn_eval_mvPoly (fun k u => xRec u k) hxRec_lip _)
            (boundedLipOn_sum Finset.univ _ fun j _ =>
              boundedLipOn_mul (hαRec_lip r j) (hxRec_lip j)))).2
      let BadJ : ({q // q ∈ J} → ℝ) → Prop := fun pJ =>
        ∃ u ∈ Box aBox bBox, ∀ q : {q // q ∈ J}, Ψ u q = pJ q
      have hSub := grid_avoidance_codim1 aBox bBox hab (fun q : {q // q ∈ J} => cAll q.val)
        (fun q : {q // q ∈ J} => wAll q.val) (fun q => hwAll_pos q.val) hcard_eq Ψ hΨ_lip
      have hSub' : ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K → ∀ BadSub : Finset ({q // q ∈ J} → Fin K),
          (∀ tJ ∈ BadSub, BadJ fun q => cAll q.val + ((tJ q).val : ℝ) * wAll q.val / (K : ℝ)) →
          #BadSub ≤ C * K ^ (#J - 1) := by
        obtain ⟨C, hC⟩ := hSub
        have hexp : Fintype.card ι = #J - 1 := by rw [Fintype.card_coe] at hcard_eq; omega
        exact ⟨C, fun K hK BadSub hBS => hexp ▸ hC K hK BadSub hBS⟩
      obtain ⟨C, hC⟩ := lift_grid_avoidance J hJpos BadJ cAll wAll hSub'
      refine ⟨C, fun K hK B hB => hC K hK B fun t ht => ?_⟩
      obtain ⟨_, hα_b, x, lam, μ, hx_b, hx_sq, hx_jstar, hlam_star, hlam_b, hμ_b,
        hx_zero, hgrad⟩ := hB t ht
      let u : ι → ℝ := fun i => match i with
        | Sum.inl k => x k.val
        | Sum.inr (Sum.inl r) => lam r.val
        | Sum.inr (Sum.inr (Sum.inl _)) => μ
        | Sum.inr (Sum.inr (Sum.inr (r, j))) => gridPt K t (Sum.inl (r.val, j))
      have hxRec_eq : xRec u = x := by
        funext j
        by_cases hj : j ∈ Jn
        · simp [xRec, hj, u]
        · have hjeq : j = jstar := by
            by_contra hne
            exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
          subst hjeq
          have hsum_rest :
              (∑ k : {k // k ∈ Jn}, u (Sum.inl k) * u (Sum.inl k)) = ∑ k ∈ Jn, x k ^ 2 := by
            rw [← Finset.sum_coe_sort Jn]
            refine Finset.sum_congr rfl fun k _ => by simp [u, sq]
          have hrem_eq : R - ∑ k ∈ Jn, x k ^ 2 = x j ^ 2 := by
            have := hx_sq
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at this
            linarith
          have hRn_nonneg : 0 ≤ R / (n : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg n)
          have hxj_sq_ge : R / (n : ℝ) ≤ x j ^ 2 := by
            have h1 : Real.sqrt (R / (n : ℝ)) * Real.sqrt (R / (n : ℝ)) ≤
                (boolSgn β * x j) * (boolSgn β * x j) :=
              mul_le_mul hx_jstar hx_jstar (Real.sqrt_nonneg _)
                (le_trans (Real.sqrt_nonneg _) hx_jstar)
            rw [Real.mul_self_sqrt hRn_nonneg] at h1
            have h2 : (boolSgn β * x j) * (boolSgn β * x j) = x j ^ 2 := by
              have hb := boolSgn_mul_self β
              calc (boolSgn β * x j) * (boolSgn β * x j)
                  = (boolSgn β * boolSgn β) * x j ^ 2 := by ring
                _ = x j ^ 2 := by rw [hb, one_mul]
            linarith
          have hmax_eq : max (R / (n : ℝ)) (R - ∑ k ∈ Jn, x k ^ 2) = (boolSgn β * x j) ^ 2 := by
            rw [hrem_eq, max_eq_right hxj_sq_ge]
            have hb := boolSgn_mul_self β
            calc x j ^ 2 = (boolSgn β * boolSgn β) * x j ^ 2 := by rw [hb, one_mul]
              _ = (boolSgn β * x j) ^ 2 := by ring
          simp only [xRec, dite_eq_right hj, hsum_rest, hmax_eq]
          rw [Real.sqrt_sq (le_trans (Real.sqrt_nonneg _) hx_jstar), ← mul_assoc,
            boolSgn_mul_self β, one_mul]
      have hα_eq : ∀ r ∈ S, ∀ j : Fin n, αRec u r j = gridPt K t (Sum.inl (r, j)) := by
        intro r hr j
        by_cases hr' : r ∈ S'
        · simp [αRec, hr', u]
        · have hreq : r = rstar := by
            by_contra hne
            exact hr' (Finset.mem_erase.mpr ⟨hne, hr⟩)
          subst hreq
          have hgj := hgrad j
          rw [← Finset.add_sum_erase _ _ hrstar, hlam_star, one_mul] at hgj
          simp only [evalGradH] at hgj
          have hsum_eq :
              (∑ r' : {r // r ∈ S'},
                u (Sum.inr (Sum.inl r')) * boolSgn (s r'.val) *
                  (eval (xRec u) (pderiv j (P r'.val)) +
                    u (Sum.inr (Sum.inr (Sum.inr (r', j)))))) =
              ∑ r' ∈ S', lam r' * (boolSgn (s r') *
                (eval x (pderiv j (P r')) + gridPt K t (Sum.inl (r', j)))) := by
            rw [hxRec_eq, ← Finset.sum_coe_sort S']
            refine Finset.sum_congr rfl fun r' _ => ?_
            simp only [u]; ring
          simp only [αRec, dite_eq_right hr', hsum_eq]
          rw [hxRec_eq]
          have hsgn := boolSgn_mul_self (s r)
          have hmul := congrArg (fun z => boolSgn (s r) * z) hgj
          rw [mul_add, mul_add, mul_zero] at hmul
          have hterm1 : boolSgn (s r) *
              (boolSgn (s r) * (eval x (pderiv j (P r)) + gridPt K t (Sum.inl (r, j)))) =
              eval x (pderiv j (P r)) + gridPt K t (Sum.inl (r, j)) := by
            rw [← mul_assoc, hsgn, one_mul]
          rw [hterm1] at hmul
          simp only [u]
          linarith
      refine ⟨u, ?_, fun q => ?_⟩
      · rintro (k | r | ⟨⟩ | ⟨r, j⟩)
        · exact abs_le.mp (hx_b k.val)
        · exact abs_le.mp (hlam_b r.val (Finset.mem_of_mem_erase r.property))
        · exact abs_le.mp hμ_b
        · exact abs_le.mp (hα_b r.val j)
      · cases hq : q.val with
        | inl rj =>
          rcases rj with ⟨r, j⟩
          have hrS : r ∈ S := by
            have hmem := hq ▸ q.property
            simp only [J, Jof, Finset.mem_union, Finset.mem_image, Finset.mem_product,
              Finset.mem_univ, and_true] at hmem
            rcases hmem with ⟨⟨r', j'⟩, hr', hEq⟩ | ⟨_, _, hEq⟩
            · cases Sum.inl.inj hEq; exact hr'
            · exact absurd hEq Sum.inr_ne_inl
          simpa [Ψ, hq, gridPt] using hα_eq r hrS j
        | inr r =>
          have hrS : r ∈ S := by
            have hmem := hq ▸ q.property
            simp only [J, Jof, Finset.mem_union, Finset.mem_image] at hmem
            rcases hmem with ⟨_, _, hEq⟩ | ⟨r', hr', hEq⟩
            · exact absurd hEq Sum.inl_ne_inr
            · cases Sum.inr.inj hEq; exact hr'
          have hz := hx_zero r hrS
          simp only [evalH] at hz
          have hsum_α : (∑ j : Fin n, αRec u r j * xRec u j) =
              ∑ j : Fin n, gridPt K t (Sum.inl (r, j)) * x j :=
            Finset.sum_congr rfl fun j _ => by rw [hα_eq r hrS j, hxRec_eq]
          dsimp only [Ψ]
          rw [hq]
          dsimp only
          rw [hsum_α, hxRec_eq]
          simp only [gridPt] at hz ⊢
          linarith
    · refine ⟨0, fun K _ B hB => ?_⟩
      have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => hrstar (hB t ht).1
      simp [hBe]
  -- Pigeonhole over the finite union of all bad grid points in `Iall → Fin K`.
  let C1 : Idx1 → ℕ := fun idx => (hT1 idx).choose
  let C2 : Idx2 → ℕ := fun idx => (hT2 idx).choose
  let C3 : Idx3 → ℕ := fun idx => (hT3 idx).choose
  let K : ℕ := 1 + (∑ idx : Idx1, C1 idx) + (∑ idx : Idx2, C2 idx) + (∑ idx : Idx3, C3 idx)
  have hK : 1 ≤ K := by omega
  let BadUnion : Finset (Iall → Fin K) :=
    Finset.univ.filter fun t =>
      (∃ idx : Idx1, Bad1 idx (gridPt K t)) ∨
      (∃ idx : Idx2, Bad2 idx (gridPt K t)) ∨
      (∃ idx : Idx3, Bad3 idx (gridPt K t))
  have hBad_card : #BadUnion ≤ (K - 1) * K ^ (Fintype.card Iall - 1) := by
    let U1 : Finset (Iall → Fin K) :=
      Finset.univ.biUnion fun idx : Idx1 => Finset.univ.filter fun t => Bad1 idx (gridPt K t)
    let U2 : Finset (Iall → Fin K) :=
      Finset.univ.biUnion fun idx : Idx2 => Finset.univ.filter fun t => Bad2 idx (gridPt K t)
    let U3 : Finset (Iall → Fin K) :=
      Finset.univ.biUnion fun idx : Idx3 => Finset.univ.filter fun t => Bad3 idx (gridPt K t)
    have hsub : BadUnion ⊆ U1 ∪ U2 ∪ U3 := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨idx, h⟩ | ⟨idx, h⟩ | ⟨idx, h⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
    have hU1 : #U1 ≤ (∑ idx : Idx1, C1 idx) * K ^ (Fintype.card Iall - 1) := by
      calc #U1 ≤ ∑ idx : Idx1, #(Finset.univ.filter fun t : Iall → Fin K =>
              Bad1 idx (gridPt K t)) := Finset.card_biUnion_le
        _ ≤ ∑ idx : Idx1, C1 idx * K ^ (Fintype.card Iall - 1) :=
            Finset.sum_le_sum fun idx _ => (hT1 idx).choose_spec K hK _ fun t ht =>
              (Finset.mem_filter.mp ht).2
        _ = (∑ idx : Idx1, C1 idx) * K ^ (Fintype.card Iall - 1) := (Finset.sum_mul ..).symm
    have hU2 : #U2 ≤ (∑ idx : Idx2, C2 idx) * K ^ (Fintype.card Iall - 1) := by
      calc #U2 ≤ ∑ idx : Idx2, #(Finset.univ.filter fun t : Iall → Fin K =>
              Bad2 idx (gridPt K t)) := Finset.card_biUnion_le
        _ ≤ ∑ idx : Idx2, C2 idx * K ^ (Fintype.card Iall - 1) :=
            Finset.sum_le_sum fun idx _ => (hT2 idx).choose_spec K hK _ fun t ht =>
              (Finset.mem_filter.mp ht).2
        _ = (∑ idx : Idx2, C2 idx) * K ^ (Fintype.card Iall - 1) := (Finset.sum_mul ..).symm
    have hU3 : #U3 ≤ (∑ idx : Idx3, C3 idx) * K ^ (Fintype.card Iall - 1) := by
      calc #U3 ≤ ∑ idx : Idx3, #(Finset.univ.filter fun t : Iall → Fin K =>
              Bad3 idx (gridPt K t)) := Finset.card_biUnion_le
        _ ≤ ∑ idx : Idx3, C3 idx * K ^ (Fintype.card Iall - 1) :=
            Finset.sum_le_sum fun idx _ => (hT3 idx).choose_spec K hK _ fun t ht =>
              (Finset.mem_filter.mp ht).2
        _ = (∑ idx : Idx3, C3 idx) * K ^ (Fintype.card Iall - 1) := (Finset.sum_mul ..).symm
    have hKsub : K - 1 = (∑ idx : Idx1, C1 idx) + (∑ idx : Idx2, C2 idx) +
        (∑ idx : Idx3, C3 idx) := by omega
    calc #BadUnion ≤ #(U1 ∪ U2 ∪ U3) := Finset.card_le_card hsub
      _ ≤ #(U1 ∪ U2) + #U3 := Finset.card_union_le _ _
      _ ≤ #U1 + #U2 + #U3 := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (∑ idx : Idx1, C1 idx) * K ^ (Fintype.card Iall - 1) +
          (∑ idx : Idx2, C2 idx) * K ^ (Fintype.card Iall - 1) +
          (∑ idx : Idx3, C3 idx) * K ^ (Fintype.card Iall - 1) := by omega
      _ = (K - 1) * K ^ (Fintype.card Iall - 1) := by rw [hKsub]; ring
  have hIall_pos : 1 ≤ Fintype.card Iall := by
    simp only [Iall, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega
  have hBad_lt : #BadUnion < #(Finset.univ : Finset (Iall → Fin K)) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hpow : K ^ Fintype.card Iall = K * K ^ (Fintype.card Iall - 1) := by
      have hcard : Fintype.card Iall = (Fintype.card Iall - 1) + 1 := by omega
      conv_lhs => rw [hcard, pow_succ']
    rw [hpow]
    have hpow_pos : 0 < K ^ (Fintype.card Iall - 1) := Nat.pow_pos (by omega)
    have hlt : K - 1 < K := by omega
    exact lt_of_le_of_lt hBad_card (Nat.mul_lt_mul_of_pos_right hlt hpow_pos)
  obtain ⟨t, _, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
  have hnot1 : ∀ idx : Idx1, ¬ Bad1 idx (gridPt K t) := fun idx h =>
    ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Or.inl ⟨idx, h⟩⟩)
  have hnot2 : ∀ idx : Idx2, ¬ Bad2 idx (gridPt K t) := fun idx h =>
    ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Or.inr (Or.inl ⟨idx, h⟩)⟩)
  have hnot3 : ∀ idx : Idx3, ¬ Bad3 idx (gridPt K t) := fun idx h =>
    ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Or.inr (Or.inr ⟨idx, h⟩)⟩)
  have hα_full : ∀ i j, |gridPt K t (Sum.inl (i, j))| ≤ ηA := fun i j => by
    linarith [hgrid_α K hK t i j]
  refine ⟨fun ij => gridPt K t (Sum.inl ij), fun i => gridPt K t (Sum.inr i),
    hgrid_α K hK t, hgrid_ε K hK t, ?_, ?_, ?_⟩
  · intro S hS s x hx
    by_contra hall
    push Not at hall
    exact hnot1 (⟨S, hS⟩, s) ⟨hα_full, x, hx, hall⟩
  · intro S hS1 hSn s x lam hx ⟨rstar, hrstar, hlam_abs⟩ hlam_b hx_zero
    by_contra hall
    push Not at hall
    let c : ℝ := lam rstar
    have hc_mul : c * c = 1 := by
      rcases eq_or_eq_neg_of_abs_eq hlam_abs with h | h <;> simp [c, h]
    let lam' : Fin m → ℝ := fun r => c * lam r
    have hlam'_star : lam' rstar = 1 := hc_mul
    have hlam'_b : ∀ r ∈ S, |lam' r| ≤ 1 := fun r hr => by
      simp only [lam', c, abs_mul, hlam_abs, one_mul]; exact hlam_b r hr
    have hgrad' : ∀ j : Fin n, ∑ r ∈ S, lam' r * evalGradH (gridPt K t) r (s r) j x = 0 := by
      intro j
      have : (∑ r ∈ S, lam' r * evalGradH (gridPt K t) r (s r) j x) =
          c * ∑ r ∈ S, lam r * evalGradH (gridPt K t) r (s r) j x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by simp only [lam']; ring
      rw [this, hall j, mul_zero]
    exact hnot2 (⟨S, hS1, hSn⟩, s, rstar)
      ⟨hrstar, hα_full, x, lam', hx, hlam'_star, hlam'_b, hx_zero, hgrad'⟩
  · intro S hS1 hSn s x lam μ hx hx_sq ⟨rstar, hrstar, hlam_abs⟩ hlam_b hμ_b hx_zero
    by_contra hall
    push Not at hall
    have hj_ex : ∃ jstar : Fin n, R / (n : ℝ) ≤ x jstar ^ 2 := by
      by_contra hnone
      push Not at hnone
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega))
      have hlt : ∑ j : Fin n, x j ^ 2 < ∑ _j : Fin n, R / (n : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ => hnone j
      have hsumR : (∑ _j : Fin n, R / (n : ℝ)) = R := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      linarith
    obtain ⟨jstar, hjstar⟩ := hj_ex
    let β : Bool := decide (0 ≤ x jstar)
    have hβ_ge : Real.sqrt (R / (n : ℝ)) ≤ boolSgn β * x jstar := by
      have h1 : Real.sqrt (R / (n : ℝ)) ≤ Real.sqrt (x jstar ^ 2) := Real.sqrt_le_sqrt hjstar
      rw [Real.sqrt_sq_eq_abs] at h1
      have h2 : boolSgn β * x jstar = |x jstar| := by
        by_cases h0 : 0 ≤ x jstar
        · simp [β, h0, boolSgn, abs_of_nonneg h0]
        · push Not at h0
          simp [β, not_le.mpr h0, boolSgn, abs_of_neg h0]
      linarith
    let c : ℝ := lam rstar
    have hc_mul : c * c = 1 := by
      rcases eq_or_eq_neg_of_abs_eq hlam_abs with h | h <;> simp [c, h]
    let lam' : Fin m → ℝ := fun r => c * lam r
    let μ' : ℝ := c * μ
    have hlam'_star : lam' rstar = 1 := hc_mul
    have hlam'_b : ∀ r ∈ S, |lam' r| ≤ 1 := fun r hr => by
      simp only [lam', c, abs_mul, hlam_abs, one_mul]; exact hlam_b r hr
    have hμ'_b : |μ'| ≤ Mμ := by
      simp only [μ', c, abs_mul, hlam_abs, one_mul]; exact hμ_b
    have hgrad' : ∀ j : Fin n,
        (∑ r ∈ S, lam' r * evalGradH (gridPt K t) r (s r) j x) + 2 * μ' * x j = 0 := by
      intro j
      have : (∑ r ∈ S, lam' r * evalGradH (gridPt K t) r (s r) j x) + 2 * μ' * x j =
          c * ((∑ r ∈ S, lam r * evalGradH (gridPt K t) r (s r) j x) + 2 * μ * x j) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => by simp only [lam']; ring
        · simp only [μ']; ring
      rw [this, hall j, mul_zero]
    exact hnot3 (⟨S, hS1, hSn⟩, s, rstar, jstar, β)
      ⟨hrstar, hα_full, x, lam', μ', hx, hx_sq, hβ_ge, hlam'_star, hlam'_b, hμ'_b, hx_zero, hgrad'⟩

/-! ### Section 4D: Locally connected ball, linear surjectivity, and first-order descent -/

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
    LocallyConnectedSpace {x : Fin n → ℝ // ∑ j : Fin n, x j ^ 2 ≤ R} := by
  let X : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨O, hO_nhds, hO_sub⟩ := hU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hO_nhds
  let V : Set X := Subtype.val ⁻¹' Metric.ball x.val r
  have hV_sub : V ⊆ U := (Set.preimage_mono hr_sub).trans hO_sub
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage continuous_subtypeVal
  have hxV : x ∈ V := Metric.mem_ball_self hr_pos
  have hball_conv : Convex ℝ (Metric.ball x.val r) := by
    intro u hu v hv a b ha hb hab
    rw [Metric.mem_ball] at hu hv ⊢
    rw [dist_pi_lt_iff hr_pos] at hu hv ⊢
    intro j
    have hu' := hu j
    have hv' := hv j
    rw [Real.dist_eq] at hu' hv' ⊢
    have heq : a * u j + b * v j - x.val j = a * (u j - x.val j) + b * (v j - x.val j) := by
      have : x.val j = (a + b) * x.val j := by rw [hab, one_mul]
      linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    calc |a * (u j - x.val j) + b * (v j - x.val j)|
        ≤ |a * (u j - x.val j)| + |b * (v j - x.val j)| := abs_add_le _ _
      _ = a * |u j - x.val j| + b * |v j - x.val j| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * r + b * r := by
          by_cases ha0 : a = 0
          · subst ha0
            have hb1 : b = 1 := by linarith
            subst hb1; linarith
          · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
            have h1 : a * |u j - x.val j| < a * r := mul_lt_mul_of_pos_left hu' ha_pos
            have h2 : b * |v j - x.val j| ≤ b * r := mul_le_mul_of_nonneg_left (le_of_lt hv') hb
            linarith
      _ = r := by rw [← add_mul, hab, one_mul]
  have hinter_conn : IsConnected (X ∩ Metric.ball x.val r) :=
    ((convex_closedBall_sq R).inter hball_conv).isConnected
      ⟨x.val, x.property, Metric.mem_ball_self hr_pos⟩
  have hV_conn : IsConnected V := by
    refine ⟨⟨x, hxV⟩, ?_⟩
    have himg : Subtype.val '' V = X ∩ Metric.ball x.val r := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.property, hy⟩
      · rintro ⟨hzX, hzb⟩; exact ⟨⟨z, hzX⟩, hzb, rfl⟩
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp
      (himg ▸ hinter_conn.isPreconnected)
  exact ⟨V, hV_sub, hV_open, hxV, hV_conn⟩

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

/-! ### Section 4E: Elementary zero-log Warren sign-pattern theorems -/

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
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : c + 1 + j = c + (j + 1) := by omega
      rw [hidx, pow_succ']
      ring
    · have hidx : c + 1 + ℓ = c + (ℓ + 1) := by omega
      rw [hidx, Nat.choose_self, pow_succ']
      ring
  rw [hsplit_rhs, hsplit_rhs2, hsplit_lhs1, hsplit_lhs2]
  have hmid :
      (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose (j + 1) * β (c + (j + 1))) +
        (∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * ℓ.choose j * β (c + (j + 1))) =
      ∑ j ∈ Finset.range ℓ, 2 ^ (j + 1) * (ℓ + 1).choose (j + 1) * β (c + (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ]
    ring
  omega

private def maxAbsPoly {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin m)) (s : Fin m → Bool) (x : Fin n → ℝ) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun r => |eval x (hPoly r (s r))| else 0

private lemma continuous_maxAbsPoly {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin m)) (s : Fin m → Bool) :
    Continuous (maxAbsPoly hPoly S s) := by
  by_cases hS : S.Nonempty
  · have hfun : maxAbsPoly hPoly S s = fun x => S.sup' hS fun r => |eval x (hPoly r (s r))| := by
      ext x; simp [maxAbsPoly, hS]
    rw [hfun]
    refine Finset.induction_on' S (by simp) ?_ hS
    intro a T _ _ _ ih hT
    by_cases hTe : T.Nonempty
    · have heq : (fun x => (insert a T).sup' hT fun r => |eval x (hPoly r (s r))|) =
          fun x => max |eval x (hPoly a (s a))|
            (T.sup' hTe fun r => |eval x (hPoly r (s r))|) := by
        ext x; exact Finset.sup'_insert hTe _
      rw [heq]
      exact (continuous_eval (hPoly a (s a))).abs.max (ih hTe)
    · rw [Finset.not_nonempty_iff_eq_empty] at hTe
      subst hTe
      simpa using (continuous_eval (hPoly a (s a))).abs
  · have hfun : maxAbsPoly hPoly S s = fun _ => 0 := by ext x; simp [maxAbsPoly, hS]
    rw [hfun]; exact continuous_const

private def critInt {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (S : Finset (Fin m)) (s : Fin m → Bool) : Set (Fin n → ℝ) :=
  {x ∈ X | ∃ lam : Fin m → ℝ, (∃ r ∈ S, |lam r| = 1) ∧ (∀ r ∈ S, |lam r| ≤ 1) ∧
    (∀ r ∉ S, lam r = 0) ∧
    ∀ j : Fin n, ∑ r ∈ S, lam r * eval x (pderiv j (hPoly r (s r))) = 0}

private def critBdry {n m : ℕ} (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (X : Set (Fin n → ℝ)) (R Mμ : ℝ) (S : Finset (Fin m)) (s : Fin m → Bool) :
    Set (Fin n → ℝ) :=
  {x ∈ X | ∑ j : Fin n, x j ^ 2 = R ∧ ∃ lam : Fin m → ℝ, ∃ μ : ℝ,
    |μ| ≤ Mμ ∧ (∃ r ∈ S, |lam r| = 1) ∧ (∀ r ∈ S, |lam r| ≤ 1) ∧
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
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) (R Mμ : ℝ) (S : Finset (Fin m)) (s : Fin m → Bool) :
    IsCompact (critBdry hPoly X R Mμ S s) := by
  let Qlam : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m => Set.Icc (-1 : ℝ) 1
  let Qμ : Set ℝ := Set.Icc (-Mμ) Mμ
  have hprod_comp : IsCompact (X ×ˢ (Qlam ×ˢ Qμ)) :=
    hX.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc)
  let Ktrip : Set ((Fin n → ℝ) × (Fin m → ℝ) × ℝ) :=
    {p ∈ X ×ˢ (Qlam ×ˢ Qμ) |
      (∑ j : Fin n, p.1 j ^ 2 = R) ∧ (∃ r ∈ S, |p.2.1 r| = 1) ∧ (∀ r ∉ S, p.2.1 r = 0) ∧
      ∀ j : Fin n,
        (∑ r ∈ S, p.2.1 r * eval p.1 (pderiv j (hPoly r (s r)))) + 2 * p.2.2 * p.1 j = 0}
  have hKtrip_closed : IsClosed Ktrip := by
    have h1 : IsClosed (X ×ˢ (Qlam ×ˢ Qμ)) := hprod_comp.isClosed
    have h2 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∑ j : Fin n, p.1 j ^ 2 = R} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp continuous_fst).pow 2) continuous_const
    have h3 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∃ r ∈ S, |p.2.1 r| = 1} := by
      have : {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∃ r ∈ S, |p.2.1 r| = 1} =
          ⋃ r ∈ S, {p | |p.2.1 r| = 1} := by ext p; simp
      rw [this]
      exact S.finite_toSet.isClosed_biUnion fun r _ =>
        isClosed_eq ((continuous_apply r).comp (continuous_fst.comp continuous_snd)).abs
          continuous_const
    have h4 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∀ r ∉ S, p.2.1 r = 0} := by
      have : {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ | ∀ r ∉ S, p.2.1 r = 0} =
          ⋂ r ∈ (Finset.univ \ S), {p | p.2.1 r = 0} := by ext p; simp
      rw [this]
      exact isClosed_biInter fun r _ =>
        isClosed_eq ((continuous_apply r).comp (continuous_fst.comp continuous_snd))
          continuous_const
    have h5 : IsClosed {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ |
        ∀ j : Fin n, (∑ r ∈ S, p.2.1 r * eval p.1 (pderiv j (hPoly r (s r)))) +
          2 * p.2.2 * p.1 j = 0} := by
      have : {p : (Fin n → ℝ) × (Fin m → ℝ) × ℝ |
          ∀ j : Fin n, (∑ r ∈ S, p.2.1 r * eval p.1 (pderiv j (hPoly r (s r)))) +
            2 * p.2.2 * p.1 j = 0} =
          ⋂ j : Fin n, {p | (∑ r ∈ S, p.2.1 r * eval p.1 (pderiv j (hPoly r (s r)))) +
            2 * p.2.2 * p.1 j = 0} := by ext p; simp
      rw [this]
      refine isClosed_iInter fun j => isClosed_eq ?_ continuous_const
      refine (continuous_finsetSum S fun r _ => ?_).add ?_
      · exact ((continuous_apply r).comp (continuous_fst.comp continuous_snd)).mul
          ((continuous_eval (pderiv j (hPoly r (s r)))).comp continuous_fst)
      · exact (continuous_const.mul (continuous_snd.comp continuous_snd)).mul
          ((continuous_apply j).comp continuous_fst)
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hKtrip_comp : IsCompact Ktrip :=
    hprod_comp.of_isClosed_subset hKtrip_closed fun _ hp => hp.1
  have himg : Prod.fst '' Ktrip = critBdry hPoly X R Mμ S s := by
    ext x
    constructor
    · rintro ⟨⟨x', lam, μ⟩, ⟨⟨hxX, hlamQ, hμQ⟩, hsq, hr1, hnot, hgrad⟩, rfl⟩
      exact ⟨hxX, hsq, lam, μ, abs_le.mpr hμQ, hr1,
        fun r _ => abs_le.mpr (hlamQ r (Set.mem_univ r)), hnot, hgrad⟩
    · rintro ⟨hxX, hsq, lam, μ, hμ_b, hr1, hlam_b, hnot, hgrad⟩
      refine ⟨(x, lam, μ), ⟨⟨hxX, fun r _ => ?_, abs_le.mp hμ_b⟩, hsq, hr1, hnot, hgrad⟩, rfl⟩
      change lam r ∈ Set.Icc (-1 : ℝ) 1
      by_cases hr : r ∈ S
      · exact abs_le.mp (hlam_b r hr)
      · rw [hnot r hr]; norm_num
  rw [← himg]
  exact hKtrip_comp.image continuous_fst

private lemma exists_good_tube_width {n m : ℕ}
    (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    {R δ Mμ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ)
    (hT1 : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      (∑ j : Fin n, x j ^ 2 ≤ R) → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0)
    (hT2 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s →
      ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0)
    (hT3 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R Mμ S s →
      ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0) :
    let X : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
    ∃ τ : ℝ, 0 < τ ∧ τ < δ / 8 ∧
      (∀ (S : Finset (Fin m)), #S = n + 1 → ∀ s : Fin m → Bool,
        ∀ x ∈ X, τ ≤ maxAbsPoly hPoly S s x) ∧
      (∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ s : Fin m → Bool,
        (∀ x ∈ critInt hPoly X S s, τ ≤ maxAbsPoly hPoly S s x) ∧
        (∀ x ∈ critBdry hPoly X R Mμ S s, τ ≤ maxAbsPoly hPoly S s x)) := by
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
      ∃ t : ℝ, 0 < t ∧ ∀ x ∈ critBdry hPoly X R Mμ idx.1.val idx.2,
        t ≤ maxAbsPoly hPoly idx.1.val idx.2 x := by
    rintro ⟨⟨S, hS1, hSn⟩, s⟩
    refine hpos_on S s (critBdry hPoly X R Mμ S s)
      (isCompact_critBdry hPoly hX_compact R Mμ S s) fun x hx => ?_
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

private lemma compBound_tube_base {n m d : ℕ} (hn : 1 ≤ n)
    (hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ)
    (hh_deg : ∀ r b, (hPoly r b).totalDegree ≤ d)
    {R Gtot Mμ τ : ℝ} (hR : 1 ≤ R) (hGtot0 : 0 ≤ Gtot) (hτ_pos : 0 < τ)
    (hMμ : (n : ℝ) * Gtot / (2 * Real.sqrt (R / (n : ℝ))) ≤ Mμ)
    (hGrad_bound : ∀ r b j, ∀ x : Fin n → ℝ, (∑ k : Fin n, x k ^ 2 ≤ R) →
      |eval x (pderiv j (hPoly r b))| ≤ Gtot)
    (hτ1 : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ s : Fin m → Bool,
      ∀ x : Fin n → ℝ, (∑ j : Fin n, x j ^ 2 ≤ R) → τ ≤ maxAbsPoly hPoly S s x)
    (hτ23 : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ s : Fin m → Bool,
      (∀ x ∈ critInt hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} S s, τ ≤ maxAbsPoly hPoly S s x) ∧
      (∀ x ∈ critBdry hPoly {x | ∑ j : Fin n, x j ^ 2 ≤ R} R Mμ S s,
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
          have hnot_Cbdry : x0 ∉ critBdry hPoly BX R Mμ S s := fun hmem => by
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
                by_cases hallS : ∀ r : {r // r ∈ S}, coeff (Sum.inl r) = 0
                · have hmu_ne : coeff (Sum.inr ()) ≠ 0 := by
                    rcases hne with ⟨r | ⟨⟩, h⟩
                    · exact absurd (hallS r) h
                    · exact h
                  have hx0_zero : ∀ j : Fin n, x0 j = 0 := by
                    intro j
                    have hj := hlin j
                    dsimp only [ιv] at hj
                    rw [Fintype.sum_sum_type] at hj
                    have hunit : (∑ a₂ : Unit, coeff (Sum.inr a₂) * w (Sum.inr a₂) j) =
                        coeff (Sum.inr ()) * w (Sum.inr ()) j :=
                      Fintype.sum_unique fun a₂ : Unit => coeff (Sum.inr a₂) * w (Sum.inr a₂) j
                    rw [hunit] at hj
                    simp only [w, hallS, zero_mul, Finset.sum_const_zero, zero_add] at hj
                    have h2 : (2 * coeff (Sum.inr ())) * x0 j = 0 := by linarith
                    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hmu_ne)
                  have hsum0 : ∑ j : Fin n, x0 j ^ 2 = 0 := by simp [hx0_zero]
                  linarith
                · push Not at hallS
                  obtain ⟨r0, hr0⟩ := hallS
                  let Lmax : ℝ := Finset.univ.sup' ⟨r0, Finset.mem_univ r0⟩
                    fun r : {r // r ∈ S} => |coeff (Sum.inl r)|
                  have hLmax_pos : 0 < Lmax :=
                    lt_of_lt_of_le (abs_pos.mpr hr0)
                      (Finset.le_sup' (fun r : {r // r ∈ S} => |coeff (Sum.inl r)|)
                        (Finset.mem_univ r0))
                  obtain ⟨r1, _, hr1_eq⟩ := Finset.exists_mem_eq_sup'
                    (⟨r0, Finset.mem_univ r0⟩ : (Finset.univ : Finset {r // r ∈ S}).Nonempty)
                    (fun r : {r // r ∈ S} => |coeff (Sum.inl r)|)
                  let lam : Fin m → ℝ := fun r =>
                    if hr : r ∈ S then coeff (Sum.inl ⟨r, hr⟩) / Lmax else 0
                  let μ : ℝ := coeff (Sum.inr ()) / Lmax
                  have hlam_r1 : |lam r1.val| = 1 := by
                    simp only [lam, dite_eq_left r1.property, abs_div, abs_of_pos hLmax_pos]
                    rw [← hr1_eq, div_self (ne_of_gt hLmax_pos)]
                  have hlam_le : ∀ r ∈ S, |lam r| ≤ 1 := fun r hr => by
                    simp only [lam, dite_eq_left hr, abs_div, abs_of_pos hLmax_pos]
                    rw [div_le_one hLmax_pos]
                    exact Finset.le_sup' (fun r' : {r // r ∈ S} => |coeff (Sum.inl r')|)
                      (Finset.mem_univ ⟨r, hr⟩)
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
                    have hmul := congrArg (fun z => z * Lmax⁻¹) hj
                    rw [zero_mul, add_mul, Finset.sum_mul] at hmul
                    rw [← Finset.sum_coe_sort S]
                    have h1 : (∑ r : {r // r ∈ S}, lam r.val *
                        eval x0 (pderiv j (hPoly r.val (s r.val)))) =
                        ∑ r : {r // r ∈ S},
                          coeff (Sum.inl r) * w (Sum.inl r) j * Lmax⁻¹ :=
                      Finset.sum_congr rfl fun r _ => by
                        simp only [lam, dite_eq_left r.property, w, div_eq_mul_inv]; ring
                    rw [h1]
                    have h2 : 2 * μ * x0 j = coeff (Sum.inr ()) * w (Sum.inr ()) j * Lmax⁻¹ := by
                      simp only [μ, w, div_eq_mul_inv]; ring
                    rw [h2]
                    exact hmul
                  have hμ_le : |μ| ≤ Mμ := by
                    have hj_ex : ∃ j0 : Fin n, R / (n : ℝ) ≤ x0 j0 ^ 2 := by
                      by_contra hnone
                      push Not at hnone
                      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
                      have hne_n : (Finset.univ : Finset (Fin n)).Nonempty :=
                        Finset.univ_nonempty_iff.mpr
                          (Fintype.card_pos_iff.mp (by rw [Fintype.card_fin]; omega))
                      have hlt := Finset.sum_lt_sum_of_nonempty hne_n fun j _ => hnone j
                      have hsumR : (∑ _j : Fin n, R / (n : ℝ)) = R := by
                        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                          nsmul_eq_mul]
                        field_simp
                      linarith
                    obtain ⟨j0, hj0⟩ := hj_ex
                    have hxj0_ge : Real.sqrt (R / (n : ℝ)) ≤ |x0 j0| := by
                      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hj0
                    have h2μ : 2 * |μ| * |x0 j0| =
                        |∑ r ∈ S, lam r * eval x0 (pderiv j0 (hPoly r (s r)))| := by
                      have hg := hgrad0 j0
                      have heq : 2 * μ * x0 j0 =
                          -(∑ r ∈ S, lam r * eval x0 (pderiv j0 (hPoly r (s r)))) := by linarith
                      have habs := congrArg abs heq
                      rw [abs_neg, abs_mul, abs_mul, abs_of_pos two_pos] at habs
                      exact habs
                    have hsum_le : |∑ r ∈ S, lam r * eval x0 (pderiv j0 (hPoly r (s r)))| ≤
                        (n : ℝ) * Gtot := by
                      calc |∑ r ∈ S, lam r * eval x0 (pderiv j0 (hPoly r (s r)))|
                          ≤ ∑ r ∈ S, |lam r * eval x0 (pderiv j0 (hPoly r (s r)))| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _r ∈ S, Gtot := Finset.sum_le_sum fun r hr => by
                            rw [abs_mul]
                            calc |lam r| * |eval x0 (pderiv j0 (hPoly r (s r)))|
                                ≤ 1 * Gtot :=
                                  mul_le_mul (hlam_le r hr) (hGrad_bound r (s r) j0 x0 hx0_X)
                                    (abs_nonneg _) zero_le_one
                              _ = Gtot := one_mul _
                        _ = (#S : ℝ) * Gtot := by simp
                        _ ≤ (n : ℝ) * Gtot :=
                            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hSn) hGtot0
                    have hsq_pos : 0 < 2 * Real.sqrt (R / (n : ℝ)) := by
                      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
                      have : 0 < R / (n : ℝ) := div_pos (by linarith) hn_pos
                      linarith [Real.sqrt_pos.mpr this]
                    have hmul : |μ| * (2 * Real.sqrt (R / (n : ℝ))) ≤ (n : ℝ) * Gtot := by
                      calc |μ| * (2 * Real.sqrt (R / (n : ℝ)))
                          = 2 * |μ| * Real.sqrt (R / (n : ℝ)) := by ring
                        _ ≤ 2 * |μ| * |x0 j0| :=
                            mul_le_mul_of_nonneg_left hxj0_ge (by positivity)
                        _ ≤ (n : ℝ) * Gtot := h2μ ▸ hsum_le
                    exact ((le_div_iff₀ hsq_pos).mpr hmul).trans hMμ
                  exact hnot_Cbdry ⟨hx0_X, hbdry, lam, μ, hμ_le, ⟨r1.val, r1.property, hlam_r1⟩,
                    hlam_le, fun r hr => dite_eq_right hr, hgrad0⟩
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
                  have hmul := congrArg (fun z => z * Lmax⁻¹) hj
                  rw [zero_mul, Finset.sum_mul] at hmul
                  rw [← Finset.sum_coe_sort S]
                  have h1 : (∑ r : {r // r ∈ S}, lam r.val *
                      eval x0 (pderiv j (hPoly r.val (s r.val)))) =
                      ∑ r : {r // r ∈ S}, coeff r * w r j * Lmax⁻¹ :=
                    Finset.sum_congr rfl fun r _ => by
                      simp only [lam, dite_eq_left r.property, w, div_eq_mul_inv]; ring
                  rw [h1]
                  exact hmul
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
                simp only [Vnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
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
    (Ptilde : Fin m → MvPolynomial (Fin n) ℝ)
    (ε : Fin m → ℝ) {R τ : ℝ} (hτ_pos : 0 < τ) (hτε : ∀ i, τ < ε i)
    (hbase : ∀ (S : Finset (Fin m)) (s : Fin m → Bool),
      let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
      let β : ℕ → ℕ := fun k =>
        if k = 0 then 1 else if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0
      CompBound ({x : BX | ∀ r ∈ S, |eval x.val (C (boolSgn (s r)) * Ptilde r - C (ε r))| < τ})
        (β #S)) :
    let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
    CompBound ({x : BX | ∀ i : Fin m, ε i - τ < |eval x.val (Ptilde i)|})
      (1 + 2 * (2 * max d 2 + 1) ^ n * ∑ k ∈ Icc 1 (min n m), 2 ^ k * m.choose k) := by
  classical
  intro BX
  have : LocallyConnectedSpace BX := locallyConnectedSpace_closedBall_sq R
  let hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ := fun r b =>
    C (boolSgn b) * Ptilde r - C (ε r)
  let β : ℕ → ℕ := fun k =>
    if k = 0 then 1 else if k ≤ n then 2 * (2 * max d 2 + 1) ^ n else 0
  let U : ℕ → Finset (Fin m) → (Fin m → Bool) → Set BX := fun ℓ S s =>
    {x : BX | (∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ) ∧
      ∀ i : Fin m, i.val < ℓ → ε i - τ < |eval x.val (Ptilde i)|}
  have hU_open : ∀ ℓ S s, IsOpen (U ℓ S s) := by
    intro ℓ S s
    have h1 : IsOpen {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ} := by
      have : {x : BX | ∀ r ∈ S, |eval x.val (hPoly r (s r))| < τ} =
          ⋂ r ∈ S, {x : BX | |eval x.val (hPoly r (s r))| < τ} := by ext x; simp
      rw [this]
      exact isOpen_biInter_finset fun r _ =>
        isOpen_lt ((continuous_eval (hPoly r (s r))).comp continuous_subtypeVal).abs
          continuous_const
    have h2 : IsOpen {x : BX | ∀ i : Fin m, i.val < ℓ → ε i - τ < |eval x.val (Ptilde i)|} := by
      have : {x : BX | ∀ i : Fin m, i.val < ℓ → ε i - τ < |eval x.val (Ptilde i)|} =
          ⋂ i ∈ (Finset.univ.filter fun i : Fin m => i.val < ℓ),
            {x : BX | ε i - τ < |eval x.val (Ptilde i)|} := by ext x; simp
      rw [this]
      exact isOpen_biInter_finset fun i _ =>
        isOpen_lt continuous_const ((continuous_eval (Ptilde i)).comp continuous_subtypeVal).abs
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
      have hcp_eq : {x ∈ U ℓ S s | |eval x.val (Ptilde i0) - ε i0| < τ} =
          U ℓ (insert i0 S) sp := by
        ext x
        simp only [U, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxS, hxlt⟩, hxi0⟩
          refine ⟨fun r hr => ?_, hxlt⟩
          rcases Finset.mem_insert.mp hr with rfl | hrS
          · have hsp : sp i0 = true := Function.update_self i0 true s
            simpa [hPoly, hsp, boolSgn] using hxi0
          · have hne : r ≠ i0 := fun h => hi0_not (h ▸ hrS)
            have hsp : sp r = s r := Function.update_of_ne hne true s
            rw [hsp]; exact hxS r hrS
        · rintro ⟨hxins, hxlt⟩
          refine ⟨⟨fun r hr => ?_, hxlt⟩, ?_⟩
          · have hne : r ≠ i0 := fun h => hi0_not (h ▸ hr)
            have hsp : sp r = s r := Function.update_of_ne hne true s
            have := hxins r (Finset.mem_insert_of_mem hr)
            rwa [hsp] at this
          · have hsp : sp i0 = true := Function.update_self i0 true s
            have := hxins i0 (Finset.mem_insert_self i0 S)
            simpa [hPoly, hsp, boolSgn] using this
      have hcm_eq : {x ∈ U ℓ S s | |-eval x.val (Ptilde i0) - ε i0| < τ} =
          U ℓ (insert i0 S) sm := by
        ext x
        simp only [U, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hxS, hxlt⟩, hxi0⟩
          refine ⟨fun r hr => ?_, hxlt⟩
          rcases Finset.mem_insert.mp hr with rfl | hrS
          · have hsm : sm i0 = false := Function.update_self i0 false s
            simpa [hPoly, hsm, boolSgn] using hxi0
          · have hne : r ≠ i0 := fun h => hi0_not (h ▸ hrS)
            have hsm : sm r = s r := Function.update_of_ne hne false s
            rw [hsm]; exact hxS r hrS
        · rintro ⟨hxins, hxlt⟩
          refine ⟨⟨fun r hr => ?_, hxlt⟩, ?_⟩
          · have hne : r ≠ i0 := fun h => hi0_not (h ▸ hr)
            have hsm : sm r = s r := Function.update_of_ne hne false s
            have := hxins r (Finset.mem_insert_of_mem hr)
            rwa [hsm] at this
          · have hsm : sm i0 = false := Function.update_self i0 false s
            have := hxins i0 (Finset.mem_insert_self i0 S)
            simpa [hPoly, hsm, boolSgn] using this
      have hnext_eq : {x ∈ U ℓ S s | ε i0 - τ < |eval x.val (Ptilde i0)|} = U (ℓ + 1) S s := by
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
        ((continuous_eval (Ptilde i0)).comp continuous_subtypeVal) hτ_pos (hτε i0)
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
      {x : BX | ∀ i : Fin m, ε i - τ < |eval x.val (Ptilde i)|} := by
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

/-- **4. Elementary zero-log Warren real polynomial strict sign-pattern theorem**
(*Trans. AMS* 1968), exact truncated binomial form for all `n, m, d ≥ 1`. -/
theorem card_strictSignPatterns_mvPoly_le {n m d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hd₁ : 1 ≤ d)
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
  have hR_ex : ∃ R : ℝ, 1 ≤ R ∧ ∀ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2 < R := by
    refine ⟨1 + ∑ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2, ?_, fun σ => ?_⟩
    · have : 0 ≤ ∑ σ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit σ j ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · have hle : (∑ j : Fin n, aWit σ j ^ 2) ≤ ∑ τ : {σ // σ ∈ 𝒮}, ∑ j : Fin n, aWit τ j ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Finset.mem_univ σ)
      linarith
  obtain ⟨R, hR_ge_one, haWit_R⟩ := hR_ex
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr (by linarith)
  have hηA_ex : ∃ ηA : ℝ, 0 < ηA ∧ (n : ℝ) * ((ηA / 2) * Real.sqrt R) = δ / 16 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine ⟨δ / (8 * (n : ℝ) * Real.sqrt R), by positivity, ?_⟩
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hsr_ne : Real.sqrt R ≠ 0 := ne_of_gt hsqrtR_pos
    field_simp; ring
  obtain ⟨ηA, hηA_pos, hηA_eq⟩ := hηA_ex
  have hGmax_ex : ∃ Gmax : ℝ, 0 ≤ Gmax ∧
      ∀ i j, ∀ x : Fin n → ℝ, (∀ k, |x k| ≤ Real.sqrt R) →
        |eval x (pderiv j (P i))| ≤ Gmax := by
    let Qbox : Set (Fin n → ℝ) :=
      Set.pi Set.univ fun _ : Fin n => Set.Icc (-Real.sqrt R) (Real.sqrt R)
    have hQbox_comp : IsCompact Qbox := isCompact_univ_pi fun _ => isCompact_Icc
    have hQbox_ne : Qbox.Nonempty := ⟨fun _ => 0, fun _ _ =>
      ⟨by linarith [Real.sqrt_nonneg R], Real.sqrt_nonneg R⟩⟩
    have hij_bound : ∀ ij : Fin m × Fin n, ∃ M : ℝ, 0 ≤ M ∧
        ∀ x ∈ Qbox, |eval x (pderiv ij.2 (P ij.1))| ≤ M := by
      intro ⟨i, j⟩
      obtain ⟨x₀, hx₀, hmax⟩ := hQbox_comp.exists_isMaxOn hQbox_ne
        (continuous_eval (pderiv j (P i))).abs.continuousOn
      exact ⟨|eval x₀ (pderiv j (P i))|, abs_nonneg _, fun x hx => hmax hx⟩
    refine ⟨∑ ij : Fin m × Fin n, (hij_bound ij).choose,
      Finset.sum_nonneg fun ij _ => (hij_bound ij).choose_spec.1, fun i j x hx => ?_⟩
    have hxQ : x ∈ Qbox := fun k _ => abs_le.mp (hx k)
    have h1 := (hij_bound (i, j)).choose_spec.2 x hxQ
    have h2 : (hij_bound (i, j)).choose ≤ ∑ ij : Fin m × Fin n, (hij_bound ij).choose :=
      Finset.single_le_sum (fun ij _ => (hij_bound ij).choose_spec.1) (Finset.mem_univ (i, j))
    linarith
  obtain ⟨Gmax, hGmax0, hGmax⟩ := hGmax_ex
  obtain ⟨α, ε, hα_b, hε_b, hT1, hT2, hT3⟩ :=
    exists_good_perturbation hn hm P hR_ge_one hδ_pos hηA_pos hGmax0
  set Mμ : ℝ := (n : ℝ) * (Gmax + ηA) / (2 * Real.sqrt (R / (n : ℝ)))
  let Ptilde : Fin m → MvPolynomial (Fin n) ℝ := fun i =>
    P i + ∑ j : Fin n, C (α (i, j)) * X j
  have hPtilde_deg : ∀ i : Fin m, (Ptilde i).totalDegree ≤ d := by
    intro i
    refine (totalDegree_add _ _).trans (max_le (hd i) ?_)
    refine totalDegree_finsetSum_le fun j _ => ?_
    calc (C (α (i, j)) * (X j : MvPolynomial (Fin n) ℝ)).totalDegree
        ≤ (C (α (i, j))).totalDegree + (X j : MvPolynomial (Fin n) ℝ).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [totalDegree_X]
      _ ≤ d := by omega
  let hPoly : Fin m → Bool → MvPolynomial (Fin n) ℝ := fun r b =>
    C (boolSgn b) * Ptilde r - C (ε r)
  have hhPoly_deg : ∀ r b, (hPoly r b).totalDegree ≤ d := fun r b => by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_mul _ _).trans (by simp [hPtilde_deg r])
  have heval_hPoly : ∀ r b x, eval x (hPoly r b) =
      boolSgn b * (eval x (P r) + ∑ j : Fin n, α (r, j) * x j) - ε r := fun r b x => by
    simp [hPoly, Ptilde, map_sub, map_mul, map_add, map_sum, eval_C, eval_X]
  have hpderiv_hPoly : ∀ r b j x, eval x (pderiv j (hPoly r b)) =
      boolSgn b * (eval x (pderiv j (P r)) + α (r, j)) := by
    intro r b j x
    have hpd : pderiv j (Ptilde r) = pderiv j (P r) + C (α (r, j)) := by
      simp only [Ptilde, map_add, map_sum]
      congr 1
      refine (Finset.sum_eq_single j ?_ ?_).trans ?_
      · intro k _ hkj; rw [pderiv_C_mul, pderiv_X_of_ne hkj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
      · rw [pderiv_C_mul, pderiv_X_self, mul_one]
    simp only [hPoly, map_sub, pderiv_C_mul, pderiv_C, sub_zero, hpd, map_mul, map_add, eval_C]
  let BX : Set (Fin n → ℝ) := {x | ∑ j : Fin n, x j ^ 2 ≤ R}
  have hx_abs_le : ∀ x : Fin n → ℝ, (∑ j : Fin n, x j ^ 2 ≤ R) → ∀ k : Fin n,
      |x k| ≤ Real.sqrt R := by
    intro x hx k
    have hsq : x k ^ 2 ≤ R :=
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ k)).trans hx
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hT1' : ∀ (S : Finset (Fin m)), #S = n + 1 → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      (∑ j : Fin n, x j ^ 2 ≤ R) → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S hS s x hx
    obtain ⟨r, hr, hne⟩ := hT1 S hS s x (hx_abs_le x hx)
    exact ⟨r, hr, by rwa [heval_hPoly]⟩
  have hT2' : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critInt hPoly BX S s → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S hS1 hSn s x ⟨hxX, lam, hlam1, hlam_b, _, hgrad⟩
    by_contra hall
    push Not at hall
    have hzero : ∀ r ∈ S,
        boolSgn (s r) * (eval x (P r) + ∑ j : Fin n, α (r, j) * x j) - ε r = 0 := fun r hr => by
      rw [← heval_hPoly]; exact hall r hr
    obtain ⟨j, hjne⟩ := hT2 S hS1 hSn s x lam (hx_abs_le x hxX) hlam1 hlam_b hzero
    exact hjne (by simpa only [hpderiv_hPoly] using hgrad j)
  have hT3' : ∀ (S : Finset (Fin m)), 1 ≤ #S → #S ≤ n → ∀ (s : Fin m → Bool) (x : Fin n → ℝ),
      x ∈ critBdry hPoly BX R Mμ S s → ∃ r ∈ S, eval x (hPoly r (s r)) ≠ 0 := by
    intro S hS1 hSn s x ⟨hxX, hsq, lam, μ, hμ_b, hlam1, hlam_b, _, hgrad⟩
    by_contra hall
    push Not at hall
    have hzero : ∀ r ∈ S,
        boolSgn (s r) * (eval x (P r) + ∑ j : Fin n, α (r, j) * x j) - ε r = 0 := fun r hr => by
      rw [← heval_hPoly]; exact hall r hr
    obtain ⟨j, hjne⟩ := hT3 S hS1 hSn s x lam μ (hx_abs_le x hxX) hsq hlam1 hlam_b hμ_b hzero
    exact hjne (by simpa only [hpderiv_hPoly] using hgrad j)
  obtain ⟨τ, hτ_pos, hτ_lt, hτ1, hτ23⟩ :=
    exists_good_tube_width hPoly hR_ge_one hδ_pos hT1' hT2' hT3'
  have hGrad_bound : ∀ r b j, ∀ x : Fin n → ℝ, (∑ k : Fin n, x k ^ 2 ≤ R) →
      |eval x (pderiv j (hPoly r b))| ≤ Gmax + ηA := by
    intro r b j x hx
    rw [hpderiv_hPoly, abs_mul, abs_boolSgn, one_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (hGmax r j x (hx_abs_le x hx)) (by linarith [hα_b r j]))
  have hbase_all := fun S s =>
    compBound_tube_base hn hPoly hhPoly_deg hR_ge_one (by linarith) hτ_pos le_rfl
      hGrad_bound hτ1 hτ23 S s
  have hUall_bound := compBound_warren_pascal (d := d) Ptilde ε (R := R) hτ_pos
    (fun i => by linarith [(hε_b i).1]) hbase_all
  let Uall : Set BX := {x : BX | ∀ i : Fin m, ε i - τ < |eval x.val (Ptilde i)|}
  let aX : {σ // σ ∈ 𝒮} → BX := fun σ => ⟨aWit σ, le_of_lt (haWit_R σ)⟩
  have haX_perturb : ∀ σ : {σ // σ ∈ 𝒮}, ∀ i : Fin m,
      |∑ j : Fin n, α (i, j) * aWit σ j| ≤ δ / 16 := by
    intro σ i
    calc |∑ j : Fin n, α (i, j) * aWit σ j|
        ≤ ∑ j : Fin n, |α (i, j) * aWit σ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (ηA / 2) * Real.sqrt R := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hα_b i j) (hx_abs_le (aWit σ) (le_of_lt (haWit_R σ)) j)
            (abs_nonneg _) (by linarith)
      _ = (n : ℝ) * ((ηA / 2) * Real.sqrt R) := by simp
      _ = δ / 16 := hηA_eq
  have haX_sign : ∀ σ : {σ // σ ∈ 𝒮}, ∀ i : Fin m,
      (σ.val i = true → 0 < eval (aWit σ) (Ptilde i)) ∧
      (σ.val i = false → eval (aWit σ) (Ptilde i) < 0) ∧
      ε i - τ < |eval (aWit σ) (Ptilde i)| := by
    intro σ i
    have hP_eval : eval (aWit σ) (Ptilde i) =
        eval (aWit σ) (P i) + ∑ j : Fin n, α (i, j) * aWit σ j := by
      simp [Ptilde, map_add, map_sum, map_mul, eval_C, eval_X]
    have hpert := abs_le.mp (haX_perturb σ i)
    have hδi := hδ_le σ i
    have hεi := (hε_b i).2
    rw [hP_eval]
    refine ⟨fun ht => ?_, fun hf => ?_, ?_⟩
    · have hpos : 0 < eval (aWit σ) (P i) := (haWit σ i).2.mp ht
      rw [abs_of_pos hpos] at hδi
      linarith
    · have hneg : eval (aWit σ) (P i) < 0 := by
        rcases lt_or_gt_of_ne (haWit σ i).1 with h | h
        · exact h
        · exact absurd ((haWit σ i).2.mpr h) (by simp [hf])
      rw [abs_of_neg hneg] at hδi
      linarith
    · have htri : |eval (aWit σ) (P i)| - |∑ j : Fin n, α (i, j) * aWit σ j| ≤
          |eval (aWit σ) (P i) + ∑ j : Fin n, α (i, j) * aWit σ j| := by
        have := abs_add_le (eval (aWit σ) (P i) + ∑ j : Fin n, α (i, j) * aWit σ j)
          (-(∑ j : Fin n, α (i, j) * aWit σ j))
        rw [add_neg_cancel_right, abs_neg] at this
        linarith
      linarith [haX_perturb σ i]
  have haX_mem : ∀ σ : {σ // σ ∈ 𝒮}, aX σ ∈ Uall := fun σ i => (haX_sign σ i).2.2
  have haX_sep : ∀ σ₁ σ₂ : {σ // σ ∈ 𝒮}, σ₁ ≠ σ₂ →
      aX σ₂ ∉ connectedComponentIn Uall (aX σ₁) := by
    intro σ₁ σ₂ hne hconn
    have hfun_ne : σ₁.val ≠ σ₂.val := fun h => hne (Subtype.ext h)
    have hi_ex : ∃ i : Fin m, σ₁.val i ≠ σ₂.val i := by
      by_contra hall; push Not at hall; exact hfun_ne (funext hall)
    obtain ⟨i, hi⟩ := hi_ex
    let Opos : Set BX := {x : BX | 0 < eval x.val (Ptilde i)}
    let Oneg : Set BX := {x : BX | eval x.val (Ptilde i) < 0}
    have hOpos_open : IsOpen Opos :=
      isOpen_lt continuous_const ((continuous_eval (Ptilde i)).comp continuous_subtypeVal)
    have hOneg_open : IsOpen Oneg :=
      isOpen_lt ((continuous_eval (Ptilde i)).comp continuous_subtypeVal) continuous_const
    have hcov : connectedComponentIn Uall (aX σ₁) ⊆ Opos ∪ Oneg := fun x hx => by
      have hxU := connectedComponentIn_subset Uall (aX σ₁) hx
      have hgt := hxU i
      have hετ : 0 < ε i - τ := by linarith [(hε_b i).1]
      have hne0 : eval x.val (Ptilde i) ≠ 0 := abs_pos.mp (lt_trans hετ hgt)
      rcases lt_or_gt_of_ne hne0 with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hpc : IsPreconnected (connectedComponentIn Uall (aX σ₁)) :=
      isPreconnected_connectedComponentIn
    have h1_mem : aX σ₁ ∈ connectedComponentIn Uall (aX σ₁) := mem_connectedComponentIn (haX_mem σ₁)
    cases hσ1 : σ₁.val i with
    | true =>
      have hσ2 : σ₂.val i = false := by
        cases h : σ₂.val i
        · rfl
        · exact absurd (hσ1.trans h.symm) hi
      have h1pos : aX σ₁ ∈ Opos := (haX_sign σ₁ i).1 hσ1
      have h2neg : aX σ₂ ∈ Oneg := (haX_sign σ₂ i).2.1 hσ2
      obtain ⟨z, _, hz1, hz2⟩ :=
        hpc Opos Oneg hOpos_open hOneg_open hcov ⟨aX σ₁, h1_mem, h1pos⟩ ⟨aX σ₂, hconn, h2neg⟩
      have hz1' : 0 < eval z.val (Ptilde i) := hz1
      have hz2' : eval z.val (Ptilde i) < 0 := hz2
      linarith
    | false =>
      have hσ2 : σ₂.val i = true := by
        cases h : σ₂.val i
        · exact absurd (hσ1.trans h.symm) hi
        · rfl
      have h1neg : aX σ₁ ∈ Oneg := (haX_sign σ₁ i).2.1 hσ1
      have h2pos : aX σ₂ ∈ Opos := (haX_sign σ₂ i).1 hσ2
      obtain ⟨z, _, hz1, hz2⟩ :=
        hpc Opos Oneg hOpos_open hOneg_open hcov ⟨aX σ₂, hconn, h2pos⟩ ⟨aX σ₁, h1_mem, h1neg⟩
      have hz1' : 0 < eval z.val (Ptilde i) := hz1
      have hz2' : eval z.val (Ptilde i) < 0 := hz2
      linarith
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
