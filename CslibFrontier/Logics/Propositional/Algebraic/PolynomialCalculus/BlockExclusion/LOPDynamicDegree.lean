/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.ProofExt
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Exact dynamic `PC`/`PCR` degree on `LOP_n`

This module establishes exact `PC`/`PCR` degree and polynomial-size refutations for `LOP_n` over
every nontrivial commutative ring `R`:

1. **Universal `PC`/`PCR` degree lower bounds on `CNF.lopCondensed n`:**
   - `CNF.lopCondensed_pcr_degree_ge` and `CNF.lopCondensed_pc_degree_ge` prove `n - 1 ≤ d` for all
     `n ≥ 4` via the standard acyclic tournament `i → j` (`i < j`).
   - `CNF.lopCondensed_three_pcr_degree_ge` and `CNF.lopCondensed_three_pc_degree_ge` prove the
     boundary `n = 3` lower bound `3 ≤ d` via the cyclic tournament `0 → 1 → 2 → 0`.
2. **Simultaneous exact `PCR` degree `n - 1` and polynomial size `≤ 3 * n ^ 4` (`n ≥ 4`):**
   - `CNF.lopCondensed_pcr_exact_deg_and_poly_size` constructs an explicit, zero-`boolAxiom` `PCR`
     refutation of `CNF.lopCondensed n` of exact degree `n - 1` and monomial size `≤ 3 * n ^ 4` via
     an `O(n^2)`-subset DAG over `U_{k, a} = {0, ..., k - 2} ∪ {a}`.
   - `CNF.lopCondensed_pc_exact_deg` projects this via `PC.RefutableInDegree.of_pcr` to exact
     single-variable `PC` degree `n - 1` on `(CNF.lopCondensed n).toBoolPolys R ++ boolAxioms`.
   - `CNF.not_satisfiable_lopCondensed` records unsatisfiability for all `n ≥ 4`.
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Algebraic Cslib.BitString

/-! ### 1. Degree-Bounded `PC` Soundness, `OrderedPair`, and `CNF.lopCondensed` -/

/-- Degree-bounded `PC` soundness: if an assignment `z : W → R` kills every input axiom of total
degree at most `d`, then `F` has no `PC` refutation of degree at most `d` over nontrivial `R`. -/
theorem PC.not_refutableInDegree_of_eval_zero {W R : Type*} [CommRing R] [Nontrivial R]
    {F : List (MvPolynomial W R)} {d : ℕ} (z : W → R)
    (hz : ∀ p ∈ F, p.totalDegree ≤ d → MvPolynomial.eval z p = 0) :
    ¬ PC.RefutableInDegree F d := by
  rintro ⟨ls, hpf, h1, hdeg⟩
  have hzero : ∀ p ∈ ls, MvPolynomial.eval z p = 0 := by
    clear h1
    induction hpf with
    | nil => intro p hp; cases hp
    | mem _ hf ih =>
      have hdt : PC.degree _ ≤ d :=
        PC.degree_le_iff.mpr fun q hq => PC.degree_le_iff.mp hdeg q (List.mem_cons_of_mem _ hq)
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hz p hf (PC.degree_le_iff.mp hdeg p List.mem_cons_self)
      · exact ih hdt p hmem
    | @linear ls' p₁ p₂ a b _ hp₁ hp₂ ih =>
      have hdt : PC.degree ls' ≤ d :=
        PC.degree_le_iff.mpr fun q hq => PC.degree_le_iff.mp hdeg q (List.mem_cons_of_mem _ hq)
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · simp [ih hdt p₁ hp₁, ih hdt p₂ hp₂]
      · exact ih hdt p hmem
    | @mulVar ls' q v _ hq ih =>
      have hdt : PC.degree ls' ≤ d :=
        PC.degree_le_iff.mpr fun r hr => PC.degree_le_iff.mp hdeg r (List.mem_cons_of_mem _ hr)
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · simp [ih hdt q hq]
      · exact ih hdt p hmem
  have h10 : (1 : R) = 0 := by simpa only [map_one] using hzero 1 h1
  exact one_ne_zero h10

/-- Canonical unordered pair `{lo, hi}` on `Fin n` with `lo < hi`. -/
structure OrderedPair (n : ℕ) where
  /-- Smaller endpoint of the unordered pair. -/
  lo : Fin n
  /-- Larger endpoint of the unordered pair. -/
  hi : Fin n
  /-- Strict ordering `lo < hi`. -/
  lt : lo < hi
  deriving DecidableEq

instance instFintypeOrderedPair (n : ℕ) : Fintype (OrderedPair n) :=
  Fintype.ofEquiv { p : Fin n × Fin n // p.1 < p.2 }
    { toFun := fun p => ⟨p.val.1, p.val.2, p.property⟩
      invFun := fun e => ⟨(e.lo, e.hi), e.lt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Directed edge literal representing "`i` beats `j`" (`x_{ij}`): positive `(⟨i, j, _⟩, true)`
when `i < j`, and negative `(⟨j, i, _⟩, false)` when `j < i`. -/
@[expose] def lopEdgeLit {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Literal (OrderedPair n) :=
  if h : i < j then (⟨i, j, h⟩, true)
  else (⟨j, i, lt_of_le_of_ne (not_lt.mp h) hij.symm⟩, false)

theorem lopEdgeLit_negate {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (lopEdgeLit i j hij).negate = lopEdgeLit j i hij.symm := by
  unfold lopEdgeLit
  by_cases h : i < j
  · have hji : ¬ (j < i) := not_lt.mpr h.le
    simp [h, hji, Std.Sat.Literal.negate]
  · have hji : j < i := lt_of_le_of_ne (not_lt.mp h) hij.symm
    simp [h, hji, Std.Sat.Literal.negate]

/-- No-source (no-minimum) clause for vertex `i`: some `j ≠ i` beats `i`. -/
@[expose] def lopNominClause (n : ℕ) (i : Fin n) : Clause (OrderedPair n) :=
  ((List.finRange n).filter (· != i)).pmap (fun j hj => lopEdgeLit j i hj)
    (fun _ hj => bne_iff_ne.mp (List.mem_filter.mp hj).2)

/-- Directed 3-cycle forbidding clause `¬(a → b ∧ b → c ∧ c → a)` for pairwise distinct
`a, b, c`. -/
@[expose] def lopCycClause {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Clause (OrderedPair n) :=
  [lopEdgeLit b a hab.symm, lopEdgeLit c b hbc.symm, lopEdgeLit a c hca.symm]

/-- Condensed linear-ordering principle `CNF.lopCondensed n` on `OrderedPair n`: `n` no-source
clauses of width `n - 1` plus `2 * C(n, 3)` directed 3-cycle clauses of width `3`. -/
@[expose] def CNF.lopCondensed (n : ℕ) : CNF (OrderedPair n) :=
  (List.finRange n).map (lopNominClause n) ++
  (List.finRange n).flatMap fun a =>
    ((List.finRange n).filter (a < ·)).flatMap fun b =>
      ((List.finRange n).filter (b < ·)).pmap (fun c _hc =>
        if h : a < b ∧ b < c then
          [lopCycClause a b c h.1.ne h.2.ne (h.1.trans h.2).ne',
           lopCycClause a c b (h.1.trans h.2).ne h.2.ne' h.1.ne']
        else []) (fun _ h => h) |>.flatten

section ClauseDegreesAndLowerBounds

private theorem mem_lopCondensed_iff {n : ℕ} {cl : Clause (OrderedPair n)} :
    cl ∈ CNF.lopCondensed n ↔
      (∃ i : Fin n, cl = lopNominClause n i) ∨
      (∃ (a b c : Fin n) (hab : a < b) (hbc : b < c),
        cl = lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne' ∨
        cl = lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne') := by
  simp only [CNF.lopCondensed, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq, List.mem_flatten, List.mem_pmap]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨a, b, hab, ls, ⟨c, hbc, rfl⟩, hcl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · simp only [hab, hbc, and_self, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hcl
      exact Or.inr ⟨a, b, c, hab, hbc, hcl⟩
  · rintro (⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, hcl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · refine Or.inr ⟨a, b, hab, _, ⟨c, hbc, rfl⟩, ?_⟩
      simp [hab, hbc, hcl]

theorem PC.BlockExclusion.totalDegree_finsetProd_X_eq_card {W R : Type*} [CommRing R] [Nontrivial R]
    (s : Finset W) :
    (∏ w ∈ s, (X w : MvPolynomial W R)).totalDegree = s.card := by
  classical
  have hle : (∏ w ∈ s, (X w : MvPolynomial W R)).totalDegree ≤ s.card :=
    (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun w _ => totalDegree_X_le w).trans (by simp))
  apply le_antisymm hle
  have hprod : (∏ w ∈ s, (X w : MvPolynomial W R)) = monomial (∑ w ∈ s, Finsupp.single w 1) 1 := by
    clear hle
    induction s using Finset.induction_on with
    | empty => simp
    | insert w s hw ih =>
      rw [Finset.prod_insert hw, ih, Finset.sum_insert hw]
      simp only [X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hmem : (∑ w ∈ s, Finsupp.single w 1) ∈ (∏ w ∈ s, (X w : MvPolynomial W R)).support := by
    rw [hprod, mem_support_iff, coeff_monomial]
    simp only [↓reduceIte]
    exact one_ne_zero
  have hdeg : (∑ w ∈ s, Finsupp.single w 1).sum (fun _ e => e) = s.card := by
    clear hle hprod hmem
    induction s using Finset.induction_on with
    | empty => simp
    | insert w s hw ih =>
      rw [Finset.sum_insert hw, Finset.card_insert_of_notMem hw,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, ih]
      omega
  exact hdeg ▸ le_totalDegree hmem

private theorem coeff_toBoolPoly_top {V R : Type*} [CommRing R] [DecidableEq V]
    (c : Clause V) (hnd : (c.map Prod.fst).Nodup) :
    ∃ u : Rˣ, (Clause.toBoolPoly R c).coeff (∑ l ∈ c.toFinset, Finsupp.single l.1 1) = u := by
  induction c with
  | nil => exact ⟨1, by simp⟩
  | cons l c ih =>
    have hnd_c : (c.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hl_not : l.1 ∉ c.map Prod.fst := (List.nodup_cons.mp hnd).1
    have hl_not_c : l ∉ c := fun h => hl_not (List.mem_map.mpr ⟨l, h, rfl⟩)
    obtain ⟨u, hu⟩ := ih hnd_c
    have hnot_fin : l ∉ c.toFinset := by rwa [List.mem_toFinset]
    let μ : V →₀ ℕ := ∑ l' ∈ c.toFinset, Finsupp.single l'.1 1
    have htop_eq : (∑ l' ∈ (l :: c).toFinset, Finsupp.single l'.1 1) =
        Finsupp.single l.1 1 + μ := by rw [List.toFinset_cons, Finset.sum_insert hnot_fin]
    have hvar_zero : ∀ ν ∈ (Clause.toBoolPoly R c).support, ν l.1 = 0 := by
      clear hu u ih htop_eq μ hnot_fin hl_not_c hnd hnd_c
      induction c with
      | nil =>
        intro ν hν
        simp only [Clause.toBoolPoly_nil, mem_support_iff, coeff_one] at hν
        split_ifs at hν with h
        · subst h; simp
        · exact absurd rfl hν
      | cons l' cs ihc =>
        intro ν hν
        have hl'_ne : l'.1 ≠ l.1 := fun h => hl_not (List.mem_map.mpr ⟨l', List.mem_cons_self, h⟩)
        have hnot' : l.1 ∉ cs.map Prod.fst := fun h => hl_not (List.mem_cons_of_mem _ h)
        rw [Clause.toBoolPoly_cons] at hν
        rcases Finset.mem_add.mp (support_mul _ _ hν) with ⟨α, hα, β, hβ, rfl⟩
        have hβ0 := ihc hnot' β hβ
        have hα0 : α l.1 = 0 := by
          by_contra hne
          have h0 : (0 : V →₀ ℕ) ≠ α := fun h => hne (by rw [← h]; simp)
          have h1' : Finsupp.single l'.1 1 ≠ α := fun h =>
            hne (by rw [← h]; simp [Finsupp.single_eq_of_ne hl'_ne.symm])
          apply mem_support_iff.mp hα
          cases hb' : l'.2
          · have h1 : 1 - l'.truthPoly R = X l'.1 := by simp [Literal.truthPoly, hb']
            rw [h1, coeff_X]; simp [h1']
          · have h1 : 1 - l'.truthPoly R = 1 - X l'.1 := by simp [Literal.truthPoly, hb']
            rw [h1, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
            change (1 : MvPolynomial V R).coeff α - (X l'.1 : MvPolynomial V R).coeff α = 0
            rw [coeff_one, coeff_X]; simp [h0, h1']
        simp [hα0, hβ0]
    have hcoeff_zero : (Clause.toBoolPoly R c).coeff (Finsupp.single l.1 1 + μ) = 0 :=
      notMem_support_iff.mp fun h => by have h0 := hvar_zero _ h; simp at h0
    rw [htop_eq, Clause.toBoolPoly_cons]
    cases hb : l.2
    · refine ⟨u, ?_⟩
      have h1 : 1 - l.truthPoly R = X l.1 := by simp [Literal.truthPoly, hb]
      rw [h1, mul_comm, coeff_mul_X', ite_eq_left_iff.mpr fun h => absurd (by simp) h,
        add_tsub_cancel_left]
      exact hu
    · refine ⟨-u, ?_⟩
      have h1 : 1 - l.truthPoly R = 1 - X l.1 := by simp [Literal.truthPoly, hb]
      rw [h1, sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      change (Clause.toBoolPoly R c).coeff (Finsupp.single l.1 1 + μ) -
        (X l.1 * Clause.toBoolPoly R c).coeff (Finsupp.single l.1 1 + μ) = ↑(-u)
      rw [hcoeff_zero, zero_sub, mul_comm, coeff_mul_X',
        ite_eq_left_iff.mpr fun h => absurd (by simp) h, add_tsub_cancel_left, hu]
      rfl

private theorem totalDegree_toBoolPoly_eq_length {V R : Type*} [CommRing R] [Nontrivial R]
    (c : Clause V) (hnd : (c.map Prod.fst).Nodup) :
    (c.toBoolPoly R).totalDegree = c.length := by
  classical
  apply le_antisymm (Clause.totalDegree_toBoolPoly_le c)
  obtain ⟨u, hu⟩ := coeff_toBoolPoly_top (R := R) c hnd
  let μ : V →₀ ℕ := ∑ l ∈ c.toFinset, Finsupp.single l.1 1
  have hmem : μ ∈ (c.toBoolPoly R).support := by rw [mem_support_iff, hu]; exact u.ne_zero
  have hdeg : μ.sum (fun _ e => e) = c.length := by
    have h1 : μ.sum (fun _ e => e) = c.toFinset.card := by
      dsimp only [μ]
      induction c.toFinset using Finset.induction_on with
      | empty => simp
      | insert l s hl ih =>
        rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl,
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, ih]
        omega
    rw [h1, List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst hnd)]
  exact hdeg ▸ le_totalDegree hmem

private theorem lopEdgeLit_fst_inj {n : ℕ} {i j₁ j₂ : Fin n} (h₁ : j₁ ≠ i) (h₂ : j₂ ≠ i)
    (heq : (lopEdgeLit j₁ i h₁).1 = (lopEdgeLit j₂ i h₂).1) : j₁ = j₂ := by
  unfold lopEdgeLit at heq
  split_ifs at heq with ha hb hb
  · exact congrArg OrderedPair.lo heq
  · have hlo := congrArg OrderedPair.lo heq; dsimp only at hlo; exact absurd hlo h₁
  · have hlo := congrArg OrderedPair.lo heq; dsimp only at hlo; exact absurd hlo.symm h₂
  · exact congrArg OrderedPair.hi heq

private theorem lopNominClause_vars_nodup (n : ℕ) (i : Fin n) :
    ((lopNominClause n i).map Prod.fst).Nodup := by
  unfold lopNominClause
  rw [List.map_pmap]
  exact List.Nodup.pmap (fun _ _ _ _ h => lopEdgeLit_fst_inj _ _ h)
    ((List.nodup_finRange n).filter _)

private theorem lopNominClause_length (n : ℕ) (i : Fin n) :
    (lopNominClause n i).length = n - 1 := by
  unfold lopNominClause
  rw [List.length_pmap, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  have hfin : ((List.finRange n).filter (· != i)).toFinset = Finset.univ.erase i := by ext j; simp
  rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private theorem totalDegree_lopNomin_pcr {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (i : Fin n) : ((lopNominClause n i).toPCRPoly R).totalDegree = n - 1 := by
  rw [Clause.toPCRPoly_eq_prod]
  have hnd : (lopNominClause n i).Nodup :=
    List.Nodup.of_map Prod.fst (lopNominClause_vars_nodup n i)
  have hinj : Function.Injective (Std.Sat.Literal.negate (α := OrderedPair n)) := fun a b h => by
    cases a; cases b
    simp only [Std.Sat.Literal.negate, Prod.mk.injEq, Bool.not_inj_iff] at h
    exact Prod.ext h.1 h.2
  rw [← Finset.prod_image (f := fun l : Literal (OrderedPair n) => (X l : MvPolynomial _ R))
    (g := Std.Sat.Literal.negate) (fun _ _ _ _ h => hinj h),
    PC.BlockExclusion.totalDegree_finsetProd_X_eq_card,
    Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd, lopNominClause_length]

private theorem totalDegree_lopNomin_bool {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (i : Fin n) : ((lopNominClause n i).toBoolPoly R).totalDegree = n - 1 := by
  rw [totalDegree_toBoolPoly_eq_length _ (lopNominClause_vars_nodup n i), lopNominClause_length]

theorem PC.BlockExclusion.lopCycClause_vars_nodup {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((lopCycClause a b c hab hbc hca).map Prod.fst).Nodup := by
  have hfst : ∀ {x y : Fin n} (h : x ≠ y), (lopEdgeLit x y h).1 = (lopEdgeLit y x h.symm).1 :=
    fun h => by rw [← lopEdgeLit_negate h]; rfl
  simp only [lopCycClause, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨fun h => hca (lopEdgeLit_fst_inj (i := b) hab hbc.symm
      ((hfst hab).trans h)).symm,
    fun h => hbc (lopEdgeLit_fst_inj (i := a) hab.symm hca
      (h.trans (hfst hca.symm)))⟩,
    fun h => hab (lopEdgeLit_fst_inj (i := c) hbc hca.symm
      ((hfst hbc).trans h)).symm⟩

private theorem totalDegree_lopCyc_pcr {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((lopCycClause a b c hab hbc hca).toPCRPoly R).totalDegree = 3 := by
  rw [Clause.toPCRPoly_eq_prod]
  have hnd : (lopCycClause a b c hab hbc hca).Nodup :=
    List.Nodup.of_map Prod.fst (PC.BlockExclusion.lopCycClause_vars_nodup hab hbc hca)
  have hinj : Function.Injective (Std.Sat.Literal.negate (α := OrderedPair n)) := fun x y h => by
    cases x; cases y
    simp only [Std.Sat.Literal.negate, Prod.mk.injEq, Bool.not_inj_iff] at h
    exact Prod.ext h.1 h.2
  rw [← Finset.prod_image (f := fun l : Literal (OrderedPair n) => (X l : MvPolynomial _ R))
    (g := Std.Sat.Literal.negate) (fun _ _ _ _ h => hinj h),
    PC.BlockExclusion.totalDegree_finsetProd_X_eq_card,
    Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hnd]
  rfl

private theorem totalDegree_lopCyc_bool {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ((lopCycClause a b c hab hbc hca).toBoolPoly R).totalDegree = 3 := by
  rw [totalDegree_toBoolPoly_eq_length _ (PC.BlockExclusion.lopCycClause_vars_nodup hab hbc hca)]
  rfl

private theorem eval_lopCyc_acyc {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne').eval
        (fun _ : OrderedPair n => true) = true ∧
    (lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne').eval
        (fun _ : OrderedPair n => true) = true := by
  have hev : ∀ {i j : Fin n} (hij : i ≠ j),
      (lopEdgeLit i j hij).2 = decide (i < j) := by
    intro i j hij; unfold lopEdgeLit; split_ifs with h <;> simp [h]
  refine ⟨(Clause.eval_eq_true_iff _ _).mpr ⟨lopEdgeLit a c (hab.trans hbc).ne,
      by simp [lopCycClause], by simp only [hev, hab.trans hbc, decide_true]⟩,
    (Clause.eval_eq_true_iff _ _).mpr ⟨lopEdgeLit b c hbc.ne,
      by simp [lopCycClause], by simp only [hev, hbc, decide_true]⟩⟩

private theorem lopCondensed_degree_ge_of_eval {W R : Type*} [CommRing R] [Nontrivial R]
    {n d D : ℕ} {toPoly : Clause (OrderedPair n) → MvPolynomial W R}
    {extra : List (MvPolynomial W R)} (z : W → R)
    (hax : ∀ p ∈ extra, MvPolynomial.eval z p = 0)
    (hnom : ∀ i : Fin n, D ≤ (toPoly (lopNominClause n i)).totalDegree ∨
      MvPolynomial.eval z (toPoly (lopNominClause n i)) = 0)
    (hcyc : ∀ (a b c : Fin n) (hab : a < b) (hbc : b < c),
      (D ≤ (toPoly (lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne')).totalDegree ∨
        MvPolynomial.eval z (toPoly (lopCycClause a b c hab.ne hbc.ne (hab.trans hbc).ne')) = 0) ∧
      (D ≤ (toPoly (lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne')).totalDegree ∨
        MvPolynomial.eval z (toPoly (lopCycClause a c b (hab.trans hbc).ne hbc.ne' hab.ne')) = 0))
    (h : PC.RefutableInDegree ((CNF.lopCondensed n).map toPoly ++ extra) d) : D ≤ d := by
  by_contra hlt
  push Not at hlt
  refine PC.not_refutableInDegree_of_eval_zero z (fun p hp hpd => ?_) h
  rcases List.mem_append.mp hp with hfC | hfA
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hfC
    rcases mem_lopCondensed_iff.mp hcl with ⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, rfl | rfl⟩
    · rcases hnom i with hdeg | hev
      · omega
      · exact hev
    · rcases (hcyc a b c hab hbc).1 with hdeg | hev
      · omega
      · exact hev
    · rcases (hcyc a b c hab hbc).2 with hdeg | hev
      · omega
      · exact hev
  · exact hax p hfA

/-- **`PCR` degree lower bound on `CNF.lopCondensed n`:** for every `n ≥ 4` and every nontrivial
commutative ring `R`, every `PCR` refutation of `(CNF.lopCondensed n).toPCRPolys R` has degree at
least `n - 1`. -/
theorem CNF.lopCondensed_pcr_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 4 ≤ n)
    (h : PC.RefutableInDegree ((CNF.lopCondensed n).toPCRPolys R) d) :
    n - 1 ≤ d := by
  have _ := hn
  rw [CNF.toPCRPolys] at h
  exact lopCondensed_degree_ge_of_eval (Literal.toPolyAssignment R (fun _ : OrderedPair n => true))
    (fun _ hfA => PCR.eval_eq_zero_of_mem_axioms _ hfA)
    (fun i => Or.inl (totalDegree_lopNomin_pcr (R := R) i).ge)
    (fun _ _ _ hab hbc =>
      ⟨Or.inr (by rw [Clause.eval_toPCRPoly, (eval_lopCyc_acyc hab hbc).1]; simp),
       Or.inr (by rw [Clause.eval_toPCRPoly, (eval_lopCyc_acyc hab hbc).2]; simp)⟩) h

/-- **`PC` degree lower bound on `CNF.lopCondensed n`:** for every `n ≥ 4` and every nontrivial
commutative ring `R`, every single-variable `PC` refutation of `(CNF.lopCondensed n).toBoolPolys R
++ boolAxioms (OrderedPair n) R` has degree at least `n - 1`. -/
theorem CNF.lopCondensed_pc_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {n d : ℕ} (hn : 4 ≤ n)
    (h : PC.RefutableInDegree
      ((CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R) d) :
    n - 1 ≤ d := by
  have _ := hn
  rw [CNF.toBoolPolys] at h
  exact lopCondensed_degree_ge_of_eval (bitPoint (R := R) (fun _ : OrderedPair n => true))
    (fun _ hfA => by obtain ⟨e, rfl⟩ := mem_boolAxioms.mp hfA; simp [boolAxiom, bitPoint, bitVal])
    (fun i => Or.inl (totalDegree_lopNomin_bool (R := R) i).ge)
    (fun _ _ _ hab hbc =>
      ⟨Or.inr (by rw [Clause.eval_toBoolPoly, (eval_lopCyc_acyc hab hbc).1]; simp),
       Or.inr (by rw [Clause.eval_toBoolPoly, (eval_lopCyc_acyc hab hbc).2]; simp)⟩) h

private def cyc3Assign : OrderedPair 3 → Bool := fun e => decide ((e.hi.val - e.lo.val) = 1)

private theorem eval_lopNomin3_cyc (i : Fin 3) :
    (lopNominClause 3 i).eval cyc3Assign = true := by
  rw [Clause.eval_eq_true_iff]
  fin_cases i
  · exact ⟨lopEdgeLit 2 0 (by decide),
      (by simp only [lopNominClause, List.mem_pmap]; exact ⟨2, by decide, rfl⟩), by decide⟩
  · exact ⟨lopEdgeLit 0 1 (by decide),
      (by simp only [lopNominClause, List.mem_pmap]; exact ⟨0, by decide, rfl⟩), by decide⟩
  · exact ⟨lopEdgeLit 1 2 (by decide),
      (by simp only [lopNominClause, List.mem_pmap]; exact ⟨1, by decide, rfl⟩), by decide⟩

/-- **Boundary `n = 3` `PCR` lower bound:** `d_PCR(lopCondensed 3) ≥ 3` over every nontrivial
commutative ring `R`. -/
theorem CNF.lopCondensed_three_pcr_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (h : PC.RefutableInDegree ((CNF.lopCondensed 3).toPCRPolys R) d) :
    3 ≤ d := by
  rw [CNF.toPCRPolys] at h
  exact lopCondensed_degree_ge_of_eval (toPoly := fun c => c.toPCRPoly R)
    (extra := PCR.axioms (OrderedPair 3) R) (Literal.toPolyAssignment R cyc3Assign)
    (fun _ hfA => PCR.eval_eq_zero_of_mem_axioms cyc3Assign hfA)
    (fun i => Or.inr (by rw [Clause.eval_toPCRPoly, eval_lopNomin3_cyc i]; simp))
    (fun _ _ _ hab hbc =>
      ⟨Or.inl (totalDegree_lopCyc_pcr (R := R) hab.ne hbc.ne (hab.trans hbc).ne').ge,
       Or.inl (totalDegree_lopCyc_pcr (R := R) (hab.trans hbc).ne hbc.ne' hab.ne').ge⟩) h

/-- **Boundary `n = 3` `PC` lower bound:** `d_PC(lopCondensed 3) ≥ 3` over every nontrivial
commutative ring `R`. -/
theorem CNF.lopCondensed_three_pc_degree_ge
    (R : Type*) [CommRing R] [Nontrivial R] {d : ℕ}
    (h : PC.RefutableInDegree
      ((CNF.lopCondensed 3).toBoolPolys R ++ boolAxioms (OrderedPair 3) R) d) :
    3 ≤ d := by
  rw [CNF.toBoolPolys] at h
  exact lopCondensed_degree_ge_of_eval (toPoly := fun c => c.toBoolPoly R)
    (extra := boolAxioms (OrderedPair 3) R) (bitPoint (R := R) cyc3Assign)
    (fun _ hfA => by
      obtain ⟨e, rfl⟩ := mem_boolAxioms.mp hfA
      cases hc : cyc3Assign e <;> simp [boolAxiom, bitPoint, bitVal, hc])
    (fun i => Or.inr (by rw [Clause.eval_toBoolPoly, eval_lopNomin3_cyc i]; simp))
    (fun _ _ _ hab hbc =>
      ⟨Or.inl (totalDegree_lopCyc_bool (R := R) hab.ne hbc.ne (hab.trans hbc).ne').ge,
       Or.inl (totalDegree_lopCyc_bool (R := R) (hab.trans hbc).ne hbc.ne' hab.ne').ge⟩) h

end ClauseDegreesAndLowerBounds

/-! ### 2. Shared Degree-3 Primitives & DAG Utilities (Reused by `LOP_n` and `E-LOP_n`) -/

namespace PC.BlockExclusion

section SharedPrimitives

variable {n : ℕ} {W R : Type*} [CommRing R]

theorem card_support_X_le_one (w : W) : (X w : MvPolynomial W R).support.card ≤ 1 := by
  simpa only [X] using card_support_monomial_le_one (Finsupp.single w 1) (1 : R)

theorem card_support_one_le_one : (1 : MvPolynomial W R).support.card ≤ 1 := by
  simpa only [show (1 : MvPolynomial W R) = monomial 0 1 from rfl] using
    card_support_monomial_le_one (0 : W →₀ ℕ) (1 : R)

theorem totalDegree_X_mul_le (w : W) (p : MvPolynomial W R) :
    (X w * p).totalDegree ≤ p.totalDegree + 1 := by
  have := totalDegree_mul (X w) p
  have := totalDegree_X_le (R := R) w
  omega

theorem pc_degree_cons_le {p : MvPolynomial W R} {ls : List (MvPolynomial W R)} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hls : PC.degree ls ≤ d) : PC.degree (p :: ls) ≤ d := by
  rw [PC.degree_cons]; exact max_le hp hls

theorem card_support_listMap_sum_le {α : Type*} (f : α → MvPolynomial W R) (c : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, (f a).support.card ≤ c) :
    ((xs.map f).sum).support.card ≤ c * xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have := card_support_add_le (f a) (xs.map f).sum
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem totalDegree_listMap_sum_le {α : Type*} (f : α → MvPolynomial W R) (d : ℕ)
    (xs : List α) (h : ∀ a ∈ xs, (f a).totalDegree ≤ d) :
    ((xs.map f).sum).totalDegree ≤ d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := totalDegree_add (f a) (xs.map f).sum
    have := h a List.mem_cons_self
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

theorem erase_triple_mid {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase b = {a, c} := by
  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩

theorem erase_triple_last {α : Type*} [DecidableEq α] {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} := by
  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · exact ⟨hac, Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl)⟩

theorem card_support_sub4_le (p₀ p₁ p₂ p₃ p₄ : MvPolynomial W R) :
    (p₀ - p₁ - p₂ - p₃ - p₄).support.card ≤
      p₀.support.card + p₁.support.card + p₂.support.card + p₃.support.card + p₄.support.card := by
  have := card_support_sub_le (p₀ - p₁ - p₂ - p₃) p₄
  have := card_support_sub_le (p₀ - p₁ - p₂) p₃
  have := card_support_sub_le (p₀ - p₁) p₂
  have := card_support_sub_le p₀ p₁
  omega

theorem totalDegree_sub4_le (p₀ p₁ p₂ p₃ p₄ : MvPolynomial W R) (d : ℕ)
    (h0 : p₀.totalDegree ≤ d) (h1 : p₁.totalDegree ≤ d) (h2 : p₂.totalDegree ≤ d)
    (h3 : p₃.totalDegree ≤ d) (h4 : p₄.totalDegree ≤ d) :
    (p₀ - p₁ - p₂ - p₃ - p₄).totalDegree ≤ d := by
  have := totalDegree_sub (p₀ - p₁ - p₂ - p₃) p₄
  have := totalDegree_sub (p₀ - p₁ - p₂) p₃
  have := totalDegree_sub (p₀ - p₁) p₂
  have := totalDegree_sub p₀ p₁
  omega

/-- Subset `U_{k, a} = {0, ..., k - 2} ∪ {a}` of size `k` (for `1 ≤ k`, `k - 1 ≤ a`). -/
@[expose] def lopPrefixSet (n k : ℕ) (a : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => i.val < k - 1) ∪ {a}

theorem lopPrefixSet_three {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    lopPrefixSet n 3 a = {⟨0, by omega⟩, ⟨1, by omega⟩, a} := by
  ext i
  simp only [lopPrefixSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff]
  omega

theorem card_lopPrefixSet {k : ℕ} {a : Fin n} (hk : 1 ≤ k) (ha : k - 1 ≤ a.val) :
    (lopPrefixSet n k a).card = k := by
  have hnot : a ∉ Finset.univ.filter fun i : Fin n => i.val < k - 1 := by simp; omega
  rw [lopPrefixSet, Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem hnot]
  have hcard : (Finset.univ.filter fun i : Fin n => i.val < k - 1).card = k - 1 := by
    let f : Fin (k - 1) → Fin n := fun j => ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩
    have heq : (Finset.univ.filter fun i : Fin n => i.val < k - 1) = Finset.univ.image f := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [heq, Finset.card_image_of_injective Finset.univ (f := f)
        (fun _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)),
      Finset.card_univ, Fintype.card_fin]
  omega

theorem length_filter_ge_finRange (n m : ℕ) (hm : m ≤ n) :
    ((List.finRange n).filter fun a => decide (m ≤ a.val)).length = n - m := by
  have hnd : ((List.finRange n).filter fun a => decide (m ≤ a.val)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun a : Fin n => a.val < m)
  have hlt_c : (Finset.univ.filter fun a : Fin n => a.val < m).card = m := by
    let f : Fin m → Fin n := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
    have heq : (Finset.univ.filter fun a : Fin n => a.val < m) = Finset.univ.image f := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [heq, Finset.card_image_of_injective Finset.univ (f := f)
        (fun _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)),
      Finset.card_univ, Fintype.card_fin]
  have hge_eq : ((List.finRange n).filter fun a => decide (m ≤ a.val)).toFinset =
      Finset.univ.filter fun a : Fin n => ¬ a.val < m := by
    ext a; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, not_lt]
  rw [hge_eq]
  simp only [Finset.card_univ, Fintype.card_fin, hlt_c] at hpart
  omega

/-- Embedded directed-edge variable `X (emb (lopEdgeLit i j hij))` (`0` if `i = j`). -/
@[expose] noncomputable def embEx (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    MvPolynomial W R :=
  if h : i = j then 0 else X (emb (lopEdgeLit i j h))

theorem embEx_eq_X (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j) :
    embEx (R := R) emb i j = X (emb (lopEdgeLit i j hij)) := by
  unfold embEx; simp only [hij, ↓reduceDIte]

theorem totalDegree_embEx_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embEx (R := R) emb i j).totalDegree ≤ 1 := by
  unfold embEx
  split_ifs
  · simp
  · exact totalDegree_X_le _

theorem card_support_embEx_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embEx (R := R) emb i j).support.card ≤ 1 := by
  unfold embEx
  split_ifs
  · simp
  · exact card_support_X_le_one _

theorem card_support_embEx_mul_le (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j)
    {p : MvPolynomial W R} {c : ℕ} (hp : p.support.card ≤ c) :
    (embEx (R := R) emb i j * p).support.card ≤ c := by
  rw [embEx_eq_X emb hij]; exact (card_support_X_mul_le _ _).trans hp

theorem totalDegree_embEx_mul_le (emb : Literal (OrderedPair n) → W) {i j : Fin n} (hij : i ≠ j)
    {p : MvPolynomial W R} {d : ℕ} (hp : p.totalDegree ≤ d) :
    (embEx (R := R) emb i j * p).totalDegree ≤ d + 1 := by
  rw [embEx_eq_X emb hij]; exact (totalDegree_X_mul_le _ _).trans (by omega)

/-- Embedded complementarity polynomial `x_{ij} + x_{ji} - 1`. -/
@[expose] noncomputable def embT (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    MvPolynomial W R :=
  embEx emb i j + embEx emb j i - 1

theorem embT_comm (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    embT (R := R) emb i j = embT emb j i := by simp only [embT, add_comm]

theorem totalDegree_embT_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embT (R := R) emb i j).totalDegree ≤ 1 := by
  dsimp only [embT]
  have := totalDegree_sub (embEx (R := R) emb i j + embEx emb j i) 1
  have := totalDegree_add (embEx (R := R) emb i j) (embEx emb j i)
  have := totalDegree_embEx_le (R := R) emb i j
  have := totalDegree_embEx_le (R := R) emb j i
  have : (1 : MvPolynomial W R).totalDegree = 0 := totalDegree_one
  omega

theorem card_support_embT_le (emb : Literal (OrderedPair n) → W) (i j : Fin n) :
    (embT (R := R) emb i j).support.card ≤ 3 := by
  dsimp only [embT]
  have := card_support_sub_le (embEx (R := R) emb i j + embEx emb j i) 1
  have := card_support_add_le (embEx (R := R) emb i j) (embEx emb j i)
  have := card_support_embEx_le (R := R) emb i j
  have := card_support_embEx_le (R := R) emb j i
  have := card_support_one_le_one (W := W) (R := R)
  omega

/-- Embedded 3-cycle monomial `x_{ab} x_{bc} x_{ca}`. -/
@[expose] noncomputable def embCyc (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    MvPolynomial W R :=
  embEx emb a b * embEx emb b c * embEx emb c a

theorem totalDegree_embCyc_le (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    (embCyc (R := R) emb a b c).totalDegree ≤ 3 := by
  dsimp only [embCyc]
  have := totalDegree_mul (embEx (R := R) emb a b * embEx emb b c) (embEx emb c a)
  have := totalDegree_mul (embEx (R := R) emb a b) (embEx emb b c)
  have := totalDegree_embEx_le (R := R) emb a b
  have := totalDegree_embEx_le (R := R) emb b c
  have := totalDegree_embEx_le (R := R) emb c a
  omega

theorem card_support_embCyc_le (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (embCyc (R := R) emb a b c).support.card ≤ 1 := by
  rw [embCyc, embEx_eq_X emb hab, embEx_eq_X emb hbc, embEx_eq_X emb hca, mul_assoc]
  exact (card_support_X_mul_le _ _).trans
    ((card_support_X_mul_le _ _).trans (card_support_X_le_one _))

theorem embCyc_mem_of_ord {F : List (MvPolynomial W R)} (emb : Literal (OrderedPair n) → W)
    (hord : ∀ {p q r : Fin n}, p < q → q < r →
      embCyc (R := R) emb p q r ∈ F ∧ embCyc (R := R) emb p r q ∈ F)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    embCyc (R := R) emb a b c ∈ F := by
  have hrot : ∀ x y z : Fin n, embCyc (R := R) emb x y z = embCyc emb y z x :=
    fun _ _ _ => by simp only [embCyc]; ring
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
  rcases lt_or_gt_of_ne hca with h3 | h3
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · exact (hord h1 h2).1
  · rw [hrot, hrot]; exact (hord h3 h1).1
  · exact (hord h3 h2).2
  · rw [hrot]; exact (hord h2 h3).1
  · rw [hrot]; exact (hord h1 h3).2
  · rw [hrot, hrot]; exact (hord h2 h1).2
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)

/-- Embedded triangle polynomial `Q(x; u, v) = x_{uv} x_{xu} + x_{vu} x_{xv} - x_{xu} x_{xv}`. -/
@[expose] noncomputable def embQ (emb : Literal (OrderedPair n) → W) (x u v : Fin n) :
    MvPolynomial W R :=
  embEx emb u v * embEx emb x u + embEx emb v u * embEx emb x v - embEx emb x u * embEx emb x v

theorem totalDegree_embQ_le (emb : Literal (OrderedPair n) → W) (x u v : Fin n) :
    (embQ (R := R) emb x u v).totalDegree ≤ 2 := by
  dsimp only [embQ]
  have := totalDegree_sub (embEx (R := R) emb u v * embEx emb x u +
    embEx emb v u * embEx emb x v) (embEx emb x u * embEx emb x v)
  have := totalDegree_add (embEx (R := R) emb u v * embEx emb x u)
    (embEx emb v u * embEx emb x v)
  have := totalDegree_mul (embEx (R := R) emb u v) (embEx emb x u)
  have := totalDegree_mul (embEx (R := R) emb v u) (embEx emb x v)
  have := totalDegree_mul (embEx (R := R) emb x u) (embEx emb x v)
  have := totalDegree_embEx_le (R := R) emb u v
  have := totalDegree_embEx_le (R := R) emb v u
  have := totalDegree_embEx_le (R := R) emb x u
  have := totalDegree_embEx_le (R := R) emb x v
  omega

theorem card_support_embQ_le (emb : Literal (OrderedPair n) → W) {x u v : Fin n}
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v) :
    (embQ (R := R) emb x u v).support.card ≤ 3 := by
  dsimp only [embQ]
  have := card_support_sub_le (embEx (R := R) emb u v * embEx emb x u +
    embEx emb v u * embEx emb x v) (embEx emb x u * embEx emb x v)
  have := card_support_add_le (embEx (R := R) emb u v * embEx emb x u)
    (embEx emb v u * embEx emb x v)
  have h1 : (embEx (R := R) emb u v * embEx emb x u).support.card ≤ 1 := by
    rw [embEx_eq_X emb huv, embEx_eq_X emb hxu]
    exact (card_support_X_mul_le _ _).trans (card_support_X_le_one _)
  have h2 : (embEx (R := R) emb v u * embEx emb x v).support.card ≤ 1 := by
    rw [embEx_eq_X emb huv.symm, embEx_eq_X emb hxv]
    exact (card_support_X_mul_le _ _).trans (card_support_X_le_one _)
  have h3 : (embEx (R := R) emb x u * embEx emb x v).support.card ≤ 1 := by
    rw [embEx_eq_X emb hxu, embEx_eq_X emb hxv]
    exact (card_support_X_mul_le _ _).trans (card_support_X_le_one _)
  omega

/-- Embedded triple polynomial `S_{a,b,c} = 1 - x_{ab} x_{ac} - x_{ba} x_{bc} - x_{ca} x_{cb}`. -/
@[expose] noncomputable def embS3 (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    MvPolynomial W R :=
  1 - embEx emb a b * embEx emb a c - embEx emb b a * embEx emb b c -
    embEx emb c a * embEx emb c b

/-- Load all `C(n, 2)` complementarity axioms `embT emb i j` (`i < j`) in `≤ n ^ 2 / 2` lines,
size `≤ 2 * n ^ 2`, and degree `≤ 1`. -/
theorem extend_load_embT {F : List (MvPolynomial W R)} (emb : Literal (OrderedPair n) → W)
    (hmem : ∀ i j : Fin n, i ≠ j → embT (R := R) emb i j ∈ F) :
    ∃ ls₀, PC.IsProof F ls₀ ∧ (∀ i j : Fin n, i ≠ j → embT (R := R) emb i j ∈ ls₀) ∧
      ls₀.length ≤ n ^ 2 ∧ PC.size ls₀ ≤ 2 * n ^ 2 ∧ PC.degree ls₀ ≤ 1 := by
  let epairs : List (Fin n × Fin n) := (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j)
  suffices ∀ (ps : List (Fin n × Fin n)), (∀ p ∈ ps, p.1 < p.2) →
      ∃ ls₀, PC.IsProof F ls₀ ∧ (∀ p ∈ ps, embT (R := R) emb p.1 p.2 ∈ ls₀) ∧
        ls₀.length = ps.length ∧ PC.size ls₀ ≤ 3 * ps.length ∧ PC.degree ls₀ ≤ 1 by
    obtain ⟨ls₀, hpf₀, hm₀, hlen₀, hs₀, hd₀⟩ := this epairs (by
      intro p hp
      simp only [epairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq] at hp
      obtain ⟨i, j, hij, rfl⟩ := hp; exact hij)
    have hlen : 2 * epairs.length ≤ n ^ 2 := by
      have hlen_sum : ∀ m : ℕ, m ≤ n →
          2 * ((List.finRange m).flatMap fun i =>
            ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
              fun j => (i, j)).length ≤ m * (2 * n - m) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hmn
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.length_append, List.length_map]
          have hpref : (((List.finRange m).map Fin.castSucc).flatMap fun i =>
              ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
                fun j => (i, j)).length =
              ((List.finRange m).flatMap fun i =>
                ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
                  fun j => (i, j)).length := by
            simp only [List.length_flatMap, List.map_map, Function.comp_def, Fin.val_castSucc,
              List.length_map]
          have hlast : ((List.finRange n).filter
              (fun j : Fin n => decide (m < j.val))).length = n - (m + 1) := by
            simpa only [Nat.lt_iff_add_one_le] using length_filter_ge_finRange n (m + 1) hmn
          have hih := ihm (by omega)
          rw [hpref, show (Fin.last m).val = m from Fin.val_last m, hlast, mul_add]
          have hsq : m * (2 * n - m) + 2 * (n - (m + 1)) + 1 = (m + 1) * (2 * n - (m + 1)) := by
            zify [show m ≤ 2 * n by omega, show m + 1 ≤ n by omega,
              show m + 1 ≤ 2 * n by omega]; ring
          omega
      have heq : epairs.length = ((List.finRange n).flatMap fun i =>
          ((List.finRange n).filter (fun j : Fin n => decide (i.val < j.val))).map
            fun j => (i, j)).length := by
        simp only [epairs, List.length_flatMap, List.length_map]
        rfl
      have h := hlen_sum n le_rfl
      rw [heq]; rw [show 2 * n - n = n by omega, ← sq] at h; exact h
    refine ⟨ls₀, hpf₀, ?_, by omega, by omega, hd₀⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hm₀ (i, j) (by simp [epairs, hlt])
    · rw [embT_comm]; exact hm₀ (j, i) (by simp [epairs, hlt])
  intro ps
  induction ps with
  | nil => intro _; exact ⟨[], PC.IsProof.nil, (fun _ h => by cases h), rfl, by simp, by simp⟩
  | cons p ps ih =>
    intro hlt
    obtain ⟨ls₀, hpf₀, hm₀, hlen₀, hs₀, hd₀⟩ := ih (fun q hq => hlt q (List.mem_cons_of_mem _ hq))
    refine ⟨embT emb p.1 p.2 :: ls₀, hpf₀.mem (hmem p.1 p.2 (hlt p List.mem_cons_self).ne), ?_,
      by simp [hlen₀], ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm₀ q hq')
    · rw [PC.size_cons]; simp only [List.length_cons]
      have := card_support_embT_le (R := R) emb p.1 p.2; omega
    · rw [PC.degree_cons]; have := totalDegree_embT_le (R := R) emb p.1 p.2; omega

/-- **Shared primitive `DeriveQ`:** derives `embQ emb x u v` in 12 lines, degree `≤ 3`, and
monomial size `≤ 38`. -/
theorem extend_embQ {F ls : List (MvPolynomial W R)} (hls : PC.IsProof F ls)
    (emb : Literal (OrderedPair n) → W) {x u v : Fin n}
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v)
    (ht_uv : embT (R := R) emb u v ∈ ls)
    (ht_xv : embT (R := R) emb x v ∈ ls)
    (ht_xu : embT (R := R) emb x u ∈ ls)
    (hc1 : embCyc (R := R) emb x u v ∈ F)
    (hc2 : embCyc (R := R) emb x v u ∈ F) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ embQ (R := R) emb x u v ∈ ls' ∧
      ls'.length = ls.length + 12 ∧
      PC.size ls' ≤ PC.size ls + 38 ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  let t1 := embCyc (R := R) emb x u v
  let t2 := embCyc (R := R) emb x v u
  let t3a := embEx (R := R) emb x v * embT emb u v
  let t3 := embEx (R := R) emb x u * t3a
  let t4a := embEx (R := R) emb x u * embT emb x v
  let t4 := embEx (R := R) emb u v * t4a
  let t5a := embEx (R := R) emb x v * embT emb x u
  let t5 := embEx (R := R) emb v u * t5a
  let c1 := t1 + t2; let c2 := c1 + t3; let c3 := c2 - t4; let c4 := c3 - t5
  have hc4_eq : c4 = embQ (R := R) emb x u v := by
    simp only [c4, c3, c2, c1, t5, t5a, t4, t4a, t3, t3a, t2, t1, embCyc, embT, embQ]; ring
  have p1 : PC.IsProof F (t1 :: ls) := hls.mem hc1
  have p2 : PC.IsProof F (t2 :: t1 :: ls) := p1.mem hc2
  have p3a : PC.IsProof F (t3a :: t2 :: t1 :: ls) := by
    dsimp only [t3a]; rw [embEx_eq_X emb hxv]; exact p2.mulVar _ (by simp [ht_uv])
  have p3 : PC.IsProof F (t3 :: t3a :: t2 :: t1 :: ls) := by
    dsimp only [t3]; rw [embEx_eq_X emb hxu]; exact p3a.mulVar _ List.mem_cons_self
  have p4a : PC.IsProof F (t4a :: t3 :: t3a :: t2 :: t1 :: ls) := by
    dsimp only [t4a]; rw [embEx_eq_X emb hxu]; exact p3.mulVar _ (by simp [ht_xv])
  have p4 : PC.IsProof F (t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) := by
    dsimp only [t4]; rw [embEx_eq_X emb huv]; exact p4a.mulVar _ List.mem_cons_self
  have p5a : PC.IsProof F (t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) := by
    dsimp only [t5a]; rw [embEx_eq_X emb hxv]; exact p4.mulVar _ (by simp [ht_xu])
  have p5 : PC.IsProof F (t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) := by
    dsimp only [t5]; rw [embEx_eq_X emb huv.symm]; exact p5a.mulVar _ List.mem_cons_self
  have pc1 : PC.IsProof F (c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_add_cons p5 (by simp) (by simp)
  have pc2 : PC.IsProof F (c2 :: c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_add_cons pc1 (by simp) (by simp)
  have pc3 : PC.IsProof F
      (c3 :: c2 :: c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_sub_cons pc2 (by simp) (by simp)
  have pc4 : PC.IsProof F
      (c4 :: c3 :: c2 :: c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls) :=
    isProof_sub_cons pc3 (by simp) (by simp)
  have st1 : t1.support.card ≤ 1 := card_support_embCyc_le emb hxu huv hxv.symm
  have st2 : t2.support.card ≤ 1 := card_support_embCyc_le emb hxv huv.symm hxu.symm
  have st3a : t3a.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hxv (card_support_embT_le emb u v)
  have st3 : t3.support.card ≤ 3 := card_support_embEx_mul_le emb hxu st3a
  have st4a : t4a.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hxu (card_support_embT_le emb x v)
  have st4 : t4.support.card ≤ 3 := card_support_embEx_mul_le emb huv st4a
  have st5a : t5a.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hxv (card_support_embT_le emb x u)
  have st5 : t5.support.card ≤ 3 := card_support_embEx_mul_le emb huv.symm st5a
  have sc1 : c1.support.card ≤ 2 := (card_support_add_le t1 t2).trans (by omega)
  have sc2 : c2.support.card ≤ 5 := (card_support_add_le c1 t3).trans (by omega)
  have sc3 : c3.support.card ≤ 8 := (card_support_sub_le c2 t4).trans (by omega)
  have sc4 : c4.support.card ≤ 3 := hc4_eq ▸ card_support_embQ_le emb hxu hxv huv
  have dt1 : t1.totalDegree ≤ 3 := totalDegree_embCyc_le emb x u v
  have dt2 : t2.totalDegree ≤ 3 := totalDegree_embCyc_le emb x v u
  have dt3a : t3a.totalDegree ≤ 2 := totalDegree_embEx_mul_le emb hxv (totalDegree_embT_le emb u v)
  have dt3 : t3.totalDegree ≤ 3 := totalDegree_embEx_mul_le emb hxu dt3a
  have dt4a : t4a.totalDegree ≤ 2 := totalDegree_embEx_mul_le emb hxu (totalDegree_embT_le emb x v)
  have dt4 : t4.totalDegree ≤ 3 := totalDegree_embEx_mul_le emb huv dt4a
  have dt5a : t5a.totalDegree ≤ 2 := totalDegree_embEx_mul_le emb hxv (totalDegree_embT_le emb x u)
  have dt5 : t5.totalDegree ≤ 3 := totalDegree_embEx_mul_le emb huv.symm dt5a
  have dc1 : c1.totalDegree ≤ 3 := (totalDegree_add t1 t2).trans (by omega)
  have dc2 : c2.totalDegree ≤ 3 := (totalDegree_add c1 t3).trans (by omega)
  have dc3 : c3.totalDegree ≤ 3 := (totalDegree_sub c2 t4).trans (by omega)
  have dc4 : c4.totalDegree ≤ 3 :=
    (hc4_eq ▸ totalDegree_embQ_le (R := R) emb x u v).trans (by omega)
  refine ⟨c4 :: c3 :: c2 :: c1 :: t5 :: t5a :: t4 :: t4a :: t3 :: t3a :: t2 :: t1 :: ls,
    fun y hy => by simp [hy], pc4, hc4_eq ▸ List.mem_cons_self, by simp, ?_, ?_⟩
  · simp only [PC.size_cons]; linarith
  · have h3 : 3 ≤ max (PC.degree ls) 3 := le_max_right _ _
    exact pc_degree_cons_le (dc4.trans h3) (pc_degree_cons_le (dc3.trans h3)
      (pc_degree_cons_le (dc2.trans h3) (pc_degree_cons_le (dc1.trans h3)
      (pc_degree_cons_le (dt5.trans h3) (pc_degree_cons_le (dt5a.trans (by omega))
      (pc_degree_cons_le (dt4.trans h3) (pc_degree_cons_le (dt4a.trans (by omega))
      (pc_degree_cons_le (dt3.trans h3) (pc_degree_cons_le (dt3a.trans (by omega))
      (pc_degree_cons_le (dt2.trans h3) (pc_degree_cons_le (dt1.trans h3)
      (le_max_left _ _))))))))))))

/-- Distinctness of `0`, `1`, and any `a` with `2 ≤ a.val` in `Fin n` (`n ≥ 3`). -/
theorem lopThree_ne {n : ℕ} (hn : 3 ≤ n) {a : Fin n} (ha : 2 ≤ a.val) :
    (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ ∧
    (⟨0, by omega⟩ : Fin n) ≠ a ∧
    (⟨1, by omega⟩ : Fin n) ≠ a :=
  ⟨Fin.ne_of_val_ne (by dsimp only; omega),
   Fin.ne_of_val_ne (by dsimp only; omega),
   Fin.ne_of_val_ne (by dsimp only; omega)⟩

/-- Prefix vertex set `{i : Fin n | i.val < k - 2}` used in the LOP/E-LOP inductive step. -/
abbrev lopPrefixA (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k - 2

/-- Decomposition of `lopPrefixSet` at step `k ≥ 4` around `lopPrefixA n k` and `u = k - 2`. -/
theorem lopPrefixSet_step_decomp {n k : ℕ} (hk4 : 4 ≤ k)
    {u a : Fin n} (hu : u.val = k - 2) (ha : k - 1 ≤ a.val) :
    u ≠ a ∧ u ∉ lopPrefixA n k ∧ a ∉ lopPrefixA n k ∧
    lopPrefixSet n (k - 1) u = insert u (lopPrefixA n k) ∧
    lopPrefixSet n (k - 1) a = insert a (lopPrefixA n k) ∧
    lopPrefixSet n k a = insert a (insert u (lopPrefixA n k)) ∧
    (lopPrefixA n k).card = k - 2 := by
  have huv : u ≠ a := Fin.ne_of_val_ne (by omega)
  have huA : u ∉ lopPrefixA n k := by simp [lopPrefixA, hu]
  have hvA : a ∉ lopPrefixA n k := by simp [lopPrefixA]; omega
  have hWu : lopPrefixSet n (k - 1) u = insert u (lopPrefixA n k) := by
    ext i; simp only [lopPrefixSet, lopPrefixA, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff]; omega
  have hWv : lopPrefixSet n (k - 1) a = insert a (lopPrefixA n k) := by
    ext i; simp only [lopPrefixSet, lopPrefixA, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert]; tauto
  have hU : lopPrefixSet n k a = insert a (insert u (lopPrefixA n k)) := by
    ext i; simp only [lopPrefixSet, lopPrefixA, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff]; omega
  have hA_card : (lopPrefixA n k).card = k - 2 := by
    have h1 := card_lopPrefixSet (n := n) (k := k - 1) (a := u) (by omega) (by omega)
    rw [hWu, Finset.card_insert_of_notMem huA] at h1; omega
  exact ⟨huv, huA, hvA, hWu, hWv, hU, hA_card⟩

/-- Shared induction-step hypotheses when moving `x` from `rem` into `done` in a peeling proof. -/
theorem lopPeel_cons_hyps {α β : Type*} {A : Finset α} {x : α} {rem done : List α}
    {k : ℕ} {ls ls₀ ls₁ ls₂ : List β} {nxt : β}
    (hrem : ∀ y ∈ x :: rem, y ∈ A) (hdone : ∀ y ∈ done, y ∈ A)
    (hlen : (x :: rem).length + done.length = k)
    (hsub₀ : ls ⊆ ls₀) (hsub₁ : ls₀ ⊆ ls₁) (hsub₂ : ls₁ ⊆ ls₂) :
    (∀ y ∈ rem, y ∈ A) ∧ (∀ y ∈ x :: done, y ∈ A) ∧
    rem.length + (x :: done).length = k ∧ ls ⊆ nxt :: ls₂ :=
  ⟨fun y hy => hrem y (List.mem_cons_of_mem _ hy),
   fun y hy => by
     rcases List.mem_cons.mp hy with rfl | hy'
     · exact hrem _ List.mem_cons_self
     · exact hdone y hy',
   by simp only [List.length_cons] at hlen ⊢; omega,
   List.Subset.trans hsub₀ (List.Subset.trans hsub₁ (List.Subset.trans hsub₂
     (List.subset_cons_self _ _)))⟩

/-- Named intermediate polynomials for the 18-step `extend_embS3` derivation. -/
private structure EmbS3Ctx (W R : Type*) [CommRing R] where
  u0 : MvPolynomial W R
  m1 : MvPolynomial W R
  s1 : MvPolynomial W R
  m2a : MvPolynomial W R
  m2 : MvPolynomial W R
  s2 : MvPolynomial W R
  m3 : MvPolynomial W R
  s3 : MvPolynomial W R
  m4a : MvPolynomial W R
  m4 : MvPolynomial W R
  s4 : MvPolynomial W R
  m5a : MvPolynomial W R
  m5 : MvPolynomial W R
  s5 : MvPolynomial W R
  k1 : MvPolynomial W R
  s6 : MvPolynomial W R
  k2 : MvPolynomial W R
  s7 : MvPolynomial W R

private noncomputable def mkEmbS3Ctx (emb : Literal (OrderedPair n) → W) (a b c : Fin n) :
    EmbS3Ctx W R :=
  let u0 := -embT (R := R) emb a b
  let m1 := embEx (R := R) emb a b * embT emb a c; let s1 := u0 - m1
  let m2a := embEx (R := R) emb c a * embT emb b c
  let m2 := embEx (R := R) emb a b * m2a; let s2 := s1 - m2
  let m3 := embEx (R := R) emb b a * embT emb b c; let s3 := s2 - m3
  let m4a := embEx (R := R) emb c b * embT emb a c
  let m4 := embEx (R := R) emb b a * m4a; let s4 := s3 - m4
  let m5a := embEx (R := R) emb c b * embT emb a b
  let m5 := embEx (R := R) emb c a * m5a; let s5 := s4 + m5
  let k1 := embCyc (R := R) emb a b c; let s6 := s5 + k1
  let k2 := embCyc (R := R) emb a c b; let s7 := s6 + k2
  ⟨u0, m1, s1, m2a, m2, s2, m3, s3, m4a, m4, s4, m5a, m5, s5, k1, s6, k2, s7⟩

private noncomputable def EmbS3Ctx.push (t : EmbS3Ctx W R) (ls : List (MvPolynomial W R)) :
    List (MvPolynomial W R) :=
  t.s7 :: t.k2 :: t.s6 :: t.k1 :: t.s5 :: t.m5 :: t.m5a :: t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 ::
    t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls

private theorem embS3Push_isProof {F ls : List (MvPolynomial W R)} (hls : PC.IsProof F ls)
    (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht_ab : embT (R := R) emb a b ∈ ls) (ht_ac : embT (R := R) emb a c ∈ ls)
    (ht_bc : embT (R := R) emb b c ∈ ls)
    (hc1 : embCyc (R := R) emb a b c ∈ F) (hc2 : embCyc (R := R) emb a c b ∈ F) :
    PC.IsProof F ((mkEmbS3Ctx (R := R) emb a b c).push ls) := by
  let t := mkEmbS3Ctx (R := R) emb a b c
  change PC.IsProof F (t.push ls); dsimp only [EmbS3Ctx.push]
  have pu0 : PC.IsProof F (t.u0 :: ls) := isProof_neg_cons hls ht_ab
  have pm1 : PC.IsProof F (t.m1 :: t.u0 :: ls) := by
    change PC.IsProof F ((embEx emb a b * embT emb a c) :: t.u0 :: ls)
    rw [embEx_eq_X emb hab]; exact pu0.mulVar _ (List.mem_cons_of_mem _ ht_ac)
  have ps1 : PC.IsProof F (t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_sub_cons (p := t.u0) (q := t.m1) pm1 (by simp) (by simp)
  have pm2a : PC.IsProof F (t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) := by
    change PC.IsProof F ((embEx emb c a * embT emb b c) :: _)
    rw [embEx_eq_X emb hac.symm]; exact ps1.mulVar _ (by simp [ht_bc])
  have pm2 : PC.IsProof F (t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) := by
    change PC.IsProof F ((embEx emb a b * t.m2a) :: _)
    rw [embEx_eq_X emb hab]; exact pm2a.mulVar _ List.mem_cons_self
  have ps2 : PC.IsProof F (t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_sub_cons (p := t.s1) (q := t.m2) pm2 (by simp) (by simp)
  have pm3 : PC.IsProof F (t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) := by
    change PC.IsProof F ((embEx emb b a * embT emb b c) :: _)
    rw [embEx_eq_X emb hab.symm]; exact ps2.mulVar _ (by simp [ht_bc])
  have ps3 : PC.IsProof F (t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_sub_cons (p := t.s2) (q := t.m3) pm3 (by simp) (by simp)
  have pm4a : PC.IsProof F
      (t.m4a :: t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) := by
    change PC.IsProof F ((embEx emb c b * embT emb a c) :: _)
    rw [embEx_eq_X emb hbc.symm]; exact ps3.mulVar _ (by simp [ht_ac])
  have pm4 : PC.IsProof F
      (t.m4 :: t.m4a :: t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) := by
    change PC.IsProof F ((embEx emb b a * t.m4a) :: _)
    rw [embEx_eq_X emb hab.symm]; exact pm4a.mulVar _ List.mem_cons_self
  have ps4 : PC.IsProof F (t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a ::
      t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_sub_cons (p := t.s3) (q := t.m4) pm4 (by simp) (by simp)
  have pm5a : PC.IsProof F (t.m5a :: t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 :: t.s2 :: t.m2 ::
      t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) := by
    change PC.IsProof F ((embEx emb c b * embT emb a b) :: _)
    rw [embEx_eq_X emb hbc.symm]; exact ps4.mulVar _ (by simp [ht_ab])
  have pm5 : PC.IsProof F (t.m5 :: t.m5a :: t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 :: t.s2 ::
      t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) := by
    change PC.IsProof F ((embEx emb c a * t.m5a) :: _)
    rw [embEx_eq_X emb hac.symm]; exact pm5a.mulVar _ List.mem_cons_self
  have ps5 : PC.IsProof F (t.s5 :: t.m5 :: t.m5a :: t.s4 :: t.m4 :: t.m4a :: t.s3 :: t.m3 ::
      t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_add_cons (p := t.s4) (q := t.m5) pm5 (by simp) (by simp)
  have ps6 : PC.IsProof F (t.s6 :: t.k1 :: t.s5 :: t.m5 :: t.m5a :: t.s4 :: t.m4 :: t.m4a ::
      t.s3 :: t.m3 :: t.s2 :: t.m2 :: t.m2a :: t.s1 :: t.m1 :: t.u0 :: ls) :=
    isProof_add_cons (p := t.s5) (q := t.k1) (ps5.mem hc1) (by simp) (by simp)
  exact isProof_add_cons (p := t.s6) (q := t.k2) (ps6.mem hc2) (by simp) (by simp)

private theorem embS3Push_size_and_deg (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ls : List (MvPolynomial W R)) :
    PC.size ((mkEmbS3Ctx (R := R) emb a b c).push ls) ≤ PC.size ls + 86 ∧
    PC.degree ((mkEmbS3Ctx (R := R) emb a b c).push ls) ≤ max (PC.degree ls) 3 := by
  let t := mkEmbS3Ctx (R := R) emb a b c
  change PC.size (t.push ls) ≤ PC.size ls + 86 ∧ PC.degree (t.push ls) ≤ max (PC.degree ls) 3
  dsimp only [EmbS3Ctx.push]
  have hs7_eq : t.s7 = embS3 (R := R) emb a b c := by
    simp only [t, mkEmbS3Ctx, embT, embCyc, embS3]; ring
  have h2c : ∀ {p q r s : Fin n}, p ≠ q → r ≠ s →
      (embEx (R := R) emb p q * embEx emb r s).support.card ≤ 1 := fun hpq hrs => by
    rw [embEx_eq_X emb hpq, embEx_eq_X emb hrs]
    exact (card_support_X_mul_le _ _).trans (card_support_X_le_one _)
  have hcd_pair : ∀ {p q r s x y z w : Fin n}, p ≠ q → r ≠ s → ∀ {g : MvPolynomial W R} {m : ℕ},
      g.support.card ≤ m → g.totalDegree ≤ 3 →
      let m1 := embEx (R := R) emb p q * embT emb z w
      let s1 := g - m1
      let m2a := embEx (R := R) emb r s * embT emb x y
      let m2 := embEx (R := R) emb p q * m2a
      (m1.support.card ≤ 3 ∧ s1.support.card ≤ m + 3 ∧ m2a.support.card ≤ 3 ∧
        m2.support.card ≤ 3 ∧ (s1 - m2).support.card ≤ m + 6) ∧
      (m1.totalDegree ≤ 3 ∧ s1.totalDegree ≤ 3 ∧ m2a.totalDegree ≤ 2 ∧
        m2.totalDegree ≤ 3 ∧ (s1 - m2).totalDegree ≤ 3) :=
    fun {p q r s x y z w} hpq hrs {g _} hgc hgd => by
      have c0 : (embEx (R := R) emb p q * embT emb z w).support.card ≤ 3 :=
        card_support_embEx_mul_le emb hpq (card_support_embT_le emb z w)
      have cs1 := (card_support_sub_le g _).trans (Nat.add_le_add hgc c0)
      have c1 : (embEx (R := R) emb r s * embT emb x y).support.card ≤ 3 :=
        card_support_embEx_mul_le emb hrs (card_support_embT_le emb x y)
      have c2 : (embEx (R := R) emb p q * (embEx emb r s * embT emb x y)).support.card ≤ 3 :=
        card_support_embEx_mul_le emb hpq c1
      have d0 : (embEx (R := R) emb p q * embT emb z w).totalDegree ≤ 3 :=
        (totalDegree_embEx_mul_le emb hpq (totalDegree_embT_le emb z w)).trans (by omega)
      have ds1 : (g - embEx (R := R) emb p q * embT emb z w).totalDegree ≤ 3 :=
        (totalDegree_sub _ _).trans (by omega)
      have d1 : (embEx (R := R) emb r s * embT emb x y).totalDegree ≤ 2 :=
        totalDegree_embEx_mul_le emb hrs (totalDegree_embT_le emb x y)
      have d2 : (embEx (R := R) emb p q * (embEx emb r s * embT emb x y)).totalDegree ≤ 3 :=
        totalDegree_embEx_mul_le emb hpq d1
      exact ⟨⟨c0, cs1, c1, c2, (card_support_sub_le _ _).trans (by omega)⟩,
        ⟨d0, ds1, d1, d2, (totalDegree_sub _ _).trans (by omega)⟩⟩
  have cu0 : t.u0.support.card ≤ 3 := by
    change (-embT (R := R) emb a b).support.card ≤ 3
    rw [support_neg]; exact card_support_embT_le emb a b
  have du0 : t.u0.totalDegree ≤ 3 := by
    change (-embT (R := R) emb a b).totalDegree ≤ 3
    rw [totalDegree_neg]; exact (totalDegree_embT_le emb a b).trans (by omega)
  obtain ⟨⟨cm1, cs1, cm2a, cm2, cs2⟩, ⟨dm1, ds1, dm2a, dm2, ds2⟩⟩ :
      (t.m1.support.card ≤ 3 ∧ t.s1.support.card ≤ 6 ∧ t.m2a.support.card ≤ 3 ∧
        t.m2.support.card ≤ 3 ∧ t.s2.support.card ≤ 9) ∧
      (t.m1.totalDegree ≤ 3 ∧ t.s1.totalDegree ≤ 3 ∧ t.m2a.totalDegree ≤ 2 ∧
        t.m2.totalDegree ≤ 3 ∧ t.s2.totalDegree ≤ 3) := hcd_pair hab hac.symm cu0 du0
  obtain ⟨⟨cm3, cs3, cm4a, cm4, cs4⟩, ⟨dm3, ds3, dm4a, dm4, ds4⟩⟩ :
      (t.m3.support.card ≤ 3 ∧ t.s3.support.card ≤ 12 ∧ t.m4a.support.card ≤ 3 ∧
        t.m4.support.card ≤ 3 ∧ t.s4.support.card ≤ 15) ∧
      (t.m3.totalDegree ≤ 3 ∧ t.s3.totalDegree ≤ 3 ∧ t.m4a.totalDegree ≤ 2 ∧
        t.m4.totalDegree ≤ 3 ∧ t.s4.totalDegree ≤ 3) := hcd_pair hab.symm hbc.symm cs2 ds2
  have cm5a : t.m5a.support.card ≤ 3 :=
    card_support_embEx_mul_le emb hbc.symm (card_support_embT_le emb a b)
  have cm5 : t.m5.support.card ≤ 3 := card_support_embEx_mul_le emb hac.symm cm5a
  have cs7 : t.s7.support.card ≤ 4 := by
    rw [hs7_eq]; dsimp only [embS3]
    have h4 := card_support_sub4_le (1 : MvPolynomial W R) (embEx emb a b * embEx emb a c)
      (embEx emb b a * embEx emb b c) (embEx emb c a * embEx emb c b) 0
    have := card_support_one_le_one (W := W) (R := R)
    have := h2c hab hac; have := h2c hab.symm hbc; have := h2c hac.symm hbc.symm
    simp only [sub_zero, support_zero, Finset.card_empty] at h4; omega
  have ck1 : t.k1.support.card ≤ 1 := card_support_embCyc_le emb hab hbc hac.symm
  have ck2 : t.k2.support.card ≤ 1 := card_support_embCyc_le emb hac hbc.symm hab.symm
  have cs6 : t.s6.support.card ≤ 5 := by
    rw [show t.s6 = t.s7 - t.k2 by simp only [t, mkEmbS3Ctx]; ring]
    have := card_support_sub_le t.s7 t.k2; omega
  have cs5 : t.s5.support.card ≤ 6 := by
    rw [show t.s5 = t.s6 - t.k1 by simp only [t, mkEmbS3Ctx]; ring]
    have := card_support_sub_le t.s6 t.k1; omega
  have dm5a : t.m5a.totalDegree ≤ 2 :=
    totalDegree_embEx_mul_le emb hbc.symm (totalDegree_embT_le emb a b)
  have dm5 : t.m5.totalDegree ≤ 3 := totalDegree_embEx_mul_le emb hac.symm dm5a
  have ds5 : t.s5.totalDegree ≤ 3 := (totalDegree_add t.s4 t.m5).trans (by omega)
  have dk1 : t.k1.totalDegree ≤ 3 := totalDegree_embCyc_le emb a b c
  have ds6 : t.s6.totalDegree ≤ 3 := (totalDegree_add t.s5 t.k1).trans (by omega)
  have dk2 : t.k2.totalDegree ≤ 3 := totalDegree_embCyc_le emb a c b
  have ds7 : t.s7.totalDegree ≤ 3 := (totalDegree_add t.s6 t.k2).trans (by omega)
  constructor
  · simp only [PC.size_cons]; linarith
  · have h3 : 3 ≤ max (PC.degree ls) 3 := le_max_right _ _
    exact pc_degree_cons_le (ds7.trans h3) (pc_degree_cons_le (dk2.trans h3)
      (pc_degree_cons_le (ds6.trans h3) (pc_degree_cons_le (dk1.trans h3)
      (pc_degree_cons_le (ds5.trans h3) (pc_degree_cons_le (dm5.trans h3)
      (pc_degree_cons_le (dm5a.trans (by omega)) (pc_degree_cons_le (ds4.trans h3)
      (pc_degree_cons_le (dm4.trans h3) (pc_degree_cons_le (dm4a.trans (by omega))
      (pc_degree_cons_le (ds3.trans h3) (pc_degree_cons_le (dm3.trans h3)
      (pc_degree_cons_le (ds2.trans h3) (pc_degree_cons_le (dm2.trans h3)
      (pc_degree_cons_le (dm2a.trans (by omega)) (pc_degree_cons_le (ds1.trans h3)
      (pc_degree_cons_le (dm1.trans h3) (pc_degree_cons_le (du0.trans h3)
      (le_max_left _ _))))))))))))))))))

/-- **Shared primitive `DeriveS3`:** derives `embS3 emb a b c` in 18 lines, degree `≤ 3`, and
monomial size `≤ 86`. -/
theorem extend_embS3 {F ls : List (MvPolynomial W R)} (hls : PC.IsProof F ls)
    (emb : Literal (OrderedPair n) → W) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht_ab : embT (R := R) emb a b ∈ ls)
    (ht_ac : embT (R := R) emb a c ∈ ls)
    (ht_bc : embT (R := R) emb b c ∈ ls)
    (hc1 : embCyc (R := R) emb a b c ∈ F)
    (hc2 : embCyc (R := R) emb a c b ∈ F) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof F ls' ∧ embS3 (R := R) emb a b c ∈ ls' ∧
      ls'.length = ls.length + 18 ∧
      PC.size ls' ≤ PC.size ls + 86 ∧
      PC.degree ls' ≤ max (PC.degree ls) 3 := by
  have ⟨hsz, hdg⟩ := embS3Push_size_and_deg (R := R) emb hab hac hbc ls
  have hmem : embS3 (R := R) emb a b c ∈ (mkEmbS3Ctx (R := R) emb a b c).push ls := by
    dsimp only [EmbS3Ctx.push]
    exact List.mem_cons.mpr (Or.inl (by simp only [mkEmbS3Ctx, embT, embCyc, embS3]; ring))
  exact ⟨(mkEmbS3Ctx (R := R) emb a b c).push ls, fun y hy => by simp [EmbS3Ctx.push, hy],
    embS3Push_isProof hls emb hab hac hbc ht_ab ht_ac ht_bc hc1 hc2, hmem,
    by simp [EmbS3Ctx.push], hsz, hdg⟩

/-- Shared final cancellation step: given `1 - (rem.map f).sum ∈ ls_c` where each `f i ∈ F` is a
single-monomial axiom of degree `≤ d`, derives `1` in `2 * rem.length` lines and size
`≤ rem.length * (rem.length + 2)`. -/
theorem extend_cancel_sum {α : Type*} {F : List (MvPolynomial W R)} {d : ℕ}
    (f : α → MvPolynomial W R) (hf_mem : ∀ a, f a ∈ F)
    (hf_card : ∀ a, (f a).support.card ≤ 1) (hf_deg : ∀ a, (f a).totalDegree ≤ d)
    (rem : List α) {ls_c : List (MvPolynomial W R)} (hpf_c : PC.IsProof F ls_c)
    (hm_c : (1 - (rem.map f).sum) ∈ ls_c) :
    ∃ ls', ls_c ⊆ ls' ∧ PC.IsProof F ls' ∧ (1 : MvPolynomial W R) ∈ ls' ∧
      ls'.length = ls_c.length + 2 * rem.length ∧
      PC.size ls' ≤ PC.size ls_c + rem.length * (rem.length + 2) ∧
      PC.degree ls' ≤ max (PC.degree ls_c) d := by
  induction rem generalizing ls_c with
  | nil =>
    exact ⟨ls_c, List.Subset.refl _, hpf_c, by simpa using hm_c, by simp, by simp, by omega⟩
  | cons a rem ih =>
    let nxt := (1 - ((a :: rem).map f).sum) + f a
    have hnxt_eq : nxt = 1 - (rem.map f).sum := by
      simp only [nxt, List.map_cons, List.sum_cons]; ring
    have p1 : PC.IsProof F (f a :: ls_c) := hpf_c.mem (hf_mem a)
    have p2 : PC.IsProof F (nxt :: f a :: ls_c) :=
      isProof_add_cons p1 (List.mem_cons_of_mem _ hm_c) List.mem_cons_self
    have hsum_c : ((rem.map f).sum).support.card ≤ rem.length := by
      simpa only [one_mul] using card_support_listMap_sum_le f 1 rem fun b _ => hf_card b
    have cnxt : nxt.support.card ≤ rem.length + 1 := by
      rw [hnxt_eq]
      have := card_support_sub_le (1 : MvPolynomial W R) (rem.map f).sum
      have := card_support_one_le_one (W := W) (R := R)
      omega
    have hsum_d : ((rem.map f).sum).totalDegree ≤ d :=
      totalDegree_listMap_sum_le f d rem fun b _ => hf_deg b
    have dnxt : nxt.totalDegree ≤ d := by
      rw [hnxt_eq]
      have := totalDegree_sub (1 : MvPolynomial W R) (rem.map f).sum
      have : (1 : MvPolynomial W R).totalDegree = 0 := totalDegree_one
      omega
    obtain ⟨ls', hsub', hpf', h1', hlen', hs', hd'⟩ := ih p2 (hnxt_eq ▸ List.mem_cons_self)
    refine ⟨ls', List.Subset.trans (fun y hy => by simp [hy]) hsub', hpf', h1', ?_, ?_, ?_⟩
    · simp only [List.length_cons] at hlen' ⊢; omega
    · simp only [PC.size_cons, List.length_cons] at hs' ⊢
      have := hf_card a; nlinarith
    · simp only [PC.degree_cons] at hd' ⊢; have := hf_deg a; omega

theorem sum_weighted_sq_le (n : ℕ) :
    12 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k ^ 2) ≤ n * (n + 1) ^ 2 * (n + 2) := by
  have hfull : ∀ m : ℕ,
      12 * (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2) = m * (m + 1) ^ 2 * (m + 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsq : 6 * (∑ k ∈ Finset.range (m + 2), k ^ 2) = (m + 1) * (m + 2) * (2 * m + 3) := by
        clear ih
        induction m with
        | zero => decide
        | succ r ihr => rw [Finset.sum_range_succ, mul_add, ihr]; ring
      have hstep : (∑ k ∈ Finset.range (m + 2), (m + 2 - k) * k ^ 2) =
          (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2) +
            ∑ k ∈ Finset.range (m + 2), k ^ 2 := by
        rw [Finset.sum_range_succ (f := fun k => (m + 2 - k) * k ^ 2),
          Finset.sum_range_succ (f := fun k => k ^ 2)]
        have heq : ∑ k ∈ Finset.range (m + 1), (m + 2 - k) * k ^ 2 =
            (∑ k ∈ Finset.range (m + 1), (m + 1 - k) * k ^ 2) +
              ∑ k ∈ Finset.range (m + 1), k ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show m + 2 - k = (m + 1 - k) + 1 by omega, add_mul, one_mul]
        rw [heq, show m + 2 - (m + 1) = 1 by omega, one_mul]; ring
      rw [hstep, mul_add, ih,
        show 12 * ∑ k ∈ Finset.range (m + 2), k ^ 2 =
          2 * (6 * ∑ k ∈ Finset.range (m + 2), k ^ 2) by ring, hsq]
      ring
  have hsub : Finset.Ico 4 (n + 1) ⊆ Finset.range (n + 1) := fun k hk =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  calc 12 * (∑ k ∈ Finset.Ico 4 (n + 1), (n + 1 - k) * k ^ 2)
      ≤ 12 * (∑ k ∈ Finset.range (n + 1), (n + 1 - k) * k ^ 2) :=
        Nat.mul_le_mul_left 12 (Finset.sum_le_sum_of_subset hsub)
    _ = n * (n + 1) ^ 2 * (n + 2) := hfull n

end SharedPrimitives

end PC.BlockExclusion

/-! ### 3. Exact Degree `n - 1` & Size `≤ 3 * n ^ 4` on `CNF.lopCondensed n` -/

section LOPUpperBound

open PC.BlockExclusion

variable {n : ℕ} {R : Type*} [CommRing R]

private noncomputable def lopNoBool (n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (Literal (OrderedPair n)) R) :=
  (CNF.lopCondensed n).map (fun c => c.toPCRPoly R) ++
    Finset.univ.toList.map (PCR.complementAxiom (R := R))

private theorem lopNoBool_subset_toPCRPolys :
    lopNoBool n R ⊆ (CNF.lopCondensed n).toPCRPolys R := by
  intro p hp
  simp only [lopNoBool, List.mem_append] at hp
  simp only [CNF.toPCRPolys, PCR.axioms, List.mem_append]
  rcases hp with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)

private theorem embT_id_mem_lopNoBool {i j : Fin n} (hij : i ≠ j) :
    embT (R := R) id i j ∈ lopNoBool n R := by
  have hlt_mem : ∀ {p q : Fin n} (hpq : p < q), embT (R := R) id p q ∈ lopNoBool n R := by
    intro p q hpq
    have heq : embT (R := R) id p q = PCR.complementAxiom ⟨p, q, hpq⟩ := by
      simp [embT, embEx, hpq.ne, hpq.ne', lopEdgeLit, hpq, not_lt.mpr hpq.le, PCR.complementAxiom]
    rw [heq]
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hlt_mem hlt
  · rw [embT_comm]; exact hlt_mem hlt

private theorem toPCRPoly_lopCyc_eq {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (lopCycClause a b c hab hbc hca).toPCRPoly R = embCyc id a b c := by
  have hnd : (lopCycClause a b c hab hbc hca).Nodup :=
    List.Nodup.of_map Prod.fst (lopCycClause_vars_nodup hab hbc hca)
  rw [Clause.toPCRPoly_eq_prod, List.prod_toFinset _ hnd]
  simp only [lopCycClause, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    lopEdgeLit_negate, embCyc, embEx, hab, hbc, hca, ↓reduceDIte, id]
  ring

private theorem embCyc_id_mem_lopNoBool {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    embCyc (R := R) id a b c ∈ lopNoBool n R :=
  embCyc_mem_of_ord id (fun hpq hqr => ⟨by
      rw [← toPCRPoly_lopCyc_eq hpq.ne hqr.ne (hpq.trans hqr).ne']
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨_, mem_lopCondensed_iff.mpr (Or.inr ⟨_, _, _, hpq, hqr, Or.inl rfl⟩), rfl⟩),
    by
      rw [← toPCRPoly_lopCyc_eq (hpq.trans hqr).ne hqr.ne' hpq.ne']
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨_, mem_lopCondensed_iff.mpr (Or.inr ⟨_, _, _, hpq, hqr, Or.inr rfl⟩), rfl⟩)⟩)
    hab hbc hca

private noncomputable def nominU (U : Finset (Fin n)) (i : Fin n) :
    MvPolynomial (Literal (OrderedPair n)) R :=
  ∏ j ∈ U.erase i, embEx id i j

private noncomputable def SU (U : Finset (Fin n)) :
    MvPolynomial (Literal (OrderedPair n)) R :=
  1 - ∑ i ∈ U, nominU U i

private theorem listProd_embEx_eq_listProd_X {i : Fin n} (xs : List (Fin n))
    (hne : ∀ j ∈ xs, j ≠ i) :
    (xs.map fun j => embEx (R := R) id i j).prod =
      ((xs.pmap (fun j hj => lopEdgeLit i j hj) (fun j hj => (hne j hj).symm)).map X).prod := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    simp only [List.map_cons, List.prod_cons, List.pmap]
    rw [embEx_eq_X id (hne j List.mem_cons_self).symm,
      ih fun x hx => hne x (List.mem_cons_of_mem _ hx)]
    rfl

private theorem card_support_nominU_le (U : Finset (Fin n)) (i : Fin n) :
    (nominU (R := R) U i).support.card ≤ 1 := by
  have heq : nominU (R := R) U i =
      (((U.erase i).toList.pmap (fun j hj => lopEdgeLit i j hj)
        (fun _ hj => (Finset.ne_of_mem_erase (Finset.mem_toList.mp hj)).symm)).map X).prod := by
    conv_lhs =>
      rw [nominU, ← Finset.toList_toFinset (U.erase i),
        List.prod_toFinset (fun j => embEx (R := R) id i j) (U.erase i).nodup_toList]
    exact listProd_embEx_eq_listProd_X (U.erase i).toList fun _ hj =>
      Finset.ne_of_mem_erase (Finset.mem_toList.mp hj)
  rw [heq]; exact card_support_listProd_X_le_one _

private theorem totalDegree_nominU_le (U : Finset (Fin n)) (i : Fin n) :
    (nominU (R := R) U i).totalDegree ≤ (U.erase i).card := by
  calc (nominU (R := R) U i).totalDegree
      ≤ ∑ j ∈ U.erase i, (embEx (R := R) id i j).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _ ∈ U.erase i, 1 := Finset.sum_le_sum fun j _ => totalDegree_embEx_le id i j
    _ = (U.erase i).card := by simp

private theorem card_support_SU_le (U : Finset (Fin n)) :
    (SU (R := R) U).support.card ≤ U.card + 1 := by
  dsimp only [SU]
  have h1 := card_support_sub_le (1 : MvPolynomial _ R) (∑ i ∈ U, nominU U i)
  have h2 : (∑ i ∈ U, nominU (R := R) U i).support.card ≤ U.card := by
    calc (∑ i ∈ U, nominU (R := R) U i).support.card
        ≤ ∑ i ∈ U, (nominU (R := R) U i).support.card := card_support_finsetSum_le _ _
      _ ≤ ∑ _ ∈ U, 1 := Finset.sum_le_sum fun i _ => card_support_nominU_le U i
      _ = U.card := by simp
  have h3 := card_support_one_le_one (W := Literal (OrderedPair n)) (R := R)
  omega

private theorem totalDegree_SU_le (U : Finset (Fin n)) :
    (SU (R := R) U).totalDegree ≤ U.card - 1 := by
  dsimp only [SU]
  have h1 := totalDegree_sub (1 : MvPolynomial _ R) (∑ i ∈ U, nominU U i)
  have h2 : (∑ i ∈ U, nominU (R := R) U i).totalDegree ≤ U.card - 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi =>
      (totalDegree_nominU_le U i).trans (by rw [Finset.card_erase_of_mem hi]))
  have h3 : (1 : MvPolynomial (Literal (OrderedPair n)) R).totalDegree = 0 := totalDegree_one
  omega

private theorem nominU_univ_mem_lopNoBool (i : Fin n) :
    nominU (R := R) Finset.univ i ∈ lopNoBool n R := by
  have heq : (lopNominClause n i).toPCRPoly R = nominU Finset.univ i := by
    have hnd : (lopNominClause n i).Nodup :=
      List.Nodup.of_map Prod.fst (lopNominClause_vars_nodup n i)
    rw [Clause.toPCRPoly_eq_prod, List.prod_toFinset _ hnd, nominU]
    have hfin : ((List.finRange n).filter (· != i)).toFinset = Finset.univ.erase i := by ext j; simp
    rw [← hfin, List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
    unfold lopNominClause
    have hgen : ∀ (xs : List (Fin n)) (hne : ∀ j ∈ xs, j ≠ i),
        ((xs.pmap (fun j hj => lopEdgeLit j i hj) hne).map
          fun l => (X l.negate : MvPolynomial _ R)).prod =
        (xs.map fun j => embEx (R := R) id i j).prod := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons j xs ih =>
        intro hne
        simp only [List.pmap, List.map_cons, List.prod_cons, lopEdgeLit_negate]
        rw [embEx_eq_X id (hne j List.mem_cons_self).symm,
          ih fun x hx => hne x (List.mem_cons_of_mem _ hx)]
        rfl
    exact hgen _ _
  rw [← heq]
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨_, mem_lopCondensed_iff.mpr (Or.inl ⟨i, rfl⟩), rfl⟩)

private noncomputable def suState (U Wu Wv : Finset (Fin n)) (u v : Fin n)
    (done rem : List (Fin n)) : MvPolynomial (Literal (OrderedPair n)) R :=
  1 - nominU U u - nominU U v - (done.map (nominU U)).sum -
    (rem.map fun x => embEx id u v * nominU Wu x + embEx id v u * nominU Wv x).sum

private theorem card_support_suState_le {U Wu Wv : Finset (Fin n)} {u v : Fin n} (huv : u ≠ v)
    (done rem : List (Fin n)) :
    (suState (R := R) U Wu Wv u v done rem).support.card ≤ 3 + done.length + 2 * rem.length := by
  have h4 := card_support_sub4_le (1 : MvPolynomial _ R) (nominU U u) (nominU U v)
    (done.map (nominU U)).sum
    (rem.map fun y => embEx id u v * nominU Wu y + embEx id v u * nominU Wv y).sum
  have := card_support_one_le_one (W := Literal (OrderedPair n)) (R := R)
  have := card_support_nominU_le (R := R) U u
  have := card_support_nominU_le (R := R) U v
  have hcd : ((done.map (nominU (R := R) U)).sum).support.card ≤ done.length := by
    simpa only [one_mul] using
      card_support_listMap_sum_le (nominU (R := R) U) 1 done fun z _ => card_support_nominU_le U z
  have hcr : ((rem.map fun y =>
      embEx (R := R) id u v * nominU Wu y + embEx id v u * nominU Wv y).sum).support.card ≤
      2 * rem.length :=
    card_support_listMap_sum_le _ 2 rem fun y _ => by
      have := card_support_add_le (embEx (R := R) id u v * nominU Wu y)
        (embEx id v u * nominU Wv y)
      have : (embEx (R := R) id u v * nominU Wu y).support.card ≤ 1 := by
        rw [embEx_eq_X id huv]
        exact (card_support_X_mul_le _ _).trans (card_support_nominU_le Wu y)
      have : (embEx (R := R) id v u * nominU Wv y).support.card ≤ 1 := by
        rw [embEx_eq_X id huv.symm]
        exact (card_support_X_mul_le _ _).trans (card_support_nominU_le Wv y)
      omega
  exact h4.trans (by omega)

private theorem totalDegree_suState_le {k : ℕ} (hk2 : 2 ≤ k) {U Wu Wv : Finset (Fin n)}
    {u v : Fin n}
    (huv : u ≠ v) (hU_c : U.card = k) (hWu_c : Wu.card = k - 1) (hWv_c : Wv.card = k - 1)
    (huU : u ∈ U) (hvU : v ∈ U) (done rem : List (Fin n))
    (hdone : ∀ z ∈ done, z ∈ U) (hrem : ∀ y ∈ rem, y ∈ Wu ∧ y ∈ Wv) :
    (suState (R := R) U Wu Wv u v done rem).totalDegree ≤ k - 1 :=
  totalDegree_sub4_le _ _ _ _ _ (k - 1) (by rw [totalDegree_one]; omega)
    ((totalDegree_nominU_le (R := R) U u).trans (by rw [Finset.card_erase_of_mem huU, hU_c]))
    ((totalDegree_nominU_le (R := R) U v).trans (by rw [Finset.card_erase_of_mem hvU, hU_c]))
    (totalDegree_listMap_sum_le (nominU (R := R) U) (k - 1) done fun z hz =>
      (totalDegree_nominU_le (R := R) U z).trans
        (by rw [Finset.card_erase_of_mem (hdone z hz), hU_c]))
    (totalDegree_listMap_sum_le _ (k - 1) rem fun y hy => by
      obtain ⟨hyWu, hyWv⟩ := hrem y hy
      have h1 : (embEx (R := R) id u v * nominU Wu y).totalDegree ≤ k - 1 := by
        rw [embEx_eq_X id huv]
        have := (totalDegree_nominU_le (R := R) Wu y).trans
          (by rw [Finset.card_erase_of_mem hyWu, hWu_c])
        exact (totalDegree_X_mul_le _ _).trans (by omega)
      have h2 : (embEx (R := R) id v u * nominU Wv y).totalDegree ≤ k - 1 := by
        rw [embEx_eq_X id huv.symm]
        have := (totalDegree_nominU_le (R := R) Wv y).trans
          (by rw [Finset.card_erase_of_mem hyWv, hWv_c])
        exact (totalDegree_X_mul_le _ _).trans (by omega)
      exact (totalDegree_add _ _).trans (by omega))

/-- Helper: support size and degree bounds for `embEx id u v * SU W`. -/
private theorem card_and_deg_embEx_mul_SU {u v : Fin n} (huv : u ≠ v)
    {W : Finset (Fin n)} {k : ℕ} (hWk : W.card = k - 1) (hk : 2 ≤ k) :
    (embEx (R := R) id u v * SU W).support.card ≤ k ∧
    (embEx (R := R) id u v * SU W).totalDegree ≤ k - 1 := by
  rw [embEx_eq_X id huv]
  exact ⟨(card_support_X_mul_le _ _).trans ((card_support_SU_le W).trans (by omega)),
    (totalDegree_X_mul_le _ _).trans (by have := totalDegree_SU_le (R := R) W; omega)⟩

/-- Helper: peeling loop over `A` inside `extend_SU_step`. -/
private theorem extend_SU_peel {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n) {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls) :
    let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k - 2
    let u : Fin n := ⟨k - 2, by omega⟩
    let Wu := lopPrefixSet n (k - 1) u
    let Wv := lopPrefixSet n (k - 1) a
    let U := lopPrefixSet n k a
    ∀ (rem done : List (Fin n)) (ls₀ : List (MvPolynomial (Literal (OrderedPair n)) R)),
      (∀ x ∈ rem, x ∈ A) → (∀ x ∈ done, x ∈ A) →
      rem.length + done.length = k - 2 →
      ls ⊆ ls₀ → PC.IsProof (lopNoBool n R) ls₀ →
      suState U Wu Wv u a done rem ∈ ls₀ →
      ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof (lopNoBool n R) ls' ∧
        suState U Wu Wv u a (rem.reverse ++ done) [] ∈ ls' ∧
        PC.size ls' ≤ PC.size ls₀ + rem.length * (5 * k + 28) ∧
        PC.degree ls' ≤ max (PC.degree ls₀) (k - 1) := by
  intro A u Wu Wv U
  obtain ⟨huv, huA, hvA, hWu_eq, hWv_eq, hU_eq, hA_card⟩ :=
    lopPrefixSet_step_decomp hk4 (u := u) rfl ha
  have hWu_card : Wu.card = k - 1 := card_lopPrefixSet (by omega) (by dsimp only [u]; omega)
  have hWv_card : Wv.card = k - 1 := card_lopPrefixSet (by omega) (by omega)
  have hU_card : U.card = k := card_lopPrefixSet (by omega) ha
  have huU : u ∈ U := by dsimp only [U]; rw [hU_eq]; simp
  have hvU : a ∈ U := by dsimp only [U]; rw [hU_eq]; simp
  intro rem; induction rem with
  | nil =>
    intro done ls₀ _ _ _ _ hpf₀ hm₀
    exact ⟨ls₀, List.Subset.refl _, hpf₀, by simpa using hm₀, by simp, by simp⟩
  | cons x rem ih =>
    intro done ls₀ hrem hdone hlen hsub₀ hpf₀ hm₀
    have hxA : x ∈ A := hrem x List.mem_cons_self
    have hxu : x ≠ u := fun h => huA (h ▸ hxA)
    have hxv : x ≠ a := fun h => hvA (h ▸ hxA)
    have hu' : u ∉ A.erase x := fun h => huA (Finset.mem_of_mem_erase h)
    have hv' : a ∉ A.erase x := fun h => hvA (Finset.mem_of_mem_erase h)
    obtain ⟨ls₁, hsub₁, hpf₁, hQm₁, _, hs₁, hd₁⟩ := extend_embQ hpf₀ id hxu hxv huv
      (hsub₀ (ht u a huv)) (hsub₀ (ht x a hxv)) (hsub₀ (ht x u hxu))
      (embCyc_id_mem_lopNoBool hxu huv hxv.symm)
      (embCyc_id_mem_lopNoBool hxv huv.symm hxu.symm)
    let xlits : List (Literal (OrderedPair n)) :=
      (A.erase x).toList.pmap (fun y hy => lopEdgeLit x y hy)
        (fun _ hy => (Finset.ne_of_mem_erase (Finset.mem_toList.mp hy)).symm)
    have hxlits_len : xlits.length = k - 3 := by
      simp only [xlits, List.length_pmap, Finset.length_toList, Finset.card_erase_of_mem hxA]
      dsimp only [A]; rw [show _ = k - 2 from hA_card]; omega
    have hxlits_prod : (xlits.map (X (R := R))).prod = nominU A x := by
      rw [nominU, ← Finset.toList_toFinset (A.erase x),
        List.prod_toFinset (fun j => embEx (R := R) id x j) (A.erase x).nodup_toList]
      exact (listProd_embEx_eq_listProd_X (A.erase x).toList fun _ hy =>
        Finset.ne_of_mem_erase (Finset.mem_toList.mp hy)).symm
    obtain ⟨ls₂, hsub₂, hpf₂, hm₂, _, hs₂, hd₂⟩ := extend_mulList hpf₁ hQm₁ xlits
    rw [hxlits_prod] at hm₂
    let nxt := suState (R := R) U Wu Wv u a (x :: done) rem
    have hnxt_eq : nxt = suState U Wu Wv u a done (x :: rem) + nominU A x * embQ id x u a := by
      have h1 : nominU (R := R) Wu x = embEx id x u * nominU A x := by
        dsimp only [Wu, A]
        rw [nominU, nominU, hWu_eq, Finset.erase_insert_of_ne hxu.symm, Finset.prod_insert hu']
      have h2 : nominU (R := R) Wv x = embEx id x a * nominU A x := by
        dsimp only [Wv, A]
        rw [nominU, nominU, hWv_eq, Finset.erase_insert_of_ne hxv.symm, Finset.prod_insert hv']
      have h3 : nominU (R := R) U x = embEx id x u * embEx id x a * nominU A x := by
        dsimp only [U, A]; rw [nominU, nominU, hU_eq, Finset.erase_insert_of_ne hxv.symm,
          Finset.erase_insert_of_ne hxu.symm,
          Finset.prod_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨huv.symm, hv'⟩),
          Finset.prod_insert hu']; ring
      dsimp only [nxt, suState, embQ]; simp only [List.map_cons, List.sum_cons]
      rw [h1, h2, h3]; ring
    have hpf₃ : PC.IsProof (lopNoBool n R) (nxt :: ls₂) := by
      rw [hnxt_eq]; exact isProof_add_cons hpf₂ (hsub₂ (hsub₁ hm₀)) hm₂
    have hnxt_c : nxt.support.card ≤ 2 * k - 1 := by
      have h1 := card_support_suState_le (R := R) (U := U) (Wu := Wu) (Wv := Wv) huv (x :: done) rem
      dsimp only [nxt]; simp only [List.length_cons] at hlen h1; omega
    have hnxt_d : nxt.totalDegree ≤ k - 1 :=
      totalDegree_suState_le (by omega) huv hU_card hWu_card hWv_card huU hvU (x :: done) rem
        (fun z hz => by
          dsimp only [U]; rw [hU_eq]; rcases List.mem_cons.mp hz with rfl | hz'
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxA)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hdone z hz')))
        (fun y hy => ⟨by dsimp only [Wu]; rw [hWu_eq]
                         exact Finset.mem_insert_of_mem (hrem y (List.mem_cons_of_mem _ hy)),
          by dsimp only [Wv]; rw [hWv_eq]
             exact Finset.mem_insert_of_mem (hrem y (List.mem_cons_of_mem _ hy))⟩)
    obtain ⟨hrem', hdone', hlen', hsub'⟩ := lopPeel_cons_hyps hrem hdone hlen hsub₀ hsub₁ hsub₂
    obtain ⟨ls_f, hsub_f, hpf_f, hm_f, hs_f, hd_f⟩ :=
      ih (x :: done) (nxt :: ls₂) hrem' hdone' hlen' hsub' hpf₃ List.mem_cons_self
    have hrev : (x :: rem).reverse ++ done = rem.reverse ++ (x :: done) := by simp
    refine ⟨ls_f, List.Subset.trans hsub₁ (List.Subset.trans hsub₂
      (List.Subset.trans (List.subset_cons_self _ _) hsub_f)), hpf_f, hrev ▸ hm_f, ?_, ?_⟩
    · rw [PC.size_cons] at hs_f
      have hm2_le : xlits.length * (embQ (R := R) id x u a).support.card ≤ 3 * (k - 3) := by
        rw [hxlits_len, mul_comm]
        exact Nat.mul_le_mul_right _ (card_support_embQ_le id hxu hxv huv)
      simp only [List.length_cons, Nat.add_mul, one_mul]; omega
    · rw [PC.degree_cons] at hd_f
      have hQd := totalDegree_embQ_le (R := R) id x u a
      rw [hxlits_len] at hd₂; omega

/-- Inductive DAG step deriving `SU (lopPrefixSet n k a)` in degree `≤ k - 1` and size
`≤ 10 * k ^ 2`. -/
private theorem extend_SU_step {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n) {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (hls : PC.IsProof (lopNoBool n R) ls)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls)
    (hSu : SU (R := R) (lopPrefixSet n (k - 1) ⟨k - 2, by omega⟩) ∈ ls)
    (hSv : SU (R := R) (lopPrefixSet n (k - 1) a) ∈ ls) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof (lopNoBool n R) ls' ∧
      SU (R := R) (lopPrefixSet n k a) ∈ ls' ∧
      PC.size ls' ≤ PC.size ls + 10 * k ^ 2 ∧
      PC.degree ls' ≤ max (PC.degree ls) (k - 1) := by
  let A := lopPrefixA n k
  let u : Fin n := ⟨k - 2, by omega⟩; let v : Fin n := a
  let Wu := lopPrefixSet n (k - 1) u; let Wv := lopPrefixSet n (k - 1) v
  let U := lopPrefixSet n k a
  obtain ⟨huv, huA, hvA, hWu_eq, hWv_eq, hU_eq, hA_card⟩ :=
    lopPrefixSet_step_decomp hk4 (u := u) (a := v) rfl ha
  have hWu_card : Wu.card = k - 1 := card_lopPrefixSet (by omega) (by dsimp only [u]; omega)
  have hWv_card : Wv.card = k - 1 := card_lopPrefixSet (by omega) (by dsimp only [v]; omega)
  let l0 := -embT (R := R) id u v
  let l1 := embEx (R := R) id u v * SU Wu; let l2 := l0 + l1
  let l3 := embEx (R := R) id v u * SU Wv; let l4 := l2 + l3
  have p0 : PC.IsProof (lopNoBool n R) (l0 :: ls) := isProof_neg_cons hls (ht u v huv)
  have p1 : PC.IsProof (lopNoBool n R) (l1 :: l0 :: ls) := by
    dsimp only [l1]; rw [embEx_eq_X id huv]; exact p0.mulVar _ (List.mem_cons_of_mem _ hSu)
  have p2 : PC.IsProof (lopNoBool n R) (l2 :: l1 :: l0 :: ls) :=
    isProof_add_cons p1 (by simp) (by simp)
  have p3 : PC.IsProof (lopNoBool n R) (l3 :: l2 :: l1 :: l0 :: ls) := by
    dsimp only [l3]; rw [embEx_eq_X id huv.symm]
    exact p2.mulVar _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hSv)))
  have p4 : PC.IsProof (lopNoBool n R) (l4 :: l3 :: l2 :: l1 :: l0 :: ls) :=
    isProof_add_cons p3 (by simp) (by simp)
  have hnom_u : nominU (R := R) U u = embEx id u v * nominU Wu u := by
    dsimp only [U, Wu]; rw [nominU, nominU, hU_eq, hWu_eq, Finset.erase_insert_of_ne huv.symm,
      Finset.erase_insert huA, Finset.prod_insert hvA]
  have hnom_v : nominU (R := R) U v = embEx id v u * nominU Wv v := by
    dsimp only [U, Wv]; rw [nominU, nominU, hU_eq, hWv_eq,
      Finset.erase_insert (by simp [huv.symm, hvA]), Finset.erase_insert hvA,
      Finset.prod_insert huA]
  have hl4_state : l4 = suState U Wu Wv u v [] A.toList := by
    have hsu : ∑ x ∈ Wu, nominU (R := R) Wu x = nominU Wu u + ∑ x ∈ A, nominU Wu x := by
      dsimp only [Wu, A]; rw [hWu_eq, Finset.sum_insert huA]
    have hsv : ∑ x ∈ Wv, nominU (R := R) Wv x = nominU Wv v + ∑ x ∈ A, nominU Wv x := by
      dsimp only [Wv, A]; rw [hWv_eq, Finset.sum_insert hvA]
    dsimp only [l4, l2, l0, l1, l3, SU, embT, suState]
    simp only [List.map_nil, List.sum_nil, sub_zero]
    rw [← List.sum_toFinset _ A.nodup_toList, Finset.toList_toFinset, hsu, hsv, hnom_u, hnom_v]
    simp only [mul_sub, mul_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]; ring
  have cl0 : l0.support.card ≤ 3 := by
    dsimp only [l0]; rw [support_neg]; exact card_support_embT_le id u v
  obtain ⟨cl1, dl1⟩ : l1.support.card ≤ k ∧ l1.totalDegree ≤ k - 1 :=
    card_and_deg_embEx_mul_SU (R := R) huv hWu_card (by omega)
  obtain ⟨cl3, dl3⟩ : l3.support.card ≤ k ∧ l3.totalDegree ≤ k - 1 :=
    card_and_deg_embEx_mul_SU (R := R) huv.symm hWv_card (by omega)
  have cl2 : l2.support.card ≤ k + 3 := (card_support_add_le l0 l1).trans (by omega)
  have cl4 : l4.support.card ≤ 2 * k + 3 := (card_support_add_le l2 l3).trans (by omega)
  have dl0 : l0.totalDegree ≤ k - 1 := by
    dsimp only [l0]; rw [totalDegree_neg]; exact (totalDegree_embT_le id u v).trans (by omega)
  have dl2 : l2.totalDegree ≤ k - 1 := (totalDegree_add l0 l1).trans (by omega)
  have dl4 : l4.totalDegree ≤ k - 1 := (totalDegree_add l2 l3).trans (by omega)
  obtain ⟨ls_end, hsub_end, hpf_end, hm_end, hs_end, hd_end⟩ := extend_SU_peel hk4 hkn ha ht
    A.toList [] (l4 :: l3 :: l2 :: l1 :: l0 :: ls) (fun x hx => A.mem_toList.mp hx)
    (fun _ h => by cases h) (by simp only [Finset.length_toList, A, hA_card, List.length_nil,
      add_zero]) (fun y hy => by simp [hy]) p4 (hl4_state ▸ List.mem_cons_self)
  have hfin_eq : suState U Wu Wv u v (A.toList.reverse ++ []) [] = SU (R := R) U := by
    dsimp only [suState, SU]; simp only [List.append_nil, List.map_nil, List.sum_nil, sub_zero]
    rw [(List.nodup_reverse.mpr A.nodup_toList).sum_map_eq_sum_of_mem_iff (s := A) fun i => by simp]
    dsimp only [U, A]
    rw [hU_eq, Finset.sum_insert (by simp [huv.symm, hvA]), Finset.sum_insert huA]; ring
  refine ⟨ls_end, List.Subset.trans (fun y hy => by simp [hy]) hsub_end, hpf_end,
    hfin_eq ▸ hm_end, ?_, ?_⟩
  · simp only [PC.size_cons, Finset.length_toList, A, hA_card] at hs_end
    have hquad : (2 * k + 3) + k + (k + 3) + k + 3 + (k - 2) * (5 * k + 28) ≤ 10 * k ^ 2 := by
      have h1 : (k - 2) * (5 * k + 28) + 2 * (5 * k + 28) = k * (5 * k + 28) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      nlinarith
    omega
  · simp only [PC.degree_cons] at hd_end; omega

/-- Helper deriving base `k = 3` polynomials `SU (lopPrefixSet n 3 a)` for all `2 ≤ a < n`. -/
private theorem lop_pcr_step1 (hn : 4 ≤ n)
    {ls₀ : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (hpf₀ : PC.IsProof (lopNoBool n R) ls₀)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls₀) (hd₀ : PC.degree ls₀ ≤ 1) :
    ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (lopNoBool n R) ls₁ ∧
      (∀ a : Fin n, 2 ≤ a.val → SU (R := R) (lopPrefixSet n 3 a) ∈ ls₁) ∧
      PC.size ls₁ ≤ PC.size ls₀ + 86 * (n - 2) ∧ PC.degree ls₁ ≤ 3 := by
  let as3 : List (Fin n) := (List.finRange n).filter fun a => decide (2 ≤ a.val)
  suffices ∀ (xs : List (Fin n)), (∀ a ∈ xs, 2 ≤ a.val) →
      ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (lopNoBool n R) ls₁ ∧
        (∀ a ∈ xs, SU (R := R) (lopPrefixSet n 3 a) ∈ ls₁) ∧
        PC.size ls₁ ≤ PC.size ls₀ + 86 * xs.length ∧ PC.degree ls₁ ≤ 3 by
    obtain ⟨ls₁, hsub₁, hpf₁, hm₁, hs₁, hd₁⟩ := this as3
      (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
    rw [length_filter_ge_finRange n 2 (by omega)] at hs₁
    exact ⟨ls₁, hsub₁, hpf₁, fun a ha => hm₁ a (by simp [as3, ha]), hs₁, hd₁⟩
  intro xs; induction xs with
  | nil =>
    intro _; exact ⟨ls₀, List.Subset.refl _, hpf₀, (fun _ h => by cases h), by simp, by omega⟩
  | cons a xs ih =>
    intro hxs
    obtain ⟨ls_a, hsub_a, hpf_a, hm_a, hs_a, hd_a⟩ :=
      ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
    have ha2 : 2 ≤ a.val := hxs a List.mem_cons_self
    let z0 : Fin n := ⟨0, by omega⟩; let z1 : Fin n := ⟨1, by omega⟩
    obtain ⟨h01, h0a, h1a⟩ := lopThree_ne (by omega : 3 ≤ n) ha2
    change z0 ≠ z1 at h01; change z0 ≠ a at h0a; change z1 ≠ a at h1a
    obtain ⟨ls_b, hsub_b, hpf_b, hm_b, _, hs_b, hd_b⟩ := extend_embS3 hpf_a id h01 h0a h1a
      (hsub_a (ht₀ z0 z1 h01)) (hsub_a (ht₀ z0 a h0a)) (hsub_a (ht₀ z1 a h1a))
      (embCyc_id_mem_lopNoBool h01 h1a h0a.symm) (embCyc_id_mem_lopNoBool h0a h1a.symm h01.symm)
    have hS3_eq : embS3 (R := R) id z0 z1 a = SU (lopPrefixSet n 3 a) := by
      have hU3 : lopPrefixSet n 3 a = {z0, z1, a} := lopPrefixSet_three (by omega) a
      rw [hU3, SU, Finset.sum_insert (by simp [h01, h0a]), Finset.sum_pair h1a]
      have he0 : ({z0, z1, a} : Finset (Fin n)).erase z0 = {z1, a} :=
        Finset.erase_insert (by simp [h01, h0a])
      simp only [nominU, he0, erase_triple_mid h01 h1a, erase_triple_last h0a h1a,
        Finset.prod_pair h1a, Finset.prod_pair h0a, Finset.prod_pair h01, embS3]; ring
    refine ⟨ls_b, List.Subset.trans hsub_a hsub_b, hpf_b, fun b hb => by
      rcases List.mem_cons.mp hb with rfl | hb'; exacts [hS3_eq ▸ hm_b, hsub_b (hm_a b hb')],
      by simp only [List.length_cons]; omega, by omega⟩

/-- Helper inductively deriving `SU (lopPrefixSet n (m + 3) a)` along the subset DAG. -/
private theorem lop_pcr_step2
    {ls₀ ls₁ : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (hsub₁ : ls₀ ⊆ ls₁) (hpf₁ : PC.IsProof (lopNoBool n R) ls₁)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls₀)
    (hS1 : ∀ a : Fin n, 2 ≤ a.val → SU (R := R) (lopPrefixSet n 3 a) ∈ ls₁)
    (hd₁ : PC.degree ls₁ ≤ 3) :
    ∀ m : ℕ, m + 3 ≤ n →
      ∃ ls₂, ls₁ ⊆ ls₂ ∧ PC.IsProof (lopNoBool n R) ls₂ ∧
        (∀ a : Fin n, m + 2 ≤ a.val → SU (R := R) (lopPrefixSet n (m + 3) a) ∈ ls₂) ∧
        PC.size ls₂ ≤ PC.size ls₁ +
          10 * (∑ k ∈ Finset.Ico 4 (m + 4), (n + 1 - k) * k ^ 2) ∧
        PC.degree ls₂ ≤ max 3 (m + 2) := by
  intro m; induction m with
  | zero => intro _; exact ⟨ls₁, List.Subset.refl _, hpf₁, fun a ha => hS1 a ha, by simp, by omega⟩
  | succ m ihm =>
    intro hmn
    obtain ⟨ls_p, hsub_p, hpf_p, hSp, hs_p, hd_p⟩ := ihm (by omega)
    let k := m + 4
    let asK : List (Fin n) := (List.finRange n).filter fun a => decide (k - 1 ≤ a.val)
    have hlayer : ∀ (xs : List (Fin n)), (∀ a ∈ xs, k - 1 ≤ a.val) →
        ∃ ls', ls_p ⊆ ls' ∧ PC.IsProof (lopNoBool n R) ls' ∧
          (∀ a ∈ xs, SU (R := R) (lopPrefixSet n k a) ∈ ls') ∧
          PC.size ls' ≤ PC.size ls_p + xs.length * (10 * k ^ 2) ∧
          PC.degree ls' ≤ max (PC.degree ls_p) (k - 1) := by
      intro xs; induction xs with
      | nil =>
        intro _; exact ⟨ls_p, List.Subset.refl _, hpf_p, (fun _ h => by cases h), by simp, by omega⟩
      | cons a xs ihx =>
        intro hxs
        obtain ⟨ls_a, hsub_a, hpf_a, hm_a, hs_a, hd_a⟩ :=
          ihx (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
        have haK : k - 1 ≤ a.val := hxs a List.mem_cons_self
        obtain ⟨ls_b, hsub_b, hpf_b, hm_b, hs_b, hd_b⟩ := extend_SU_step (k := k) (by omega)
          (by omega) haK hpf_a (fun i j hij => hsub_a (hsub_p (hsub₁ (ht₀ i j hij))))
          (hsub_a (hSp ⟨k - 2, by omega⟩ (by change m + 2 ≤ k - 2; dsimp only [k]; omega)))
          (hsub_a (hSp a (by dsimp only [k] at haK; omega)))
        refine ⟨ls_b, List.Subset.trans hsub_a hsub_b, hpf_b, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb'; exacts [hm_b, hsub_b (hm_a b hb')],
          by simp only [List.length_cons, Nat.add_mul, one_mul]; omega, by omega⟩
    obtain ⟨ls_n, hsub_n, hpf_n, hm_n, hs_n, hd_n⟩ := hlayer asK
      (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
    rw [length_filter_ge_finRange n (k - 1) (by omega),
      show n - (k - 1) = n + 1 - k by omega] at hs_n
    refine ⟨ls_n, List.Subset.trans hsub_p hsub_n, hpf_n,
      fun a ha => hm_n a (by simp [asK, k]; omega), ?_, ?_⟩
    · have hIco : Finset.Ico 4 (m + 1 + 4) = insert k (Finset.Ico 4 (m + 4)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, k]; omega
      rw [hIco, Finset.sum_insert (by simp [k]), mul_add]
      have hcomm : (n + 1 - k) * (10 * k ^ 2) = 10 * ((n + 1 - k) * k ^ 2) := by ring
      omega
    · dsimp only [k] at hd_n; omega

/-- **Exact `PCR.degree = n - 1` & polynomial size `≤ 3 * n ^ 4` (zero `boolAxiom`):**
for every `n ≥ 4` and every nontrivial commutative ring `R`, `CNF.lopCondensed n` has `PCR` degree
at least `n - 1` (even with all Boolean axioms), and admits an explicit zero-`boolAxiom` `PCR`
refutation achieving exact degree `n - 1` and monomial size at most `3 * n ^ 4`. -/
theorem CNF.lopCondensed_pcr_exact_deg_and_poly_size
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 4 ≤ n) :
    let F_full := (CNF.lopCondensed n).toPCRPolys R
    let F_nobool := (CNF.lopCondensed n).map (fun c => c.toPCRPoly R) ++
      Finset.univ.toList.map (PCR.complementAxiom (R := R))
    (∀ d, PC.RefutableInDegree F_full d → n - 1 ≤ d) ∧
    ∃ ls : List (MvPolynomial (Literal (OrderedPair n)) R),
      PC.IsProof F_nobool ls ∧ (1 : MvPolynomial (Literal (OrderedPair n)) R) ∈ ls ∧
      PC.degree ls = n - 1 ∧ PC.size ls ≤ 3 * n ^ 4 := by
  intro F_full F_nobool
  refine ⟨fun d hd => CNF.lopCondensed_pcr_degree_ge R hn hd, ?_⟩
  change ∃ ls, PC.IsProof (lopNoBool n R) ls ∧ 1 ∈ ls ∧ PC.degree ls = n - 1 ∧
    PC.size ls ≤ 3 * n ^ 4
  obtain ⟨ls₀, hpf₀, ht₀, _, hs₀, hd₀⟩ :=
    extend_load_embT (F := lopNoBool n R) id (fun _ _ hij => embT_id_mem_lopNoBool hij)
  obtain ⟨ls₁, hsub₁, hpf₁, hS1, hs₁, hd₁⟩ := lop_pcr_step1 hn hpf₀ ht₀ hd₀
  obtain ⟨ls₂, _, hpf₂, hS₂, hs₂, hd₂⟩ := lop_pcr_step2 hsub₁ hpf₁ ht₀ hS1 hd₁ (n - 3) (by omega)
  have hUn : lopPrefixSet n (n - 3 + 3) ⟨n - 1, by omega⟩ = Finset.univ := by
    ext i; simp only [lopPrefixSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun _ => trivial, fun _ => by omega⟩
  have hSn_list : SU (R := R) Finset.univ =
      1 - ((List.finRange n).map (nominU Finset.univ)).sum := by
    rw [SU, (List.nodup_finRange n).sum_map_eq_sum_of_mem_iff (s := Finset.univ) fun i => by simp]
  obtain ⟨ls_f, _, hpf_f, h1_f, _, hs_f, hd_f⟩ := extend_cancel_sum (d := n - 1)
    (nominU (R := R) Finset.univ) nominU_univ_mem_lopNoBool
    (fun i => card_support_nominU_le Finset.univ i)
    (fun i => (totalDegree_nominU_le Finset.univ i).trans
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]))
    (List.finRange n) hpf₂
    (hSn_list ▸ (hUn ▸ hS₂ ⟨n - 1, by omega⟩ (by change n - 3 + 2 ≤ n - 1; omega)))
  have hdeg_le : PC.degree ls_f ≤ n - 1 := by omega
  have hdeg_ge : n - 1 ≤ PC.degree ls_f :=
    CNF.lopCondensed_pcr_degree_ge R hn ⟨ls_f, hpf_f.mono lopNoBool_subset_toPCRPolys, h1_f, le_rfl⟩
  have hsize_le : PC.size ls_f ≤ 3 * n ^ 4 := by
    rw [List.length_finRange] at hs_f
    rw [show n - 3 + 4 = n + 1 by omega] at hs₂
    have hsum := sum_weighted_sq_le n
    have h12 : 12 * PC.size ls_f ≤ 12 * (3 * n ^ 4) := by
      have htot : 12 * (2 * n ^ 2 + 86 * (n - 2) + n * (n + 2)) +
          10 * (n * (n + 1) ^ 2 * (n + 2)) ≤ 12 * (3 * n ^ 4) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [show 4 + m - 2 = m + 2 by omega]
        have hpoly : 12 * (2 * (4 + m) ^ 2 + 86 * (m + 2) + (4 + m) * (4 + m + 2)) +
            10 * ((4 + m) * (4 + m + 1) ^ 2 * (4 + m + 2)) +
            (26 * m ^ 4 + 376 * m ^ 3 + 1930 * m ^ 2 + 2972 * m + 480) =
            12 * (3 * (4 + m) ^ 4) := by ring
        omega
      omega
    omega
  exact ⟨ls_f, hpf_f, h1_f, le_antisymm hdeg_le hdeg_ge, hsize_le⟩

/-- **Single-variable `PC` exact degree `= n - 1` on `CNF.lopCondensed n`:** projecting the `PCR`
refutation via `PC.RefutableInDegree.of_pcr` settles exact single-variable `PC` degree `n - 1` on
`(CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R` for all `n ≥ 4`. -/
theorem CNF.lopCondensed_pc_exact_deg
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 4 ≤ n) :
    (∀ d, PC.RefutableInDegree
      ((CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R) d → n - 1 ≤ d) ∧
    PC.RefutableInDegree
      ((CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R) (n - 1) := by
  refine ⟨fun d hd => CNF.lopCondensed_pc_degree_ge R hn hd, ?_⟩
  obtain ⟨_, ls, hpf, h1, hdeg, _⟩ := CNF.lopCondensed_pcr_exact_deg_and_poly_size R hn
  have hpcr : PC.RefutableInDegree ((CNF.lopCondensed n).toPCRPolys R) (n - 1) :=
    ⟨ls, hpf.mono lopNoBool_subset_toPCRPolys, h1, hdeg.le⟩
  have hlit_inj {x₁ y₁ x₂ y₂ : Fin n} (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂)
      (heq : lopEdgeLit x₁ y₁ h₁ = lopEdgeLit x₂ y₂ h₂) : x₁ = x₂ ∧ y₁ = y₂ := by
    unfold lopEdgeLit at heq
    split_ifs at heq <;> simp_all
  have hcyc_nodup {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
      (lopCycClause x y z hxy hyz hzx).Nodup := by
    simp only [lopCycClause, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hxy (hlit_inj _ _ h).2, fun h => hzx.symm (hlit_inj _ _ h).2⟩,
      fun h => hyz (hlit_inj _ _ h).2⟩
  have hcl_nodup : ∀ cl ∈ CNF.lopCondensed n, cl.Nodup := by
    intro cl hcl
    rcases mem_lopCondensed_iff.mp hcl with ⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, hcl'⟩
    · exact ((List.nodup_finRange n).filter _).pmap fun _ _ _ _ h => (hlit_inj _ _ h).1
    · rcases hcl' with rfl | rfl <;> exact hcyc_nodup _ _ _
  exact PC.RefutableInDegree.of_pcr hcl_nodup hpcr

/-- `CNF.lopCondensed n` is unsatisfiable for all `n ≥ 4` (soundness corollary). -/
theorem CNF.not_satisfiable_lopCondensed {n : ℕ} (hn : 4 ≤ n) :
    ¬ (CNF.lopCondensed n).Satisfiable := by
  obtain ⟨_, ls, hpf, h1, _, _⟩ := CNF.lopCondensed_pcr_exact_deg_and_poly_size ℤ hn
  exact CNF.not_satisfiable_of_pcr (hpf.mono lopNoBool_subset_toPCRPolys) h1

end LOPUpperBound

end Cslib.Logic.PL
