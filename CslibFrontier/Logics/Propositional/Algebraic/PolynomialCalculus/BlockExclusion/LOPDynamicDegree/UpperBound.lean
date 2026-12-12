/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.LowerBounds
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.Primitives
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.TotalDegree

/-!
# Exact Dynamic `PC`/`PCR` Degree and Polynomial-Size Refutations on `LOP_n`

This module constructs explicit zero-`boolAxiom` `PCR` refutations of `CNF.lopCondensed n` for
all `n ≥ 4` over every nontrivial commutative ring `R`, achieving simultaneous exact degree
`n - 1` and polynomial monomial size `≤ 3 * n ^ 4`, and derives the single-variable `PC` exact
degree and unsatisfiability corollaries.

## Main results

* `Cslib.Logic.PL.CNF.lopCondensed_pcr_exact_deg_and_poly_size`: simultaneous exact `PCR` degree
  `n - 1` and monomial size `≤ 3 * n ^ 4` without Boolean axioms (`n ≥ 4`).
* `Cslib.Logic.PL.CNF.lopCondensed_pc_exact_deg`: exact single-variable `PC` degree `n - 1` via
  `PC.RefutableInDegree.of_pcr`.
* `Cslib.Logic.PL.CNF.not_satisfiable_lopCondensed`: unsatisfiability of `CNF.lopCondensed n` for
  all `n ≥ 4`.

## Implementation notes

The refutation walks an `O(n ^ 2)`-subset DAG over `U_{k, a} = {0, ..., k - 2} ∪ {a}` (`3 ≤ k ≤ n`,
`k - 1 ≤ a`), maintaining the subset polynomial `SU U = 1 - ∑ i ∈ U, nominU U i`. Each inductive
step `k - 1 → k` initializes `suState` from `SU (U_{k - 1, k - 2})` and `SU (U_{k - 1, a})`, peels
elements `x ∈ {0, ..., k - 3}` using `extend_embQ` and `extend_mulList`, and finally cancels
`SU Finset.univ` against the `n` no-source clauses via `extend_cancel_sum`.
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Algebraic PC.BlockExclusion

/-! ### Zero-`boolAxiom` system and subset-DAG polynomials -/

section SubsetPolynomials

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
  · rw [embT_comm]
    exact hlt_mem hlt

private theorem toPCRPoly_lopCyc_eq {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (lopCycClause a b c hab hbc hca).toPCRPoly R = embCyc id a b c := by
  have hnd : (lopCycClause a b c hab hbc hca).Nodup :=
    List.Nodup.of_map Prod.fst (lopCycClause_vars_nodup hab hbc hca)
  rw [Clause.toPCRPoly_eq_prod, List.prod_toFinset _ hnd]
  simp only [lopCycClause, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [lopEdgeLit_negate, embCyc, embEx, hab, hbc, hca, ↓reduceDIte, id]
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
  rw [heq]
  exact card_support_listProd_X_le_one _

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
  have hsum : (∑ i ∈ U, nominU (R := R) U i).totalDegree ≤ U.card - 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi =>
      (totalDegree_nominU_le U i).trans (by rw [Finset.card_erase_of_mem hi]))
  total_degree [SU]

private theorem nominU_univ_mem_lopNoBool (i : Fin n) :
    nominU (R := R) Finset.univ i ∈ lopNoBool n R := by
  have heq : (lopNominClause n i).toPCRPoly R = nominU Finset.univ i := by
    have hnd : (lopNominClause n i).Nodup :=
      List.Nodup.of_map Prod.fst (lopNominClause_vars_nodup n i)
    rw [Clause.toPCRPoly_eq_prod, List.prod_toFinset _ hnd, nominU]
    have hfin : ((List.finRange n).filter (· != i)).toFinset = Finset.univ.erase i := by
      ext j
      simp
    rw [← hfin, List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
    unfold lopNominClause
    have hgen : ∀ (xs : List (Fin n)) (hne : ∀ j ∈ xs, j ≠ i),
        ((xs.pmap (fun j hj => lopEdgeLit j i hj) hne).map
          fun l => (X l.negate : MvPolynomial _ R)).prod =
        (xs.map fun j => embEx (R := R) id i j).prod := by
      intro xs
      induction xs with
      | nil =>
        intro _
        simp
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
      have := card_support_embEx_mul_le (R := R) id huv (card_support_nominU_le Wu y)
      have := card_support_embEx_mul_le (R := R) id huv.symm (card_support_nominU_le Wv y)
      omega
  exact h4.trans (by omega)

private theorem totalDegree_suState_le {k : ℕ} (hk2 : 2 ≤ k) {U Wu Wv : Finset (Fin n)}
    {u v : Fin n}
    (huv : u ≠ v) (hU_c : U.card = k) (hWu_c : Wu.card = k - 1) (hWv_c : Wv.card = k - 1)
    (huU : u ∈ U) (hvU : v ∈ U) (done rem : List (Fin n))
    (hdone : ∀ z ∈ done, z ∈ U)
    (hrem_u : ∀ y ∈ rem, y ∈ Wu) (hrem_v : ∀ y ∈ rem, y ∈ Wv) :
    (suState (R := R) U Wu Wv u v done rem).totalDegree ≤ k - 1 :=
  totalDegree_sub4_le _ _ _ _ _ (k - 1) (by total_degree)
    ((totalDegree_nominU_le (R := R) U u).trans (by rw [Finset.card_erase_of_mem huU, hU_c]))
    ((totalDegree_nominU_le (R := R) U v).trans (by rw [Finset.card_erase_of_mem hvU, hU_c]))
    (totalDegree_listMap_sum_le (nominU (R := R) U) (k - 1) done fun z hz =>
      (totalDegree_nominU_le (R := R) U z).trans
        (by rw [Finset.card_erase_of_mem (hdone z hz), hU_c]))
    (totalDegree_listMap_sum_le _ (k - 1) rem fun y hy => by
      have h1 : (embEx (R := R) id u v * nominU Wu y).totalDegree ≤ k - 1 := by
        have hnom := (totalDegree_nominU_le (R := R) Wu y).trans
          (by rw [Finset.card_erase_of_mem (hrem_u y hy), hWu_c])
        exact (totalDegree_embEx_mul_le id huv hnom).trans (by omega)
      have h2 : (embEx (R := R) id v u * nominU Wv y).totalDegree ≤ k - 1 := by
        have hnom := (totalDegree_nominU_le (R := R) Wv y).trans
          (by rw [Finset.card_erase_of_mem (hrem_v y hy), hWv_c])
        exact (totalDegree_embEx_mul_le id huv.symm hnom).trans (by omega)
      total_degree)

/-- Support size and degree bounds for `embEx id u v * SU W`. -/
private theorem card_and_deg_embEx_mul_SU {u v : Fin n} (huv : u ≠ v)
    {W : Finset (Fin n)} {k : ℕ} (hWk : W.card = k - 1) (hk : 2 ≤ k) :
    (embEx (R := R) id u v * SU W).support.card ≤ k ∧
    (embEx (R := R) id u v * SU W).totalDegree ≤ k - 1 :=
  ⟨card_support_embEx_mul_le id huv ((card_support_SU_le W).trans (by omega)),
   (totalDegree_embEx_mul_le id huv (totalDegree_SU_le (R := R) W)).trans (by omega)⟩

end SubsetPolynomials

/-! ### Subset-DAG inductive refutation -/

section LOPDAGRefutation

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Peeling loop over `lopPrefixA n k` inside `extend_SU_step`. -/
private theorem extend_SU_peel {k : ℕ} (hk4 : 4 ≤ k) {u a : Fin n}
    (hu : u.val = k - 2) (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls)
    (rem done : List (Fin n)) (ls₀ : List (MvPolynomial (Literal (OrderedPair n)) R))
    (hrem : ∀ x ∈ rem, x ∈ lopPrefixA n k) (hdone : ∀ x ∈ done, x ∈ lopPrefixA n k)
    (hlen : rem.length + done.length = k - 2)
    (hsub₀ : ls ⊆ ls₀) (hpf₀ : PC.IsProof (lopNoBool n R) ls₀)
    (hm₀ : suState (lopPrefixSet n k a) (lopPrefixSet n (k - 1) u)
      (lopPrefixSet n (k - 1) a) u a done rem ∈ ls₀) :
    ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof (lopNoBool n R) ls' ∧
      suState (lopPrefixSet n k a) (lopPrefixSet n (k - 1) u)
        (lopPrefixSet n (k - 1) a) u a (rem.reverse ++ done) [] ∈ ls' ∧
      PC.size ls' ≤ PC.size ls₀ + rem.length * (5 * k + 28) ∧
      PC.degree ls' ≤ max (PC.degree ls₀) (k - 1) := by
  obtain ⟨huv, huA, hvA, hWu_eq, hWv_eq, hU_eq, hA_card⟩ :=
    lopPrefixSet_step_decomp hk4 hu ha
  have hWu_card : (lopPrefixSet n (k - 1) u).card = k - 1 :=
    card_lopPrefixSet (by omega) (by omega)
  have hWv_card : (lopPrefixSet n (k - 1) a).card = k - 1 :=
    card_lopPrefixSet (by omega) (by omega)
  have hU_card : (lopPrefixSet n k a).card = k := card_lopPrefixSet (by omega) ha
  have huU : u ∈ lopPrefixSet n k a := by
    rw [hU_eq]
    simp
  have hvU : a ∈ lopPrefixSet n k a := by
    rw [hU_eq]
    simp
  induction rem generalizing done ls₀ with
  | nil =>
    exact ⟨ls₀, List.Subset.refl _, hpf₀, by simpa using hm₀, by simp, by simp⟩
  | cons x rem ih =>
    have hxA : x ∈ lopPrefixA n k := hrem x List.mem_cons_self
    have hxu : x ≠ u := fun h => huA (h ▸ hxA)
    have hxv : x ≠ a := fun h => hvA (h ▸ hxA)
    have hu' : u ∉ (lopPrefixA n k).erase x := fun h => huA (Finset.mem_of_mem_erase h)
    have hv' : a ∉ (lopPrefixA n k).erase x := fun h => hvA (Finset.mem_of_mem_erase h)
    -- Step 1: derive `embQ id x u a` and multiply by `nominU (lopPrefixA n k) x`.
    obtain ⟨ls₁, hsub₁, hpf₁, hQm₁, _, hs₁, hd₁⟩ := extend_embQ hpf₀ id hxu hxv huv
      (hsub₀ (ht u a huv)) (hsub₀ (ht x a hxv)) (hsub₀ (ht x u hxu))
      (embCyc_id_mem_lopNoBool hxu huv hxv.symm)
      (embCyc_id_mem_lopNoBool hxv huv.symm hxu.symm)
    let xlits : List (Literal (OrderedPair n)) :=
      ((lopPrefixA n k).erase x).toList.pmap (fun y hy => lopEdgeLit x y hy)
        (fun _ hy => (Finset.ne_of_mem_erase (Finset.mem_toList.mp hy)).symm)
    have hxlits_len : xlits.length = k - 3 := by
      simp only [xlits, List.length_pmap, Finset.length_toList,
        Finset.card_erase_of_mem hxA, hA_card]
      omega
    have hxlits_prod : (xlits.map (X (R := R))).prod = nominU (lopPrefixA n k) x := by
      rw [nominU, ← Finset.toList_toFinset ((lopPrefixA n k).erase x),
        List.prod_toFinset (fun j => embEx (R := R) id x j) ((lopPrefixA n k).erase x).nodup_toList]
      exact (listProd_embEx_eq_listProd_X ((lopPrefixA n k).erase x).toList fun _ hy =>
        Finset.ne_of_mem_erase (Finset.mem_toList.mp hy)).symm
    obtain ⟨ls₂, hsub₂, hpf₂, hm₂, _, hs₂, hd₂⟩ := extend_mulList hpf₁ hQm₁ xlits
    rw [hxlits_prod] at hm₂
    -- Step 2: add the scaled `embQ` to move `x` from `rem` into `done`.
    let nxt := suState (R := R) (lopPrefixSet n k a) (lopPrefixSet n (k - 1) u)
      (lopPrefixSet n (k - 1) a) u a (x :: done) rem
    have hnxt_eq : nxt =
        suState (lopPrefixSet n k a) (lopPrefixSet n (k - 1) u)
          (lopPrefixSet n (k - 1) a) u a done (x :: rem) +
        nominU (lopPrefixA n k) x * embQ id x u a := by
      have h1 : nominU (R := R) (lopPrefixSet n (k - 1) u) x =
          embEx id x u * nominU (lopPrefixA n k) x := by
        rw [nominU, nominU, hWu_eq, Finset.erase_insert_of_ne hxu.symm, Finset.prod_insert hu']
      have h2 : nominU (R := R) (lopPrefixSet n (k - 1) a) x =
          embEx id x a * nominU (lopPrefixA n k) x := by
        rw [nominU, nominU, hWv_eq, Finset.erase_insert_of_ne hxv.symm, Finset.prod_insert hv']
      have h3 : nominU (R := R) (lopPrefixSet n k a) x =
          embEx id x u * embEx id x a * nominU (lopPrefixA n k) x := by
        have hav : a ∉ insert u ((lopPrefixA n k).erase x) :=
          fun h => (Finset.mem_insert.mp h).elim huv.symm hv'
        rw [nominU, nominU, hU_eq, Finset.erase_insert_of_ne hxv.symm,
          Finset.erase_insert_of_ne hxu.symm, Finset.prod_insert hav, Finset.prod_insert hu']
        ring
      dsimp only [nxt, suState, embQ]
      simp only [List.map_cons, List.sum_cons]
      rw [h1, h2, h3]
      ring
    have hpf₃ : PC.IsProof (lopNoBool n R) (nxt :: ls₂) :=
      hnxt_eq ▸ isProof_add_cons hpf₂ (hsub₂ (hsub₁ hm₀)) hm₂
    have hnxt_c : nxt.support.card ≤ 2 * k - 1 := by
      have h1 := card_support_suState_le (R := R) (U := lopPrefixSet n k a)
        (Wu := lopPrefixSet n (k - 1) u) (Wv := lopPrefixSet n (k - 1) a) huv (x :: done) rem
      simp only [List.length_cons] at hlen h1
      exact h1.trans (by omega)
    have hnxt_d : nxt.totalDegree ≤ k - 1 :=
      totalDegree_suState_le (by omega) huv hU_card hWu_card hWv_card huU hvU (x :: done) rem
        (fun z hz => by
          rw [hU_eq]
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxA)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hdone z hz')))
        (fun y hy => by
          rw [hWu_eq]
          exact Finset.mem_insert_of_mem (hrem y (List.mem_cons_of_mem _ hy)))
        (fun y hy => by
          rw [hWv_eq]
          exact Finset.mem_insert_of_mem (hrem y (List.mem_cons_of_mem _ hy)))
    -- Step 3: finish the remaining elements by induction and combine size/degree bounds.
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
      simp only [List.length_cons, Nat.add_mul, one_mul]
      omega
    · rw [PC.degree_cons] at hd_f
      have hQd := totalDegree_embQ_le (R := R) id x u a
      rw [hxlits_len] at hd₂
      omega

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
  let u : Fin n := ⟨k - 2, by omega⟩
  let v : Fin n := a
  let Wu := lopPrefixSet n (k - 1) u
  let Wv := lopPrefixSet n (k - 1) v
  let U := lopPrefixSet n k a
  obtain ⟨huv, huA, hvA, hWu_eq, hWv_eq, hU_eq, hA_card⟩ :=
    lopPrefixSet_step_decomp hk4 (u := u) (a := v) rfl ha
  have hu_val : u.val = k - 2 := rfl
  have hWu_card : Wu.card = k - 1 := card_lopPrefixSet (by omega) (by omega)
  have hWv_card : Wv.card = k - 1 := card_lopPrefixSet (by omega) (by omega)
  -- Phase 1: combine `-embT id u v`, `embEx id u v * SU Wu`, and `embEx id v u * SU Wv`.
  let l0 := -embT (R := R) id u v
  let l1 := embEx (R := R) id u v * SU Wu
  let l2 := l0 + l1
  let l3 := embEx (R := R) id v u * SU Wv
  let l4 := l2 + l3
  have p0 : PC.IsProof (lopNoBool n R) (l0 :: ls) := isProof_neg_cons hls (ht u v huv)
  have p1 : PC.IsProof (lopNoBool n R) (l1 :: l0 :: ls) :=
    isProof_embEx_mul_cons p0 id huv (List.mem_cons_of_mem _ hSu)
  have p2 : PC.IsProof (lopNoBool n R) (l2 :: l1 :: l0 :: ls) :=
    isProof_add_cons p1 (by simp) (by simp)
  have p3 : PC.IsProof (lopNoBool n R) (l3 :: l2 :: l1 :: l0 :: ls) :=
    isProof_embEx_mul_cons p2 id huv.symm
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hSv)))
  have p4 : PC.IsProof (lopNoBool n R) (l4 :: l3 :: l2 :: l1 :: l0 :: ls) :=
    isProof_add_cons p3 (by simp) (by simp)
  have hnom_u : nominU (R := R) U u = embEx id u v * nominU Wu u := by
    dsimp only [U, Wu]
    rw [nominU, nominU, hU_eq, hWu_eq, Finset.erase_insert_of_ne huv.symm,
      Finset.erase_insert huA, Finset.prod_insert hvA]
  have hnom_v : nominU (R := R) U v = embEx id v u * nominU Wv v := by
    dsimp only [U, Wv]
    rw [nominU, nominU, hU_eq, hWv_eq,
      Finset.erase_insert (by simp [huv.symm, hvA]), Finset.erase_insert hvA,
      Finset.prod_insert huA]
  have hl4_state : l4 = suState U Wu Wv u v [] A.toList := by
    have hsu : ∑ x ∈ Wu, nominU (R := R) Wu x = nominU Wu u + ∑ x ∈ A, nominU Wu x := by
      dsimp only [Wu, A]
      rw [hWu_eq, Finset.sum_insert huA]
    have hsv : ∑ x ∈ Wv, nominU (R := R) Wv x = nominU Wv v + ∑ x ∈ A, nominU Wv x := by
      dsimp only [Wv, A]
      rw [hWv_eq, Finset.sum_insert hvA]
    dsimp only [l4, l2, l0, l1, l3, SU, embT, suState]
    simp only [List.map_nil, List.sum_nil, sub_zero]
    rw [← List.sum_toFinset _ A.nodup_toList, Finset.toList_toFinset, hsu, hsv, hnom_u, hnom_v]
    simp only [mul_sub, mul_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring
  -- Phase 2: track support and degree bounds for the 5 setup lines, then peel `A`.
  have cl0 : l0.support.card ≤ 3 :=
    support_neg (p := embT (R := R) id u v) ▸ card_support_embT_le id u v
  obtain ⟨cl1, dl1⟩ : l1.support.card ≤ k ∧ l1.totalDegree ≤ k - 1 :=
    card_and_deg_embEx_mul_SU (R := R) huv hWu_card (by omega)
  obtain ⟨cl3, dl3⟩ : l3.support.card ≤ k ∧ l3.totalDegree ≤ k - 1 :=
    card_and_deg_embEx_mul_SU (R := R) huv.symm hWv_card (by omega)
  have cl2 : l2.support.card ≤ k + 3 := (card_support_add_le l0 l1).trans (by omega)
  have cl4 : l4.support.card ≤ 2 * k + 3 := (card_support_add_le l2 l3).trans (by omega)
  have dl0 : l0.totalDegree ≤ k - 1 :=
    (totalDegree_neg (a := embT (R := R) id u v) ▸ totalDegree_embT_le id u v).trans (by omega)
  have dl2 : l2.totalDegree ≤ k - 1 := by total_degree
  have dl4 : l4.totalDegree ≤ k - 1 := by total_degree
  obtain ⟨ls_end, hsub_end, hpf_end, hm_end, hs_end, hd_end⟩ :=
    extend_SU_peel hk4 (u := u) (a := v) rfl ha ht A.toList []
      (l4 :: l3 :: l2 :: l1 :: l0 :: ls) (fun x hx => A.mem_toList.mp hx)
      (fun _ h => by cases h)
      (by simp only [Finset.length_toList, A, hA_card, List.length_nil, add_zero])
      (fun y hy => by simp [hy]) p4 (hl4_state ▸ List.mem_cons_self)
  have hfin_eq : suState U Wu Wv u v (A.toList.reverse ++ []) [] = SU (R := R) U := by
    dsimp only [suState, SU]
    simp only [List.append_nil, List.map_nil, List.sum_nil, sub_zero]
    rw [(List.nodup_reverse.mpr A.nodup_toList).sum_map_eq_sum_of_mem_iff (s := A) fun i => by simp]
    dsimp only [U, A]
    rw [hU_eq, Finset.sum_insert (by simp [huv.symm, hvA]), Finset.sum_insert huA]
    ring
  refine ⟨ls_end, List.Subset.trans (fun y hy => by simp [hy]) hsub_end, hpf_end,
    hfin_eq ▸ hm_end, ?_, ?_⟩
  · simp only [PC.size_cons, Finset.length_toList, A, hA_card] at hs_end
    have hmul : (k - 2) * (5 * k + 28) + 2 * (5 * k + 28) = k * (5 * k + 28) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  · simp only [PC.degree_cons] at hd_end
    omega

/-- Derive all base `k = 3` polynomials `SU (lopPrefixSet n 3 a)` for `2 ≤ a < n`. -/
private theorem lop_pcr_step1 (hn : 4 ≤ n)
    {ls₀ : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (hpf₀ : PC.IsProof (lopNoBool n R) ls₀)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls₀) (hd₀ : PC.degree ls₀ ≤ 1) :
    ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (lopNoBool n R) ls₁ ∧
      (∀ a : Fin n, 2 ≤ a.val → SU (R := R) (lopPrefixSet n 3 a) ∈ ls₁) ∧
      PC.size ls₁ ≤ PC.size ls₀ + 86 * (n - 2) ∧ PC.degree ls₁ ≤ 3 := by
  have hlist : ∀ (xs : List (Fin n)), (∀ a ∈ xs, 2 ≤ a.val) →
      ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (lopNoBool n R) ls₁ ∧
        (∀ a ∈ xs, SU (R := R) (lopPrefixSet n 3 a) ∈ ls₁) ∧
        PC.size ls₁ ≤ PC.size ls₀ + 86 * xs.length ∧ PC.degree ls₁ ≤ 3 := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact ⟨ls₀, List.Subset.refl _, hpf₀, (fun _ h => by cases h), by simp, by omega⟩
    | cons a xs ih =>
      intro hxs
      obtain ⟨ls_a, hsub_a, hpf_a, hm_a, hs_a, hd_a⟩ :=
        ih fun b hb => hxs b (List.mem_cons_of_mem _ hb)
      have ha2 : 2 ≤ a.val := hxs a List.mem_cons_self
      let z0 : Fin n := ⟨0, by omega⟩
      let z1 : Fin n := ⟨1, by omega⟩
      obtain ⟨h01, h0a, h1a⟩ := lopThree_ne (by omega : 3 ≤ n) ha2
      change z0 ≠ z1 at h01
      change z0 ≠ a at h0a
      change z1 ≠ a at h1a
      obtain ⟨ls_b, hsub_b, hpf_b, hm_b, _, hs_b, hd_b⟩ := extend_embS3 hpf_a id h01 h0a h1a
        (hsub_a (ht₀ z0 z1 h01)) (hsub_a (ht₀ z0 a h0a)) (hsub_a (ht₀ z1 a h1a))
        (embCyc_id_mem_lopNoBool h01 h1a h0a.symm) (embCyc_id_mem_lopNoBool h0a h1a.symm h01.symm)
      have hS3_eq : embS3 (R := R) id z0 z1 a = SU (lopPrefixSet n 3 a) := by
        have hU3 : lopPrefixSet n 3 a = {z0, z1, a} := lopPrefixSet_three (by omega) a
        have he0 : ({z0, z1, a} : Finset (Fin n)).erase z0 = {z1, a} :=
          Finset.erase_insert (by simp [h01, h0a])
        rw [hU3, SU, Finset.sum_insert (by simp [h01, h0a]), Finset.sum_pair h1a]
        simp only [nominU, he0, erase_triple_mid h01 h1a, erase_triple_last h0a h1a]
        simp only [Finset.prod_pair h1a, Finset.prod_pair h0a, Finset.prod_pair h01, embS3]
        ring
      refine ⟨ls_b, List.Subset.trans hsub_a hsub_b, hpf_b, ?_, ?_, by omega⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hS3_eq ▸ hm_b
        · exact hsub_b (hm_a b hb')
      · simp only [List.length_cons]
        omega
  let as3 : List (Fin n) := (List.finRange n).filter fun a => decide (2 ≤ a.val)
  obtain ⟨ls₁, hsub₁, hpf₁, hm₁, hs₁, hd₁⟩ := hlist as3
    fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2
  rw [length_filter_ge_finRange n 2 (by omega)] at hs₁
  exact ⟨ls₁, hsub₁, hpf₁, fun a ha => hm₁ a (by simp [as3, ha]), hs₁, hd₁⟩

/-- Inductively derive `SU (lopPrefixSet n (m + 3) a)` along the subset DAG. -/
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
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨ls₁, List.Subset.refl _, hpf₁, fun a ha => hS1 a ha, by simp, by omega⟩
  | succ m ihm =>
    intro hmn
    obtain ⟨ls_p, hsub_p, hpf_p, hSp, hs_p, hd_p⟩ := ihm (by omega)
    let k := m + 4
    let asK : List (Fin n) := (List.finRange n).filter fun a => decide (k - 1 ≤ a.val)
    -- Derive `SU (lopPrefixSet n k a)` across all `a` in layer `k = m + 4`.
    have hlayer : ∀ (xs : List (Fin n)), (∀ a ∈ xs, k - 1 ≤ a.val) →
        ∃ ls', ls_p ⊆ ls' ∧ PC.IsProof (lopNoBool n R) ls' ∧
          (∀ a ∈ xs, SU (R := R) (lopPrefixSet n k a) ∈ ls') ∧
          PC.size ls' ≤ PC.size ls_p + xs.length * (10 * k ^ 2) ∧
          PC.degree ls' ≤ max (PC.degree ls_p) (k - 1) := by
      intro xs
      induction xs with
      | nil =>
        intro _
        exact ⟨ls_p, List.Subset.refl _, hpf_p, (fun _ h => by cases h), by simp, by omega⟩
      | cons a xs ihx =>
        intro hxs
        obtain ⟨ls_a, hsub_a, hpf_a, hm_a, hs_a, hd_a⟩ :=
          ihx fun b hb => hxs b (List.mem_cons_of_mem _ hb)
        have haK : k - 1 ≤ a.val := hxs a List.mem_cons_self
        obtain ⟨ls_b, hsub_b, hpf_b, hm_b, hs_b, hd_b⟩ := extend_SU_step (k := k) (by omega)
          (by omega) haK hpf_a (fun i j hij => hsub_a (hsub_p (hsub₁ (ht₀ i j hij))))
          (hsub_a (hSp ⟨k - 2, by omega⟩ le_rfl))
          (hsub_a (hSp a (Nat.le_of_succ_le haK)))
        refine ⟨ls_b, List.Subset.trans hsub_a hsub_b, hpf_b, ?_, ?_, by omega⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hm_b
          · exact hsub_b (hm_a b hb')
        · simp only [List.length_cons, Nat.add_mul, one_mul]
          omega
    obtain ⟨ls_n, hsub_n, hpf_n, hm_n, hs_n, hd_n⟩ := hlayer asK
      fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2
    have hlen_asK : asK.length = n + 1 - k := by
      dsimp only [asK]
      rw [length_filter_ge_finRange n (k - 1) (by omega)]
      omega
    rw [hlen_asK] at hs_n
    refine ⟨ls_n, List.Subset.trans hsub_p hsub_n, hpf_n, ?_, ?_, ?_⟩
    · intro a ha
      exact hm_n a (by
        simp only [asK, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, k]
        omega)
    · have hIco : Finset.Ico 4 (m + 1 + 4) = insert k (Finset.Ico 4 (m + 4)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, k]
        omega
      rw [hIco, Finset.sum_insert (by simp [k]), mul_add]
      have hcomm : (n + 1 - k) * (10 * k ^ 2) = 10 * ((n + 1 - k) * k ^ 2) := by ring
      omega
    · dsimp only [k] at hd_n
      omega

end LOPDAGRefutation

/-! ### Exact `PCR`/`PC` degree headlines and unsatisfiability -/

section LOPHeadlines

/-- **Exact `PCR.degree = n - 1` & polynomial size `≤ 3 * n ^ 4` (zero `boolAxiom`):**
for every `n ≥ 4` and every nontrivial commutative ring `R`, `CNF.lopCondensed n` has `PCR` degree
at least `n - 1` (even with all Boolean axioms), and admits an explicit zero-`boolAxiom` `PCR`
refutation achieving exact degree `n - 1` and monomial size at most `3 * n ^ 4`. -/
theorem CNF.lopCondensed_pcr_exact_deg_and_poly_size
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 4 ≤ n) :
    (∀ d, PC.RefutableInDegree ((CNF.lopCondensed n).toPCRPolys R) d → n - 1 ≤ d) ∧
    ∃ ls : List (MvPolynomial (Literal (OrderedPair n)) R),
      PC.IsProof ((CNF.lopCondensed n).map (fun c => c.toPCRPoly R) ++
        Finset.univ.toList.map (PCR.complementAxiom (R := R))) ls ∧
      (1 : MvPolynomial (Literal (OrderedPair n)) R) ∈ ls ∧
      PC.degree ls = n - 1 ∧ PC.size ls ≤ 3 * n ^ 4 := by
  refine ⟨fun d hd => CNF.lopCondensed_pcr_degree_ge R hn hd, ?_⟩
  change ∃ ls, PC.IsProof (lopNoBool n R) ls ∧ 1 ∈ ls ∧ PC.degree ls = n - 1 ∧
    PC.size ls ≤ 3 * n ^ 4
  -- Assemble the four phases: load `embT`, base `k = 3`, DAG induction, and final cancellation.
  obtain ⟨ls₀, hpf₀, ht₀, _, hs₀, hd₀⟩ :=
    extend_load_embT (F := lopNoBool n R) id (fun _ _ hij => embT_id_mem_lopNoBool hij)
  obtain ⟨ls₁, hsub₁, hpf₁, hS1, hs₁, hd₁⟩ := lop_pcr_step1 hn hpf₀ ht₀ hd₀
  obtain ⟨ls₂, _, hpf₂, hS₂, hs₂, hd₂⟩ := lop_pcr_step2 hsub₁ hpf₁ ht₀ hS1 hd₁ (n - 3) (by omega)
  have hUn : lopPrefixSet n (n - 3 + 3) ⟨n - 1, by omega⟩ = Finset.univ := by
    ext i
    simp only [mem_lopPrefixSet, Finset.mem_univ, iff_true, Fin.ext_iff]
    omega
  have hSn_list : SU (R := R) Finset.univ =
      1 - ((List.finRange n).map (nominU Finset.univ)).sum := by
    rw [SU, (List.nodup_finRange n).sum_map_eq_sum_of_mem_iff (s := Finset.univ) fun i => by simp]
  have hlast : n - 3 + 2 ≤ n - 1 := by omega
  obtain ⟨ls_f, _, hpf_f, h1_f, _, hs_f, hd_f⟩ := extend_cancel_sum (d := n - 1)
    (nominU (R := R) Finset.univ) nominU_univ_mem_lopNoBool
    (fun i => card_support_nominU_le Finset.univ i)
    (fun i => (totalDegree_nominU_le Finset.univ i).trans
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]))
    (List.finRange n) hpf₂
    (hSn_list ▸ (hUn ▸ hS₂ ⟨n - 1, by omega⟩ hlast))
  -- Match the exact degree `n - 1` and bound total monomial size by `3 * n ^ 4`.
  have hdeg_le : PC.degree ls_f ≤ n - 1 := by omega
  have hdeg_ge : n - 1 ≤ PC.degree ls_f :=
    CNF.lopCondensed_pcr_degree_ge R hn ⟨ls_f, hpf_f.mono lopNoBool_subset_toPCRPolys, h1_f, le_rfl⟩
  rw [List.length_finRange] at hs_f
  have hIco_hi : n - 3 + 4 = n + 1 := by omega
  rw [hIco_hi] at hs₂
  have hsum := sum_weighted_sq_le n
  have htot : 12 * (2 * n ^ 2 + 86 * (n - 2) + n * (n + 2)) +
      10 * (n * (n + 1) ^ 2 * (n + 2)) ≤ 12 * (3 * n ^ 4) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsub : 4 + m - 2 = m + 2 := by omega
    rw [hsub]
    have hpoly : 12 * (2 * (4 + m) ^ 2 + 86 * (m + 2) + (4 + m) * (4 + m + 2)) +
        10 * ((4 + m) * (4 + m + 1) ^ 2 * (4 + m + 2)) +
        (26 * m ^ 4 + 376 * m ^ 3 + 1930 * m ^ 2 + 2972 * m + 480) =
        12 * (3 * (4 + m) ^ 4) := by ring
    omega
  exact ⟨ls_f, hpf_f, h1_f, le_antisymm hdeg_le hdeg_ge, by omega⟩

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
  have hcl_nodup : ∀ cl ∈ CNF.lopCondensed n, cl.Nodup := by
    intro cl hcl
    rcases mem_lopCondensed_iff.mp hcl with ⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, rfl | rfl⟩
    · exact List.Nodup.of_map Prod.fst (lopNominClause_vars_nodup n i)
    · exact List.Nodup.of_map Prod.fst (lopCycClause_vars_nodup _ _ _)
    · exact List.Nodup.of_map Prod.fst (lopCycClause_vars_nodup _ _ _)
  exact PC.RefutableInDegree.of_pcr hcl_nodup hpcr

/-- `CNF.lopCondensed n` is unsatisfiable for all `n ≥ 4` (soundness corollary). -/
theorem CNF.not_satisfiable_lopCondensed {n : ℕ} (hn : 4 ≤ n) :
    ¬ (CNF.lopCondensed n).Satisfiable := by
  obtain ⟨_, ls, hpf, h1, _, _⟩ := CNF.lopCondensed_pcr_exact_deg_and_poly_size ℤ hn
  exact CNF.not_satisfiable_of_pcr (hpf.mono lopNoBool_subset_toPCRPolys) h1

end LOPHeadlines

end Cslib.Logic.PL
