/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.ChaikenMatrixTreeAndPrufer.Prufer
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.Finset.Sort

/-!
# Cayley's Multinomial Degree-Sequence Formula and Vertex-Weight Generating Polynomial

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
consequences of Prüfer's bijection (`pruferEquiv`) and degree-frequency law
(`degree_eq_count_pruferEquiv_add_one`):

* `cayley_card_trees_with_degreeSeq`: Cayley's (1889) multinomial count of labelled trees on
  `Fin (n + 2)` with a prescribed degree sequence `d`.
* `exists_tree_with_degreeSeq_iff`: exact realizability characterization for tree degree sequences
  on `Fin (n + 2)`.
* `cayley_sum_prod_vertexWeight_trees`: all-`CommRing` multivariate vertex-weight generating
  polynomial `∑ c, ∏ v, x v ^ ((pruferDecode n c).degree v - 1) = (∑ v, x v) ^ n`.

## Main results

* `cayley_card_trees_with_degreeSeq`: `Nat.card` of trees on `Fin (n + 2)` with degree sequence `d`
  equals `Nat.multinomial Finset.univ (fun v => d v - 1)`.
* `exists_tree_with_degreeSeq_iff`: `d : Fin (n + 2) → ℕ` is a tree degree sequence iff
  `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * n + 2`.
* `cayley_sum_prod_vertexWeight_trees`: multivariate Cayley generating identity over every
  `CommRing R`.

## Implementation notes

`card_words_with_fiber_counts` counts words `c : Fin k → Fin N` with prescribed letter frequencies
`m` by induction on the alphabet `s : Finset (Fin N)` via `Finset.cons_induction`, bijecting each
word with the pair `(A, c')` of positions carrying the distinguished letter `a` and the restricted
word on `Aᶜ`. Combining this with `pruferEquiv` and `degree_eq_count_pruferEquiv_add_one` yields
both Cayley's multinomial formula and exact realizability via `Nat.multinomial_pos`.

## References

* [A. Cayley, *A theorem on trees*][Cayley1889].
* H. Prüfer, *Neuer Beweis eines Satzes über Permutationen*, Arch. Math. Phys. (3) 27 (1918).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.ChaikenAndPrufer

open scoped BigOperators

universe u

private theorem card_words_with_fiber_counts {N : ℕ} (m : Fin N → ℕ) :
    ∀ (s : Finset (Fin N)) (k : ℕ), (∑ a ∈ s, m a) = k →
      (Finset.univ.filter fun c : Fin k → Fin N =>
        (∀ j : Fin k, c j ∈ s) ∧
          ∀ a ∈ s, (Finset.univ.filter fun j : Fin k => c j = a).card = m a).card =
        Nat.multinomial s m := by
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    intro k hk
    rw [Finset.sum_empty] at hk
    subst hk
    rw [Nat.multinomial_empty]
    have huniv : (Finset.univ.filter fun c : Fin 0 → Fin N =>
        (∀ j : Fin 0, c j ∈ (∅ : Finset (Fin N))) ∧
          ∀ a ∈ (∅ : Finset (Fin N)),
            (Finset.univ.filter fun j : Fin 0 => c j = a).card = m a) =
        Finset.univ := by
      ext c
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
  | cons a s ha ih =>
    intro k hk
    rw [Finset.sum_cons] at hk
    set k₀ := ∑ x ∈ s, m x
    have hk_eq : m a + k₀ = k := hk
    rw [Nat.multinomial_cons ha m, ← ih k₀ rfl]
    let ValidS := Finset.univ.filter fun c' : Fin k₀ → Fin N =>
      (∀ j : Fin k₀, c' j ∈ s) ∧
        ∀ x ∈ s, (Finset.univ.filter fun j : Fin k₀ => c' j = x).card = m x
    let PowA := (Finset.univ : Finset (Fin k)).powersetCard (m a)
    have hcard_prod : (PowA ×ˢ ValidS).card = (m a + k₀).choose (m a) * ValidS.card := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hk_eq]
    rw [← hcard_prod]
    have hAc_card : ∀ A : Finset (Fin k), A.card = m a → Aᶜ.card = k₀ := by
      intro A hA
      rw [Finset.card_compl, Fintype.card_fin, hA]
      omega
    have hemb_symm : ∀ (A : Finset (Fin k)) (hA : A.card = m a) {j : Fin k} (hj : j ∈ Aᶜ),
        Aᶜ.orderEmbOfFin (hAc_card A hA) ((Aᶜ.orderIsoOfFin (hAc_card A hA)).symm ⟨j, hj⟩) = j :=
      fun A hA _ hj =>
        congrArg Subtype.val ((Aᶜ.orderIsoOfFin (hAc_card A hA)).apply_symm_apply ⟨_, hj⟩)
    -- Biject words `c` on `cons a s` with pairs `(positions of a, word on remaining positions)`.
    refine Finset.card_nbij
      (fun c : Fin k → Fin N =>
        let A := Finset.univ.filter fun j : Fin k => c j = a
        (A, fun idx : Fin k₀ =>
          if hA : A.card = m a then c (Aᶜ.orderEmbOfFin (hAc_card A hA) idx) else a))
      ?_ ?_ ?_
    · -- Maps into `PowA ×ˢ ValidS`.
      intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      set A := Finset.univ.filter fun j : Fin k => c j = a with hA_def
      have hA : A.card = m a := hc.right a (Finset.mem_cons_self a s)
      dsimp only
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩, ?_⟩
      rw [Finset.mem_filter]
      dsimp only
      let emb := Aᶜ.orderEmbOfFin (hAc_card A hA)
      refine ⟨Finset.mem_univ _, fun idx => ?_, fun x hx => ?_⟩
      · rw [← hA_def, dite_eq_left hA]
        have hnotA : emb idx ∉ A :=
          Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Aᶜ (hAc_card A hA) idx)
        have hne_a : c (emb idx) ≠ a := by
          simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using hnotA
        exact (Finset.mem_cons.mp (hc.left (emb idx))).resolve_left hne_a
      · simp only [← hA_def, dite_eq_left hA]
        have hx_ne_a : x ≠ a := fun heq => ha (heq ▸ hx)
        have hbij_fib : (Finset.univ.filter fun idx : Fin k₀ => c (emb idx) = x).card =
            (Finset.univ.filter fun j : Fin k => c j = x).card := by
          refine Finset.card_nbij (fun idx : Fin k₀ => emb idx) ?_
            (fun _ _ _ _ h => emb.injective h) ?_
          · intro idx hidx
            simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hidx
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj_Ac : j ∈ Aᶜ := by
              simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
              exact fun hja => hx_ne_a (hj.symm.trans hja)
            let idx := (Aᶜ.orderIsoOfFin (hAc_card A hA)).symm ⟨j, hj_Ac⟩
            have hemb_idx : emb idx = j := hemb_symm A hA hj_Ac
            exact ⟨idx, by simp [hemb_idx, hj], hemb_idx⟩
        rw [hbij_fib]
        exact hc.right x (Finset.mem_cons.mpr (Or.inr hx))
    · -- Injectivity on valid words.
      intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      obtain ⟨hA_eq, hc'_eq⟩ := Prod.mk.inj heq
      set A₁ := Finset.univ.filter fun j : Fin k => c₁ j = a
      have hA₁ : A₁.card = m a := hc₁.right a (Finset.mem_cons_self a s)
      have hA₂ : (Finset.univ.filter fun j : Fin k => c₂ j = a).card = m a :=
        hc₂.right a (Finset.mem_cons_self a s)
      funext j
      by_cases hj : j ∈ A₁
      · exact (Finset.mem_filter.mp hj).right.trans
          (Finset.mem_filter.mp ((Finset.ext_iff.mp hA_eq j).mp hj)).right.symm
      · have hj_Ac₁ : j ∈ A₁ᶜ := Finset.mem_compl.mpr hj
        let idx := (A₁ᶜ.orderIsoOfFin (hAc_card A₁ hA₁)).symm ⟨j, hj_Ac₁⟩
        have hval := congrFun hc'_eq idx
        simp only [dite_eq_left hA₁, dite_eq_left hA₂] at hval
        have hemb₁ : A₁ᶜ.orderEmbOfFin (hAc_card A₁ hA₁) idx = j := hemb_symm A₁ hA₁ hj_Ac₁
        have hcomp_eq : (A₁ᶜ.orderEmbOfFin (hAc_card A₁ hA₁) : Fin k₀ → Fin k) =
            (Finset.univ.filter fun j' => c₂ j' = a)ᶜ.orderEmbOfFin (hAc_card _ hA₂) := by
          congr!
        have hemb₂ : (Finset.univ.filter fun j' => c₂ j' = a)ᶜ.orderEmbOfFin
            (hAc_card _ hA₂) idx = j := (congrFun hcomp_eq idx).symm.trans hemb₁
        rwa [hemb₁, hemb₂] at hval
    · -- Surjectivity onto `PowA ×ˢ ValidS`.
      rintro ⟨A, c'⟩ hp
      obtain ⟨hA_mem, hc'_mem_set⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      have hA : A.card = m a := (Finset.mem_powersetCard.mp hA_mem).right
      obtain ⟨_, hc'_mem, hc'_cnt⟩ := Finset.mem_filter.mp hc'_mem_set
      let iso := Aᶜ.orderIsoOfFin (hAc_card A hA)
      let c (j : Fin k) : Fin N :=
        if hj : j ∈ A then a else c' (iso.symm ⟨j, Finset.mem_compl.mpr hj⟩)
      have hfilter_a : (Finset.univ.filter fun j : Fin k => c j = a) = A := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
        by_cases hj : j ∈ A
        · simp [hj]
        · simp only [hj, ↓reduceDIte, iff_false]
          exact fun heq => ha (heq ▸ hc'_mem _)
      refine ⟨c, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j => ?_, fun x hx => ?_⟩
        · dsimp only [c]
          split_ifs
          · exact Finset.mem_cons_self a s
          · exact Finset.mem_cons.mpr (Or.inr (hc'_mem _))
        · rcases Finset.mem_cons.mp hx with rfl | hxs
          · rw [hfilter_a, hA]
          · have hx_ne_a : x ≠ a := fun heq => ha (heq ▸ hxs)
            rw [← hc'_cnt x hxs]
            symm
            refine Finset.card_nbij (fun idx : Fin k₀ => (iso idx).val) ?_
              (fun _ _ _ _ h => iso.injective (Subtype.ext h)) ?_
            · intro idx hidx
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
              have hj_notA : (iso idx).val ∉ A := Finset.mem_compl.mp (iso idx).property
              simp [c, dite_eq_right hj_notA, iso.symm_apply_apply idx, hidx]
            · intro j hj_f
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, c] at hj_f
              have hjA : j ∉ A := fun h => hx_ne_a (hj_f.symm.trans (dite_eq_left h))
              rw [dite_eq_right hjA] at hj_f
              let idx := iso.symm ⟨j, Finset.mem_compl.mpr hjA⟩
              exact ⟨idx, by simp [idx, hj_f], hemb_symm A hA (Finset.mem_compl.mpr hjA)⟩
      · rw [Prod.mk.injEq]
        refine ⟨hfilter_a, ?_⟩
        funext idx
        have hA_filt : (Finset.univ.filter fun j : Fin k => c j = a).card = m a :=
          hfilter_a.symm ▸ hA
        have hj_notA : Aᶜ.orderEmbOfFin (hAc_card A hA) idx ∉ A :=
          Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Aᶜ (hAc_card A hA) idx)
        have hemb_eq : (Finset.univ.filter fun j : Fin k => c j = a)ᶜ.orderEmbOfFin
            (hAc_card _ hA_filt) idx =
            Aᶜ.orderEmbOfFin (hAc_card A hA) idx := by
          congr!
        dsimp only [c]
        rw [dite_eq_left hA_filt, hemb_eq, dite_eq_right hj_notA]
        exact congrArg c' (iso.symm_apply_apply idx)

/-- **Cayley's Multinomial Degree-Sequence Theorem (1889)** [Cayley1889]: for any
`d : Fin (n + 2) → ℕ` with `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * n + 2`, the number of labelled
trees on `Fin (n + 2)` with degree sequence `d` equals
`Nat.multinomial Finset.univ (fun v => d v - 1)` (satisfying
`(∏ v, (d v - 1)!) * cnt = n!` by `Nat.multinomial_spec`). -/
theorem cayley_card_trees_with_degreeSeq {n : ℕ} (d : Fin (n + 2) → ℕ)
    (hd : ∀ v : Fin (n + 2), 1 ≤ d v) (hsum : ∑ v : Fin (n + 2), d v = 2 * n + 2) :
    Nat.card {T : SimpleGraph (Fin (n + 2)) //
        T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v} =
      Nat.multinomial Finset.univ (fun v => d v - 1) := by
  have hsum_sub : (∑ v : Fin (n + 2), (d v - 1)) = n := by
    have hadd : (∑ v : Fin (n + 2), ((d v - 1) + 1)) = 2 * n + 2 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hd v)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hadd
    omega
  have hcnt_eq : Nat.card {T : SimpleGraph (Fin (n + 2)) //
      T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v} =
      (Finset.univ.filter fun c : Fin n → Fin (n + 2) =>
        (∀ j : Fin n, c j ∈ (Finset.univ : Finset (Fin (n + 2)))) ∧
          ∀ v ∈ (Finset.univ : Finset (Fin (n + 2))),
            (Finset.univ.filter fun j : Fin n => c j = v).card = d v - 1).card := by
    set S := Finset.univ.filter fun c : Fin n → Fin (n + 2) =>
      (∀ j : Fin n, c j ∈ (Finset.univ : Finset (Fin (n + 2)))) ∧
        ∀ v ∈ (Finset.univ : Finset (Fin (n + 2))),
          (Finset.univ.filter fun j : Fin n => c j = v).card = d v - 1
    have hcardS : S.card = Nat.card {c : Fin n → Fin (n + 2) // c ∈ S} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hcardS]
    refine Nat.card_congr
      { toFun := fun T => ⟨pruferEquiv n ⟨T.val, T.property.left⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, implies_true, true_and]
          intro v
          let _ : DecidableRel T.val.Adj := Classical.decRel T.val.Adj
          have hdeg_v := degree_eq_count_pruferEquiv_add_one ⟨T.val, T.property.left⟩ v
          have hnc : T.val.degree v = d v :=
            (T.val.ncard_neighborSet (v := v)).symm.trans (T.property.right v)
          have hdv := hd v
          rw [hnc] at hdeg_v
          omega⟩
        invFun := fun c => ⟨((pruferEquiv n).symm c.val).val,
          ((pruferEquiv n).symm c.val).property, fun v => by
            rw [pruferEquiv_symm_apply, SimpleGraph.ncard_neighborSet,
              degree_pruferDecode n c.val v]
            have hc_mem := (Finset.mem_filter.mp c.property).right.right v (Finset.mem_univ v)
            rw [hc_mem]
            exact Nat.sub_add_cancel (hd v)⟩
        left_inv := fun T => Subtype.ext (by
          change ((pruferEquiv n).symm (pruferEquiv n ⟨T.val, T.property.left⟩)).val = T.val
          rw [(pruferEquiv n).symm_apply_apply])
        right_inv := fun c => Subtype.ext ((pruferEquiv n).apply_symm_apply c.val) }
  exact hcnt_eq.trans
    (card_words_with_fiber_counts (fun v : Fin (n + 2) => d v - 1) Finset.univ n hsum_sub)

/-- **Exact tree degree-sequence realizability `iff`:** `d : Fin (n + 2) → ℕ` is the degree
sequence of a tree on `Fin (n + 2)` if and only if `∀ v, 1 ≤ d v` and `∑ v, d v = 2 * n + 2`. -/
theorem exists_tree_with_degreeSeq_iff {n : ℕ} (d : Fin (n + 2) → ℕ) :
    (∃ T : SimpleGraph (Fin (n + 2)),
        T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v) ↔
      (∀ v : Fin (n + 2), 1 ≤ d v) ∧ ∑ v : Fin (n + 2), d v = 2 * n + 2 := by
  constructor
  · rintro ⟨T, hT, hd_eq⟩
    let _ : DecidableRel T.Adj := Classical.decRel T.Adj
    have hdeg_eq : ∀ v : Fin (n + 2), T.degree v = d v :=
      fun v => (T.ncard_neighborSet (v := v)).symm.trans (hd_eq v)
    refine ⟨fun v => ?_, ?_⟩
    · rw [← hdeg_eq v]
      let w : Fin (n + 2) := if v = 0 then 1 else 0
      have hvw : v ≠ w := by
        dsimp only [w]
        split_ifs with hv0
        · rw [hv0]
          exact Fin.zero_ne_one
        · exact hv0
      obtain ⟨walk⟩ := hT.connected v w
      have hvu : T.Adj v walk.snd := walk.adj_snd (SimpleGraph.Walk.not_nil_of_ne hvw)
      refine Finset.card_pos.mpr ⟨walk.snd, ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hvu
    · have hsum_deg := T.sum_degrees_eq_twice_card_edges
      have hedges := hT.card_edgeFinset
      rw [Fintype.card_fin] at hedges
      have hcongr : (∑ v : Fin (n + 2), d v) = ∑ v : Fin (n + 2), T.degree v :=
        Finset.sum_congr rfl fun v _ => (hdeg_eq v).symm
      omega
  · rintro ⟨hd, hsum⟩
    have hcnt := cayley_card_trees_with_degreeSeq d hd hsum
    have hpos : 0 < Nat.card {T : SimpleGraph (Fin (n + 2)) //
        T.IsTree ∧ ∀ v : Fin (n + 2), Set.ncard (T.neighborSet v) = d v} := by
      rw [hcnt]
      exact Nat.multinomial_pos Finset.univ (fun v => d v - 1)
    obtain ⟨⟨T, hT⟩⟩ := Nat.card_pos_iff.mp hpos
    exact ⟨T, hT⟩

/-- **Cayley's multivariate vertex-weight generating polynomial** over *every* `[CommRing R]`:
summing over Prüfer codes `c : Fin n → Fin (n + 2)` (which biject with labelled trees on
`Fin (n + 2)` via `pruferEquiv n`),
`∑ c, ∏ v, x v ^ ((pruferDecode n c).degree v - 1) = (∑ v, x v) ^ n`. -/
theorem cayley_sum_prod_vertexWeight_trees {R : Type u} [CommRing R] (n : ℕ)
    (x : Fin (n + 2) → R) :
    (∑ c : Fin n → Fin (n + 2),
      ∏ v : Fin (n + 2), x v ^ ((pruferDecode n c).degree v - 1)) =
      (∑ v : Fin (n + 2), x v) ^ n := by
  have hterm : ∀ c : Fin n → Fin (n + 2),
      (∏ v : Fin (n + 2), x v ^ ((pruferDecode n c).degree v - 1)) =
        ∏ j : Fin n, x (c j) := by
    intro c
    have hdeg : ∀ v : Fin (n + 2),
        (pruferDecode n c).degree v - 1 = (Finset.univ.filter fun j : Fin n => c j = v).card := by
      intro v
      rw [degree_pruferDecode n c v, Nat.add_sub_cancel]
    have hpow : ∀ v ∈ (Finset.univ : Finset (Fin (n + 2))),
        x v ^ ((pruferDecode n c).degree v - 1) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => c j = v), x (c j) := by
      intro v _
      rw [hdeg v, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).right]
    rw [Finset.prod_congr rfl hpow,
      Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  have hsum_eq : (∑ c : Fin n → Fin (n + 2), ∏ v : Fin (n + 2),
      x v ^ ((pruferDecode n c).degree v - 1)) =
      ∑ c : Fin n → Fin (n + 2), ∏ j : Fin n, x (c j) :=
    Finset.sum_congr rfl fun c _ => hterm c
  rw [hsum_eq, ← Fintype.prod_sum (fun (_ : Fin n) (v : Fin (n + 2)) => x v),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Cslib.Combinatorics.ChaikenAndPrufer
