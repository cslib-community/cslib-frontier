/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.SecondEigenvalue
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.LiminfLimsup
import CslibFrontier.Foundations.Combinatorics.Expander.AlonBoppana
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lower bounds for the second eigenvalue of a regular simple graph

If two disjointly supported weights on the vertices of a regular graph have no edge between their
supports, then the second adjacency eigenvalue is at least the smaller of their Rayleigh quotients.
This gives elementary lower bounds for the ratio `λ₂ / n` of a graph with two vertices or two edges
that are far apart. Large regular graphs contain such edges, and so the ratio is asymptotically at
least `2 √(n - 1) / n`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.one_div_sqrt_le_secondEigenvalueRatio`: [Roth2006],
  Proposition 13.11.
* `Cslib.ForMathlib.SimpleGraph.le_secondEigenvalueRatio_of_edges`: [Roth2006],
  equation (13.9).
* `Cslib.ForMathlib.SimpleGraph.exists_forall_sub_le_secondEigenvalueRatio` and
  `Cslib.ForMathlib.SimpleGraph.le_liminf_secondEigenvalueRatio`: [Roth2006], Theorem 13.12.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

open Finset Matrix SimpleGraph Filter

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

/-- Two nonnegative weights with disjoint supports and no edge between the supports bound the second
adjacency eigenvalue from below by any common lower bound of their Rayleigh quotients. -/
theorem le_secondEigenvalueRatio_mul_of_separated [Nontrivial V] (hG : G.IsRegularOfDegree n)
    (hn : 0 < n) {f g : V → ℝ} {μ : ℝ} (hf : 0 < ∑ v, f v) (hg : 0 < ∑ v, g v)
    (hfg : f ⬝ᵥ g = 0) (hAfg : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) = 0)
    (hμf : μ * (f ⬝ᵥ f) ≤ f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f))
    (hμg : μ * (g ⬝ᵥ g) ≤ g ⬝ᵥ (G.adjMatrix ℝ *ᵥ g)) :
    μ ≤ secondEigenvalueRatio G n * n := by
  set a := ∑ v, g v
  set b := ∑ v, f v
  have hsymm : g ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_adjMatrix, dotProduct_comm, hAfg]
  have hpos (h : V → ℝ) (hh : 0 < ∑ v, h v) : 0 < h ⬝ᵥ h := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) fun h0 => ?_
    rw [eq_comm, dotProduct_self_eq_zero] at h0
    simp [h0] at hh
  have h := dotProduct_adjMatrix_mulVec_le_secondEigenvalueRatio hG hn (y := a • f - b • g) (by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
    exact sub_eq_zero.2 (mul_comm _ _))
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hAfg, hsymm, hfg, dotProduct_comm g f, mul_zero, sub_zero,
    zero_sub] at h
  have h₁ := mul_le_mul_of_nonneg_left hμf (mul_self_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left hμg (mul_self_nonneg b)
  have h₃ : 0 < a * a * (f ⬝ᵥ f) + b * b * (g ⬝ᵥ g) := by
    have := hpos f hf; have := hpos g hg; positivity
  refine le_of_mul_le_mul_right ?_ h₃
  linarith

/-- The weight that is `1` at `s` and `1 / √n` at the neighbours of `s`. -/
private noncomputable def star (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (s : V) : V → ℝ :=
  fun u => if u = s then 1 else if G.Adj s u then 1 / √n else 0

omit [Fintype V] in
private theorem star_nonneg (s u : V) : 0 ≤ star G n s u := by
  rw [star]; split_ifs <;> positivity

omit [Fintype V] in
private theorem edist_le_one_of_star_ne_zero {s u : V} (h : star G n s u ≠ 0) :
    G.edist s u ≤ 1 := by
  rw [star] at h
  split_ifs at h with h₁ h₂
  · simp [h₁]
  · exact (SimpleGraph.edist_eq_one_iff_adj.2 h₂).le
  · exact absurd rfl h

private theorem star_dotProduct (s : V) (h : V → ℝ) :
    star G n s ⬝ᵥ h = h s + (1 / √n) * ∑ u ∈ G.neighborFinset s, h u := by
  have hsum : star G n s = Pi.single s 1 + fun u => if G.Adj s u then 1 / √n else 0 := by
    funext u
    by_cases hu : u = s
    · subst hu; simp [star]
    · simp [star, hu]
  rw [hsum, add_dotProduct, single_dotProduct, one_mul, mul_sum]
  congr 1
  simp only [dotProduct, ite_mul, zero_mul, ← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- **[Roth2006], Proposition 13.11**: an `n`-regular graph with two vertices at distance at least
four has `λ₂ / n ≥ 1 / √n`. The distance may be infinite. -/
theorem one_div_sqrt_le_secondEigenvalueRatio [Nontrivial V] (hG : G.IsRegularOfDegree n) {s t : V}
    (hst : 4 ≤ G.edist s t) : 1 / √n ≤ secondEigenvalueRatio G n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [secondEigenvalueRatio]
  have hn' : (0 : ℝ) < n := mod_cast hn
  have hr : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hr2 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have hfar (u v : V) (hu : star G n s u ≠ 0) (hv : star G n t v ≠ 0) : ¬G.edist u v ≤ 1 := by
    intro huv
    have h₁ := edist_le_one_of_star_ne_zero hu
    have h₂ := edist_le_one_of_star_ne_zero hv
    have h₃ : G.edist s t ≤ 1 + 1 + 1 :=
      G.edist_triangle.trans (add_le_add (G.edist_triangle.trans (add_le_add h₁ huv))
        (SimpleGraph.edist_comm.trans_le h₂))
    have h₄ : (4 : ℕ∞) ≤ 3 := hst.trans (h₃.trans_eq (by norm_num))
    exact absurd h₄ (by decide)
  have hsum (s : V) : ∑ u ∈ G.neighborFinset s, star G n s u = √n := by
    rw [sum_congr rfl (g := fun _ => 1 / √(n : ℝ)) fun u hu => by
      have := (G.mem_neighborFinset _ _).1 hu
      simp [star, this, this.ne'], sum_const, card_neighborFinset_eq_degree, hG s, nsmul_eq_mul]
    field_simp
    rw [sq, hr2]
  have hself (s : V) : star G n s s = 1 := by simp [star]
  have hnorm (s : V) : star G n s ⬝ᵥ star G n s = 2 := by
    rw [star_dotProduct, hsum, hself]
    field_simp
    norm_num
  have hform (s : V) : √n * (star G n s ⬝ᵥ star G n s) ≤
      star G n s ⬝ᵥ (G.adjMatrix ℝ *ᵥ star G n s) := by
    rw [hnorm, star_dotProduct]
    simp only [adjMatrix_mulVec_apply]
    rw [hsum]
    have h₁ : (n : ℝ) ≤ ∑ u ∈ G.neighborFinset s, ∑ v ∈ G.neighborFinset u, star G n s v := by
      have : ∑ u ∈ G.neighborFinset s, (1 : ℝ) = n := by
        rw [sum_const, card_neighborFinset_eq_degree, hG s, nsmul_eq_mul, mul_one]
      rw [← this]
      refine sum_le_sum fun u hu => ?_
      rw [← hself s]
      exact single_le_sum (f := fun v => star G n s v) (fun v _ => star_nonneg s v)
        ((G.mem_neighborFinset _ _).2 ((G.mem_neighborFinset _ _).1 hu).symm)
    have h₂ : 1 / √(n : ℝ) * n = √n := by rw [one_div, inv_mul_eq_div, div_eq_iff hr.ne', hr2]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (one_div_pos.2 hr).le
    linarith
  have hpos (s : V) : 0 < ∑ u, star G n s u :=
    sum_pos' (fun u _ => star_nonneg s u) ⟨s, mem_univ _, by rw [hself]; exact one_pos⟩
  have h := le_secondEigenvalueRatio_mul_of_separated hG hn (hpos s) (hpos t)
    (sum_eq_zero fun u _ => by
      by_contra h
      exact hfar u u (left_ne_zero_of_mul h) (right_ne_zero_of_mul h) (by simp))
    (sum_eq_zero fun u _ => by
      by_contra h
      have hu := left_ne_zero_of_mul h
      have := right_ne_zero_of_mul h
      rw [adjMatrix_mulVec_apply] at this
      obtain ⟨v, hv, hv0⟩ := exists_ne_zero_of_sum_ne_zero this
      exact hfar u v hu hv0
        (SimpleGraph.edist_eq_one_iff_adj.2 ((G.mem_neighborFinset _ _).1 hv)).le)
    (hform s) (hform t)
  rw [div_le_iff₀ hr]
  refine le_of_mul_le_mul_right ?_ hr
  rwa [one_mul, mul_assoc, hr2]

/-- **[Roth2006], equation (13.9)**: if the ends of one edge of an `n`-regular graph are at distance
at least `2 κ` from the ends of another, then
`λ₂ / n ≥ (2 √(n - 1) / n) (1 - 1 / κ) + 1 / (κ n)`. -/
theorem le_secondEigenvalueRatio_of_edges [Nontrivial V] (hG : G.IsRegularOfDegree n) {κ : ℕ}
    (hκ : 0 < κ) {u₀ w₀ u₁ w₁ : V} (h₀ : G.Adj u₀ w₀) (h₁ : G.Adj u₁ w₁)
    (hfar : ∀ a ∈ ({u₀, w₀} : Set V), ∀ b ∈ ({u₁, w₁} : Set V), (2 * κ : ℕ) ≤ G.edist a b) :
    2 * √((n : ℝ) - 1) / n * (1 - 1 / κ) + 1 / (κ * n) ≤ secondEigenvalueRatio G n := by
  have hκ' : (0 : ℝ) < κ := mod_cast hκ
  have hn : 0 < n := by
    rw [← hG u₀, ← card_neighborFinset_eq_degree]
    exact card_pos.2 ⟨w₀, (G.mem_neighborFinset _ _).2 h₀⟩
  have hn' : (0 : ℝ) < n := mod_cast hn
  rcases (Nat.succ_le_of_lt hn).eq_or_lt with h1 | h2
  · subst h1
    have hdeg (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w) : v = w := by
      have := card_le_one.1 ((card_neighborFinset_eq_degree G u).trans (hG u)).le
      exact this _ ((G.mem_neighborFinset _ _).2 huv) _ ((G.mem_neighborFinset _ _).2 huw)
    let f (u w : V) : V → ℝ := fun v => if v = u ∨ v = w then 1 else 0
    have hAf (u w : V) (huw : G.Adj u w) : G.adjMatrix ℝ *ᵥ f u w = f u w := by
      have h := (adjMatrix_mulVec_eq_smul_iff hG (x := f u w)).2 fun a b hab => by
        have : (a = u ∨ a = w) ↔ (b = u ∨ b = w) := by
          constructor
          · rintro (rfl | rfl)
            · exact .inr (hdeg _ _ _ hab huw)
            · exact .inl (hdeg _ _ _ hab huw.symm)
          · rintro (rfl | rfl)
            · exact .inr (hdeg _ _ _ hab.symm huw)
            · exact .inl (hdeg _ _ _ hab.symm huw.symm)
        simp only [f, this]
      simpa using h
    have hdisj : f u₀ w₀ ⬝ᵥ f u₁ w₁ = 0 := sum_eq_zero fun v _ => by
      by_contra h
      have ha : v = u₀ ∨ v = w₀ := by
        by_contra h'; exact left_ne_zero_of_mul h (by simp only [f, h', ite_false])
      have hb : v = u₁ ∨ v = w₁ := by
        by_contra h'; exact right_ne_zero_of_mul h (by simp only [f, h', ite_false])
      have := hfar v (by simpa using ha) v (by simpa using hb)
      rw [SimpleGraph.edist_self] at this
      have := Nat.cast_eq_zero.1 (le_antisymm this zero_le)
      omega
    have hpos (u w : V) : 0 < ∑ v, f u w v :=
      sum_pos' (fun v _ => by simp only [f]; split_ifs <;> norm_num) ⟨u, mem_univ _, by simp [f]⟩
    have h := le_secondEigenvalueRatio_mul_of_separated (μ := 1) hG one_pos (hpos u₀ w₀)
      (hpos u₁ w₁) hdisj (by rw [hAf _ _ h₁, hdisj]) (by rw [hAf _ _ h₀, one_mul])
      (by rw [hAf _ _ h₁, one_mul])
    have hκ1 : 1 / (κ : ℝ) ≤ 1 := (div_le_one hκ').2 (mod_cast hκ)
    simp only [Nat.succ_eq_add_one, zero_add, Nat.cast_one, sub_self, Real.sqrt_zero, mul_zero,
      zero_div, zero_mul, mul_one] at h ⊢
    exact hκ1.trans h
  obtain ⟨R, hR, rfl⟩ := RotationMap.exists_isSimple_toSimpleGraph_eq hG
  have : NeZero n := ⟨hn.ne'⟩
  have hreach (r : ℕ) (u v : V) (h : R.ReachableIn r u v) : R.toSimpleGraph.edist u v ≤ r := by
    induction r generalizing v with
    | zero => rw [(R.reachableIn_zero u v).1 h]; simp
    | succ r ih =>
      rcases (R.reachableIn_succ r u v).1 h with h | ⟨w, i, hw, rfl⟩
      · exact (ih v h).trans (by exact_mod_cast r.le_succ)
      · have hadj : R.toSimpleGraph.Adj w (R.neighbor w i) := hR.toSimpleGraph_adj_iff.2 ⟨i, rfl⟩
        refine SimpleGraph.edist_triangle.trans ((add_le_add (ih w hw)
          (SimpleGraph.edist_eq_one_iff_adj.2 hadj).le).trans ?_)
        push_cast; rfl
  have hsep : R.EdgeBallSeparated u₀ w₀ u₁ w₁ (κ - 1) := fun v hv hv' => by
    obtain ⟨a, ha, hav⟩ : ∃ a ∈ ({u₀, w₀} : Set V), R.toSimpleGraph.edist a v ≤ (κ - 1 + 1 : ℕ) :=
      hv.elim (fun h => ⟨u₀, by simp, hreach _ _ _ h⟩) fun h => ⟨w₀, by simp, hreach _ _ _ h⟩
    obtain ⟨b, hb, hbv⟩ : ∃ b ∈ ({u₁, w₁} : Set V), R.toSimpleGraph.edist b v ≤ (κ - 1 : ℕ) :=
      hv'.elim (fun h => ⟨u₁, by simp, hreach _ _ _ h⟩) fun h => ⟨w₁, by simp, hreach _ _ _ h⟩
    have h := (hfar a ha b hb).trans (SimpleGraph.edist_triangle.trans
      (add_le_add hav (SimpleGraph.edist_comm.trans_le hbv)))
    have h' : 2 * κ ≤ κ - 1 + 1 + (κ - 1) := by exact_mod_cast h
    omega
  have h := R.alonBoppana_secondEigenvalue_ge (by rwa [Fintype.card_fin]) (κ - 1) u₀ w₀ u₁ w₁
    (hR.toSimpleGraph_adj_iff.1 h₀) (hR.toSimpleGraph_adj_iff.1 h₁) hsep
  have hr := secondEigenvalueRatio_eq hR
  rw [Fintype.card_fin] at h hr
  rw [← hr, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hκ.ne'), Nat.cast_one, sub_add_cancel] at h
  refine le_of_mul_le_mul_left (le_of_eq_of_le ?_ h) hn'
  field_simp
  ring

/-- **[Roth2006], Theorem 13.12, uniform form**: for every degree `n` and every `ε > 0`, all
`n`-regular graphs with sufficiently many vertices have `λ₂ / n ≥ 2 √(n - 1) / n - ε`. -/
theorem exists_forall_sub_le_secondEigenvalueRatio (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (W : Type*) [Fintype W] [DecidableEq W] [Nontrivial W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.IsRegularOfDegree n → M ≤ Fintype.card W →
        2 * √((n : ℝ) - 1) / n - ε ≤ secondEigenvalueRatio H n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun W _ _ _ H _ _ _ => by simp [secondEigenvalueRatio, hε.le]⟩
  have hn' : (0 : ℝ) < n := mod_cast hn
  set A := 2 * √((n : ℝ) - 1) / n with hA
  have hA₀ : 0 ≤ A := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (A / ε)
  have hκ : 0 < k + 1 := k.succ_pos
  refine ⟨(n + 1) ^ (2 * (k + 1) + 1) + 1, fun W _ _ _ H _ hH hW => ?_⟩
  obtain ⟨u₀⟩ : Nonempty W := inferInstance
  have hnb (u : W) : ∃ w, H.Adj u w := by
    have : 0 < #(H.neighborFinset u) := by rw [card_neighborFinset_eq_degree, hH u]; exact hn
    obtain ⟨w, hw⟩ := card_pos.1 this
    exact ⟨w, (H.mem_neighborFinset _ _).1 hw⟩
  classical
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ¬H.edist u₀ u₁ ≤ (2 * (k + 1) + 1 : ℕ) := by
    by_contra! h
    have := H.card_edist_le_le (D := n) (fun v => (hH v).le) u₀ (2 * (k + 1) + 1)
    rw [filter_true_of_mem fun v _ => h v, card_univ] at this
    omega
  obtain ⟨w₀, hw₀⟩ := hnb u₀
  obtain ⟨w₁, hw₁⟩ := hnb u₁
  have h := le_secondEigenvalueRatio_of_edges hH hκ hw₀ hw₁ fun a ha b hb => by
    by_contra! hlt
    refine hu₁ ?_
    have h₁ : H.edist u₀ a ≤ 1 := by
      rcases ha with rfl | rfl
      · simp
      · exact (SimpleGraph.edist_eq_one_iff_adj.2 hw₀).le
    have h₂ : H.edist b u₁ ≤ 1 := by
      rcases hb with rfl | rfl
      · simp
      · exact (SimpleGraph.edist_eq_one_iff_adj.2 hw₁.symm).le
    have h₃ : H.edist a b ≤ (2 * (k + 1) : ℕ) := hlt.le
    have h₄ : H.edist a b ≤ (2 * (k + 1) - 1 : ℕ) := by
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      rw [← hd] at hlt ⊢
      have : d < 2 * (k + 1) := by exact_mod_cast hlt
      exact_mod_cast Nat.le_sub_one_of_lt this
    refine (SimpleGraph.edist_triangle.trans (add_le_add (SimpleGraph.edist_triangle.trans
      (add_le_add h₁ h₄)) h₂)).trans ?_
    have : 1 + (2 * (k + 1) - 1) + 1 ≤ 2 * (k + 1) + 1 := by omega
    exact_mod_cast this
  refine le_trans ?_ h
  have hk' : A / ((k + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hk
    push_cast
    nlinarith
  have h₀ : 0 ≤ 1 / (((k + 1 : ℕ) : ℝ) * n) := by positivity
  have h₁ : A * (1 - 1 / ((k + 1 : ℕ) : ℝ)) = A - A / ((k + 1 : ℕ) : ℝ) := by ring
  rw [h₁]
  linarith

/-- **[Roth2006], Theorem 13.12**: along every sequence of distinct `n`-regular graphs, the limit
inferior of `λ₂ / n` is at least `2 √(n - 1) / n`. The graphs have at least two vertices and the
vertex sets `{0, …, m i + 1}`. Graphs that are not isomorphic are in particular distinct. -/
theorem le_liminf_secondEigenvalueRatio (n : ℕ) {m : ℕ → ℕ}
    (H : ∀ i, SimpleGraph (Fin (m i + 2))) [∀ i, DecidableRel (H i).Adj]
    (hreg : ∀ i, (H i).IsRegularOfDegree n)
    (hinj : Function.Injective fun i => (⟨m i, H i⟩ : Σ k, SimpleGraph (Fin (k + 2)))) :
    2 * √((n : ℝ) - 1) / n ≤ liminf (fun i => secondEigenvalueRatio (H i) n) atTop := by
  have hbdd (i : ℕ) : secondEigenvalueRatio (H i) n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [secondEigenvalueRatio]
    · exact secondEigenvalueRatio_le_one (hreg i) hn
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← sub_le_iff_le_add]
  obtain ⟨M, hM⟩ := exists_forall_sub_le_secondEigenvalueRatio n hε
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hbdd) ?_
  classical
  have hfin : {i | m i < M}.Finite := by
    refine ((finite_toSet ((range M).sigma fun k =>
      (univ : Finset (SimpleGraph (Fin (k + 2)))))).preimage hinj.injOn).subset fun i hi => ?_
    simpa using hi
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [hfin.compl_mem_cofinite] with i hi
  refine hM _ (H i) (hreg i) ?_
  have : M ≤ m i := not_lt.1 hi
  simp only [Fintype.card_fin]
  omega

end Cslib.ForMathlib.SimpleGraph
