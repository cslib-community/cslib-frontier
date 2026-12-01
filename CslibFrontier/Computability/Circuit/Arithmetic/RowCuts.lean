/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Foundations.Data.MvPolynomial.HomogeneousComponent
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Balanced cuts of the set-multilinear part of a circuit

**[OpenAI2026HamiltonianPermanent, Lemma 3.2 (Balanced cuts)].** Let the variables be sorted
into `d ≥ 2` rows (`row : ι → Fin d`). The *row multidegree* of a monomial counts its variables in
each row, and the component of a polynomial of row multidegree `m`
(`Cslib.Circuits.Arithmetic.RowCuts.comp`) is a weighted homogeneous component. The coefficients
that use one variable from each row form the component of the full row multidegree
(`Cslib.Circuits.Arithmetic.RowCuts.full`). A row set `J` is *balanced* if `d ≤ 3 |J| ≤ 2d`
(`Cslib.Circuits.Arithmetic.RowCuts.cuts`).

If `P` is computed within `s` nodes, its full component is a sum over the balanced row sets `J`
of at most `s` products `c_{h,J} p_{h,J}`, where `p_{h,J}` has row multidegree `J` and `c_{h,J}`
has the complementary row multidegree (`Cslib.Circuits.Arithmetic.RowCuts.exists_cut_sum`). So
the coefficient tensor is a sum of at most `2^d` tensors
(`Cslib.Circuits.Arithmetic.RowCuts.card_cuts_le`), one per balanced cut, each of rank at most
`s` across its cut: `p_{h,J}` involves only the rows of `J` and `c_{h,J}` only the others
(`Cslib.Circuits.Arithmetic.RowCuts.le_of_mem_vars`). The paper's bound is `2^{O(d)} (s + 1)`.

The proof follows the paper's parse-tree argument in the form of a forward induction over the
nodes. The component of row multidegree `m` of a product is the sum over `a + b = m` of the
products of the components; when `3 |m| > 2d`, the larger of `a`, `b` either still has more than
`2d/3` rows, where the induction applies, or is balanced, and then its component is an *exit*.
Every row multidegree below the full one has entries `0` and `1`, so the row multidegrees are the
row sets of the paper. The statement for border size (closures) is not formalized.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 3.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open MvPolynomial Finset

namespace Cslib.Circuits.Arithmetic.RowCuts

variable {K : Type} [CommRing K] {ι : Type} {d : ℕ} (row : ι → Fin d)

/-- The row weight of a variable: one in its row. -/
@[expose] noncomputable def rowWt (v : ι) : Fin d →₀ ℕ := Finsupp.single (row v) 1

/-- The component of row multidegree `m`. -/
@[expose] noncomputable def comp (m : Fin d →₀ ℕ) : MvPolynomial ι K →ₗ[K] MvPolynomial ι K :=
  weightedHomogeneousComponent (rowWt row) m

/-- The full row multidegree: one variable from each row. -/
@[expose] noncomputable def full (d : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm 1

/-- The balanced row multidegrees below `m`: `J ≤ m` with `d ≤ 3 |J| ≤ 2d`. -/
@[expose] noncomputable def cuts (m : Fin d →₀ ℕ) : Finset (Fin d →₀ ℕ) :=
  (Iic m).filter fun J => d ≤ 3 * J.degree ∧ 3 * J.degree ≤ 2 * d

theorem degree_full : (full d).degree = d := by
  rw [Finsupp.degree_eq_sum]
  simp [full]

/-- There are at most `2^d` balanced row sets. -/
theorem card_cuts_le : (cuts (full d)).card ≤ 2 ^ d := by
  refine (card_filter_le _ _).trans ?_
  rw [Finsupp.card_Iic]
  simp [full]

/-- A polynomial of row multidegree `J` only involves variables in the rows of `J`. -/
theorem le_of_mem_vars {J : Fin d →₀ ℕ} {p : MvPolynomial ι K}
    (hp : p.IsWeightedHomogeneous (rowWt row) J) {v : ι} (hv : v ∈ MvPolynomial.vars p) :
    1 ≤ J (row v) := by
  classical
  obtain ⟨μ, hμ, hμv⟩ := (MvPolynomial.mem_vars_iff_mem_support v).1 hv
  have hw := hp (mem_support_iff.1 hμ)
  rw [← hw, Finsupp.weight_apply, Finsupp.sum_apply]
  have hle : μ v • rowWt row v (row v) ≤ μ.sum fun u k => (k • rowWt row u) (row v) := by
    rw [Finsupp.sum]
    exact single_le_sum (f := fun u => (μ u • rowWt row u) (row v)) (fun _ _ => Nat.zero_le _)
      hμv
  have h1 : μ v • rowWt row v (row v) = μ v := by simp [rowWt]
  have h2 : 1 ≤ μ v := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hμv)
  simp only [Finsupp.smul_apply] at hle ⊢
  omega

/-! ### Decompositions over exits -/

variable (l : ℕ → MvPolynomial ι K) (s : ℕ)

/-- `Q` is a sum, over the balanced `J ≤ m` and the nodes `h < s`, of products of a polynomial of
row multidegree `m - J` and the component of row multidegree `J` of the node `h`. -/
def Dec (m : Fin d →₀ ℕ) (Q : MvPolynomial ι K) : Prop :=
  ∃ c : ℕ → (Fin d →₀ ℕ) → MvPolynomial ι K,
    (∀ h J, (c h J).IsWeightedHomogeneous (rowWt row) (m - J)) ∧
      Q = ∑ h ∈ range s, ∑ J ∈ cuts m, c h J * comp row J (l h)

variable {row l s}

theorem Dec.zero (m : Fin d →₀ ℕ) : Dec row l s m 0 :=
  ⟨fun _ _ => 0, fun _ _ => isWeightedHomogeneous_zero _ _ _, by simp⟩

theorem Dec.add {m : Fin d →₀ ℕ} {Q Q' : MvPolynomial ι K} (h : Dec row l s m Q)
    (h' : Dec row l s m Q') : Dec row l s m (Q + Q') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c + c', fun h J => (hc h J).add (hc' h J), by
    simp only [Pi.add_apply, add_mul, sum_add_distrib]⟩

theorem Dec.sum {m : Fin d →₀ ℕ} {α : Type} (S : Finset α) {Q : α → MvPolynomial ι K}
    (h : ∀ a ∈ S, Dec row l s m (Q a)) : Dec row l s m (∑ a ∈ S, Q a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Dec.zero m
  | insert a S ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Multiplying by a polynomial of row multidegree `b` raises the row multidegree by `b`. -/
theorem Dec.mul_left {a b : Fin d →₀ ℕ} {A Q : MvPolynomial ι K}
    (hA : A.IsWeightedHomogeneous (rowWt row) b) (h : Dec row l s a Q) :
    Dec row l s (a + b) (A * Q) := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun h J => if J ∈ cuts a then A * c h J else 0, fun h J => ?_, ?_⟩
  · dsimp only
    split_ifs with hJ
    · have hJa : J ≤ a := mem_Iic.1 (mem_filter.1 hJ).1
      have : a + b - J = b + (a - J) := by
        rw [add_comm a b, add_tsub_assoc_of_le hJa]
      rw [this]
      exact hA.mul (hc h J)
    · exact isWeightedHomogeneous_zero _ _ _
  · rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum]
    have hsub : cuts a ⊆ cuts (a + b) := fun J hJ => by
      simp only [cuts, mem_filter, mem_Iic] at hJ ⊢
      exact ⟨hJ.1.trans le_self_add, hJ.2⟩
    rw [← sum_subset hsub fun J _ hJ => by simp [hJ]]
    refine sum_congr rfl fun J hJ => ?_
    simp only [hJ, ite_true, mul_assoc]

/-- A balanced component of a node, times a polynomial of the complementary row multidegree. -/
theorem Dec.exit {m a : Fin d →₀ ℕ} (ha : a ∈ cuts m) {h₀ : ℕ} (hh₀ : h₀ < s)
    {A : MvPolynomial ι K} (hA : A.IsWeightedHomogeneous (rowWt row) (m - a)) :
    Dec row l s m (A * comp row a (l h₀)) := by
  classical
  refine ⟨fun h J => if h = h₀ ∧ J = a then A else 0, fun h J => ?_, ?_⟩
  · dsimp only
    split_ifs with hJ
    · rw [hJ.2]
      exact hA
    · exact isWeightedHomogeneous_zero _ _ _
  · rw [sum_eq_single h₀, sum_eq_single a]
    · simp
    · intro J _ hJ
      simp [hJ]
    · exact fun h => absurd ha h
    · intro h _ hh
      exact sum_eq_zero fun J _ => by simp [hh]
    · exact fun h => absurd (mem_range.2 hh₀) h

/-! ### The induction over the nodes -/

theorem le_full_of_le {a m : Fin d →₀ ℕ} (ha : a ≤ m) (hm : m ≤ full d) : a ≤ full d :=
  ha.trans hm

/-- **The exits of the nodes.** For a straight-line program and every row multidegree `m ≤ full`
with `3 |m| > 2d`, the component of row multidegree `m` of each node is a sum over the exits. -/
theorem dec_comp (hd : 2 ≤ d)
    (hl : ∀ k < s, (∃ i, l k = X i) ∨ (∃ a, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) :
    ∀ k < s, ∀ m : Fin d →₀ ℕ, m ≤ full d → 2 * d < 3 * m.degree →
      Dec row l s m (comp row m (l k)) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk m hm hdeg
    have hm2 : 2 ≤ m.degree := by omega
    rcases hl k hk with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
    · rw [hi, comp, (isWeightedHomogeneous_X K (rowWt row) i).weightedHomogeneousComponent_ne]
      · exact Dec.zero m
      · intro h
        have h1 : (rowWt row i).degree = 1 := by simp [rowWt]
        have h2 := congrArg Finsupp.degree h
        omega
    · rw [ha, comp, (isWeightedHomogeneous_C (rowWt row) a).weightedHomogeneousComponent_ne]
      · exact Dec.zero m
      · intro h
        have h2 := congrArg Finsupp.degree h
        simp only [map_zero] at h2
        omega
    · rw [hij, map_add]
      exact (ih i hi (by omega) m hm hdeg).add (ih j hj (by omega) m hm hdeg)
    · rw [hij, comp, weightedHomogeneousComponent_mul_eq_sum]
      refine Dec.sum _ fun ab hab => ?_
      have hsum : ab.1 + ab.2 = m := mem_antidiagonal.1 hab
      have hdsum : ab.1.degree + ab.2.degree = m.degree := by rw [← map_add, hsum]
      have ha_le : ab.1 ≤ m := hsum ▸ le_self_add
      have hb_le : ab.2 ≤ m := hsum ▸ le_add_self
      have hca := weightedHomogeneousComponent_isWeightedHomogeneous (R := K) (w := rowWt row)
        ab.1 (l i)
      have hcb := weightedHomogeneousComponent_isWeightedHomogeneous (R := K) (w := rowWt row)
        ab.2 (l j)
      rcases le_total ab.2.degree ab.1.degree with hab' | hab'
      · -- the first factor is the larger
        by_cases hbig : 2 * d < 3 * ab.1.degree
        · have h := (ih i hi (by omega) ab.1 (ha_le.trans hm) hbig).mul_left hcb
          rw [hsum] at h
          rw [mul_comm]
          exact h
        · have hcut : ab.1 ∈ cuts m := by
            simp only [cuts, mem_filter, mem_Iic]
            exact ⟨ha_le, by omega, by omega⟩
          have hrest : m - ab.1 = ab.2 := by rw [← hsum, add_tsub_cancel_left]
          rw [mul_comm]
          exact Dec.exit hcut (by omega) (hrest ▸ hcb)
      · -- the second factor is the larger
        by_cases hbig : 2 * d < 3 * ab.2.degree
        · have h := (ih j hj (by omega) ab.2 (hb_le.trans hm) hbig).mul_left hca
          rw [add_comm, hsum] at h
          exact h
        · have hcut : ab.2 ∈ cuts m := by
            simp only [cuts, mem_filter, mem_Iic]
            exact ⟨hb_le, by omega, by omega⟩
          have hrest : m - ab.2 = ab.1 := by rw [← hsum, add_tsub_cancel_right]
          exact Dec.exit hcut (by omega) (hrest ▸ hca)

/-- **Balanced cuts** [OpenAI2026HamiltonianPermanent, Lemma 3.2]: if `P` is computed within `s`
nodes and `d ≥ 2`, its component using one variable from each row is a sum, over the balanced row
sets `J`, of at most `s` products of a polynomial of row multidegree `full - J` and one of row
multidegree `J`. -/
theorem exists_cut_sum (hd : 2 ≤ d) {P : MvPolynomial ι K} (hP : ComputedWithin P s) :
    ∃ c p : ℕ → (Fin d →₀ ℕ) → MvPolynomial ι K,
      (∀ h J, (c h J).IsWeightedHomogeneous (rowWt row) (full d - J)) ∧
      (∀ h J, (p h J).IsWeightedHomogeneous (rowWt row) J) ∧
      comp row (full d) P = ∑ J ∈ cuts (full d), ∑ h ∈ range s, c h J * p h J := by
  obtain ⟨l, hl, kout, hkout, hPl⟩ := hP.exists_steps
  obtain ⟨c, hc, hdec⟩ := dec_comp (row := row) (l := l) hd hl kout hkout (full d) le_rfl
    (by rw [degree_full]; omega)
  refine ⟨c, fun h J => comp row J (l h), hc, fun h J =>
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  rw [← hPl, hdec, sum_comm]

end Cslib.Circuits.Arithmetic.RowCuts
