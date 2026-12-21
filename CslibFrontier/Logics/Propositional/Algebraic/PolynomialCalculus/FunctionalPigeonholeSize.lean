/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphFunctionalPigeonhole
public import CslibFrontier.Logics.Propositional.Pigeonhole.Variants
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Axioms
import CslibFrontier.Foundations.Data.MvPolynomial.Support
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SizeDegree
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.ThreeXORSeparation
import CslibFrontier.Tactic.LinarithCast

/-!
# Size lower bounds for the functional pigeonhole principle by restriction to a graph

[Mikša and Nordström, Theorem 5.9][MiksaNordstrom2024]: the functional pigeonhole principle
`FPHP^{n+1}_n` has `PC` and `PCR` refutations only of exponential size. The formula
`FPHP(G)` of a bipartite graph `G` is the restriction of `FPHP^m_n` that sets the variable of every
non-edge to `false`. A refutation of `FPHP^m_n` becomes one of `FPHP(G)` by substituting `0` for
these variables, without more monomials, so the size bound of `FPHP(G)` (Theorem 5.8,
`GraphFunctionalPigeonhole.lean`) holds for `FPHP^m_n`. The variables of `FPHP(G)` are the edges
of `G`, at most `d m` of them, whereas `FPHP^m_n` has `m n`: the restriction is what makes the
size–degree tradeoff `Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size` give an exponential
bound.

## Main results

* `Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size_of_restrict`: a size lower bound for a refutation
  of a system `F₁` from a substitution of variables and constants that sends `F₁` to `0` and to
  the inputs of a system `F₂` of high refutation degree.
* `Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_functionalPigeonhole`,
  `Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_functionalPigeonhole`: the size bound of
  `FPHP^m_n` for `PC` and `PCR` from a boundary expander `G` of bounded left degree.
* `Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_functionalPigeonhole_succ`,
  `Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_functionalPigeonhole_succ`: `FPHP^{n+1}_n` needs
  `exp (n / 2 ^ 106)` monomials in `PC` and `exp (n / 2 ^ 107)` in `PCR` for `n ≥ 2 ^ 53`, from the
  left-degree-3 boundary expanders of `exists_threeXOR_boundaryExpander`.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, Theorems 5.8 and 5.9
-/

public section

namespace Cslib.Logic.PL.PC

open Finset MvPolynomial Cslib.Bipartite Cslib.Logic.PL.CNF Cslib.Logic.PL.Algebraic

section Restriction

variable {σ τ R : Type*} [CommRing R]

/-- Substituting a variable or a constant for each variable does not increase the number of
monomials. -/
theorem card_support_aeval_le {g : σ → MvPolynomial τ R}
    (hg : ∀ v, (∃ w, g v = X w) ∨ ∃ c, g v = C c) (p : MvPolynomial σ R) :
    #(aeval g p).support ≤ #p.support := by
  classical
  have hC : ∀ c : R, #(C c : MvPolynomial τ R).support ≤ 1 := fun c => by
    rw [C_apply]; exact card_support_monomial_le_one _ _
  have hone : ∀ v, #(g v).support ≤ 1 := fun v => (hg v).elim
    (fun ⟨w, hw⟩ => hw ▸ card_support_monomial_le_one _ _) fun ⟨c, hc⟩ => hc ▸ hC c
  have hpow : ∀ (v : σ) (k : ℕ), #(g v ^ k).support ≤ 1 := by
    intro v k
    induction k with
    | zero => rw [pow_zero, ← C_1]; exact hC 1
    | succ k ih =>
      rw [pow_succ]
      exact (card_support_mul_le _ _).trans (by simpa using Nat.mul_le_mul ih (hone v))
  have hprod : ∀ (T : Finset σ) (f : σ → ℕ), #(∏ i ∈ T, g i ^ f i).support ≤ 1 := by
    intro T f
    induction T using Finset.induction_on with
    | empty => rw [prod_empty, ← C_1]; exact hC 1
    | insert a T ha ih =>
      rw [prod_insert ha]
      exact (card_support_mul_le _ _).trans (by simpa using Nat.mul_le_mul (hpow a (f a)) ih)
  have hterm : ∀ (s : σ →₀ ℕ) (a : R), #(aeval g (monomial s a)).support ≤ 1 := by
    intro s a
    rw [aeval_monomial, algebraMap_eq]
    exact (card_support_mul_le _ _).trans (by
      simpa [Finsupp.prod] using Nat.mul_le_mul (hC a) (hprod s.support s))
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (card_le_card support_sum).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_card_nsmul _ _ 1 fun s _ => hterm s _

/-- If every input of `F₁` is `0` or an input of `F₂`, a refutation of `F₁` of degree `d` is one of
`F₂`. -/
theorem RefutableInDegree.of_forall_eq_zero_or_mem [Nontrivial R] {F₁ F₂ : List (MvPolynomial σ R)}
    {d : ℕ} (h : RefutableInDegree F₁ d) (hF : ∀ f ∈ F₁, f = 0 ∨ f ∈ F₂) :
    RefutableInDegree F₂ d :=
  h.aeval_of_totalDegree_le_one (g := X) (fun v => totalDegree_X_le v) fun f hf hd => by
    rcases hF f hf with rfl | hf2
    · simp
    · simpa [aeval_X_left_apply] using mem_derivable_of_mem hf2 hd

/-- **A size lower bound through a substitution.** Let `ls` be a polynomial calculus refutation of
`F₁`, and let `g` substitute a variable or a constant for every variable, so that every input of
`F₁` becomes `0` or an input of `F₂`, and every variable of `τ` has its Boolean axiom among the
images. If every refutation of `F₂` has degree at least `D`, and the inputs of `F₂` have degree at
most `d₀`, then `ls` has at least `exp ((D - d₀ - 2) ^ 2 / (4 N))` monomials, where `N` is the
number of variables of `τ`. -/
theorem IsProof.exp_sq_div_le_size_of_restrict [Nontrivial R] [Fintype τ]
    {F₁ ls : List (MvPolynomial σ R)} {F₂ : List (MvPolynomial τ R)} {g : σ → MvPolynomial τ R}
    {d₀ D : ℕ} (h : IsProof F₁ ls) (h1 : 1 ∈ ls) (hg : ∀ v, (∃ w, g v = X w) ∨ ∃ c, g v = C c)
    (hmap : ∀ f ∈ F₁, aeval g f = 0 ∨ aeval g f ∈ F₂)
    (hbool : ∀ y : τ, ∃ f ∈ F₁, aeval g f = boolAxiom y)
    (hF : ∀ f ∈ F₂, f.totalDegree ≤ d₀) (hD : ∀ e, RefutableInDegree F₂ e → D ≤ e)
    (hgap : d₀ + 2 ≤ D) :
    Real.exp (((D : ℝ) - d₀ - 2) ^ 2 / (4 * Fintype.card τ)) ≤ size ls := by
  have hmap' : ∀ f ∈ F₁.map (aeval g), f = 0 ∨ f ∈ F₂ := fun f hf => by
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf
    exact hmap f' hf'
  refine ((h.map_aeval hg).exp_sq_div_le_size (List.mem_map.2 ⟨1, h1, map_one _⟩)
    (fun y => by
      obtain ⟨f, hf, hfy⟩ := hbool y
      exact List.mem_map.2 ⟨f, hf, hfy⟩)
    (fun f hf => by
      rcases hmap' f hf with rfl | hf2
      · simp
      · exact hF f hf2)
    (fun e he => hD e (he.of_forall_eq_zero_or_mem hmap')) hgap).trans (Nat.cast_le.2 ?_)
  simp only [size, List.map_map]
  exact List.sum_le_sum fun p _ => card_support_aeval_le hg p

end Restriction

section Boolean

variable {m n : ℕ} {𝕜 : Type*} [CommRing 𝕜] {G : Fin m → Fin n → Bool}

/-- The substitution of `FPHP^m_n` into `FPHP(G)`: the variable of an edge stays, the variable of
a non-edge becomes `0`. -/
private noncomputable def edgeSubst (G : Fin m → Fin n → Bool) (𝕜 : Type*) [CommRing 𝕜]
    (e : Fin m × Fin n) : MvPolynomial {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜 :=
  if h : G e.1 e.2 = true then X ⟨e, h⟩ else 0

private theorem edgeSubst_cases (e : Fin m × Fin n) :
    (∃ w, edgeSubst G 𝕜 e = X w) ∨ ∃ c, edgeSubst G 𝕜 e = C c := by
  unfold edgeSubst
  split_ifs with h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨0, by simp⟩

private theorem toBoolPoly_negPair {V : Type*} (a b : V) :
    Clause.toBoolPoly 𝕜 ([(a, false), (b, false)] : Clause V) = X a * X b := by
  simp [Clause.toBoolPoly_cons, Literal.truthPoly]

/-- The substitution turns the pigeon clause of `u` in `PHP^m_n` into that in `PHP(G)`. -/
private theorem aeval_edgeSubst_pigeonClause (u : Fin m) :
    aeval (edgeSubst G 𝕜) (Clause.toBoolPoly 𝕜 (pigeonClause n u)) =
      Clause.toBoolPoly 𝕜 (graphPigeonClause G u) := by
  have key : ∀ L : List (Fin n),
      aeval (edgeSubst G 𝕜) (Clause.toBoolPoly 𝕜
        (L.map fun j => ((u, j), true) : Clause (Fin m × Fin n))) =
      Clause.toBoolPoly 𝕜 (L.filterMap fun v =>
        if h : G u v = true then some (⟨(u, v), h⟩, true) else none :
          Clause {e : Fin m × Fin n // G e.1 e.2 = true}) := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      by_cases h : G u j = true
      · simp [Clause.toBoolPoly_cons, ih, Literal.truthPoly, edgeSubst, h]
      · simp [Clause.toBoolPoly_cons, ih, Literal.truthPoly, edgeSubst, h]
  exact key (List.finRange n)

/-- Under the substitution, every input of `FPHP^m_n` is `0` or an input of `FPHP(G)`. -/
private theorem aeval_edgeSubst_mem {f : MvPolynomial (Fin m × Fin n) 𝕜}
    (hf : f ∈ (functionalPigeonhole m n).toBoolPolys 𝕜 ++ boolAxioms (Fin m × Fin n) 𝕜) :
    aeval (edgeSubst G 𝕜) f = 0 ∨ aeval (edgeSubst G 𝕜) f ∈
      (graphFunctionalPigeonhole G).toBoolPolys 𝕜 ++
        boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜 := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    refine (mem_functionalPigeonhole.1 hc).elim ?_ fun h => h.elim ?_ ?_
    · rintro ⟨i, rfl⟩
      exact .inr (List.mem_append_left _ (by
        rw [aeval_edgeSubst_pigeonClause]
        exact List.mem_map.2 ⟨_, mem_graphFunctionalPigeonhole.2
          (.inl (mem_graphPigeonhole.2 (.inl ⟨i, rfl⟩))), rfl⟩))
    · rintro ⟨i, j, k, hjk, rfl⟩
      rw [toBoolPoly_negPair, map_mul, aeval_X, aeval_X]
      by_cases hj : G i j = true
      · by_cases hk : G i k = true
        · refine .inr (List.mem_append_left _ ?_)
          simp only [edgeSubst, hj, hk, ↓reduceDIte]
          rw [← toBoolPoly_negPair]
          exact List.mem_map.2 ⟨_, mem_graphFunctionalPigeonhole.2
            (.inr ⟨i, j, k, hj, hk, hjk, rfl⟩), rfl⟩
        · simp [edgeSubst, hk]
      · simp [edgeSubst, hj]
    · rintro ⟨i, k, j, hik, rfl⟩
      rw [holeClause, toBoolPoly_negPair, map_mul, aeval_X, aeval_X]
      by_cases hi : G i j = true
      · by_cases hk : G k j = true
        · refine .inr (List.mem_append_left _ ?_)
          simp only [edgeSubst, hi, hk, ↓reduceDIte]
          rw [← toBoolPoly_negPair]
          exact List.mem_map.2 ⟨_, mem_graphFunctionalPigeonhole.2
            (.inl (mem_graphPigeonhole.2 (.inr ⟨i, k, j, hi, hk, hik, rfl⟩))), rfl⟩
        · simp [edgeSubst, hk]
      · simp [edgeSubst, hi]
  · obtain ⟨e, rfl⟩ := mem_boolAxioms.1 hf
    by_cases h : G e.1 e.2 = true
    · refine .inr (List.mem_append_right _ ?_)
      simpa [boolAxiom, edgeSubst, h] using boolAxiom_mem_boolAxioms (R := 𝕜) (⟨e, h⟩ :
        {e : Fin m × Fin n // G e.1 e.2 = true})
    · simp [boolAxiom, edgeSubst, h]

end Boolean

section Twin

variable {m n : ℕ} {𝕜 : Type*} [CommRing 𝕜] {G : Fin m → Fin n → Bool}

/-- The substitution of the twin-variable `FPHP^m_n` into `FPHP(G)`: the literals of an edge stay,
the true literal of a non-edge becomes `0` and its false literal `1`. -/
private noncomputable def edgeSubstTwin (G : Fin m → Fin n → Bool) (𝕜 : Type*) [CommRing 𝕜]
    (l : Literal (Fin m × Fin n)) :
    MvPolynomial (Literal {e : Fin m × Fin n // G e.1 e.2 = true}) 𝕜 :=
  if h : G l.1.1 l.1.2 = true then X (⟨l.1, h⟩, l.2) else if l.2 then 0 else 1

private theorem edgeSubstTwin_cases (l : Literal (Fin m × Fin n)) :
    (∃ w, edgeSubstTwin G 𝕜 l = X w) ∨ ∃ c, edgeSubstTwin G 𝕜 l = C c := by
  unfold edgeSubstTwin
  split_ifs with h h'
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨0, by simp⟩
  · exact .inr ⟨1, by simp⟩

/-- The squarefree polynomial of the pigeon clause of `u` in `PHP(G)` is the product of the
substituted false literals of the row of `u`. -/
private theorem toPCRPoly_graphPigeonClause (u : Fin m) :
    Clause.toPCRPoly (graphPigeonClause G u) 𝕜 =
      ∏ j : Fin n, edgeSubstTwin G 𝕜 ((u, j), false) := by
  have key : ∀ L : List (Fin n), L.Nodup →
      Clause.toPCRPoly (L.filterMap fun v =>
        if h : G u v = true then some (⟨(u, v), h⟩, true) else none :
          Clause {e : Fin m × Fin n // G e.1 e.2 = true}) 𝕜 =
      (L.map fun j => edgeSubstTwin G 𝕜 ((u, j), false)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      intro hL
      rw [List.nodup_cons] at hL
      by_cases h : G u j = true
      · have hnot : (⟨(u, j), h⟩, true) ∉ (L.filterMap fun v =>
            if h : G u v = true then some (⟨(u, v), h⟩, true) else none :
              Clause {e : Fin m × Fin n // G e.1 e.2 = true}) := by
          intro hmem
          obtain ⟨a, ha, haj⟩ := List.mem_filterMap.1 hmem
          split_ifs at haj with hau
          obtain rfl : a = j := by simpa using haj
          exact hL.1 ha
        simp only [List.filterMap_cons, h, ↓reduceDIte, List.map_cons, List.prod_cons]
        rw [Clause.toPCRPoly_cons_of_not_mem hnot, ih hL.2]
        simp [edgeSubstTwin, h, Std.Sat.Literal.negate]
      · simp [h, ih hL.2, edgeSubstTwin]
  rw [Fin.prod_univ_def]
  exact key _ (List.nodup_finRange n)

/-- Under the twin substitution, every input of `FPHP^m_n` is `0` or an input of `FPHP(G)`. -/
private theorem aeval_edgeSubstTwin_mem {f : MvPolynomial (Literal (Fin m × Fin n)) 𝕜}
    (hf : f ∈ (functionalPigeonhole m n).toPCRPolys 𝕜) :
    aeval (edgeSubstTwin G 𝕜) f = 0 ∨ aeval (edgeSubstTwin G 𝕜) f ∈
      (graphFunctionalPigeonhole G).toPCRPolys 𝕜 := by
  rcases mem_functionalPigeonhole_toPCRPolys_iff.1 hf with ⟨i, rfl⟩ | hsh
  · refine .inr (List.mem_append_left _ ?_)
    rw [map_prod]
    simp only [aeval_X]
    rw [← toPCRPoly_graphPigeonClause]
    exact List.mem_map.2 ⟨_, mem_graphFunctionalPigeonhole.2
      (.inl (mem_graphPigeonhole.2 (.inl ⟨i, rfl⟩))), rfl⟩
  rcases hsh with ⟨i, j, k, hjk, rfl⟩ | ⟨i, k, j, hik, rfl⟩ | hax
  · rw [map_mul, aeval_X, aeval_X]
    by_cases hj : G i j = true
    · by_cases hk : G i k = true
      · refine .inr (List.mem_append_left _ ?_)
        simp only [edgeSubstTwin, hj, hk, ↓reduceDIte]
        rw [← toPCRPoly_negative_pair (by simpa using hjk.ne)]
        exact List.mem_map.2 ⟨_, mem_graphFunctionalPigeonhole.2
          (.inr ⟨i, j, k, hj, hk, hjk, rfl⟩), rfl⟩
      · simp [edgeSubstTwin, hk]
    · simp [edgeSubstTwin, hj]
  · rw [map_mul, aeval_X, aeval_X]
    by_cases hi : G i j = true
    · by_cases hk : G k j = true
      · refine .inr (List.mem_append_left _ ?_)
        simp only [edgeSubstTwin, hi, hk, ↓reduceDIte]
        rw [← toPCRPoly_negative_pair (by simpa using hik.ne)]
        exact List.mem_map.2 ⟨_, mem_graphFunctionalPigeonhole.2
          (.inl (mem_graphPigeonhole.2 (.inr ⟨i, k, j, hi, hk, hik, rfl⟩))), rfl⟩
      · simp [edgeSubstTwin, hk]
    · simp [edgeSubstTwin, hi]
  · obtain hc | hb := List.mem_append.1 hax
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
      by_cases h : G v.1 v.2 = true
      · refine .inr ((graphFunctionalPigeonhole G).axioms_subset_toPCRPolys ?_)
        have := PCR.complementAxiom_mem_axioms (R := 𝕜) (⟨v, h⟩ :
          {e : Fin m × Fin n // G e.1 e.2 = true})
        simpa [PCR.complementAxiom, edgeSubstTwin, h] using this
      · simp [PCR.complementAxiom, edgeSubstTwin, h]
    · obtain ⟨l, rfl⟩ := mem_boolAxioms.1 hb
      by_cases h : G l.1.1 l.1.2 = true
      · refine .inr ((graphFunctionalPigeonhole G).axioms_subset_toPCRPolys ?_)
        have := PCR.boolAxiom_mem_axioms (R := 𝕜) ((⟨l.1, h⟩, l.2) :
          Literal {e : Fin m × Fin n // G e.1 e.2 = true})
        simpa [boolAxiom, edgeSubstTwin, h] using this
      · obtain ⟨v, b⟩ := l
        cases b <;> simp [boolAxiom, edgeSubstTwin, h]

end Twin

section Size

variable {m n : ℕ} {𝕜 : Type*} [Field 𝕜] {G : Fin m → Fin n → Bool}

/-- **Theorem 5.9 of [MiksaNordstrom2024] from an expander, for `PC`.** Let `G` be a bipartite graph
between `m` pigeons and `n` holes in which every pigeon has at most `d ≥ 1` neighbours, and every
set of at most `s ≥ 1` pigeons has at least `c` unique neighbours per pigeon. If `d D ≤ c s / 2` and
`max d 2 + 2 ≤ D`, every polynomial calculus refutation of `FPHP^m_n` has at least
`exp ((D - max d 2 - 2) ^ 2 / (4 N))` monomials, where `N` bounds the number of edges of `G`.

The refutation is restricted to `FPHP(G)` by setting the variable of every non-edge to `0`. -/
theorem exp_le_of_pc_refutableInSize_functionalPigeonhole {s c : ℝ} {d D N S : ℕ}
    (hd1 : 1 ≤ d) (hm : 0 < m) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2) (hgap : max d 2 + 2 ≤ D)
    (hN : Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ N)
    (hS : RefutableInSize
      ((functionalPigeonhole m n).toBoolPolys 𝕜 ++ boolAxioms (Fin m × Fin n) 𝕜) S) :
    Real.exp ((((D : ℝ) - (max d 2 : ℕ) - 2) ^ 2) / (4 * N)) ≤ S := by
  obtain ⟨ls, hls, h1, hlen⟩ := hS
  have hE := card_edges_pos_of_size hd1 hm hexp hs hD (by omega)
  have hbool : ∀ y : {e : Fin m × Fin n // G e.1 e.2 = true},
      ∃ f ∈ (functionalPigeonhole m n).toBoolPolys 𝕜 ++ boolAxioms (Fin m × Fin n) 𝕜,
        aeval (edgeSubst G 𝕜) f = boolAxiom y := fun ⟨e, he⟩ =>
    ⟨boolAxiom e, List.mem_append_right _ (boolAxiom_mem_boolAxioms _),
      by simp [boolAxiom, edgeSubst, he]⟩
  refine le_trans ?_ ((hls.exp_sq_div_le_size_of_restrict h1 edgeSubst_cases
    (fun _ hf => aeval_edgeSubst_mem hf) hbool
    (fun f hf => totalDegree_le_of_mem_graphFunctionalPigeonhole hdeg hf)
    (fun e he => le_of_refutableInDegree_graphFunctionalPigeonhole hd1 hdeg hexp hs hD he)
    hgap).trans (Nat.cast_le.2 hlen))
  gcongr

/-- **Theorem 5.9 of [MiksaNordstrom2024] from an expander, for `PCR`.** The same with twin
variables: every refutation of `FPHP^m_n` has at least `exp ((D - max d 2 - 2) ^ 2 / (8 N))`
monomials. -/
theorem exp_le_of_pcr_refutableInSize_functionalPigeonhole {s c : ℝ} {d D N S : ℕ}
    (hd1 : 1 ≤ d) (hm : 0 < m) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2) (hgap : max d 2 + 2 ≤ D)
    (hN : Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ N)
    (hS : RefutableInSize ((functionalPigeonhole m n).toPCRPolys 𝕜) S) :
    Real.exp ((((D : ℝ) - (max d 2 : ℕ) - 2) ^ 2) / (8 * N)) ≤ S := by
  obtain ⟨ls, hls, h1, hlen⟩ := hS
  have hE := card_edges_pos_of_size hd1 hm hexp hs hD (by omega)
  have hbool : ∀ y : Literal {e : Fin m × Fin n // G e.1 e.2 = true},
      ∃ f ∈ (functionalPigeonhole m n).toPCRPolys 𝕜, aeval (edgeSubstTwin G 𝕜) f = boolAxiom y :=
    fun ⟨⟨e, he⟩, b⟩ => ⟨boolAxiom (e, b), List.mem_append_right _ (PCR.boolAxiom_mem_axioms _),
      by simp [boolAxiom, edgeSubstTwin, he]⟩
  refine le_trans ?_ ((hls.exp_sq_div_le_size_of_restrict h1 edgeSubstTwin_cases
    (fun _ hf => aeval_edgeSubstTwin_mem hf) hbool
    (fun f hf => totalDegree_le_of_mem_graphFunctionalPigeonhole_pcr hdeg hf)
    (fun e he => le_of_refutableInDegree_graphFunctionalPigeonhole_pcr hd1 hdeg hexp hs hD he)
    hgap).trans (Nat.cast_le.2 hlen))
  have hcard : (4 : ℝ) * Fintype.card (Literal {e : Fin m × Fin n // G e.1 e.2 = true}) =
      8 * Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} := by
    simp only [Literal, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcard]
  gcongr

end Size

section Family

variable {𝕜 : Type*} [Field 𝕜]

/-- A graph with left degrees at most `d` has at most `m d` edges. -/
theorem card_edges_le {m n d : ℕ} {G : Fin m → Fin n → Bool}
    (hdeg : ∀ u, #{v | G u v = true} ≤ d) :
    Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ m * d := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  calc ∑ u : Fin m, ∑ v : Fin n, (if G u v = true then 1 else 0)
      = ∑ u : Fin m, #{v | G u v = true} :=
        sum_congr rfl fun u _ => (card_filter _ _).symm
    _ ≤ ∑ _u : Fin m, d := sum_le_sum fun u _ => hdeg u
    _ = m * d := by simp

/-- The parameters of the left-degree-3 expander of `exists_threeXOR_boundaryExpander` read as a
bipartite graph, with the degree bound `D = ⌊n / 2 ^ 49⌋` of Theorem 5.8. -/
private theorem exists_threeXOR_graph (n : ℕ) (hn : 2 ^ 53 ≤ n) :
    ∃ (G : Fin (n + 1) → Fin n → Bool) (D : ℕ), (∀ u, #{v | G u v = true} ≤ 3) ∧
      (∀ J : Finset (Fin (n + 1)), (#J : ℝ) ≤ ((n / 2 ^ 44 : ℕ) : ℝ) →
        (1 / 2 : ℝ) * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J)) ∧
      (3 : ℝ) * D ≤ (1 / 2) * ((n / 2 ^ 44 : ℕ) : ℝ) / 2 ∧ 1 ≤ ((n / 2 ^ 44 : ℕ) : ℝ) ∧
      max 3 2 + 2 ≤ D ∧ (n : ℝ) / 2 ^ 51 ≤ (D : ℝ) - (max 3 2 : ℕ) - 2 := by
  classical
  obtain ⟨H, hH3, hH⟩ := exists_threeXOR_boundaryExpander n (le_trans (by norm_num) hn)
  refine ⟨fun u v => decide (v ∈ H u), n / 2 ^ 49, fun u => ?_, fun J hJ => ?_, ?_⟩
  · have : (univ.filter fun v => decide (v ∈ H u) = true) = H u := by ext; simp
    rw [this, hH3]
  · rcases J.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hU : uniqueNeighbors (fun u v => decide (v ∈ H u) = true) J = uniqueBoundary H J := by
        ext v
        simp [uniqueNeighbors, uniqueBoundary, bipartiteBelow]
      rw [hU]
      have h := hH J (card_pos.2 hne) (by exact_mod_cast hJ)
      cast_linarith
  · set D := n / 2 ^ 49 with hDdef
    have hD1 : D * 2 ^ 49 ≤ n := Nat.div_mul_le_self n _
    have hD2 : n < D * 2 ^ 49 + 2 ^ 49 := Nat.lt_div_mul_add (by norm_num)
    have hR : 12 * D ≤ n / 2 ^ 44 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 12 * D * 2 ^ 44 ≤ 2 ^ 5 * D * 2 ^ 44 := by gcongr; norm_num
        _ = D * 2 ^ 49 := by ring
        _ ≤ n := hD1
    have hD1r : (D : ℝ) * 2 ^ 49 ≤ n := by exact_mod_cast hD1
    have hD2r : (n : ℝ) < D * 2 ^ 49 + 2 ^ 49 := by exact_mod_cast hD2
    have hnr : (2 : ℝ) ^ 53 ≤ n := by exact_mod_cast hn
    have hRr : (12 : ℝ) * D ≤ ((n / 2 ^ 44 : ℕ) : ℝ) := by exact_mod_cast hR
    have hD15 : (15 : ℝ) ≤ D := by nlinarith
    have hDn : (n : ℝ) / 2 ^ 50 ≤ D := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have hD5 : max 3 2 + 2 ≤ D := by
      have : (5 : ℝ) ≤ D := by linarith
      have : 5 ≤ D := by exact_mod_cast this
      simpa using this
    refine ⟨by linarith, by linarith, hD5, ?_⟩
    norm_num
    nlinarith

/-- The arithmetic of Theorem 5.9: from `t ≥ n / 2 ^ 51` and `n ≥ 2 ^ 53`, the exponent
`t ^ 2 / (k (3 (n + 1)))` of the size bound with `k ∈ {4, 8}` is at least `n / (2 ^ 102 k 4)`. -/
private theorem exponent_le {n : ℕ} {t k : ℝ} (hk : 0 < k) (hn : 2 ^ 53 ≤ n)
    (ht : (n : ℝ) / 2 ^ 51 ≤ t) :
    (n : ℝ) / (2 ^ 102 * k * 4) ≤ t ^ 2 / (k * (((n + 1) * 3 : ℕ) : ℝ)) := by
  have hx : (2 : ℝ) ^ 53 ≤ n := by exact_mod_cast hn
  have h1 := pow_le_pow_left₀ (by positivity) ht 2
  have h2 : 3 * (n : ℝ) ≤ n * n := by nlinarith
  have key : (n : ℝ) * (3 * (n + 1)) ≤ t ^ 2 * (2 ^ 102 * 4) := by nlinarith
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (n : ℝ) * (k * ((n + 1) * 3)) = k * (n * (3 * (n + 1))) := by ring
    _ ≤ k * (t ^ 2 * (2 ^ 102 * 4)) := by gcongr
    _ = t ^ 2 * (2 ^ 102 * k * 4) := by ring

/-- **Theorem 5.9 of [MiksaNordstrom2024], for `PC`.** For `n ≥ 2 ^ 53`, every polynomial calculus
refutation of the functional pigeonhole principle `FPHP^{n+1}_n` over a field has at least
`exp (n / 2 ^ 106)` monomials. -/
theorem exp_le_of_pc_refutableInSize_functionalPigeonhole_succ {n S : ℕ} (hn : 2 ^ 53 ≤ n)
    (hS : RefutableInSize ((functionalPigeonhole (n + 1) n).toBoolPolys 𝕜 ++
      boolAxioms (Fin (n + 1) × Fin n) 𝕜) S) :
    Real.exp ((n : ℝ) / 2 ^ 106) ≤ S := by
  obtain ⟨G, D, hdeg, hexp, hD, hs, hgap, ht⟩ := exists_threeXOR_graph n hn
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_of_pc_refutableInSize_functionalPigeonhole
    (c := 1 / 2) (N := (n + 1) * 3) (by norm_num) n.succ_pos hdeg hexp hs hD hgap
    (card_edges_le hdeg) hS)
  exact (le_of_eq (by norm_num)).trans (exponent_le (k := 4) (by norm_num) hn ht)

/-- **Theorem 5.9 of [MiksaNordstrom2024], for `PCR`.** For `n ≥ 2 ^ 53`, every polynomial calculus
resolution refutation of `FPHP^{n+1}_n` over a field has at least `exp (n / 2 ^ 107)` monomials. -/
theorem exp_le_of_pcr_refutableInSize_functionalPigeonhole_succ {n S : ℕ} (hn : 2 ^ 53 ≤ n)
    (hS : RefutableInSize ((functionalPigeonhole (n + 1) n).toPCRPolys 𝕜) S) :
    Real.exp ((n : ℝ) / 2 ^ 107) ≤ S := by
  obtain ⟨G, D, hdeg, hexp, hD, hs, hgap, ht⟩ := exists_threeXOR_graph n hn
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_of_pcr_refutableInSize_functionalPigeonhole
    (c := 1 / 2) (N := (n + 1) * 3) (by norm_num) n.succ_pos hdeg hexp hs hD hgap
    (card_edges_le hdeg) hS)
  exact (le_of_eq (by norm_num)).trans (exponent_le (k := 8) (by norm_num) hn ht)

end Family

end Cslib.Logic.PL.PC
