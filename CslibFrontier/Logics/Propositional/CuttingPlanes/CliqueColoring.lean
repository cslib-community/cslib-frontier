/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential cutting planes lower bounds for clique–colouring formulas

This module proves **Krajíček's exponential lower bound for bounded-weight (and polynomial-weight)
cutting planes** on the clique–colouring formulas `Clique_{n,k}(p, q) ∧ Color_{n,r}(p, z)`
(`Cslib.Logic.PL.CNF.cliqueColoring`) [Krajíček, Corollary 7.3(2)][Krajicek1997], complementing the
resolution lower bound of `CslibFrontier/Logics/Propositional/Resolution/CliqueColoring.lean`
(Corollary 7.3(1)).

In `CNF.clique n k`, every shared edge variable `p` occurs only positively
(`Cslib.Logic.PL.CNF.eq_true_of_mem_clique`), so its cutting planes translation
`(CNF.clique n k).toIneqs` has nonnegative coefficients at most `1` on every shared edge variable
(`M₀ = 1`). Krajíček's monotone feasible interpolation theorem for cutting planes
(`Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit`) therefore converts any cutting
planes refutation `ls` of `(CNF.cliqueColoring n k r).toIneqs` whose private clique-variable
coefficients have absolute value at most `M` into a monotone Boolean circuit of size at most
`(ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)` separating `k`-cliques from `r`-colourable
graphs (`Cslib.Logic.PL.CuttingPlanes.exists_separates_of_isProof_cliqueColoring`), where
`t ≥ max (⌈log₂ (2 M k n + 1)⌉ + 1) (⌈log₂ e⌉ · (⌈log₂ (2 e + 1)⌉ + 1))` and `e = edgeCount n`.

Combining this with the Alon–Boppana monotone circuit lower bound
(`Cslib.Circuits.Monotone.two_pow_lt_size_of_separates`,
`Cslib.Circuits.Monotone.two_pow_lt_size_of_separates_sqrt`) yields:

* **Explicit Alon–Boppana cutting planes bound**
  (`Cslib.Logic.PL.CuttingPlanes.two_pow_lt_of_isProof_cliqueColoring`):
  `2 ^ l < (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)` (and `2 ^ (l - (4 * t + 2)) < ls.length`
  whenever `4 * t + 2 ≤ l`).
* **Krajíček Corollary 7.3(2) (`n ≥ 2 ^ 40` general form)**
  (`Cslib.Logic.PL.CuttingPlanes.two_pow_lt_of_isProof_cliqueColoring_sqrt`):
  for `n ≥ 2 ^ 40` and `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`,
  `2 ^ (⌊n^{1/4}⌋ / 2) < (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)`.
* **Explicit `2 ^ Ω(n^{1/4})` bounded-weight exponential line lower bound**
  (`two_pow_div_eight_lt_length_of_isProof_cliqueColoring_of_coeff_le`):
  for every `n ≥ 2 ^ 76` and `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, every cutting planes refutation `ls` of
  `(CNF.cliqueColoring n k (k - 1)).toIneqs` with private clique-variable coefficients bounded by
  `2 ^ (⌊n^{1/4}⌋ / 16)` has strictly more than `2 ^ (⌊n^{1/4}⌋ / 8)` lines.
* **No polynomial-size, polynomial-weight cutting planes refutations**
  (`Cslib.Logic.PL.CuttingPlanes.eventually_not_exists_poly_polyWeight_refutation_cliqueColoring`,
  `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_weight_refutation_cliqueColoring`):
  for any polynomial line bound `f` and any polynomial coefficient bound `g`, cutting planes cannot
  refute `(CNF.cliqueColoring n (⌊√n⌋ + 1) ⌊√n⌋).toIneqs` within `f n` lines and coefficient bound
  `g n` for all `n`.

**Scope note:** Like Krajíček Theorem 6.4 / Corollary 7.3(2), the `2 ^ Ω(n^{1/4})` Alon–Boppana
lower bound at `k = ⌊√n⌋ + 1` assumes bounded coefficient magnitudes `M` (up to
`2 ^ (⌊n^{1/4}⌋ / 16)`, covering all polynomial-weight cutting planes proofs). Unrestricted-weight
and semantic cutting planes lower bounds (such as Pudlák's unconditional bound via monotone real
circuits [Pudlák][Pudlak1997]) are outside the scope of this module.

## Main results

* `Cslib.Logic.PL.CNF.toIneqs_appendShared`: the inequalities of `φ.appendShared ψ` are the union
  of the relabelled inequalities of `φ` and `ψ`.
* `Cslib.Logic.PL.CuttingPlanes.exists_separates_of_isProof_cliqueColoring`: monotone feasible
  interpolation specialized to `CNF.cliqueColoring`.
* `Cslib.Logic.PL.CuttingPlanes.two_pow_lt_of_isProof_cliqueColoring`,
  `Cslib.Logic.PL.CuttingPlanes.two_pow_sub_lt_length_of_isProof_cliqueColoring`: explicit
  Alon–Boppana cutting planes lower bounds.
* `Cslib.Logic.PL.CuttingPlanes.two_pow_lt_of_isProof_cliqueColoring_sqrt`,
  `Cslib.Logic.PL.CuttingPlanes.two_pow_div_eight_lt_length_of_isProof_cliqueColoring_of_coeff_le`:
  **Krajíček Corollary 7.3(2)** (`2 ^ Ω(n^{1/4})` exponential line lower bound for cutting planes
  with weights up to `2 ^ (⌊n^{1/4}⌋ / 16)`).
* `Cslib.Logic.PL.CuttingPlanes.eventually_not_exists_poly_polyWeight_refutation_cliqueColoring`,
  `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_weight_refutation_cliqueColoring`:
  asymptotic non-existence of polynomial-size, polynomial-weight cutting planes refutations.

## References

* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*, Theorem 6.4 and Corollary 7.3(2)][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
-/

public section

open Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique

namespace Cslib.Logic.PL.CuttingPlanes

section MonotoneInterpolation

/-- The inequalities of `φ.appendShared ψ` are the union of the relabelled inequalities of `φ` and
`ψ`. -/
theorem _root_.Cslib.Logic.PL.CNF.toIneqs_appendShared {X Y Z : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (φ : CNF (X ⊕ Y)) (ψ : CNF (X ⊕ Z)) :
    (φ.appendShared ψ).toIneqs =
      Ineq.relabel (Sum.map id Sum.inl) '' φ.toIneqs ∪
        Ineq.relabel (Sum.map id Sum.inr) '' ψ.toIneqs := by
  have hinjL : (Sum.map (id : X → X) (Sum.inl : Y → Y ⊕ Z)).Injective :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩
  have hinjR : (Sum.map (id : X → X) (Sum.inr : Z → Y ⊕ Z)).Injective :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩
  rw [← CNF.toIneqs_relabel hinjL φ, ← CNF.toIneqs_relabel hinjR ψ]
  ext I
  simp only [CNF.appendShared, CNF.toIneqs, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨c, hc | hc, rfl⟩
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨c, Or.inl hc, rfl⟩
    · exact ⟨c, Or.inr hc, rfl⟩

/-- If variable `v` occurs only positively in clause `c`, then `c.toIneq.coeff v` is `0` or `1`,
hence nonnegative and of absolute value at most `1`. -/
private theorem coeff_toIneq_of_positive {V : Type*} [DecidableEq V] {c : Clause V} {v : V}
    (hpos : ∀ b, (v, b) ∈ c → b = true) :
    0 ≤ c.toIneq.coeff v ∧ |c.toIneq.coeff v| ≤ 1 := by
  have hcoeff : c.toIneq.coeff v = ∑ l ∈ c.toFinset, l.toIneq.coeff v := by
    simp only [Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum]
    exact map_sum (Finsupp.applyAddHom v) (fun l : Literal V => l.toIneq.coeff) c.toFinset
  have hterm : ∀ l ∈ c.toFinset, l.toIneq.coeff v = if l = (v, true) then 1 else 0 := by
    intro l hl
    rcases l with ⟨w, b⟩
    by_cases hw : w = v
    · subst hw
      have hb : b = true := hpos b (List.mem_toFinset.1 hl)
      subst hb
      simp [Literal.toIneq, Ineq.nonneg]
    · cases b <;> simp [Literal.toIneq, Ineq.nonneg, Ineq.leOne, hw]
  rw [hcoeff, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs <;> norm_num

/-- **Monotone feasible interpolation for cutting planes on `CNF.cliqueColoring`**: any cutting
planes refutation `ls` of `(CNF.cliqueColoring n k r).toIneqs` with private clique-variable
coefficients bounded by `M` yields a monotone Boolean circuit of size at most
`(ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)` separating `k`-cliques from `r`-colourable
graphs. -/
theorem exists_separates_of_isProof_cliqueColoring {n k r M t : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))}
    (h : IsProof (CNF.cliqueColoring n k r).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * (k * n) + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * edgeCount n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature (edgeCount n) 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      Separates k r fun x => C.eval Monotone.interpretation x 0 := by
  have hrew : (CNF.cliqueColoring n k r).toIneqs =
      Ineq.relabel (Sum.map id Sum.inl) '' (CNF.clique n k).toIneqs ∪
        Ineq.relabel (Sum.map id Sum.inr) '' (CNF.coloring n r).toIneqs :=
    CNF.toIneqs_appendShared (CNF.clique n k) (CNF.coloring n r)
  rw [hrew] at h
  have hpos : ∀ E ∈ (CNF.clique n k).toIneqs, ∀ i, 0 ≤ E.coeff (.inl i) := by
    rintro E ⟨c, hc', rfl⟩ i
    exact (coeff_toIneq_of_positive fun b hb => CNF.eq_true_of_mem_clique hc' hb).1
  have hM₀ : ∀ E ∈ (CNF.clique n k).toIneqs, ∀ i, |E.coeff (.inl i)| ≤ (1 : ℕ) := by
    rintro E ⟨c, hc', rfl⟩ i
    simpa using (coeff_toIneq_of_positive fun b hb => CNF.eq_true_of_mem_clique hc' hb).2
  have hcardY : Fintype.card (Fin k × Fin n) = k * n := by simp
  obtain ⟨C, hsize, hU, hV⟩ := h.exists_monotone_circuit (t := t) hc hpos hM₀ hM
    (by rwa [hcardY]) (by simpa [one_mul] using ht₃)
  refine ⟨C, hsize, CNF.isInterpolant_clique_coloring_iff.1 ⟨fun u q hq => ?_, fun v z hz => ?_⟩⟩
  · exact hU u q ((CNF.holds_toIneqs_iff (Sum.elim u q) (CNF.clique n k)).2 hq)
  · exact hV v z ((CNF.holds_toIneqs_iff (Sum.elim v z) (CNF.coloring n r)).2 hz)

end MonotoneInterpolation

section ExplicitLowerBounds

/-- Elementary exponential peeling lemma: from `2 ^ l < (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)`
and `4 * t + 2 ≤ l`, conclude `2 ^ (l - (4 * t + 2)) < s`. -/
private theorem two_pow_sub_lt_of_lt_mul_pow {l t s : ℕ} (hlt : 4 * t + 2 ≤ l)
    (h : 2 ^ l < (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)) :
    2 ^ (l - (4 * t + 2)) < s := by
  by_contra hle
  push Not at hle
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hbound : (0 * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ≤ 2 ^ l := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 * t + 1 ≤ l)
    omega
  · have h1 : s * 2 ^ (2 * t) + 1 ≤ 2 * (s * 2 ^ (2 * t)) := by
      have hpos : 1 ≤ s * 2 ^ (2 * t) := Nat.mul_pos hs (Nat.two_pow_pos _)
      omega
    have h2 : (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ≤ s * 2 ^ (4 * t + 2) := by
      calc (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)
          ≤ (2 * (s * 2 ^ (2 * t))) * 2 ^ (2 * t + 1) := Nat.mul_le_mul_right _ h1
        _ = s * (2 * 2 ^ (2 * t) * 2 ^ (2 * t + 1)) := by ring
        _ = s * 2 ^ (4 * t + 2) := by
          congr 1
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
    have h3 : s * 2 ^ (4 * t + 2) ≤ 2 ^ l := by
      calc s * 2 ^ (4 * t + 2)
          ≤ 2 ^ (l - (4 * t + 2)) * 2 ^ (4 * t + 2) := Nat.mul_le_mul_right _ hle
        _ = 2 ^ (l - (4 * t + 2) + (4 * t + 2)) := (pow_add 2 _ _).symm
        _ = 2 ^ l := by rw [Nat.sub_add_cancel hlt]
    omega

/-- **Cutting planes lower bound for clique–colouring (Alon–Boppana form)**: for `2 ≤ l`,
`2 * l ^ 2 ≤ r < k`, and `8 * l * (Nat.log 2 n + 3) * k ≤ n`, every bounded-weight cutting planes
refutation `ls` of `(CNF.cliqueColoring n k r).toIneqs` satisfies
`2 ^ l < (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)`. -/
theorem two_pow_lt_of_isProof_cliqueColoring {n k r l M t : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))}
    (hl : 2 ≤ l) (hr : 2 * l ^ 2 ≤ r) (hrk : r < k)
    (hn : 8 * l * (Nat.log 2 n + 3) * k ≤ n)
    (h : IsProof (CNF.cliqueColoring n k r).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * (k * n) + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * edgeCount n + 1) + 1) ≤ t) :
    2 ^ l < (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) := by
  obtain ⟨C, hsize, hsep⟩ := exists_separates_of_isProof_cliqueColoring h hc hM ht₂ ht₃
  exact (Monotone.two_pow_lt_size_of_separates hl hr hrk hn hsep).trans_le hsize

/-- Pure line-count form of `two_pow_lt_of_isProof_cliqueColoring` when `4 * t + 2 ≤ l`. -/
theorem two_pow_sub_lt_length_of_isProof_cliqueColoring {n k r l M t : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))}
    (hl : 2 ≤ l) (hr : 2 * l ^ 2 ≤ r) (hrk : r < k)
    (hn : 8 * l * (Nat.log 2 n + 3) * k ≤ n) (hlt : 4 * t + 2 ≤ l)
    (h : IsProof (CNF.cliqueColoring n k r).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * (k * n) + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * edgeCount n + 1) + 1) ≤ t) :
    2 ^ (l - (4 * t + 2)) < ls.length :=
  two_pow_sub_lt_of_lt_mul_pow hlt
    (two_pow_lt_of_isProof_cliqueColoring hl hr hrk hn h hc hM ht₂ ht₃)

/-- **Krajíček Corollary 7.3(2) (general `t` form)** [Krajíček, Corollary 7.3(2)][Krajicek1997]:
for `n ≥ 2 ^ 40` and `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, every bounded-weight cutting planes refutation `ls` of
`(CNF.cliqueColoring n k (k - 1)).toIneqs` satisfies
`2 ^ (⌊n^{1/4}⌋ / 2) < (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)`. -/
theorem two_pow_lt_of_isProof_cliqueColoring_sqrt {n k M t : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))))}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    (h : IsProof (CNF.cliqueColoring n k (k - 1)).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * (k * n) + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * edgeCount n + 1) + 1) ≤ t) :
    2 ^ (n.sqrt.sqrt / 2) < (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) := by
  obtain ⟨C, hsize, hsep⟩ := exists_separates_of_isProof_cliqueColoring h hc hM ht₂ ht₃
  exact (Monotone.two_pow_lt_size_of_separates_sqrt hn hk hk' hsep).trans_le hsize

/-! ### Explicit `2 ^ Ω(n^{1/4})` exponential lower bound -/

private theorem twelve_mul_quad_le_two_pow {b : ℕ} (hb : 19 ≤ b) :
    12 * (8 * b + 8) * (8 * b + 11) ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    have hstep : 12 * (8 * (b + 1) + 8) * (8 * (b + 1) + 11) ≤
        2 * (12 * (8 * b + 8) * (8 * b + 11)) := by
      nlinarith
    calc 12 * (8 * (b + 1) + 8) * (8 * (b + 1) + 11)
        ≤ 2 * (12 * (8 * b + 8) * (8 * b + 11)) := hstep
      _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (b + 1) := by rw [pow_succ']

private theorem two_pow_div_four_le_sqrt_sqrt {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (Nat.log 2 n / 4) ≤ n.sqrt.sqrt := by
  have h1 : (2 ^ (Nat.log 2 n / 4)) ^ 4 ≤ n := by
    calc (2 ^ (Nat.log 2 n / 4)) ^ 4 = 2 ^ (Nat.log 2 n / 4 * 4) := (pow_mul 2 _ 4).symm
      _ ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self _ 4)
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  refine Nat.le_sqrt.2 (Nat.le_sqrt.2 ?_)
  have hsq : (2 ^ (Nat.log 2 n / 4)) ^ 4 =
      ((2 ^ (Nat.log 2 n / 4)) * (2 ^ (Nat.log 2 n / 4))) *
      ((2 ^ (Nat.log 2 n / 4)) * (2 ^ (Nat.log 2 n / 4))) := by ring
  exact hsq ▸ h1

private theorem edgeCount_le_sq (n : ℕ) : edgeCount n ≤ n ^ 2 := by
  rw [edgeCount_eq_choose, Nat.choose_two_right]
  calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ _
    _ ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    _ = n ^ 2 := (sq n).symm

/-- **Krajíček Corollary 7.3(2) — Explicit `2 ^ Ω(n^{1/4})` exponential cutting planes lower
bound** [Krajíček, Corollary 7.3(2)][Krajicek1997]: for every `n ≥ 2 ^ 76` and
`⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, every cutting planes refutation `ls` of
`(CNF.cliqueColoring n k (k - 1)).toIneqs` whose private clique-variable coefficients are bounded
by `2 ^ (⌊n^{1/4}⌋ / 16)` has strictly more than `2 ^ (⌊n^{1/4}⌋ / 8)` lines. -/
theorem two_pow_div_eight_lt_length_of_isProof_cliqueColoring_of_coeff_le {n k : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))))}
    (hn : 2 ^ 76 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    (h : IsProof (CNF.cliqueColoring n k (k - 1)).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ (2 ^ (n.sqrt.sqrt / 16) : ℕ)) :
    2 ^ (n.sqrt.sqrt / 8) < ls.length := by
  have hn40 : 2 ^ 40 ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn
  have hlog : 76 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hn
  set L := Nat.log 2 n + 1
  set b := Nat.log 2 n / 4
  have hb19 : 19 ≤ b := by omega
  have hL_le : L ≤ 4 * b + 4 := by omega
  have hq_ge : 2 ^ b ≤ n.sqrt.sqrt := two_pow_div_four_le_sqrt_sqrt (by omega)
  have hquad_le : 12 * (2 * L * (2 * L + 3)) ≤ n.sqrt.sqrt := by
    calc 12 * (2 * L * (2 * L + 3))
        ≤ 12 * (8 * b + 8) * (8 * b + 11) := by nlinarith
      _ ≤ 2 ^ b := twelve_mul_quad_le_two_pow hb19
      _ ≤ n.sqrt.sqrt := hq_ge
  have hn_lt : n < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) n
  have hkn_le : k * n ≤ 2 ^ (2 * L) := by
    have hk_le : k ≤ n := by
      have hsq : n.sqrt ≤ n := Nat.sqrt_le_self n
      have hsq2 : n.sqrt + 2 ≤ n := by
        have h1 : 2 ^ 38 ≤ n.sqrt := Nat.le_sqrt.2 (by
          calc 2 ^ 38 * 2 ^ 38 = 2 ^ 76 := by norm_num
            _ ≤ n := hn)
        have h2 : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
        nlinarith
      omega
    calc k * n ≤ n * n := Nat.mul_le_mul_right n hk_le
      _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hn_lt.le hn_lt.le
      _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
  have ht₂ : Nat.clog 2 (2 * 2 ^ (n.sqrt.sqrt / 16) * (k * n) + 1) + 1 ≤ n.sqrt.sqrt / 12 := by
    have hpow : 2 * 2 ^ (n.sqrt.sqrt / 16) * (k * n) + 1 ≤
        2 ^ (n.sqrt.sqrt / 16 + 2 * L + 2) := by
      have h1 : 2 * 2 ^ (n.sqrt.sqrt / 16) * (k * n) ≤
          2 ^ (n.sqrt.sqrt / 16 + 2 * L + 1) := by
        calc 2 * 2 ^ (n.sqrt.sqrt / 16) * (k * n)
            ≤ 2 * 2 ^ (n.sqrt.sqrt / 16) * 2 ^ (2 * L) := Nat.mul_le_mul_left _ hkn_le
          _ = 2 ^ (n.sqrt.sqrt / 16 + 2 * L + 1) := by
            rw [pow_succ, pow_add]
            ring
      have h2 : 1 ≤ 2 ^ (n.sqrt.sqrt / 16 + 2 * L + 1) := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hclog : Nat.clog 2 (2 * 2 ^ (n.sqrt.sqrt / 16) * (k * n) + 1) ≤
        n.sqrt.sqrt / 16 + 2 * L + 2 :=
      (Nat.clog_mono_right 2 hpow).trans_eq (Nat.clog_pow 2 _ (by omega))
    have hL_small : 48 * (2 * L + 3) ≤ n.sqrt.sqrt := by
      have : 4 ≤ 2 * L := by omega
      nlinarith
    omega
  have ht₃ : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * edgeCount n + 1) + 1) ≤
      n.sqrt.sqrt / 12 := by
    have he_le : edgeCount n ≤ 2 ^ (2 * L) := by
      calc edgeCount n ≤ n ^ 2 := edgeCount_le_sq n
        _ ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hn_lt.le 2
        _ = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
    have hclog1 : Nat.clog 2 (edgeCount n) ≤ 2 * L :=
      (Nat.clog_mono_right 2 he_le).trans_eq (Nat.clog_pow 2 _ (by omega))
    have h2e_le : 2 * edgeCount n + 1 ≤ 2 ^ (2 * L + 2) := by
      have h1 : 2 * edgeCount n ≤ 2 ^ (2 * L + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left 2 he_le
      have h2 : 1 ≤ 2 ^ (2 * L + 1) := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hclog2 : Nat.clog 2 (2 * edgeCount n + 1) ≤ 2 * L + 2 :=
      (Nat.clog_mono_right 2 h2e_le).trans_eq (Nat.clog_pow 2 _ (by omega))
    have hprod : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * edgeCount n + 1) + 1) ≤
        2 * L * (2 * L + 3) :=
      Nat.mul_le_mul hclog1 (by omega)
    omega
  have hmain := two_pow_lt_of_isProof_cliqueColoring_sqrt hn40 hk hk' h hc hM ht₂ ht₃
  have hq524 : 524288 ≤ n.sqrt.sqrt := le_trans (by decide : 524288 ≤ 2 ^ 19)
    ((Nat.pow_le_pow_right (by omega) hb19).trans hq_ge)
  have hlt : 4 * (n.sqrt.sqrt / 12) + 2 ≤ n.sqrt.sqrt / 2 := by omega
  have hpeel := two_pow_sub_lt_of_lt_mul_pow hlt hmain
  have hexp : n.sqrt.sqrt / 8 ≤ n.sqrt.sqrt / 2 - (4 * (n.sqrt.sqrt / 12) + 2) := by omega
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hexp) hpeel

/-! ### Asymptotic non-existence of polynomial-size, polynomial-weight cutting planes refutations -/

private theorem eventually_pow_le_two_pow_sqrt_sqrt_div (C d : ℕ) (hd : 0 < d) :
    ∀ᶠ n in Filter.atTop, n ^ C ≤ 2 ^ (n.sqrt.sqrt / d) := by
  have hpoly : PolynomiallyBounded (fun m : ℕ => ((d * m + d) ^ 4) ^ C) := by
    fun_prop
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hpoly.eventually_lt_two_pow
  refine Filter.eventually_atTop.2 ⟨(d * m₀ + d) ^ 4, fun n hn => ?_⟩
  set m := n.sqrt.sqrt / d
  have hm0 : m₀ ≤ m := by
    have hq : d * m₀ + d ≤ n.sqrt.sqrt := by
      refine Nat.le_sqrt.2 (Nat.le_sqrt.2 ?_)
      have hsq : (d * m₀ + d) ^ 4 =
          ((d * m₀ + d) * (d * m₀ + d)) * ((d * m₀ + d) * (d * m₀ + d)) := by ring
      exact hsq ▸ hn
    have hdiv : (d * m₀ + d) / d ≤ n.sqrt.sqrt / d := Nat.div_le_div_right hq
    have hsimp : (d * m₀ + d) / d = m₀ + 1 := by
      rw [show d * m₀ + d = d * (m₀ + 1) by ring, Nat.mul_div_cancel_left _ hd]
    omega
  have hn_lt : n ≤ (d * m + d) ^ 4 := by
    have hq_lt : n.sqrt.sqrt < d * m + d := by
      have hmod := Nat.div_add_mod n.sqrt.sqrt d
      have hlt := Nat.mod_lt n.sqrt.sqrt hd
      have hm_eq : d * m = d * (n.sqrt.sqrt / d) := rfl
      omega
    have hq_le : n.sqrt.sqrt + 1 ≤ d * m + d := hq_lt
    have h1 : n.sqrt < (d * m + d) ^ 2 := by
      calc n.sqrt < (n.sqrt.sqrt + 1) * (n.sqrt.sqrt + 1) := Nat.lt_succ_sqrt n.sqrt
        _ ≤ (d * m + d) * (d * m + d) := Nat.mul_le_mul hq_le hq_le
        _ = (d * m + d) ^ 2 := (sq _).symm
    have h2 : n < ((d * m + d) ^ 2) ^ 2 := by
      calc n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
        _ ≤ (d * m + d) ^ 2 * (d * m + d) ^ 2 := Nat.mul_le_mul h1 h1
        _ = ((d * m + d) ^ 2) ^ 2 := (sq _).symm
    have h3 : ((d * m + d) ^ 2) ^ 2 = (d * m + d) ^ 4 := by ring
    omega
  exact (Nat.pow_le_pow_left hn_lt C).trans (hm₀ m hm0).le

/-- **No polynomial-size, polynomial-weight cutting planes refutations of `CliqueColoring`**: for
every line-count exponent `C` and every coefficient-magnitude exponent `D`, eventually for all `n`,
`(CNF.cliqueColoring n (⌊√n⌋ + 1) ⌊√n⌋).toIneqs` has no cutting planes refutation `ls` with
`ls.length ≤ n ^ C` and private clique-variable coefficients bounded by `n ^ D`. -/
theorem eventually_not_exists_poly_polyWeight_refutation_cliqueColoring (C D : ℕ) :
    ∀ᶠ n in Filter.atTop,
      ¬ ∃ ls, IsProof (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt).toIneqs ls ∧
        Ineq.contra ∈ ls ∧
        ls.length ≤ n ^ C ∧
        ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ (n ^ D : ℕ) := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 76),
    eventually_pow_le_two_pow_sqrt_sqrt_div C 8 (by omega),
    eventually_pow_le_two_pow_sqrt_sqrt_div D 16 (by omega)] with n hn hC hD
  rintro ⟨ls, hls, hc, hlen, hM⟩
  have hM' : ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ (2 ^ (n.sqrt.sqrt / 16) : ℕ) :=
    fun I hI y => (hM I hI y).trans (Nat.cast_le.2 hD)
  have hlb := two_pow_div_eight_lt_length_of_isProof_cliqueColoring_of_coeff_le
    (k := n.sqrt + 1) hn (Nat.lt_succ_self _) (by omega) hls hc hM'
  omega

/-- **Polynomially bounded-weight cutting planes cannot refute `CliqueColoring`**: no polynomially
bounded line budget `f` and polynomially bounded coefficient budget `g` suffice to refute
`(CNF.cliqueColoring n (⌊√n⌋ + 1) ⌊√n⌋).toIneqs` for all `n`. -/
theorem not_exists_polynomiallyBounded_weight_refutation_cliqueColoring :
    ¬ ∃ (f g : ℕ → ℕ), PolynomiallyBounded f ∧ PolynomiallyBounded g ∧
      ∀ n, ∃ ls, IsProof (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt).toIneqs ls ∧
        Ineq.contra ∈ ls ∧
        ls.length ≤ f n ∧
        ∀ I ∈ ls, ∀ y, |I.coeff (.inr (.inl y))| ≤ (g n : ℕ) := by
  rintro ⟨f, g, ⟨C, hC⟩, ⟨D, hD⟩, href⟩
  have hno := eventually_not_exists_poly_polyWeight_refutation_cliqueColoring C D
  obtain ⟨n, hn, hfn, hgn⟩ := (hno.and (hC.and hD)).exists
  obtain ⟨ls, hls, hc, hlen, hM⟩ := href n
  exact hn ⟨ls, hls, hc, hlen.trans hfn, fun I hI y => (hM I hI y).trans (Nat.cast_le.2 hgn)⟩

end ExplicitLowerBounds

end Cslib.Logic.PL.CuttingPlanes
