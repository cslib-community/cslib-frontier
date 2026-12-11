/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Byzantine.Gradecast
public import CslibFrontier.Init
public import CslibFrontier.Probability.Uniform
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Feldman–Micali Graded Verifiable Secret Sharing (`GradedVSS`)

This module formalizes Protocol `GradedVSS = (GradedSV, GradedR)` of
[Feldman and Micali][FeldmanMicali1997] (§6.2–6.3, Definition 12–13, Lemma 2, Protocols
`GradedSV` and `GradedR`, and Theorem 2, printed pp. 896–905) directly on top of
`Cslib.Distributed.Byzantine.Gradecast`, as the primary downstream consumer of `Gradecast` for
`#11037`.

## Source-to-Lean mapping

* **Bivariate polynomials (`BivarPoly K t`, Lemma 2, p. 900):** Degree-`(t, t)` asymmetric
  bivariate polynomials `f(X, Y) = ∑ i ≤ t, ∑ j ≤ t, coeff i j X^i Y^j` over a field `K` with
  non-zero injective party evaluation points `α : P ↪ K` (`∀ i, α i ≠ 0`). `rowVec` and `colVec`
  extract the degree-`≤ t` row and column share polynomials `P_i(Y) = f(α i, Y)` and
  `Q_i(X) = f(X, α i)`; `bivarInterpolate` and `existsUnique_bivarPoly_of_consistent` formalize
  Lemma 2's unique interpolation from `t + 1` rows.
* **Protocol `GradedSV` (p. 901):** Given a static faulty set `F : Finset P` (`F.card ≤ t`,
  `3 * t < Fintype.card P`), dealer `dealer : P`, and schedule `sched : GradedSVSchedule P K t`:
  - Step 2 (`step2Share`): honest dealer distributes `⟨f.rowVec (α i), f.colVec (α i)⟩`; faulty
    dealer distributes `sched.byzStep2 i`.
  - Step 3 (`step3Val`): each honest `j` sends `Q_j(α i)` to `i`.
  - Step 4 (`step4Out`): each party `k` gradecasts `disagree(j)` via `Gradecast.gradecastOutput`
    when its row share disagrees with `j`'s Step-3 value (or either is absent).
  - Step 5 (`step5Out`): dealer gradecasts `Q_j(α k)` via `Gradecast.gradecastOutput` whenever it
    hears (`grade ≥ 1`) `disagree(j)` from `k` in Step 4.
  - Step 6 (`step6Out`): each party `i` gradecasts `badshare` via `Gradecast.gradecastOutput` if it
    accepts (`grade = 2`) `disagree(j)` from `k` in Step 4 and either fails to accept the dealer's
    Step-5 reply or sees an inconsistency with its own share (`k = i` or `j = i`).
  - Step 7 (`step7Out`): dealer gradecasts `(P_s, Q_s)` via `Gradecast.gradecastOutput` whenever it
    hears (`grade ≥ 1`) `badshare` from `s` in Step 6.
  - Step 8 (`step8BadshareHonest`, `step8Inbox`): honest `i` distributes `badshare` if (a) it
    gradecasted `badshare` in Step 6, (b) it accepted `badshare` from more than `t` parties, or
    (c) for some `j` whose Step-6 `badshare` it accepted, it did not accept a consistent Step-7
    reply from the dealer.
  - Step 9 (`step9RecoverableHonest`, `step9Inbox`): honest `i` distributes `recoverable` iff at
    most `t` parties sent `badshare` in Step 8.
  - Step 10 (`gradedSVOutput`): outputs grade `2` if `≥ |P| - t` parties sent `recoverable`, `1`
    else if `≥ t + 1` parties sent `recoverable`, and `0` otherwise.
* **Protocol `GradedR` (p. 902):** Honest parties distribute their Step-2 shares, override party
  `j`'s share with the dealer's Step-7 gradecast whenever they accepted `badshare` from `j` in
  Step 6 and heard the dealer in Step 7 (`finalShareView`), count pairwise consistencies
  (`recoverCount`), interpolate from any `t + 1` parties with `recoverCount ≥ |P| - t`, and output
  `F(0, 0)` (`gradedROutput`).
* **All four properties of Definition 13 / Theorem 2 (pp. 896–897, 900–905):**
  1. `gradedSV_semiunanimity` (Semiunanimity)
  2. `gradedSV_acceptance` (Acceptance of good secrets)
  3. `gradedVSS_verifiability` (Verifiability: secret fixed at end of `GradedSV` across all
     `GradedR` schedules, equaling `dealerPoly.secret` when `dealer ∉ F`)
  4. `gradedSVAdvView_dist_eq` and `gradedSV_unpredictability` (Unpredictability: exact
     `1 / Fintype.card K` adversarial guessing probability under uniform secret and uniform
     polynomial randomness, even when Steps 3–9 Byzantine tables adapt to the adversary's Step-2
     shares).

## Deviations from [FeldmanMicali1997] §6.2–6.3

1. **Field `K` vs. smallest prime `p > max(n, m)` and `mod m`:** Works over any field `K` with
   non-zero injective evaluation points `α : P ↪ K`, outputting `F(0, 0) : K` directly (with
   candidate-secret set `K` in `gradedSV_unpredictability` over `[Fintype K]`).
2. **Thresholds (`|P| - t` and `t + 1` vs. `2t + 1` and `t + 1`):** Uses `Fintype.card P - t`
   for high-confidence thresholds (matching `Gradecast`'s convention for all `3 * t < |P|`,
   coinciding with `2t + 1` at `|P| = 3t + 1`).
3. **Adversary model and running time:** Fixes the static corrupted set `F` (`F.card ≤ t`) and
   per-step Byzantine message tables (with Step 3–9 tables allowed to depend arbitrarily on `F`'s
   Step-2 shares in `gradedSV_unpredictability`). Adaptive mid-execution corruption and the
   expected-polynomial-time clause of Theorem 2 are not formalized here (`#11037`).

## Main definitions

* `Cslib.Distributed.Byzantine.GradedVSS.BivarPoly`, `SharePair`, `polyEval`, `bivarInterpolate`:
  asymmetric degree-`(t, t)` bivariate polynomial algebra and interpolation.
* `Cslib.Distributed.Byzantine.GradedVSS.ByzGradecastTable`, `GradedSVSchedule`,
  `GradedRSchedule`: schedule types for `GradedSV` and `GradedR`.
* `Cslib.Distributed.Byzantine.GradedVSS.gradedSVOutput`, `gradedROutput`: outputs of `GradedSV`
  and `GradedR`.
* `Cslib.Distributed.Byzantine.GradedVSS.GradedSVAdvView`, `gradedSVAdvView`: complete adversarial
  observable view across Steps 2–9 of `GradedSV`.

## Main results

* `Cslib.Distributed.Byzantine.GradedVSS.existsUnique_bivarPoly_of_consistent`: bivariate
  interpolation and uniqueness (Lemma 2, [FeldmanMicali1997], p. 900).
* `Cslib.Distributed.Byzantine.GradedVSS.gradedSV_semiunanimity`: Definition 13(1) (p. 896).
* `Cslib.Distributed.Byzantine.GradedVSS.gradedSV_acceptance`: Definition 13(2) (p. 897).
* `Cslib.Distributed.Byzantine.GradedVSS.gradedVSS_verifiability`: Definition 13(3) (p. 897).
* `Cslib.Distributed.Byzantine.GradedVSS.gradedSVAdvView_dist_eq`,
  `Cslib.Distributed.Byzantine.GradedVSS.gradedSV_unpredictability`: Definition 13(4) (p. 897).

## References

* [P. Feldman, S. Micali, *An Optimal Probabilistic Protocol for Synchronous Byzantine
  Agreement*][FeldmanMicali1997]
-/

public section

namespace Cslib.Distributed.Byzantine.GradedVSS

open Cslib.Distributed.Byzantine Cslib.Distributed.Byzantine.Gradecast Finset

/-! ### 1. Degree-`≤ t` Univariate and Asymmetric Bivariate Polynomials (Lemma 2) -/

/-- Evaluate the degree-`≤ t` polynomial with coefficient vector `c : Fin (t + 1) → K` at `x`. -/
@[expose] def polyEval {K : Type*} [Semiring K] {t : ℕ} (c : Fin (t + 1) → K) (x : K) : K :=
  ∑ d : Fin (t + 1), c d * x ^ d.val

/-- Convert a degree-`≤ t` coefficient vector into a `Polynomial K`. -/
noncomputable def toPoly {K : Type*} [Semiring K] {t : ℕ} (c : Fin (t + 1) → K) : Polynomial K :=
  ∑ d : Fin (t + 1), Polynomial.C (c d) * Polynomial.X ^ d.val

private theorem eval_toPoly {K : Type*} [CommSemiring K] {t : ℕ} (c : Fin (t + 1) → K) (x : K) :
    (toPoly c).eval x = polyEval c x := by
  simp [toPoly, polyEval, Polynomial.eval_finsetSum]

private theorem coeff_toPoly {K : Type*} [Semiring K] {t : ℕ} (c : Fin (t + 1) → K)
    (d : Fin (t + 1)) : (toPoly c).coeff d.val = c d := by
  have hsum : (toPoly c).coeff d.val =
      ∑ e : Fin (t + 1), (Polynomial.C (c e) * Polynomial.X ^ e.val).coeff d.val := by
    rw [toPoly]
    exact map_sum (Polynomial.lcoeff K d.val)
      (fun e : Fin (t + 1) => Polynomial.C (c e) * Polynomial.X ^ e.val) Finset.univ
  rw [hsum, Finset.sum_eq_single d]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro e _ hed
    have hne : d.val ≠ e.val := fun h => hed (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro h; exact absurd (Finset.mem_univ d) h

private theorem natDegree_toPoly_le {K : Type*} [Semiring K] {t : ℕ} (c : Fin (t + 1) → K) :
    (toPoly c).natDegree ≤ t := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
  calc
    (Polynomial.C (c d) * Polynomial.X ^ d.val).natDegree
      ≤ (Polynomial.C (c d)).natDegree + (Polynomial.X ^ d.val).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + d.val := Nat.add_le_add (by simp) (Polynomial.natDegree_X_pow_le d.val)
    _ ≤ t := by omega

private theorem polyVec_eq_of_eval_eq_on {P K : Type*} [Field K] {t : ℕ}
    {S : Finset P} (hS : t + 1 ≤ S.card) (α : P ↪ K) {c₁ c₂ : Fin (t + 1) → K}
    (heq : ∀ j ∈ S, polyEval c₁ (α j) = polyEval c₂ (α j)) :
    c₁ = c₂ := by
  classical
  have hsub : toPoly c₁ - toPoly c₂ = 0 := by
    by_contra hne
    have hdeg : (toPoly c₁ - toPoly c₂).natDegree ≤ t :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_toPoly_le c₁)
        (natDegree_toPoly_le c₂))
    have hroots : S.image α ⊆ (toPoly c₁ - toPoly c₂).roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, eval_toPoly, eval_toPoly, heq j hj, sub_self]
    have hcard₁ : (S.image α).card = S.card := Finset.card_image_of_injective S α.injective
    have hcard₂ : (toPoly c₁ - toPoly c₂).roots.toFinset.card ≤ t :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
    have hcard₃ := Finset.card_le_card hroots
    omega
  have hpoly : toPoly c₁ = toPoly c₂ := sub_eq_zero.mp hsub
  funext d
  rw [← coeff_toPoly c₁ d, ← coeff_toPoly c₂ d, hpoly]

/-- Asymmetric degree-`(t, t)` bivariate polynomial over `K`:
`f(X, Y) = ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), coeff i j * X ^ i * Y ^ j`. -/
@[ext]
structure BivarPoly (K : Type*) (t : ℕ) where
  /-- Coefficient of `X^i * Y^j`. -/
  coeff : Fin (t + 1) → Fin (t + 1) → K
  deriving @[expose] DecidableEq

namespace BivarPoly

/-- Constant term `f(0, 0)`, representing the dealer's secret. -/
@[expose] def secret {K : Type*} {t : ℕ} (f : BivarPoly K t) : K :=
  f.coeff 0 0

/-- Row polynomial `P_x(Y) = f(x, Y)` as a degree-`≤ t` coefficient vector. -/
@[expose] def rowVec {K : Type*} [Semiring K] {t : ℕ} (f : BivarPoly K t) (x : K) :
    Fin (t + 1) → K :=
  fun j => ∑ i : Fin (t + 1), f.coeff i j * x ^ i.val

/-- Column polynomial `Q_y(X) = f(X, y)` as a degree-`≤ t` coefficient vector. -/
@[expose] def colVec {K : Type*} [Semiring K] {t : ℕ} (f : BivarPoly K t) (y : K) :
    Fin (t + 1) → K :=
  fun i => ∑ j : Fin (t + 1), f.coeff i j * y ^ j.val

/-- Pairwise consistency of any bivariate polynomial: `P_x(y) = Q_y(x)`. -/
theorem polyEval_rowVec_eq_colVec {K : Type*} [CommSemiring K] {t : ℕ} (f : BivarPoly K t)
    (x y : K) : polyEval (f.rowVec x) y = polyEval (f.colVec y) x := by
  simp only [polyEval, rowVec, colVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

instance {K : Type*} [Add K] {t : ℕ} : Add (BivarPoly K t) where
  add f g := ⟨fun i j => f.coeff i j + g.coeff i j⟩

instance {K : Type*} [SMul K K] {t : ℕ} : SMul K (BivarPoly K t) where
  smul c f := ⟨fun i j => c • f.coeff i j⟩

private theorem rowVec_add {K : Type*} [Semiring K] {t : ℕ} (f g : BivarPoly K t) (x : K) :
    (f + g).rowVec x = fun j => f.rowVec x j + g.rowVec x j := by
  funext j
  change (∑ i : Fin (t + 1), (f.coeff i j + g.coeff i j) * x ^ i.val) =
    (∑ i : Fin (t + 1), f.coeff i j * x ^ i.val) + (∑ i : Fin (t + 1), g.coeff i j * x ^ i.val)
  simp_rw [add_mul]
  exact Finset.sum_add_distrib

private theorem colVec_add {K : Type*} [Semiring K] {t : ℕ} (f g : BivarPoly K t) (y : K) :
    (f + g).colVec y = fun i => f.colVec y i + g.colVec y i := by
  funext i
  change (∑ j : Fin (t + 1), (f.coeff i j + g.coeff i j) * y ^ j.val) =
    (∑ j : Fin (t + 1), f.coeff i j * y ^ j.val) + (∑ j : Fin (t + 1), g.coeff i j * y ^ j.val)
  simp_rw [add_mul]
  exact Finset.sum_add_distrib

private theorem rowVec_smul {K : Type*} [CommSemiring K] {t : ℕ} (c : K) (f : BivarPoly K t)
    (x : K) : (c • f).rowVec x = fun j => c * f.rowVec x j := by
  funext j
  change (∑ i : Fin (t + 1), (c * f.coeff i j) * x ^ i.val) =
    c * ∑ i : Fin (t + 1), f.coeff i j * x ^ i.val
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_assoc c _ _

private theorem colVec_smul {K : Type*} [CommSemiring K] {t : ℕ} (c : K) (f : BivarPoly K t)
    (y : K) : (c • f).colVec y = fun i => c * f.colVec y i := by
  funext i
  change (∑ j : Fin (t + 1), (c * f.coeff i j) * y ^ j.val) =
    c * ∑ j : Fin (t + 1), f.coeff i j * y ^ j.val
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc c _ _

end BivarPoly

/-- Lagrange-interpolated degree-`(t, t)` bivariate polynomial matching `rows k` at `X = α k`
for all `k ∈ S` when `S.card = t + 1` ([FeldmanMicali1997], Lemma 2, p. 900). -/
noncomputable def bivarInterpolate {P K : Type*} [DecidableEq P] [Field K] {t : ℕ}
    (S : Finset P) (α : P ↪ K) (rows : P → Fin (t + 1) → K) : BivarPoly K t where
  coeff a b := ∑ k ∈ S, (Lagrange.basis S α k).coeff a.val * rows k b

/-- Interpolating on `S` (`S.card = t + 1`) reproduces `rows k` at every node `k ∈ S`. -/
theorem rowVec_bivarInterpolate {P K : Type*} [DecidableEq P] [Field K] {t : ℕ}
    {S : Finset P} (hS : S.card = t + 1) (α : P ↪ K) (rows : P → Fin (t + 1) → K)
    {k : P} (hk : k ∈ S) :
    (bivarInterpolate S α rows).rowVec (α k) = rows k := by
  funext b
  simp only [BivarPoly.rowVec, bivarInterpolate, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hdeg : ∀ l ∈ S, (Lagrange.basis S α l).natDegree ≤ t := fun l hl => by
    have h := Lagrange.degree_basis (s := S) (v := α) α.injective.injOn hl
    have hnd : (Lagrange.basis S α l).natDegree ≤ S.card - 1 :=
      Polynomial.natDegree_le_iff_degree_le.mpr (by rw [h])
    omega
  have heval : ∀ l ∈ S,
      (∑ i : Fin (t + 1), (Lagrange.basis S α l).coeff i.val * (α k) ^ i.val) =
        (Lagrange.basis S α l).eval (α k) := by
    intro l hl
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg l hl))]
    exact Fin.sum_univ_eq_sum_range (fun i => (Lagrange.basis S α l).coeff i * (α k) ^ i) (t + 1)
  calc
    ∑ l ∈ S, ∑ i : Fin (t + 1), (Lagrange.basis S α l).coeff i.val * rows l b * (α k) ^ i.val
      = ∑ l ∈ S, (∑ i : Fin (t + 1), (Lagrange.basis S α l).coeff i.val * (α k) ^ i.val) *
          rows l b := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ l ∈ S, (Lagrange.basis S α l).eval (α k) * rows l b :=
        Finset.sum_congr rfl fun l hl => by rw [heval l hl]
    _ = rows k b := by
        rw [Finset.sum_eq_single k]
        · rw [Lagrange.eval_basis_self α.injective.injOn hk, one_mul]
        · intro l hl hlk
          rw [Lagrange.eval_basis_of_ne hlk hk, zero_mul]
        · intro h; exact absurd hk h

/-- Uniqueness of a degree-`(t, t)` bivariate polynomial from `t + 1` row polynomials
([FeldmanMicali1997], Lemma 2, p. 900). -/
theorem bivarPoly_eq_of_rowVec_eq_on {P K : Type*} [Field K] {t : ℕ}
    {S : Finset P} (hS : t + 1 ≤ S.card) (α : P ↪ K) {f₁ f₂ : BivarPoly K t}
    (heq : ∀ k ∈ S, f₁.rowVec (α k) = f₂.rowVec (α k)) :
    f₁ = f₂ := by
  ext a b
  have hcol : (fun i : Fin (t + 1) => f₁.coeff i b) = fun i => f₂.coeff i b :=
    polyVec_eq_of_eval_eq_on hS α fun k hk => by
      have hk' := congrFun (heq k hk) b
      simpa [polyEval, BivarPoly.rowVec] using hk'
  exact congrFun hcol a

/-- **Lemma 2** ([Feldman and Micali][FeldmanMicali1997], §6.3, p. 900): any pairwise-consistent
family of row and column degree-`≤ t` polynomials on `G` with `t + 1 ≤ G.card` uniquely determines
a bivariate polynomial `f : BivarPoly K t` matching all rows and columns on `G`. -/
theorem existsUnique_bivarPoly_of_consistent {P K : Type*} [Field K] {t : ℕ}
    {G : Finset P} (hG : t + 1 ≤ G.card) (α : P ↪ K)
    (rows cols : P → Fin (t + 1) → K)
    (hcons : ∀ i ∈ G, ∀ j ∈ G, polyEval (rows i) (α j) = polyEval (cols j) (α i)) :
    ∃! f : BivarPoly K t, ∀ i ∈ G, f.rowVec (α i) = rows i ∧ f.colVec (α i) = cols i := by
  classical
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hG
  let f := bivarInterpolate S α rows
  have hSrow : ∀ k ∈ S, f.rowVec (α k) = rows k := fun k hk =>
    rowVec_bivarInterpolate hScard α rows hk
  have hGcol : ∀ j ∈ G, f.colVec (α j) = cols j := fun j hj =>
    polyVec_eq_of_eval_eq_on (le_of_eq hScard.symm) α fun k hk => by
      rw [← f.polyEval_rowVec_eq_colVec, hSrow k hk, hcons k (hSG hk) j hj]
  have hGrow : ∀ i ∈ G, f.rowVec (α i) = rows i := fun i hi =>
    polyVec_eq_of_eval_eq_on hG α fun j hj => by
      rw [f.polyEval_rowVec_eq_colVec, hGcol j hj, hcons i hi j hj]
  refine ⟨f, fun i hi => ⟨hGrow i hi, hGcol i hi⟩, fun g hg => ?_⟩
  exact bivarPoly_eq_of_rowVec_eq_on hG α fun i hi => (hg i hi).1.trans (hGrow i hi).symm

/-! ### 2. Protocol `GradedSV` and `GradedR` Definitions (§6.3, pp. 901–902) -/

/-- Pair `(P_i, Q_i)` of row and column degree-`≤ t` share polynomials over `K`. -/
structure SharePair (K : Type*) (t : ℕ) where
  /-- Row share polynomial `P_i(Y) = f(α i, Y)`. -/
  row : Fin (t + 1) → K
  /-- Column share polynomial `Q_i(X) = f(X, α i)`. -/
  col : Fin (t + 1) → K
  deriving @[expose] DecidableEq

instance {K : Type*} [Zero K] {t : ℕ} : Inhabited (SharePair K t) :=
  ⟨⟨0, 0⟩⟩

/-- Byzantine message table for a single `Gradecast` invocation (rounds 1–3 only); the honest
sender's input is supplied by the enclosing protocol. -/
structure ByzGradecastTable (P Val : Type*) where
  /-- Per-receiver round-1 values injected when the gradecast sender is faulty. -/
  byzR1 : P → Option Val
  /-- Round-2 echo messages injected by faulty parties `s ∈ F`. -/
  byzR2 : P → P → Option Val
  /-- Round-3 vote messages injected by faulty parties `s ∈ F`. -/
  byzR3 : P → P → Option Val

/-- Assemble a full `GradecastSchedule` from a protocol-determined honest `dealerInput` and a
Byzantine message table. -/
@[expose] def ByzGradecastTable.toSchedule {P Val : Type*} (tbl : ByzGradecastTable P Val)
    (dealerInput : Option Val) : GradecastSchedule P Val where
  dealerInput := dealerInput
  byzR1 := tbl.byzR1
  byzR2 := tbl.byzR2
  byzR3 := tbl.byzR3

/-- Byzantine message tables for Steps 2–9 of `GradedSV` (independent of the honest dealer's
polynomial `dealerPoly`). -/
structure GradedSVByz (P K : Type*) (t : ℕ) where
  /-- Step-2 shares sent by a faulty dealer to each party. -/
  byzStep2 : P → Option (SharePair K t)
  /-- Step-3 values `Q_j(α i)` sent by faulty party `j` to `i`. -/
  byzStep3 : P → P → Option K
  /-- Step-4 Byzantine gradecast tables for `k`'s gradecast of `disagree(j)`. -/
  byzStep4 : P → P → ByzGradecastTable P Unit
  /-- Step-5 Byzantine gradecast tables for the dealer's reply to `(k, j)`. -/
  byzStep5 : P → P → ByzGradecastTable P K
  /-- Step-6 Byzantine gradecast tables for `s`'s gradecast of `badshare`. -/
  byzStep6 : P → ByzGradecastTable P Unit
  /-- Step-7 Byzantine gradecast tables for the dealer's share reveal for `s`. -/
  byzStep7 : P → ByzGradecastTable P (SharePair K t)
  /-- Step-8 `badshare` flags sent by faulty `s` to `i`. -/
  byzStep8 : P → P → Bool
  /-- Step-9 `recoverable` flags sent by faulty `s` to `i`. -/
  byzStep9 : P → P → Bool

/-- Complete execution schedule for `GradedSV`: the honest dealer's bivariate polynomial paired
with the Byzantine message tables `byz`. -/
structure GradedSVSchedule (P K : Type*) (t : ℕ) where
  /-- Degree-`(t, t)` bivariate polynomial chosen by an honest dealer. -/
  dealerPoly : BivarPoly K t
  /-- Byzantine message tables for Steps 2–9. -/
  byz : GradedSVByz P K t

/-- Byzantine message schedule for `GradedR` Step 1: shares sent by faulty `j` to `i`. -/
structure GradedRSchedule (P K : Type*) (t : ℕ) where
  /-- Shares distributed by faulty party `j` to receiver `i` in `GradedR` Step 1. -/
  byzShare : P → P → Option (SharePair K t)

section Protocol

variable {P K : Type*} [Fintype P] [DecidableEq P] [Field K] [DecidableEq K]

/-- Step 2 of `GradedSV`: share pair received by party `i` from `dealer`. -/
@[expose] def step2Share {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Option (SharePair K t) :=
  if dealer ∈ F then sched.byz.byzStep2 i
  else some ⟨sched.dealerPoly.rowVec (α i), sched.dealerPoly.colVec (α i)⟩

/-- Step 3 of `GradedSV`: value received by `i` from `j` (honest `j` sends `Q_j(α i)`). -/
@[expose] def step3Val {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i j : P) : Option K :=
  if j ∈ F then sched.byz.byzStep3 j i
  else (step2Share α F dealer sched j).map fun sp => polyEval sp.col (α i)

/-- Step 4 honest input: party `k` gradecasts `disagree(j)` (`some ()`) iff `P_k(α j) ≠ Q_j(α k)`
or either share/value is missing. -/
@[expose] def step4DisagreeInput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (k j : P) : Option Unit :=
  match step2Share α F dealer sched k, step3Val α F dealer sched k j with
  | some sp, some v => if polyEval sp.row (α j) = v then none else some ()
  | _, _ => some ()

/-- Step 4 Gradecast output at party `i` for `k`'s gradecast of `disagree(j)`. -/
@[expose] def step4Out {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (k j i : P) : GradecastOutput Unit :=
  gradecastOutput F k t
    ((sched.byz.byzStep4 k j).toSchedule (step4DisagreeInput α F dealer sched k j)) i

/-- Step 5 honest dealer input: if `dealer` heard (`grade ≥ 1`) `disagree(j)` from `k` in Step 4,
it gradecasts `f(α k, α j) = Q_j(α k)`. -/
@[expose] def step5DealerInput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (k j : P) : Option K :=
  if 1 ≤ (step4Out α F dealer sched k j dealer).grade.val then
    some (polyEval (sched.dealerPoly.colVec (α j)) (α k))
  else none

/-- Step 5 Gradecast output at party `i` for the dealer's response to `(k, j)`. -/
@[expose] def step5Out {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (k j i : P) : GradecastOutput K :=
  @gradecastOutput P K _ _ _ ⟨0⟩ F dealer t
    ((sched.byz.byzStep5 k j).toSchedule (step5DealerInput α F dealer sched k j)) i

/-- Step 6 honest input: party `i` gradecasts `badshare` (`some ()`) if for some `(k, j)` it
accepted `disagree(j)` from `k` in Step 4 and either failed to accept the dealer's Step-5 reply or
found it inconsistent with its own share (`k = i` or `j = i`). -/
@[expose] def step6BadshareInput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Option Unit :=
  if ∃ k j : P, (step4Out α F dealer sched k j i).grade = 2 ∧
      ((step5Out α F dealer sched k j i).grade ≠ 2 ∨
       (k = i ∧ (match step2Share α F dealer sched i with
         | none => true
         | some sp => decide (polyEval sp.row (α j) ≠ (step5Out α F dealer sched k j i).val)) =
           true) ∨
       (j = i ∧ (match step2Share α F dealer sched i with
         | none => true
         | some sp => decide (polyEval sp.col (α k) ≠ (step5Out α F dealer sched k j i).val)) =
           true))
  then some () else none

/-- Step 6 Gradecast output at party `i` for party `s`'s `badshare` gradecast. -/
@[expose] def step6Out {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (s i : P) : GradecastOutput Unit :=
  gradecastOutput F s t
    ((sched.byz.byzStep6 s).toSchedule (step6BadshareInput α F dealer sched s)) i

/-- Step 7 honest dealer input: if `dealer` heard (`grade ≥ 1`) `badshare` from `s` in Step 6, it
gradecasts `s`'s share pair `(P_s, Q_s)`. -/
@[expose] def step7DealerInput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (s : P) : Option (SharePair K t) :=
  if 1 ≤ (step6Out α F dealer sched s dealer).grade.val then
    some ⟨sched.dealerPoly.rowVec (α s), sched.dealerPoly.colVec (α s)⟩
  else none

/-- Step 7 Gradecast output at party `i` for the dealer's share reveal for `s`. -/
@[expose] def step7Out {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (s i : P) : GradecastOutput (SharePair K t) :=
  gradecastOutput F dealer t
    ((sched.byz.byzStep7 s).toSchedule (step7DealerInput α F dealer sched s)) i

/-- Step 8 honest predicate: party `i` distributes `badshare` (`true`) iff (a) it gradecasted
`badshare` in Step 6, (b) it accepted `badshare` from strictly more than `t` parties in Step 6, or
(c) some party `j` whose Step-6 `badshare` it accepted lacks an accepted, consistent Step-7
reveal from the dealer. -/
@[expose] def step8BadshareHonest {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Bool :=
  (step6BadshareInput α F dealer sched i).isSome ||
  decide (t < (Finset.univ.filter fun j : P => (step6Out α F dealer sched j i).grade = 2).card) ||
  decide (∃ j : P, (step6Out α F dealer sched j i).grade = 2 ∧
    ((step7Out α F dealer sched j i).grade ≠ 2 ∨
     (match step2Share α F dealer sched i with
      | none => true
      | some sp =>
          decide (polyEval sp.col (α j) ≠ polyEval (step7Out α F dealer sched j i).val.row (α i) ∨
            polyEval sp.row (α j) ≠ polyEval (step7Out α F dealer sched j i).val.col (α i))) =
       true))

/-- Step 8 inbox of receiver `i` indexed by sender `s`. -/
@[expose] def step8Inbox {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i s : P) : Bool :=
  if s ∈ F then sched.byz.byzStep8 s i else step8BadshareHonest α F dealer sched s

/-- Step 9 honest predicate: party `i` distributes `recoverable` (`true`) iff at most `t` senders
sent `badshare` in Step 8. -/
@[expose] def step9RecoverableHonest {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Bool :=
  decide ((Finset.univ.filter fun s : P => step8Inbox α F dealer sched i s = true).card ≤ t)

/-- Step 9 inbox of receiver `i` indexed by sender `s`. -/
@[expose] def step9Inbox {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i s : P) : Bool :=
  if s ∈ F then sched.byz.byzStep9 s i else step9RecoverableHonest α F dealer sched s

/-- Step 10 (`GradedSV` output): party `i`'s verification grade in `{0, 1, 2}`:
- `2` if at least `Fintype.card P - t` parties sent `recoverable` in Step 9;
- `1` otherwise if at least `t + 1` parties sent `recoverable`;
- `0` otherwise. -/
@[expose] def gradedSVOutput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (i : P) : Fin 3 :=
  let cnt := (Finset.univ.filter fun s : P => step9Inbox α F dealer sched i s = true).card
  if Fintype.card P - t ≤ cnt then 2
  else if t + 1 ≤ cnt then 1
  else 0

/-- `GradedR` Step 1–2 final share view of party `i` for party `j`: overrides `j`'s Step-1
distributed share with the dealer's Step-7 reveal whenever `i` accepted `badshare` from `j` in
Step 6 and heard (`grade ≥ 1`) the dealer in Step 7. -/
@[expose] def finalShareView {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (rsched : GradedRSchedule P K t) (i j : P) :
    Option (SharePair K t) :=
  if (step6Out α F dealer sched j i).grade = 2 ∧
      1 ≤ (step7Out α F dealer sched j i).grade.val then
    some (step7Out α F dealer sched j i).val
  else if j ∈ F then rsched.byzShare j i
  else step2Share α F dealer sched j

/-- `GradedR` Step 2 consistency count for party `j` in `i`'s view: number of parties `k` whose
final column share agrees with `j`'s final row share at `(α j, α k)`. -/
@[expose] def recoverCount {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (rsched : GradedRSchedule P K t) (i j : P) : ℕ :=
  (Finset.univ.filter fun k : P =>
    (match finalShareView α F dealer sched rsched i j,
        finalShareView α F dealer sched rsched i k with
    | some spj, some spk => decide (polyEval spj.row (α k) = polyEval spk.col (α j))
    | _, _ => false) = true).card

/-- Candidate set of parties achieving at least `Fintype.card P - t` consistency votes in `i`'s
`GradedR` view. -/
@[expose] def recoverCandidates {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (rsched : GradedRSchedule P K t) (i : P) : Finset P :=
  Finset.univ.filter fun k : P => Fintype.card P - t ≤ recoverCount α F dealer sched rsched i k

/-- Output of `GradedR` for party `i`: if `t + 1 ≤ (recoverCandidates ... i).card`, interpolates
the bivariate polynomial from a `(t + 1)`-subset of `recoverCandidates` and outputs `F(0, 0)`;
otherwise outputs `0`. -/
noncomputable def gradedROutput {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) (rsched : GradedRSchedule P K t) (i : P) : K :=
  if h : t + 1 ≤ (recoverCandidates α F dealer sched rsched i).card then
    let S := (Finset.exists_subset_card_eq h).choose
    (bivarInterpolate S α fun k =>
      (finalShareView α F dealer sched rsched i k).elim 0 SharePair.row).secret
  else 0

/-! ### 3. Properties 1–3 of Definition 13 / Theorem 2 (pp. 896–905) -/

/-- **Property 1 (Semiunanimity)** ([Feldman and Micali][FeldmanMicali1997], Definition 13(1) and
Theorem 2, pp. 896–900): if `3 * t < Fintype.card P`, `F.card ≤ t`, and any party `i` outputs
verification grade `2`, then every party `j` outputs verification grade at least `1`. -/
theorem gradedSV_semiunanimity {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {i : P} (hi : gradedSVOutput α F dealer sched i = 2) (j : P) :
    1 ≤ (gradedSVOutput α F dealer sched j).val := by
  have hiCnt : Fintype.card P - t ≤
      (Finset.univ.filter fun s : P => step9Inbox α F dealer sched i s = true).card := by
    dsimp only [gradedSVOutput] at hi
    split_ifs at hi with h₂
    · exact h₂
    · simp at hi
    · simp at hi
  have hHon : ∀ s ∉ F, step9Inbox α F dealer sched i s = step9Inbox α F dealer sched j s :=
    fun s hs => by simp only [step9Inbox, hs, ↓reduceIte]
  have hle := card_filter_le_sdiff_add (F := F) hHon true
  have hjSub : ((Finset.univ \ F).filter fun s => step9Inbox α F dealer sched j s = true).card ≤
      (Finset.univ.filter fun s => step9Inbox α F dealer sched j s = true).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
  have hjCnt : t + 1 ≤
      (Finset.univ.filter fun s : P => step9Inbox α F dealer sched j s = true).card := by
    omega
  dsimp only [gradedSVOutput]
  split_ifs
  · decide
  · decide

private theorem honestDealer_step6_none {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    (sched : GradedSVSchedule P K t) {i : P} (hi : i ∉ F) :
    step6BadshareInput α F dealer sched i = none := by
  let _ : Inhabited K := ⟨0⟩
  unfold step6BadshareInput
  rw [ite_eq_right]
  rintro ⟨k, j, h4acc, hfail⟩
  exfalso
  have h4heard : 1 ≤ (step4Out α F dealer sched k j dealer).grade.val := by
    have hgap : (step4Out α F dealer sched k j i).grade.val ≤
        (step4Out α F dealer sched k j dealer).grade.val + 1 :=
      grade_gap_le_one h3t hF k
        ((sched.byz.byzStep4 k j).toSchedule (step4DisagreeInput α F dealer sched k j)) i dealer
    rw [h4acc] at hgap
    change 2 ≤ _ at hgap
    omega
  have h5inp : step5DealerInput α F dealer sched k j =
      some (polyEval (sched.dealerPoly.colVec (α j)) (α k)) := by
    simp [step5DealerInput, h4heard]
  have h5acc : step5Out α F dealer sched k j i =
      ⟨polyEval (sched.dealerPoly.colVec (α j)) (α k), 2⟩ :=
    validity h3t hF hd
      ((sched.byz.byzStep5 k j).toSchedule (step5DealerInput α F dealer sched k j)) h5inp i
  rcases hfail with h5ne | ⟨rfl, hrow⟩ | ⟨rfl, hcol⟩
  · exact h5ne (congrArg GradecastOutput.grade h5acc)
  · simp only [step2Share, hd, ↓reduceIte, h5acc, decide_eq_true_eq] at hrow
    exact hrow (sched.dealerPoly.polyEval_rowVec_eq_colVec (α k) (α j))
  · simp only [step2Share, hd, ↓reduceIte, h5acc, decide_eq_true_eq] at hcol
    exact hcol rfl

private theorem honestDealer_step8_false {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    (sched : GradedSVSchedule P K t) {i : P} (hi : i ∉ F) :
    step8BadshareHonest α F dealer sched i = false := by
  have h6none : ∀ g ∉ F, step6BadshareInput α F dealer sched g = none :=
    fun g hg => honestDealer_step6_none h3t α hF hd sched hg
  have h6sub : (Finset.univ.filter fun j : P => (step6Out α F dealer sched j i).grade = 2) ⊆ F := by
    intro j hj
    by_contra hjF
    have h0 : step6Out α F dealer sched j i = ⟨(), 0⟩ :=
      gradecastOutput_eq_zero_of_none h3t hF hjF
        ((sched.byz.byzStep6 j).toSchedule (step6BadshareInput α F dealer sched j))
        (h6none j hjF) i
    have h2 := (Finset.mem_filter.mp hj).2
    rw [h0] at h2
    simp at h2
  have h6card : ¬ t < (Finset.univ.filter fun j : P =>
      (step6Out α F dealer sched j i).grade = 2).card := by
    have := (Finset.card_le_card h6sub).trans hF
    omega
  have h7ok : ¬ ∃ j : P, (step6Out α F dealer sched j i).grade = 2 ∧
      ((step7Out α F dealer sched j i).grade ≠ 2 ∨
       (match step2Share α F dealer sched i with
        | none => true
        | some sp =>
            decide (polyEval sp.col (α j) ≠ polyEval (step7Out α F dealer sched j i).val.row (α i) ∨
              polyEval sp.row (α j) ≠ polyEval (step7Out α F dealer sched j i).val.col (α i))) =
         true) := by
    rintro ⟨j, h6acc, hbad⟩
    have h6heard : 1 ≤ (step6Out α F dealer sched j dealer).grade.val := by
      have hgap : (step6Out α F dealer sched j i).grade.val ≤
          (step6Out α F dealer sched j dealer).grade.val + 1 :=
        grade_gap_le_one h3t hF j
          ((sched.byz.byzStep6 j).toSchedule (step6BadshareInput α F dealer sched j)) i dealer
      rw [h6acc] at hgap
      change 2 ≤ _ at hgap
      omega
    have h7inp : step7DealerInput α F dealer sched j =
        some ⟨sched.dealerPoly.rowVec (α j), sched.dealerPoly.colVec (α j)⟩ := by
      simp [step7DealerInput, h6heard]
    have h7acc : step7Out α F dealer sched j i =
        ⟨⟨sched.dealerPoly.rowVec (α j), sched.dealerPoly.colVec (α j)⟩, 2⟩ :=
      validity h3t hF hd
        ((sched.byz.byzStep7 j).toSchedule (step7DealerInput α F dealer sched j)) h7inp i
    rcases hbad with h7ne | hne
    · exact h7ne (congrArg GradecastOutput.grade h7acc)
    · simp only [step2Share, hd, ↓reduceIte, h7acc, decide_eq_true_eq] at hne
      rcases hne with hne₁ | hne₂
      · exact hne₁ (sched.dealerPoly.polyEval_rowVec_eq_colVec (α j) (α i)).symm
      · exact hne₂ (sched.dealerPoly.polyEval_rowVec_eq_colVec (α i) (α j))
  simp only [step8BadshareHonest, h6none i hi, Option.isSome_none, h6card, decide_false,
    Bool.false_or, h7ok]

/-- **Property 2 (Acceptance of good secrets)** ([Feldman and Micali][FeldmanMicali1997],
Definition 13(2) and Theorem 2, pp. 897, 900–902): when `3 * t < Fintype.card P`, `F.card ≤ t`,
and the dealer is honest (`dealer ∉ F`), every party `i` outputs verification grade `2`. -/
theorem gradedSV_acceptance {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    (sched : GradedSVSchedule P K t) (i : P) :
    gradedSVOutput α F dealer sched i = 2 := by
  have h9hon : ∀ s ∉ F, step9RecoverableHonest α F dealer sched s = true := by
    intro s hs
    simp only [step9RecoverableHonest, decide_eq_true_eq]
    have hsub : (Finset.univ.filter fun u : P => step8Inbox α F dealer sched s u = true) ⊆ F := by
      intro u hu
      by_contra huF
      have hm := (Finset.mem_filter.mp hu).2
      simp [step8Inbox, huF, honestDealer_step8_false h3t α hF hd sched huF] at hm
    exact (Finset.card_le_card hsub).trans hF
  have hcnt : Fintype.card P - t ≤
      (Finset.univ.filter fun s : P => step9Inbox α F dealer sched i s = true).card := by
    have hH : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
    refine hH.trans (Finset.card_le_card fun s hs => ?_)
    have hsF := (Finset.mem_sdiff.mp hs).2
    simp [step9Inbox, hsF, h9hon s hsF]
  simp [gradedSVOutput, hcnt]

private theorem step2Share_isSome_of_step6_none {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {g : P} (hg : g ∉ F) (h6 : step6BadshareInput α F dealer sched g = none) :
    ∃ sp, step2Share α F dealer sched g = some sp := by
  cases h2 : step2Share α F dealer sched g with
  | some sp => exact ⟨sp, rfl⟩
  | none =>
      exfalso
      have h4inp : step4DisagreeInput α F dealer sched g g = some () := by
        simp [step4DisagreeInput, h2]
      have h4acc : (step4Out α F dealer sched g g g).grade = 2 :=
        congrArg GradecastOutput.grade (validity h3t hF hg _ h4inp g)
      have h6some : step6BadshareInput α F dealer sched g = some () := by
        unfold step6BadshareInput
        rw [ite_eq_left]
        exact ⟨g, g, h4acc, Or.inr (Or.inl ⟨rfl, by simp [h2]⟩)⟩
      rw [h6] at h6some
      cases h6some

private theorem step6_badshare_of_disagree {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {i j : P} (hi : i ∉ F) (hj : j ∉ F)
    {spi spj : SharePair K t}
    (h2i : step2Share α F dealer sched i = some spi)
    (h2j : step2Share α F dealer sched j = some spj)
    (hneq : polyEval spi.row (α j) ≠ polyEval spj.col (α i)) :
    step6BadshareInput α F dealer sched i = some () ∨
      step6BadshareInput α F dealer sched j = some () := by
  let _ : Inhabited K := ⟨0⟩
  have h3 : step3Val α F dealer sched i j = some (polyEval spj.col (α i)) := by
    simp [step3Val, hj, h2j]
  have h4inp : step4DisagreeInput α F dealer sched i j = some () := by
    simp [step4DisagreeInput, h2i, h3, hneq]
  have h4i : (step4Out α F dealer sched i j i).grade = 2 :=
    congrArg GradecastOutput.grade (validity h3t hF hi _ h4inp i)
  have h4j : (step4Out α F dealer sched i j j).grade = 2 :=
    congrArg GradecastOutput.grade (validity h3t hF hi _ h4inp j)
  by_contra hboth
  push Not at hboth
  have h6i : step6BadshareInput α F dealer sched i = none := by
    cases h : step6BadshareInput α F dealer sched i with
    | none => rfl
    | some u => cases u; exact absurd h hboth.1
  have h6j : step6BadshareInput α F dealer sched j = none := by
    cases h : step6BadshareInput α F dealer sched j with
    | none => rfl
    | some u => cases u; exact absurd h hboth.2
  have h5i : (step5Out α F dealer sched i j i).grade = 2 ∧
      polyEval spi.row (α j) = (step5Out α F dealer sched i j i).val := by
    dsimp only [step6BadshareInput] at h6i
    split_ifs at h6i with hex
    push Not at hex
    obtain ⟨h5g, h5v, _⟩ := hex i j h4i
    exact ⟨h5g, by simpa [h2i] using h5v rfl⟩
  have h5j : (step5Out α F dealer sched i j j).grade = 2 ∧
      polyEval spj.col (α i) = (step5Out α F dealer sched i j j).val := by
    dsimp only [step6BadshareInput] at h6j
    split_ifs at h6j with hex
    push Not at hex
    obtain ⟨h5g, _, h5v⟩ := hex i j h4j
    exact ⟨h5g, by simpa [h2j] using h5v rfl⟩
  have hagree : (step5Out α F dealer sched i j i).val =
      (step5Out α F dealer sched i j j).val :=
    agreement_of_pos_grade h3t hF dealer
      ((sched.byz.byzStep5 i j).toSchedule (step5DealerInput α F dealer sched i j))
      (show 1 ≤ (step5Out α F dealer sched i j i).grade.val by rw [h5i.1]; decide)
      (show 1 ≤ (step5Out α F dealer sched i j j).grade.val by rw [h5j.1]; decide)
  exact hneq (h5i.2.trans (hagree.trans h5j.2.symm))

private theorem step6_forces_reset_of_satisfied {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {g i G : P} (hg : g ∉ F) (h6g : step6BadshareInput α F dealer sched g = some ())
    (hiSat : step8BadshareHonest α F dealer sched i = false) :
    (step6Out α F dealer sched g G).grade = 2 ∧
      1 ≤ (step7Out α F dealer sched g G).grade.val := by
  have h6G : (step6Out α F dealer sched g G).grade = 2 :=
    congrArg GradecastOutput.grade (validity h3t hF hg _ h6g G)
  have h6i : (step6Out α F dealer sched g i).grade = 2 :=
    congrArg GradecastOutput.grade (validity h3t hF hg _ h6g i)
  have h7i : (step7Out α F dealer sched g i).grade = 2 := by
    simp only [step8BadshareHonest, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hiSat
    by_contra hne
    exact hiSat.2 ⟨g, h6i, Or.inl hne⟩
  have hgap : (step7Out α F dealer sched g i).grade.val ≤
      (step7Out α F dealer sched g G).grade.val + 1 :=
    grade_gap_le_one h3t hF dealer
      ((sched.byz.byzStep7 g).toSchedule (step7DealerInput α F dealer sched g)) i G
  rw [h7i] at hgap
  change 2 ≤ _ at hgap
  exact ⟨h6G, by omega⟩

private theorem satisfied_card_ge {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {i₀ : P} (hver : 1 ≤ (gradedSVOutput α F dealer sched i₀).val) :
    t + 1 ≤ ((Finset.univ \ F).filter fun g =>
      step8BadshareHonest α F dealer sched g = false).card := by
  have h9cnt : t + 1 ≤
      (Finset.univ.filter fun s : P => step9Inbox α F dealer sched i₀ s = true).card := by
    dsimp only [gradedSVOutput] at hver
    split_ifs at hver with h₂ h₁
    · omega
    · exact h₁
    · simp at hver
  have hrec : ∃ h₀ ∈ Finset.univ.filter (fun s => step9Inbox α F dealer sched i₀ s = true),
      h₀ ∉ F := by
    finset_card
  obtain ⟨h₀, hh₀Mem, hh₀Hon⟩ := hrec
  have hh₀Rec : step9RecoverableHonest α F dealer sched h₀ = true := by
    have hm := (Finset.mem_filter.mp hh₀Mem).2
    simpa [step9Inbox, hh₀Hon] using hm
  have h8le : (Finset.univ.filter fun s => step8Inbox α F dealer sched h₀ s = true).card ≤ t := by
    simpa [step9RecoverableHonest] using hh₀Rec
  have hbad_le : ((Finset.univ \ F).filter fun g =>
      step8BadshareHonest α F dealer sched g = true).card ≤ t := by
    refine le_trans (Finset.card_le_card fun g hg => ?_) h8le
    obtain ⟨hgS, hgB⟩ := Finset.mem_filter.mp hg
    simp [step8Inbox, (Finset.mem_sdiff.mp hgS).2, hgB]
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ \ F)
    (p := fun g => step8BadshareHonest α F dealer sched g = true)
  have hH : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
  have hneg : ((Finset.univ \ F).filter fun g =>
      ¬ step8BadshareHonest α F dealer sched g = true) =
      (Finset.univ \ F).filter fun g => step8BadshareHonest α F dealer sched g = false := by
    ext g; simp
  rw [hneg] at hpart
  omega

/-- **Property 3 (Verifiability)** ([Feldman and Micali][FeldmanMicali1997], Definition 13(3) and
Theorem 2, pp. 897, 902–905): whenever `3 * t < Fintype.card P`, `F.card ≤ t`, and some party `i₀`
outputs verification grade `≥ 1` at the end of `GradedSV`, there exists a secret `a : K`
**determined solely by `GradedSV`** such that for **every** `GradedR` schedule `rsched` and every
honest party `G ∉ F`, `gradedROutput ... rsched G = a`; moreover, if the dealer is honest
(`dealer ∉ F`), `a = sched.dealerPoly.secret`. -/
theorem gradedVSS_verifiability {t : ℕ} (h3t : 3 * t < Fintype.card P) (α : P ↪ K)
    {F : Finset P} (hF : F.card ≤ t) (dealer : P) (sched : GradedSVSchedule P K t)
    {i₀ : P} (hver : 1 ≤ (gradedSVOutput α F dealer sched i₀).val) :
    ∃ a : K,
      (∀ (rsched : GradedRSchedule P K t) (G : P), G ∉ F →
        gradedROutput α F dealer sched rsched G = a) ∧
      (dealer ∉ F → a = sched.dealerPoly.secret) := by
  let Sat : Finset P := (Finset.univ \ F).filter fun g =>
    step8BadshareHonest α F dealer sched g = false
  have hSatCard : t + 1 ≤ Sat.card := satisfied_card_ge h3t α hF dealer sched hver
  have hSat6 : ∀ g ∈ Sat, step6BadshareInput α F dealer sched g = none := by
    intro g hg
    have h8 := (Finset.mem_filter.mp hg).2
    simp only [step8BadshareHonest, Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at h8
    exact h8.1.1
  have hSat2 : ∀ g ∈ Sat, ∃ sp, step2Share α F dealer sched g = some sp := fun g hg =>
    step2Share_isSome_of_step6_none h3t α hF dealer sched
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2 (hSat6 g hg)
  have hSatCons : ∀ i ∈ Sat, ∀ j ∈ Sat,
      polyEval ((step2Share α F dealer sched i).elim 0 SharePair.row) (α j) =
        polyEval ((step2Share α F dealer sched j).elim 0 SharePair.col) (α i) := by
    intro i hi j hj
    obtain ⟨spi, h2i⟩ := hSat2 i hi
    obtain ⟨spj, h2j⟩ := hSat2 j hj
    simp only [h2i, h2j, Option.elim_some]
    by_contra hneq
    rcases step6_badshare_of_disagree h3t α hF dealer sched
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 h2i h2j hneq with h6i | h6j
    · rw [hSat6 i hi] at h6i
      cases h6i
    · rw [hSat6 j hj] at h6j
      cases h6j
  obtain ⟨FS, hFSfit, hFSuniq⟩ := existsUnique_bivarPoly_of_consistent hSatCard α
    (fun i => (step2Share α F dealer sched i).elim 0 SharePair.row)
    (fun i => (step2Share α F dealer sched i).elim 0 SharePair.col)
    hSatCons
  refine ⟨FS.secret, fun rsched G hGF => ?_, fun hd => ?_⟩
  · -- Claim T2-3: for every good `g ∉ F`, `G`'s final share view of `g` lies on `FS`.
    have hT23 : ∀ g ∉ F, ∃ spg, finalShareView α F dealer sched rsched G g = some spg ∧
        spg.row = FS.rowVec (α g) ∧ spg.col = FS.colVec (α g) := by
      intro g hgF
      by_cases hreset : (step6Out α F dealer sched g G).grade = 2 ∧
          1 ≤ (step7Out α F dealer sched g G).grade.val
      · -- Case (b): `G` resets `g`'s shares from the dealer's Step-7 gradecast.
        have h6g : step6BadshareInput α F dealer sched g = some () := by
          cases h6 : step6BadshareInput α F dealer sched g with
          | some u =>
              cases u
              rfl
          | none =>
              have h0 : step6Out α F dealer sched g G = ⟨(), 0⟩ :=
                gradecastOutput_eq_zero_of_none h3t hF hgF
                  ((sched.byz.byzStep6 g).toSchedule (step6BadshareInput α F dealer sched g)) h6 G
              have h2 := hreset.1
              rw [h0] at h2
              simp at h2
        let spg := (step7Out α F dealer sched g G).val
        have h7sat : ∀ i ∈ Sat,
            (step7Out α F dealer sched g i).val = spg ∧
            (∀ spi, step2Share α F dealer sched i = some spi →
              polyEval spi.col (α g) = polyEval spg.row (α i) ∧
              polyEval spi.row (α g) = polyEval spg.col (α i)) := by
          intro i hi
          have h6i : (step6Out α F dealer sched g i).grade = 2 :=
            congrArg GradecastOutput.grade (validity h3t hF hgF _ h6g i)
          have hiSat := (Finset.mem_filter.mp hi).2
          simp only [step8BadshareHonest, Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hiSat
          have h7g : (step7Out α F dealer sched g i).grade = 2 := by
            by_contra hne
            exact hiSat.2 ⟨g, h6i, Or.inl hne⟩
          have h7pos : 1 ≤ (step7Out α F dealer sched g i).grade.val := by
            rw [h7g]
            decide
          have h7eq : (step7Out α F dealer sched g i).val = spg :=
            agreement_of_pos_grade h3t hF dealer
              ((sched.byz.byzStep7 g).toSchedule (step7DealerInput α F dealer sched g))
              h7pos hreset.2
          refine ⟨h7eq, fun spi h2i => ?_⟩
          by_contra hbad
          apply hiSat.2
          refine ⟨g, h6i, Or.inr ?_⟩
          simp only [h2i, decide_eq_true_eq, h7eq]
          exact not_and_or.mp hbad
        have hrow : spg.row = FS.rowVec (α g) :=
          polyVec_eq_of_eval_eq_on hSatCard α fun i hi => by
            obtain ⟨spi, h2i⟩ := hSat2 i hi
            have hcol := (hFSfit i hi).2
            simp only [h2i, Option.elim_some] at hcol
            rw [← ((h7sat i hi).2 spi h2i).1, ← hcol, FS.polyEval_rowVec_eq_colVec]
        have hcol : spg.col = FS.colVec (α g) :=
          polyVec_eq_of_eval_eq_on hSatCard α fun i hi => by
            obtain ⟨spi, h2i⟩ := hSat2 i hi
            have hrowi := (hFSfit i hi).1
            simp only [h2i, Option.elim_some] at hrowi
            rw [← ((h7sat i hi).2 spi h2i).2, ← hrowi, ← FS.polyEval_rowVec_eq_colVec]
        exact ⟨spg, by simp [finalShareView, hreset, spg], hrow, hcol⟩
      · -- Case (a): `G` uses `g`'s Step-2 share directly.
        obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < Sat.card)
        have h6gNone : step6BadshareInput α F dealer sched g = none := by
          cases h6 : step6BadshareInput α F dealer sched g with
          | none => rfl
          | some u =>
              cases u
              exact absurd (step6_forces_reset_of_satisfied h3t α hF dealer sched hgF h6
                (Finset.mem_filter.mp hi₁).2) hreset
        obtain ⟨spg, h2g⟩ := step2Share_isSome_of_step6_none h3t α hF dealer sched hgF h6gNone
        have hrow : spg.row = FS.rowVec (α g) :=
          polyVec_eq_of_eval_eq_on hSatCard α fun i hi => by
            obtain ⟨spi, h2i⟩ := hSat2 i hi
            rw [FS.polyEval_rowVec_eq_colVec]
            have hcoli := (hFSfit i hi).2
            simp only [h2i, Option.elim_some] at hcoli
            rw [hcoli]
            by_contra hneq
            rcases step6_badshare_of_disagree h3t α hF dealer sched hgF
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2 h2g h2i hneq with h6g | h6i
            · rw [h6gNone] at h6g
              cases h6g
            · rw [hSat6 i hi] at h6i
              cases h6i
        have hcol : spg.col = FS.colVec (α g) :=
          polyVec_eq_of_eval_eq_on hSatCard α fun i hi => by
            obtain ⟨spi, h2i⟩ := hSat2 i hi
            rw [← FS.polyEval_rowVec_eq_colVec]
            have hrowi := (hFSfit i hi).1
            simp only [h2i, Option.elim_some] at hrowi
            rw [hrowi]
            by_contra hneq
            rcases step6_badshare_of_disagree h3t α hF dealer sched
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2 hgF h2i h2g
                (Ne.symm hneq) with h6i | h6g
            · rw [hSat6 i hi] at h6i
              cases h6i
            · rw [h6gNone] at h6g
              cases h6g
        exact ⟨spg, by simp [finalShareView, hreset, hgF, h2g], hrow, hcol⟩
    -- Claim T2-4: every candidate `k` with `recoverCount ≥ |P| - t` has `row = FS.rowVec (α k)`.
    have hT24 : ∀ k ∈ recoverCandidates α F dealer sched rsched G,
        (finalShareView α F dealer sched rsched G k).elim 0 SharePair.row = FS.rowVec (α k) := by
      intro k hk
      have hcnt : Fintype.card P - t ≤ recoverCount α F dealer sched rsched G k :=
        (Finset.mem_filter.mp hk).2
      let M := Finset.univ.filter fun j : P =>
        (match finalShareView α F dealer sched rsched G k,
            finalShareView α F dealer sched rsched G j with
        | some spk, some spj => decide (polyEval spk.row (α j) = polyEval spj.col (α k))
        | _, _ => false) = true
      have hMcard : Fintype.card P - t ≤ M.card := hcnt
      have hMH : t + 1 ≤ (M \ F).card := by finset_card
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < (M \ F).card)
      have hj₀M := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj₀).1).2
      cases hvk : finalShareView α F dealer sched rsched G k with
      | none => simp [hvk] at hj₀M
      | some spk =>
          simp only [Option.elim_some]
          refine polyVec_eq_of_eval_eq_on hMH α fun j hj => ?_
          obtain ⟨hjM, hjF⟩ := Finset.mem_sdiff.mp hj
          obtain ⟨spj, hvj, _, hcolj⟩ := hT23 j hjF
          have hmatch := (Finset.mem_filter.mp hjM).2
          simp only [hvk, hvj, decide_eq_true_eq] at hmatch
          rw [hmatch, hcolj, FS.polyEval_rowVec_eq_colVec]
    -- Every honest party lies in `recoverCandidates`, so at least `t + 1` candidates exist.
    have hHsub : Finset.univ \ F ⊆ recoverCandidates α F dealer sched rsched G := by
      intro g hg
      have hgF := (Finset.mem_sdiff.mp hg).2
      obtain ⟨spg, hvg, hrowg, _⟩ := hT23 g hgF
      rw [recoverCandidates, Finset.mem_filter]
      refine ⟨Finset.mem_univ g, ?_⟩
      rw [recoverCount]
      have hHcard : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
      refine hHcard.trans (Finset.card_le_card fun j hj => ?_)
      have hjF := (Finset.mem_sdiff.mp hj).2
      obtain ⟨spj, hvj, _, hcolj⟩ := hT23 j hjF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvg, hvj, decide_eq_true_eq]
      rw [hrowg, hcolj, FS.polyEval_rowVec_eq_colVec]
    have hCands : t + 1 ≤ (recoverCandidates α F dealer sched rsched G).card := by
      have hHcard : Fintype.card P - t ≤ (Finset.univ \ F).card := by finset_card
      have := Finset.card_le_card hHsub
      omega
    unfold gradedROutput
    simp only [hCands, ↓reduceDIte]
    set S := (Finset.exists_subset_card_eq hCands).choose
    have hSspec := (Finset.exists_subset_card_eq hCands).choose_spec
    have hEq : bivarInterpolate S α
        (fun k => (finalShareView α F dealer sched rsched G k).elim 0 SharePair.row) = FS :=
      bivarPoly_eq_of_rowVec_eq_on (le_of_eq hSspec.2.symm) α fun k hk => by
        rw [rowVec_bivarInterpolate hSspec.2 α _ hk, hT24 k (hSspec.1 hk)]
    exact congrArg BivarPoly.secret hEq
  · -- When the dealer is honest, `FS = sched.dealerPoly`.
    have hEq : sched.dealerPoly = FS := hFSuniq sched.dealerPoly fun i hi => by
      simp [step2Share, hd]
    exact congrArg BivarPoly.secret hEq.symm

/-! ### 4. Property 4 (Unpredictability / Exact Privacy, p. 897) -/

/-- Non-secret coefficient index `(i, j) ≠ (0, 0)` of a degree-`(t, t)` bivariate polynomial. -/
abbrev BivarRandomIndex (t : ℕ) := { p : Fin (t + 1) × Fin (t + 1) // p ≠ (0, 0) }

/-- Non-secret coefficient randomness for sampling a uniform degree-`(t, t)` bivariate polynomial
with a prescribed secret `s = f(0, 0)`. -/
abbrev BivarRandomness (K : Type*) (t : ℕ) := BivarRandomIndex t → K

/-- Construct the bivariate polynomial with secret `s` and non-secret coefficients `r`. -/
@[expose] def BivarPoly.ofSecret {K : Type*} {t : ℕ} (s : K) (r : BivarRandomness K t) :
    BivarPoly K t where
  coeff i j := if h : (i, j) = (0, 0) then s else r ⟨(i, j), h⟩

@[simp] theorem BivarPoly.secret_ofSecret {K : Type*} {t : ℕ} (s : K) (r : BivarRandomness K t) :
    (BivarPoly.ofSecret s r).secret = s := by
  simp [BivarPoly.ofSecret, BivarPoly.secret]

private theorem BivarPoly.ofSecret_add {K : Type*} [Add K] {t : ℕ} (s₁ s₂ : K)
    (r₁ r₂ : BivarRandomness K t) :
    BivarPoly.ofSecret (s₁ + s₂) (r₁ + r₂) =
      BivarPoly.ofSecret s₁ r₁ + BivarPoly.ofSecret s₂ r₂ := by
  ext i j
  simp only [BivarPoly.ofSecret, HAdd.hAdd, Add.add]
  split_ifs <;> rfl

private theorem BivarPoly.ofSecret_self {K : Type*} {t : ℕ} (f : BivarPoly K t) :
    BivarPoly.ofSecret f.secret (fun idx => f.coeff idx.val.1 idx.val.2) = f := by
  ext i j
  simp only [BivarPoly.ofSecret]
  split_ifs with h
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; rfl
  · rfl

private noncomputable def vanishBivar {P K : Type*} [Field K] (t : ℕ)
    (α : P ↪ K) (F : Finset P) : BivarPoly K t :=
  let v := Lagrange.nodal F α
  let u := (v.eval 0)⁻¹ • v
  ⟨fun i j => u.coeff i.val * u.coeff j.val⟩

private theorem secret_vanishBivar {P K : Type*} [Field K] (t : ℕ)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) (F : Finset P) :
    (vanishBivar t α F).secret = 1 := by
  have hv0 : (Lagrange.nodal F α).eval 0 ≠ 0 :=
    Lagrange.eval_nodal_not_at_node fun i _ => (hα₀ i).symm
  simp only [vanishBivar, BivarPoly.secret, Fin.val_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_smul, smul_eq_mul, inv_mul_cancel₀ hv0, mul_one]

private theorem rowVec_vanishBivar {P K : Type*} [Field K] {t : ℕ}
    (α : P ↪ K) {F : Finset P} (hF : F.card ≤ t) {b : P} (hb : b ∈ F) :
    (vanishBivar t α F).rowVec (α b) = 0 := by
  let v := Lagrange.nodal F α
  let u := (v.eval 0)⁻¹ • v
  have hdeg : u.natDegree ≤ t :=
    (Polynomial.natDegree_smul_le _ _).trans (Lagrange.natDegree_nodal.le.trans hF)
  have hu0 : u.eval (α b) = 0 := by
    simp [u, v, Lagrange.eval_nodal_at_node hb]
  funext j
  change (∑ i : Fin (t + 1), (u.coeff i.val * u.coeff j.val) * (α b) ^ i.val) = 0
  have hsum : (∑ i : Fin (t + 1), (u.coeff i.val * u.coeff j.val) * (α b) ^ i.val) =
      (∑ i : Fin (t + 1), u.coeff i.val * (α b) ^ i.val) * u.coeff j.val := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, Fin.sum_univ_eq_sum_range (fun i => u.coeff i * (α b) ^ i) (t + 1),
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), hu0, zero_mul]

private theorem colVec_vanishBivar {P K : Type*} [Field K] {t : ℕ}
    (α : P ↪ K) {F : Finset P} (hF : F.card ≤ t) {b : P} (hb : b ∈ F) :
    (vanishBivar t α F).colVec (α b) = 0 := by
  have hsym : (vanishBivar t α F).colVec (α b) = (vanishBivar t α F).rowVec (α b) := by
    funext i
    simp only [BivarPoly.colVec, BivarPoly.rowVec, vanishBivar]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsym, rowVec_vanishBivar α hF hb]

/-- Complete adversarial observable view across Steps 2–9 of `GradedSV` for the corrupted set `F`:
Step-2 shares of `b ∈ F`, Step-3 messages delivered to `b ∈ F`, every honest Gradecast input across
Steps 4–7 (which determines all messages sent by honest parties inside those Gradecasts), and every
honest broadcast in Steps 8–9. -/
@[ext]
structure GradedSVAdvView (P K : Type*) (t : ℕ) (F : Finset P) where
  /-- Step-2 shares received by each faulty party `b ∈ F`. -/
  step2Shares : F → Option (SharePair K t)
  /-- Step-3 values delivered to each faulty party `b ∈ F` from every party `j`. -/
  step3ToAdv : F → P → Option K
  /-- Honest Step-4 `disagree` gradecast inputs for all `(k, j)`. -/
  step4Inputs : P → P → Option Unit
  /-- Honest Step-5 dealer gradecast inputs for all `(k, j)`. -/
  step5Inputs : P → P → Option K
  /-- Honest Step-6 `badshare` gradecast inputs for all `s`. -/
  step6Inputs : P → Option Unit
  /-- Honest Step-7 dealer gradecast inputs for all `s`. -/
  step7Inputs : P → Option (SharePair K t)
  /-- Honest Step-8 `badshare` broadcasts. -/
  step8Honest : P → Bool
  /-- Honest Step-9 `recoverable` broadcasts. -/
  step9Honest : P → Bool

/-- Extract the complete adversarial observable view of a `GradedSV` execution. -/
@[expose] def gradedSVAdvView {t : ℕ} (α : P ↪ K) (F : Finset P) (dealer : P)
    (sched : GradedSVSchedule P K t) : GradedSVAdvView P K t F where
  step2Shares b := step2Share α F dealer sched b.val
  step3ToAdv b j := step3Val α F dealer sched b.val j
  step4Inputs k j := if k ∈ F then none else step4DisagreeInput α F dealer sched k j
  step5Inputs k j := if dealer ∈ F then none else step5DealerInput α F dealer sched k j
  step6Inputs s := if s ∈ F then none else step6BadshareInput α F dealer sched s
  step7Inputs s := if dealer ∈ F then none else step7DealerInput α F dealer sched s
  step8Honest s := if s ∈ F then false else step8BadshareHonest α F dealer sched s
  step9Honest s := if s ∈ F then false else step9RecoverableHonest α F dealer sched s

private theorem gradecastOutput_eq_of_faulty_dealer {Val : Type*} [DecidableEq Val] [Inhabited Val]
    {F : Finset P} {d : P} (hd : d ∈ F) (t : ℕ) (tbl : ByzGradecastTable P Val)
    (inp₁ inp₂ : Option Val) (i : P) :
    gradecastOutput F d t (tbl.toSchedule inp₁) i =
      gradecastOutput F d t (tbl.toSchedule inp₂) i := by
  have h1 : round1Inbox F d (tbl.toSchedule inp₁) = round1Inbox F d (tbl.toSchedule inp₂) := by
    funext u; simp [round1Inbox, ByzGradecastTable.toSchedule, hd]
  have h2 : ∀ u, round2Inbox F d (tbl.toSchedule inp₁) u =
      round2Inbox F d (tbl.toSchedule inp₂) u := by
    intro u; funext v; simp only [round2Inbox, congrFun h1 v]; rfl
  have h3v : round3HonestVote F d t (tbl.toSchedule inp₁) =
      round3HonestVote F d t (tbl.toSchedule inp₂) := by
    funext u; simp only [round3HonestVote, h2 u]
  have h3 : round3Inbox F d t (tbl.toSchedule inp₁) i =
      round3Inbox F d t (tbl.toSchedule inp₂) i := by
    funext u; simp only [round3Inbox, congrFun h3v u]; rfl
  simp only [gradecastOutput, h3]

private theorem gradedSVAdvView_eq_of_shares_eq {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) {F : Finset P} (hF : F.card ≤ t) {dealer : P} (hd : dealer ∉ F)
    {f₁ f₂ : BivarPoly K t}
    (hrow : ∀ b ∈ F, f₁.rowVec (α b) = f₂.rowVec (α b))
    (hcol : ∀ b ∈ F, f₁.colVec (α b) = f₂.colVec (α b))
    (byz : GradedSVByz P K t) :
    gradedSVAdvView α F dealer ⟨f₁, byz⟩ = gradedSVAdvView α F dealer ⟨f₂, byz⟩ := by
  let s₁ : GradedSVSchedule P K t := ⟨f₁, byz⟩
  let s₂ : GradedSVSchedule P K t := ⟨f₂, byz⟩
  change gradedSVAdvView α F dealer s₁ = gradedSVAdvView α F dealer s₂
  have hstep2 : ∀ b ∈ F, step2Share α F dealer s₁ b = step2Share α F dealer s₂ b := fun b hb => by
    simp [step2Share, hd, s₁, s₂, hrow b hb, hcol b hb]
  have hstep3 : ∀ b ∈ F, ∀ j, step3Val α F dealer s₁ b j = step3Val α F dealer s₂ b j := by
    intro b hb j
    simp only [step3Val, step2Share, hd, ↓reduceIte, s₁, s₂]
    split_ifs with hj
    · rfl
    · simp only [Option.map_some, Option.some.injEq]
      rw [← f₁.polyEval_rowVec_eq_colVec, ← f₂.polyEval_rowVec_eq_colVec, hrow b hb]
  have hstep4 : ∀ k ∉ F, ∀ j,
      step4DisagreeInput α F dealer s₁ k j = step4DisagreeInput α F dealer s₂ k j := by
    intro k hk j
    simp only [step4DisagreeInput, step2Share, step3Val, hd, ↓reduceIte, s₁, s₂]
    by_cases hj : j ∈ F
    · simp only [hj, ↓reduceIte]
      cases hbj : byz.byzStep3 j k with
      | none => rfl
      | some v =>
          dsimp only
          rw [f₁.polyEval_rowVec_eq_colVec, f₂.polyEval_rowVec_eq_colVec, hcol j hj]
    · simp only [hj, ↓reduceIte, Option.map_some,
        f₁.polyEval_rowVec_eq_colVec, f₂.polyEval_rowVec_eq_colVec, ↓reduceIte]
  have hstep4Out : ∀ k j i,
      step4Out α F dealer s₁ k j i = step4Out α F dealer s₂ k j i := by
    intro k j i
    by_cases hk : k ∈ F
    · exact gradecastOutput_eq_of_faulty_dealer hk t (byz.byzStep4 k j) _ _ i
    · dsimp only [step4Out]
      change gradecastOutput F k t
          ((byz.byzStep4 k j).toSchedule (step4DisagreeInput α F dealer s₁ k j)) i =
        gradecastOutput F k t
          ((byz.byzStep4 k j).toSchedule (step4DisagreeInput α F dealer s₂ k j)) i
      rw [hstep4 k hk j]
  have hstep5 : ∀ k j, step5DealerInput α F dealer s₁ k j = step5DealerInput α F dealer s₂ k j := by
    intro k j
    dsimp only [step5DealerInput]
    rw [hstep4Out k j dealer]
    split_ifs with hheard
    · by_cases hj : j ∈ F
      · simp [s₁, s₂, hcol j hj]
      · by_cases hk : k ∈ F
        · simp only [s₁, s₂, ← f₁.polyEval_rowVec_eq_colVec,
            ← f₂.polyEval_rowVec_eq_colVec, hrow k hk]
        · exfalso
          have h4none : step4DisagreeInput α F dealer s₂ k j = none := by
            simp [step4DisagreeInput, step2Share, step3Val, hd, hj, s₂,
              f₂.polyEval_rowVec_eq_colVec]
          have h0 : step4Out α F dealer s₂ k j dealer = ⟨(), 0⟩ :=
            gradecastOutput_eq_zero_of_none h3t hF hk
              ((byz.byzStep4 k j).toSchedule (step4DisagreeInput α F dealer s₂ k j)) h4none dealer
          rw [h0] at hheard
          simp at hheard
    · rfl
  have hstep6 : ∀ s ∉ F, step6BadshareInput α F dealer s₁ s = none ∧
      step6BadshareInput α F dealer s₂ s = none := fun s hs =>
    ⟨honestDealer_step6_none h3t α hF hd s₁ hs, honestDealer_step6_none h3t α hF hd s₂ hs⟩
  have hstep6Out : ∀ s i, step6Out α F dealer s₁ s i = step6Out α F dealer s₂ s i := by
    intro s i
    by_cases hs : s ∈ F
    · exact gradecastOutput_eq_of_faulty_dealer hs t (byz.byzStep6 s) _ _ i
    · dsimp only [step6Out]
      change gradecastOutput F s t
          ((byz.byzStep6 s).toSchedule (step6BadshareInput α F dealer s₁ s)) i =
        gradecastOutput F s t
          ((byz.byzStep6 s).toSchedule (step6BadshareInput α F dealer s₂ s)) i
      rw [(hstep6 s hs).1, (hstep6 s hs).2]
  have hstep7 : ∀ s, step7DealerInput α F dealer s₁ s = step7DealerInput α F dealer s₂ s := by
    intro s
    dsimp only [step7DealerInput]
    rw [hstep6Out s dealer]
    split_ifs with hheard
    · by_cases hs : s ∈ F
      · simp [s₁, s₂, hrow s hs, hcol s hs]
      · exfalso
        have h0 : step6Out α F dealer s₂ s dealer = ⟨(), 0⟩ :=
          gradecastOutput_eq_zero_of_none h3t hF hs
            ((byz.byzStep6 s).toSchedule (step6BadshareInput α F dealer s₂ s))
            (hstep6 s hs).2 dealer
        rw [h0] at hheard
        simp at hheard
    · rfl
  have hstep8 : ∀ s ∉ F, step8BadshareHonest α F dealer s₁ s = false ∧
      step8BadshareHonest α F dealer s₂ s = false := fun s hs =>
    ⟨honestDealer_step8_false h3t α hF hd s₁ hs, honestDealer_step8_false h3t α hF hd s₂ hs⟩
  have hstep9 : ∀ s ∉ F,
      step9RecoverableHonest α F dealer s₁ s = step9RecoverableHonest α F dealer s₂ s := by
    intro s hs
    have hin : step8Inbox α F dealer s₁ s = step8Inbox α F dealer s₂ s := by
      funext u
      dsimp only [step8Inbox]
      split_ifs with hu
      · rfl
      · exact (hstep8 u hu).1.trans (hstep8 u hu).2.symm
    dsimp only [step9RecoverableHonest]
    rw [hin]
  refine GradedSVAdvView.ext (funext fun b => hstep2 b.val b.property)
    (funext fun b => funext fun j => hstep3 b.val b.property j)
    (funext fun k => funext fun j => ite_congr rfl (fun _ => rfl) (fun hk => hstep4 k hk j))
    (funext fun k => funext fun j => ite_congr rfl (fun _ => rfl) (fun _ => hstep5 k j))
    (funext fun s => ite_congr rfl (fun _ => rfl)
      (fun hs => (hstep6 s hs).1.trans (hstep6 s hs).2.symm))
    (funext fun s => ite_congr rfl (fun _ => rfl) (fun _ => hstep7 s))
    (funext fun s => ite_congr rfl (fun _ => rfl)
      (fun hs => (hstep8 s hs).1.trans (hstep8 s hs).2.symm))
    (funext fun s => ite_congr rfl (fun _ => rfl) (fun hs => hstep9 s hs))

/-- **Exact view invariance (Definition 13(4'), p. 897):** when `3 * t < Fintype.card P`,
`F.card ≤ t`, `dealer ∉ F`, and `[Fintype K]`, for any two secrets `s₁, s₂ : K` and any adaptive
Byzantine message strategy `advByz : (F → SharePair K t) → GradedSVByz P K t` choosing Steps 3–9
Byzantine messages from the adversary's Step-2 shares, the `PMF` distribution of the entire
adversarial observable view `gradedSVAdvView` is identical under `s₁` and `s₂`. -/
theorem gradedSVAdvView_dist_eq [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    {dealer : P} (hd : dealer ∉ F)
    (advByz : (F → SharePair K t) → GradedSVByz P K t) (s₁ s₂ : K) :
    (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map
        (fun r =>
          let f := BivarPoly.ofSecret s₁ r
          gradedSVAdvView α F dealer
            ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩) =
      (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map
        (fun r =>
          let f := BivarPoly.ofSecret s₂ r
          gradedSVAdvView α F dealer
            ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩) := by
  let Δ : BivarPoly K t := (s₂ - s₁) • vanishBivar t α F
  let rΔ : BivarRandomness K t := fun idx => Δ.coeff idx.val.1 idx.val.2
  have hshift :
      (fun r =>
        let f := BivarPoly.ofSecret s₂ (r + rΔ)
        gradedSVAdvView α F dealer
          ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩) =
      (fun r =>
        let f := BivarPoly.ofSecret s₁ r
        gradedSVAdvView α F dealer
          ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩) := by
    funext r
    have hpoly : BivarPoly.ofSecret s₂ (r + rΔ) = BivarPoly.ofSecret s₁ r + Δ := by
      have hsec : s₂ = s₁ + (s₂ - s₁) := (add_sub_cancel s₁ s₂).symm
      have hΔeq : BivarPoly.ofSecret (s₂ - s₁) rΔ = Δ := by
        have hΔsec : Δ.secret = s₂ - s₁ := by
          change (s₂ - s₁) * (vanishBivar t α F).secret = s₂ - s₁
          rw [secret_vanishBivar t α hα₀ F, mul_one]
        simpa [← hΔsec] using BivarPoly.ofSecret_self Δ
      conv_lhs => rw [hsec, BivarPoly.ofSecret_add, hΔeq]
    have hrow : ∀ b ∈ F, (BivarPoly.ofSecret s₂ (r + rΔ)).rowVec (α b) =
        (BivarPoly.ofSecret s₁ r).rowVec (α b) := by
      intro b hb
      rw [hpoly, BivarPoly.rowVec_add]
      funext j
      simp [Δ, BivarPoly.rowVec_smul, rowVec_vanishBivar α hF hb]
    have hcol : ∀ b ∈ F, (BivarPoly.ofSecret s₂ (r + rΔ)).colVec (α b) =
        (BivarPoly.ofSecret s₁ r).colVec (α b) := by
      intro b hb
      rw [hpoly, BivarPoly.colVec_add]
      funext i
      simp [Δ, BivarPoly.colVec_smul, colVec_vanishBivar α hF hb]
    have hshares : (fun b : F =>
          SharePair.mk ((BivarPoly.ofSecret s₂ (r + rΔ)).rowVec (α b.val))
            ((BivarPoly.ofSecret s₂ (r + rΔ)).colVec (α b.val))) =
        (fun b : F =>
          SharePair.mk ((BivarPoly.ofSecret s₁ r).rowVec (α b.val))
            ((BivarPoly.ofSecret s₁ r).colVec (α b.val))) := by
      funext b
      simp only [hrow b.val b.property, hcol b.val b.property]
    simp only [hshares]
    exact gradedSVAdvView_eq_of_shares_eq h3t α hF hd hrow hcol _
  rw [← hshift]
  relabel_uniform (Equiv.addRight rΔ)

/-- **Property 4 (Unpredictability)** ([Feldman and Micali][FeldmanMicali1997], Definition 13(4)
and Theorem 2, p. 897): when a secret `s` is chosen uniformly in `K` and shared via `GradedSV` with
an honest dealer (`dealer ∉ F`) and at most `t` corrupted parties (`F.card ≤ t`,
`3 * t < Fintype.card P`), any adversarial predictor `guess` (even after an adaptive Step 3–9
strategy `advByz` depending on `F`'s Step-2 shares) guesses `s` with probability exactly
`(Fintype.card K : ENNReal)⁻¹`. -/
theorem gradedSV_unpredictability [Fintype K] {t : ℕ} (h3t : 3 * t < Fintype.card P)
    (α : P ↪ K) (hα₀ : ∀ i : P, α i ≠ 0) {F : Finset P} (hF : F.card ≤ t)
    {dealer : P} (hd : dealer ∉ F)
    (advByz : (F → SharePair K t) → GradedSVByz P K t)
    (guess : GradedSVAdvView P K t F → K) :
    ((Cslib.Probability.PMF.uniformOfFintype K).bind fun s =>
      (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map fun r =>
        let f := BivarPoly.ofSecret s r
        decide (guess (gradedSVAdvView α F dealer
          ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩) = s)) true =
      (Fintype.card K : ENNReal)⁻¹ := by
  let view (s : K) (r : BivarRandomness K t) : GradedSVAdvView P K t F :=
    let f := BivarPoly.ofSecret s r
    gradedSVAdvView α F dealer ⟨f, advByz fun b => ⟨f.rowVec (α b.val), f.colVec (α b.val)⟩⟩
  have hdist : ∀ s : K,
      (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map (view s) =
        (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map (view 0) :=
    fun s => gradedSVAdvView_dist_eq h3t α hα₀ hF hd advByz s 0
  have hinner : ∀ s : K,
      ((Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map
        fun r => decide (guess (view s r) = s)) =
      ((Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map (view 0)).map
        fun v => decide (guess v = s) := by
    intro s
    rw [← hdist s, PMF.map_comp]
    rfl
  simp_rw [view] at hinner
  simp_rw [hinner]
  rw [PMF.bind_apply]
  let pv : PMF (GradedSVAdvView P K t F) :=
    (Cslib.Probability.PMF.uniformOfFintype (BivarRandomness K t)).map (view 0)
  have hswap :
      (∑' s : K, (Cslib.Probability.PMF.uniformOfFintype K) s *
        (pv.map fun v => decide (guess v = s)) true) =
      ∑' v : GradedSVAdvView P K t F,
        pv v *
          (∑' s : K, (Cslib.Probability.PMF.uniformOfFintype K) s *
            (if decide (guess v = s) = true then 1 else 0)) := by
    simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun v => ?_
    refine tsum_congr fun s => ?_
    by_cases h : guess v = s <;> simp [h, mul_comm]
  change (∑' s : K, (Cslib.Probability.PMF.uniformOfFintype K) s *
    (pv.map fun v => decide (guess v = s)) true) = _
  rw [hswap]
  have hpoint : ∀ v : GradedSVAdvView P K t F,
      (∑' s : K, (Cslib.Probability.PMF.uniformOfFintype K) s *
        (if decide (guess v = s) = true then 1 else 0)) =
      (Fintype.card K : ENNReal)⁻¹ := by
    intro v
    rw [tsum_eq_single (guess v)]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply]
    · intro s hs
      have hne : decide (guess v = s) = false := decide_eq_false (Ne.symm hs)
      simp [hne]
  simp_rw [hpoint, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Protocol

end Cslib.Distributed.Byzantine.GradedVSS
