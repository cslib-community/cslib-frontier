/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
import CslibFrontier.Foundations.BooleanAnalysis.AffineDegree
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialEvaluationBounds
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.LinearCombination

/-!
# Degree bounds for subset sum

The **subset-sum polynomial** `m - ∑ᵢ cᵢ xᵢ` (`Cslib.Logic.PL.Algebraic.subsetSumPoly`) over a field
`F`, with the Boolean axioms, asks for a subset of the coefficients `cᵢ` summing to `m`.
Theorem 5.1 of the author manuscript of Impagliazzo, Pudlák and Sgall [ImpagliazzoPudlakSgall1999]
(Section 4 of ECCC TR97-042) states that for nonzero real `c₁, …, cₙ` and arbitrary real `m`, this
polynomial has no polynomial calculus refutation of degree `⌈n/2⌉`. Here this is
`Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`, for the polynomial calculus proofs
`Cslib.Logic.PL.PC.IsProof` with the Boolean axioms as inputs. Since the Nullstellensatz proofs
`Cslib.Logic.PL.NS.IsProof` are simulated in the same degree
(`Cslib.Logic.PL.PC.RefutableInDegree.of_ns`), the bound also holds for Nullstellensatz
(`Cslib.Logic.PL.NS.not_refutableInDegree_subsetSumPoly`). When `m` is not a subset sum of the
`cᵢ`, the system is refutable in degree `n + 1` by completeness
(`Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_iff`), so this is a genuine degree lower bound.

For unit weights `c = 1`, `Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one` extends the
variable-splitting argument of Section 4, Theorem 4.2 of the author manuscript of
[ImpagliazzoPudlakSgall1999] (numbered Theorem 3.2 in ECCC TR97-042) to arbitrary fields `F` and
arbitrary field elements `m` satisfying `∀ j ≤ n, (j : F) ≠ m`. (The manuscript's proof uses
`m ∉ {0, …, n}` in the field; a literal reading of the printed characteristic comparison can admit
satisfiable instances such as `m = 4`, `n = 1` in `𝔽₃`. Stating `∀ j ≤ n, (j : F) ≠ m` directly
and handling repeated roots via coprimality and degree-bounded Euclidean reduction yields a
refutation of degree at most `⌈n/2⌉ + 1`, and `0` when `n = 0`, over every field `F`.)

The proof of the lower bound in Theorem 5.1 holds over every field in which `⌈n/2⌉!` is nonzero,
so in characteristic zero and in every characteristic larger than `⌈n/2⌉`; the source states it
over `ℝ`. This is a mild generalization of the source statement, with the same proof: Lemma 5.2 is
applied only to functions of degree below `⌈n/2⌉`, and needs `1, …, deg r + 1` to be nonzero.

The lower-bound proof follows the source, through the invariant method
(`Cslib.Logic.PL.PC.IsProof.mem_of_degree_le`). Let `L x = m - ∑ᵢ cᵢ xᵢ`, and let `M` be the
polynomials that agree on the cube with `L * r` for a function `r` of degree at most `d - 1`.

* `M` is a submodule containing the subset-sum polynomial (`r = 1`) and the Boolean axioms
  (`r = 0`).
* If `p ∈ M` and `X i * p` has degree at most `d`, then `p` has degree at most `d - 1`, and so
  has `L * r`. Lemma 5.2 of the source (`Cslib.BitString.totalDegree_affine_mul`) bounds the
  degree of `r` by `d - 2`, which leaves room for the factor `xᵢ`.
* A refutation would put `1` in `M`, so `1 = L * r` on the cube with `r ≠ 0`. Lemma 5.2 would
  then give the constant `1` degree at least one.

## Main definitions

* `Cslib.Logic.PL.Algebraic.subsetSumPoly`: the polynomial `m - ∑ᵢ cᵢ xᵢ`.

## Main results

* `Cslib.Logic.PL.Algebraic.isBoolSolution_subsetSumPoly_iff`: the `0/1` solutions are the subsets
  summing to `m`.
* `Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`: manuscript Theorem 5.1 of
  [ImpagliazzoPudlakSgall1999], extended to fields with `⌈n/2⌉! ≠ 0`.
* `Cslib.Logic.PL.NS.not_refutableInDegree_subsetSumPoly`: the same bound for Nullstellensatz.
* `Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_iff`: refutability in degree `n + 1`
  exactly when no subset sums to `m`.
* `Cslib.Logic.PL.PC.refutableInDegree_subsetSumPoly_one`: arbitrary-field extension of manuscript
  Theorem 4.2 (ECCC TR97-042 Theorem 3.2) of [ImpagliazzoPudlakSgall1999], giving a
  degree-`⌈n/2⌉ + 1` PC refutation for unit weights over every field when `m ∉ {0, …, n}`.

## References

* [R. Impagliazzo, P. Pudlák, J. Sgall, *Lower bounds for the polynomial calculus and the Gröbner
  basis algorithm*][ImpagliazzoPudlakSgall1999]
-/

open MvPolynomial Cslib.BitString

namespace Cslib.Logic.PL

namespace Algebraic

variable {ι F : Type*} [Field F] [Fintype ι]

/-- The **subset-sum polynomial** `m - ∑ᵢ cᵢ xᵢ`, whose `0/1` zeros are the subsets of the
coefficients `cᵢ` summing to `m`. -/
@[expose] public noncomputable def subsetSumPoly (c : ι → F) (m : F) : MvPolynomial ι F :=
  C m - ∑ i, C (c i) * X i

/-- The subset-sum polynomial has degree at most one. -/
public theorem totalDegree_subsetSumPoly_le (c : ι → F) (m : F) :
    (subsetSumPoly c m).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega)
    ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)))
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le _ _).trans (by simp))

/-- The `0/1` solutions of the subset-sum polynomial are the subsets of the coefficients summing
to `m`. -/
public theorem isBoolSolution_subsetSumPoly_iff (c : ι → F) (m : F) (x : ι → Bool) :
    IsBoolSolution [subsetSumPoly c m] x ↔ ∑ i, c i * bitVal F (x i) = m := by
  simp only [IsBoolSolution, List.mem_singleton, forall_eq, subsetSumPoly, map_sub, eval_C,
    map_sum, map_mul, eval_X]
  rw [sub_eq_zero, eq_comm]

/-- Evaluation on the cube, as an algebra map into functions on the cube. -/
private noncomputable abbrev cube : MvPolynomial ι F →ₐ[F] ((ι → Bool) → F) :=
  aeval fun i (x : ι → Bool) => bitVal F (x i)

omit [Fintype ι] in
private theorem cube_mem_lowDegree (p : MvPolynomial ι F) :
    cube p ∈ lowDegree F ι p.totalDegree := by
  rw [lowDegree_eq_map_restrictTotalDegree]
  exact ⟨p, (mem_restrictTotalDegree _ _ _).2 le_rfl, rfl⟩

private theorem cube_subsetSumPoly (c : ι → F) (m : F) :
    cube (subsetSumPoly c m) = fun x => m - ∑ i, c i * bitVal F (x i) := by
  funext x
  simp [subsetSumPoly, Finset.sum_apply]

omit [Fintype ι] in
private theorem cube_boolAxiom (i : ι) : cube (boolAxiom i : MvPolynomial ι F) = 0 := by
  funext x
  simp [boolAxiom, bitVal_pow _ two_ne_zero]

/-- The invariant of the proof of Theorem 5.1: the polynomials that agree on the cube with
`L * r` for some `r` of degree at most `k`, where `L x = m - ∑ᵢ cᵢ xᵢ`. -/
private noncomputable def invariant (c : ι → F) (m : F) (k : ℕ) :
    Submodule F (MvPolynomial ι F) :=
  (Submodule.map (LinearMap.mulLeft F (fun x : ι → Bool => m - ∑ i, c i * bitVal F (x i)))
    (lowDegree F ι k)).comap cube.toLinearMap

private theorem mem_invariant {c : ι → F} {m : F} {k : ℕ} {p : MvPolynomial ι F} :
    p ∈ invariant c m k ↔
      ∃ r ∈ lowDegree F ι k, (fun x => m - ∑ i, c i * bitVal F (x i)) * r = cube p := by
  simp [invariant]

/-- Multiplying by a variable stays in the invariant within degree `d`, when `2 (d - 1) < n`. -/
private theorem mulVar_mem_invariant {c : ι → F} (hc : ∀ i, c i ≠ 0) (m : F) {d : ℕ}
    (hd : 2 * (d - 1) < Fintype.card ι)
    (hF : ∀ j : ℕ, 0 < j → j ≤ (Fintype.card ι + 1) / 2 → (j : F) ≠ 0) (i : ι)
    (p : MvPolynomial ι F)
    (hp : p ∈ invariant c m (d - 1)) (hXp : (X i * p).totalDegree ≤ d) :
    X i * p ∈ invariant c m (d - 1) := by
  obtain ⟨r, hr, hp⟩ := mem_invariant.1 hp
  rw [mem_invariant]
  by_cases hp0 : p = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [mul_zero, hp0, mul_zero, map_zero]⟩
  by_cases hr0 : r = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [map_mul, ← hp, hr0, mul_zero, mul_zero]⟩
  -- `p` has degree at most `d - 1`, hence so has `L * r`, and `r` has degree at most `d - 2`
  have hdeg : p.totalDegree ≤ d - 1 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero i) hp0, totalDegree_X] at hXp; omega
  have hrk : BitString.totalDegree r ≤ d - 1 := totalDegree_le_of_mem_lowDegree hr
  have h52 := totalDegree_affine_mul hc m (fun j hj hjr => hF j hj (by omega)) hr0 (by omega)
  have hLr : BitString.totalDegree ((fun x => m - ∑ i, c i * bitVal F (x i)) * r) ≤ d - 1 :=
    hp ▸ totalDegree_le_of_mem_lowDegree (lowDegree_mono hdeg (cube_mem_lowDegree p))
  exact ⟨(fun x => bitVal F (x i)) * r, lowDegree_mono (by omega)
      (mul_mem_lowDegree (bitVal_mem_lowDegree i) (mem_lowDegree_totalDegree r)),
    by rw [map_mul, ← hp, aeval_X]; ring⟩

end Algebraic

open Algebraic

variable {ι F : Type*} [Field F] [Fintype ι]

/-- **Theorem 5.1 of [ImpagliazzoPudlakSgall1999].** Let `c₁, …, cₙ` be nonzero, `n ≥ 1`, and `m`
arbitrary, over a field in which `⌈n/2⌉!` is nonzero. Then the subset-sum polynomial `m - ∑ᵢ cᵢ xᵢ`,
with the Boolean axioms, has no polynomial calculus refutation of degree `⌈n/2⌉ = (n + 1) / 2`.
The source states the theorem over `ℝ`. For `n = 0` and `m ≠ 0` the constant `m` refutes itself
in degree `0`. -/
public theorem PC.not_refutableInDegree_subsetSumPoly [Nonempty ι] {c : ι → F}
    (hc : ∀ i, c i ≠ 0) (m : F) (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ}
    (hd : d ≤ (Fintype.card ι + 1) / 2) :
    ¬ PC.RefutableInDegree ([subsetSumPoly c m] ++ boolAxioms ι F) d := by
  classical
  rintro ⟨ls, hls, h1, hdeg⟩
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hF' : ∀ j : ℕ, 0 < j → j ≤ (Fintype.card ι + 1) / 2 → (j : F) ≠ 0 := fun j hj hjn hj0 => by
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hj hjn
    exact hF (by rw [hq, Nat.cast_mul, hj0, zero_mul])
  have hmem := hls.mem_of_degree_le hdeg (invariant c m (d - 1)) ?_
    (fun i p hp hXp => mulVar_mem_invariant hc m (by omega) hF' i p hp hXp) 1 h1
  · obtain ⟨r, hr, h1⟩ := mem_invariant.1 hmem
    rw [map_one] at h1
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [mul_zero] at h1
      exact zero_ne_one h1
    have hrd := totalDegree_le_of_mem_lowDegree hr
    have h52 := totalDegree_affine_mul hc m (fun j hj hjr => hF' j hj (by omega)) hr0 (by omega)
    rw [h1] at h52
    have h0 : BitString.totalDegree (1 : (ι → Bool) → F) = 0 :=
      Nat.le_zero.1 (totalDegree_le_of_mem_lowDegree (one_mem_lowDegree 0))
    omega
  · rintro f hf _
    rcases List.mem_append.1 hf with hf | hf
    · obtain rfl := List.mem_singleton.1 hf
      exact mem_invariant.2 ⟨1, one_mem_lowDegree _, by rw [mul_one, cube_subsetSumPoly]⟩
    · obtain ⟨i, rfl⟩ := mem_boolAxioms.1 hf
      exact mem_invariant.2 ⟨0, Submodule.zero_mem _, by rw [cube_boolAxiom, mul_zero]⟩

/-- **Theorem 5.1 of [ImpagliazzoPudlakSgall1999] for Nullstellensatz.** Under the hypotheses of
`Cslib.Logic.PL.PC.not_refutableInDegree_subsetSumPoly`, the subset-sum polynomial, with the
Boolean axioms, has no Nullstellensatz refutation of degree `⌈n/2⌉`. -/
public theorem NS.not_refutableInDegree_subsetSumPoly [Nonempty ι] {c : ι → F}
    (hc : ∀ i, c i ≠ 0) (m : F) (hF : (((Fintype.card ι + 1) / 2).factorial : F) ≠ 0) {d : ℕ}
    (hd : d ≤ (Fintype.card ι + 1) / 2) :
    ¬ NS.RefutableInDegree ([subsetSumPoly c m] ++ boolAxioms ι F) d := fun h =>
  PC.not_refutableInDegree_subsetSumPoly hc m hF hd (.of_ns h)

/-- The subset-sum polynomial, with the Boolean axioms, has a polynomial calculus refutation of
degree `n + 1` exactly when no subset of the coefficients sums to `m`. -/
public theorem PC.refutableInDegree_subsetSumPoly_iff (c : ι → F) (m : F) :
    PC.RefutableInDegree ([subsetSumPoly c m] ++ boolAxioms ι F) (Fintype.card ι + 1) ↔
      ∀ x : ι → Bool, ∑ i, c i * bitVal F (x i) ≠ m := by
  have hdegree : max 1 (Fintype.card ι + 1) = Fintype.card ι + 1 := max_eq_right (by lia)
  simpa only [hdegree, isBoolSolution_subsetSumPoly_iff] using
    (PC.refutableInDegree_max_iff (F := [subsetSumPoly c m]) (D := 1)
      (by simpa using totalDegree_subsetSumPoly_le c m))

/-! ### Matching `⌈n/2⌉ + 1` PC upper bound for unit-weight subset sum -/

omit [Fintype ι] in
private theorem totalDegree_aeval_le_natDegree {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1)
    (p : Polynomial F) : (Polynomial.aeval S p).totalDegree ≤ p.natDegree :=
  (Polynomial.totalDegree_aeval_mvPolynomial_le p S).trans (by
    simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree hS)

omit [Fintype ι] in
private theorem totalDegree_sum_X_le (A : Finset ι) :
    (∑ i ∈ A, (X i : MvPolynomial ι F)).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun i _ => totalDegree_X_le i

omit [Fintype ι] in
private theorem totalDegree_descPochhammer_aeval_le {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1)
    (r : ℕ) : (Polynomial.aeval S (descPochhammer F r)).totalDegree ≤ r :=
  (totalDegree_aeval_le_natDegree hS _).trans (descPochhammer_natDegree F r).le

omit [Fintype ι] in
/-- From the Boolean axioms alone, polynomial calculus derives the falling-factorial annihilator
`descPochhammer F (#A + 1)` evaluated at `∑ i ∈ A, X i` in degree `d ≥ #A + 1`: it vanishes on
`{0, 1}^ι` since `∑ i ∈ A, x i ≤ #A < #A + 1`, so Boolean Combinatorial Nullstellensatz writes it
as a bounded-degree combination of Boolean axioms. -/
private theorem descPochhammer_sum_X_mem_derivable [Finite ι] {L : List (MvPolynomial ι F)} {d : ℕ}
    (hbool : ∀ i : ι, boolAxiom i ∈ L) (A : Finset ι) (hcard : A.card + 1 ≤ d) :
    Polynomial.aeval (∑ i ∈ A, (X i : MvPolynomial ι F)) (descPochhammer F (A.card + 1)) ∈
      PC.derivable L d := by
  classical
  have := Fintype.ofFinite ι
  set p := Polynomial.aeval (∑ i ∈ A, (X i : MvPolynomial ι F)) (descPochhammer F (A.card + 1))
  have hpdeg : p.totalDegree ≤ d :=
    (totalDegree_descPochhammer_aeval_le (totalDegree_sum_X_le A) (A.card + 1)).trans hcard
  have hvanish : ∀ x : ι → Bool, eval (bitPoint x) p = 0 := fun x => by
    have hev : eval (bitPoint x) p =
        (descPochhammer F (A.card + 1)).eval (eval (bitPoint x) (∑ i ∈ A, X i)) := by
      have h := (Polynomial.aeval_algHom_apply (aeval (bitPoint x) : MvPolynomial ι F →ₐ[F] F)
        (∑ i ∈ A, (X i : MvPolynomial ι F)) (descPochhammer F (A.card + 1))).symm
      have hcoe (q : MvPolynomial ι F) : aeval (bitPoint x) q = eval (bitPoint x) q :=
        DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval (bitPoint x)) q
      simpa only [p, hcoe, Polynomial.coe_aeval_eq_eval] using h
    have hsum : eval (bitPoint x) (∑ i ∈ A, (X i : MvPolynomial ι F)) =
        (((A.filter fun i => x i = true).card : ℕ) : F) := by
      simp [bitPoint, bitVal, Finset.sum_boole]
    rw [hev, hsum]
    exact descPochhammer_eval_natCast_of_lt (Nat.lt_succ_of_le (Finset.card_filter_le A _))
  obtain ⟨q, hqdeg, hqsum⟩ := exists_sum_mul_boolAxiom_eq_of_forall_eval_bitPoint hvanish
  rw [hqsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hqi : q i = 0
  · simp [hqi]
  · have htot := totalDegree_mul_of_isDomain (boolAxiom_ne_zero (R := F) i) hqi
    have hle : (boolAxiom i : MvPolynomial ι F).totalDegree + (q i).totalDegree ≤ d :=
      htot ▸ (hqdeg i).trans hpdeg
    exact PC.mul_mem_derivable (PC.mem_derivable_of_mem (hbool i) (by omega)) hle

omit [Fintype ι] in
/-- Degree-preserving substitution along a derived linear equation `Y - Z ∈ PC.derivable L d`:
for any univariate polynomial `q` of degree at most `d`, `aeval Y q - aeval Z q` lies in
`PC.derivable L d`. -/
private theorem aeval_sub_mem_derivable {L : List (MvPolynomial ι F)} {d : ℕ}
    {Y Z : MvPolynomial ι F} (hY : Y.totalDegree ≤ 1) (hZ : Z.totalDegree ≤ 1)
    (hYZ : Y - Z ∈ PC.derivable L d) (q : Polynomial F) (hq : q.natDegree ≤ d) :
    Polynomial.aeval Y q - Polynomial.aeval Z q ∈ PC.derivable L d := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [← mul_sub, algebraMap_eq, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  have hkd : k ≤ d := le_trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hq
  rcases k with _ | k
  · simp
  · rw [← geom_sum₂_mul]
    refine PC.mul_mem_derivable hYZ ?_
    have hYZd : (Y - Z).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le hY hZ)
    have hgs : (∑ j ∈ Finset.range (k + 1), Y ^ j * Z ^ (k - j)).totalDegree ≤ k :=
      totalDegree_finsetSum_le fun j hj => by
        have hjlt : j < k + 1 := Finset.mem_range.1 hj
        have h1 := (totalDegree_pow Y j).trans (by simpa using Nat.mul_le_mul_left j hY)
        have h2 := (totalDegree_pow Z (k - j)).trans
          (by simpa using Nat.mul_le_mul_left (k - j) hZ)
        exact (totalDegree_mul _ _).trans (by omega)
    simpa only [Nat.add_sub_cancel] using (Nat.add_le_add hYZd hgs).trans (by omega)

omit [Fintype ι] in
/-- Degree-preserving Euclidean algorithm in `PC.derivable`: if `aeval S p` and `aeval S q` are
derivable in degree `d` with `S.totalDegree ≤ 1` and `p.natDegree, q.natDegree ≤ d`, then
`aeval S (EuclideanDomain.gcd p q)` is also derivable in degree `d`. -/
private theorem aeval_gcd_mem_derivable [DecidableEq F] {L : List (MvPolynomial ι F)} {d : ℕ}
    {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1) (p q : Polynomial F)
    (hpd : p.natDegree ≤ d) (hqd : q.natDegree ≤ d)
    (hdp : Polynomial.aeval S p ∈ PC.derivable L d)
    (hdq : Polynomial.aeval S q ∈ PC.derivable L d) :
    Polynomial.aeval S (EuclideanDomain.gcd p q) ∈ PC.derivable L d := by
  induction p using Polynomial.degree_lt_wf.induction generalizing q with
  | h p ih =>
    by_cases hpz : p = 0
    · subst hpz; simpa [EuclideanDomain.gcd_zero_left] using hdq
    have hlt : (q % p).degree < p.degree := Polynomial.degree_mod_lt q hpz
    have hrem : Polynomial.aeval S (q % p) ∈ PC.derivable L d := by
      rw [EuclideanDomain.mod_eq_sub_mul_div, mul_comm, map_sub, map_mul]
      refine Submodule.sub_mem _ hdq ?_
      by_cases hdiv : q / p = 0
      · rw [hdiv, map_zero, zero_mul]; exact Submodule.zero_mem _
      have hpq : p.degree ≤ q.degree :=
        not_lt.1 ((Polynomial.div_eq_zero_iff hpz).not.1 hdiv)
      have hq0 : q ≠ 0 := fun h0 => hdiv (by simp [h0])
      have hadd := Polynomial.degree_add_div hpz hpq
      rw [Polynomial.degree_eq_natDegree hpz, Polynomial.degree_eq_natDegree hdiv,
        Polynomial.degree_eq_natDegree hq0] at hadd
      norm_cast at hadd
      exact PC.mul_mem_derivable hdp (by
        have h1 := totalDegree_aeval_le_natDegree hS p
        have h2 := totalDegree_aeval_le_natDegree hS (q / p)
        omega)
    have hrem_deg : (q % p).natDegree ≤ d := by
      by_cases hr0 : q % p = 0
      · simp [hr0]
      · rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hpz] at hlt
        norm_cast at hlt
        omega
    rw [EuclideanDomain.gcd_val]
    exact ih (q % p) hlt p hrem_deg hpd hrem hdp

/-- Coprimality of `descPochhammer F (a + 1)` and `(descPochhammer F (b + 1)).comp (C m - X)`
whenever `m` is not any natural number `≤ a + b`. -/
private theorem isCoprime_descPochhammer_comp {a b : ℕ} {m : F}
    (hm : ∀ j : ℕ, j ≤ a + b → (j : F) ≠ m) :
    IsCoprime (descPochhammer F (a + 1))
      ((descPochhammer F (b + 1)).comp (Polynomial.C m - Polynomial.X)) := by
  let g : Polynomial F := (descPochhammer F (b + 1)).comp (Polynomial.C m - Polynomial.X)
  suffices ∀ r : ℕ, r ≤ a + 1 → IsCoprime (descPochhammer F r) g from this (a + 1) le_rfl
  intro r
  induction r with
  | zero => intro _; simpa using isCoprime_one_left
  | succ r' ih =>
    intro hr
    rw [descPochhammer_succ_right]
    refine IsCoprime.mul_left (ih (by omega))
      ((Polynomial.irreducible_X_sub_C (r' : F)).coprime_iff_not_dvd.2 ?_)
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    simp only [g, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      descPochhammer_eval_eq_prod_range]
    refine Finset.prod_ne_zero_iff.2 fun s hs hz => ?_
    have hs' : s < b + 1 := Finset.mem_range.1 hs
    have hkeq : ((r' + s : ℕ) : F) = m := by
      push_cast
      linear_combination -hz
    exact hm (r' + s) (by omega) hkeq

omit [Fintype ι] in
/-- Any pair of coprime univariate polynomials `p, q` of degree at most `d` that evaluate to
elements of `PC.derivable L d` at a degree-`≤ 1` polynomial `S` yields `1 ∈ PC.derivable L d`. -/
private theorem one_mem_derivable_of_isCoprime {L : List (MvPolynomial ι F)} {d : ℕ}
    {S : MvPolynomial ι F} (hS : S.totalDegree ≤ 1) {p q : Polynomial F}
    (hpd : p.natDegree ≤ d) (hqd : q.natDegree ≤ d)
    (hdp : Polynomial.aeval S p ∈ PC.derivable L d)
    (hdq : Polynomial.aeval S q ∈ PC.derivable L d) (hcop : IsCoprime p q) :
    (1 : MvPolynomial ι F) ∈ PC.derivable L d := by
  classical
  have hgcd := aeval_gcd_mem_derivable hS p q hpd hqd hdp hdq
  obtain ⟨u, hu, hueq⟩ := Polynomial.isUnit_iff.1 (EuclideanDomain.gcd_isUnit_iff.mpr hcop)
  rw [← hueq, Polynomial.aeval_C, algebraMap_eq] at hgcd
  have h1 := Submodule.smul_mem (PC.derivable L d) u⁻¹ hgcd
  rwa [smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hu.ne_zero, map_one] at h1

/-- **Arbitrary-field extension of manuscript Theorem 4.2 (ECCC TR97-042 Theorem 3.2) of
[ImpagliazzoPudlakSgall1999]** (unit-weight subset sum upper bound): over every field `F` and every
`m : F` with `∀ j ≤ n, (j : F) ≠ m`, the unit-weight subset-sum system
`[subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F` has a polynomial calculus refutation of degree at
most `⌈n/2⌉ + 1 = (n + 1) / 2 + 1` (and degree `0` when `n = 0`). -/
public theorem PC.refutableInDegree_subsetSumPoly_one {m : F}
    (hm : ∀ j : ℕ, j ≤ Fintype.card ι → (j : F) ≠ m) :
    PC.RefutableInDegree ([subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F)
      (if Fintype.card ι = 0 then 0 else (Fintype.card ι + 1) / 2 + 1) := by
  classical
  set L := [subsetSumPoly (fun _ => 1) m] ++ boolAxioms ι F
  have hax_mem : subsetSumPoly (fun _ => 1) m ∈ L :=
    List.mem_append_left _ (List.mem_singleton_self _)
  by_cases hn0 : Fintype.card ι = 0
  · rw [ite_eq_left hn0]
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hn0
    have hm0 : m ≠ 0 := by simpa using (hm 0 (Nat.zero_le _)).symm
    have hax : subsetSumPoly (fun _ : ι => (1 : F)) m = C m := by simp [subsetSumPoly]
    have h1 : (1 : MvPolynomial ι F) ∈ PC.derivable L 0 := by
      have := Submodule.smul_mem (PC.derivable L 0) m⁻¹
        (PC.mem_derivable_of_mem hax_mem (by rw [hax, totalDegree_C]))
      rwa [hax, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hm0, map_one] at this
    exact PC.exists_isProof_of_mem_derivable hax_mem (by rw [hax, totalDegree_C]) h1
  · rw [ite_eq_right hn0]
    set k : ℕ := (Fintype.card ι + 1) / 2
    set d : ℕ := k + 1
    obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := k)
      (by rw [Finset.card_univ]; omega)
    set B : Finset ι := Finset.univ \ A
    have hBcard : B.card = Fintype.card ι - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hAcard]
    set SA : MvPolynomial ι F := ∑ i ∈ A, X i
    set SB : MvPolynomial ι F := ∑ i ∈ B, X i
    have hSA : SA.totalDegree ≤ 1 := totalDegree_sum_X_le A
    have hbool : ∀ i : ι, boolAxiom i ∈ L := fun i =>
      List.mem_append_right _ (boolAxiom_mem_boolAxioms i)
    have hderA := descPochhammer_sum_X_mem_derivable (d := d) hbool A (by omega)
    have hderB := descPochhammer_sum_X_mem_derivable (d := d) hbool B (by omega)
    have hlin : SB - (C m - SA) ∈ PC.derivable L d := by
      have heq : SB - (C m - SA) = -subsetSumPoly (fun _ => 1) m := by
        have hpart := Finset.sum_sdiff (Finset.subset_univ A)
          (f := fun i : ι => (X i : MvPolynomial ι F))
        simp only [SA, SB, B, subsetSumPoly, map_one, one_mul]; linear_combination hpart
      exact heq ▸ Submodule.neg_mem _ (PC.mem_derivable_of_mem hax_mem
        ((totalDegree_subsetSumPoly_le _ _).trans (by dsimp only [d, k]; omega)))
    have hsub := aeval_sub_mem_derivable (totalDegree_sum_X_le B)
      ((totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) hSA)) hlin
      (descPochhammer F (B.card + 1))
      ((descPochhammer_natDegree F _).le.trans (by dsimp only [d, k]; omega))
    let g : Polynomial F := (descPochhammer F (B.card + 1)).comp (Polynomial.C m - Polynomial.X)
    have hderg : Polynomial.aeval SA g ∈ PC.derivable L d := by
      have hdiff : Polynomial.aeval SA g = Polynomial.aeval SB (descPochhammer F (B.card + 1)) -
          (Polynomial.aeval SB (descPochhammer F (B.card + 1)) -
            Polynomial.aeval (C m - SA) (descPochhammer F (B.card + 1))) := by
        simp only [g, Polynomial.aeval_comp, map_sub, Polynomial.aeval_C, Polynomial.aeval_X,
          algebraMap_eq]; ring
      exact hdiff ▸ Submodule.sub_mem _ hderB hsub
    have hgd : g.natDegree ≤ d := by
      have h1 : (Polynomial.C m - Polynomial.X : Polynomial F).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      have h2 := (Polynomial.natDegree_comp_le (p := descPochhammer F (B.card + 1))
        (q := Polynomial.C m - Polynomial.X)).trans
        ((Nat.mul_le_mul (descPochhammer_natDegree F _).le h1).trans_eq (Nat.mul_one _))
      dsimp only [g, d, k]; omega
    exact PC.exists_isProof_of_mem_derivable hax_mem
      ((totalDegree_subsetSumPoly_le _ _).trans (by dsimp only [d, k]; omega))
      (one_mem_derivable_of_isCoprime hSA
        ((descPochhammer_natDegree F _).le.trans (by dsimp only [d]; omega))
        hgd hderA hderg (isCoprime_descPochhammer_comp (fun j hj => hm j (by omega))))

end Cslib.Logic.PL
