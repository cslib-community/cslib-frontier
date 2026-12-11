/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.MultilinearRestriction
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.ThreeXORSeparation
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.TseitinExpander
public import CslibFrontier.Logics.Propositional.Tseitin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import CslibFrontier.Foundations.Data.MvPolynomial.DisjointVars
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Atserias–Hakoniemi size–degree tradeoff and exponential Sum-of-Squares size lower bounds

[Atserias and Hakoniemi][AtseriasHakoniemi2019] proved that short Sum-of-Squares (`SoS`) and
Positivstellensatz (`Psatz`) refutations over the Boolean cube `{0, 1}ⁿ` can be converted into
low-degree refutations: if a system of affine inequalities `I₀` together with the Boolean box
constraints `X v ≥ 0`, `1 - X v ≥ 0` and Boolean axioms `X v ^ 2 - X v = 0` on `N` variables has
a `k`-factor Positivstellensatz refutation whose squared polynomials have total monomial count `s`
(`SOS.Psatz.RefutableInMonomialSize`), then it has a Positivstellensatz refutation of degree at
most `k + 4 √(N log s) + 6` (`SOS.Psatz.exists_refutableInDegree_le_of_refutableInMonomialSize`).
Consequently, any degree lower bound `D ≥ k + 6` implies a monomial-size lower bound of at least
`exp ((D - k - 6)² / (16 N))` (`SOS.Psatz.exp_le_of_refutableInMonomialSize`). Taking `k = 1`
recovers standard Sum-of-Squares refutations `∑ hᵢ gᵢ + ∑ cⱼ sⱼ² fⱼ + ∑ c'ₗ tₗ² = -1` of CNF
formulas (`SOS.Psatz.cnfIneqs`, `SOS.Psatz.booleanAxioms`).

The proof is completely primal and elementary, requiring no Hahn–Banach separation or real
completeness, and holds over **every** strictly ordered field `R` (including `ℚ` and `ℝ`):

1. **Multilinear reduction:** any polynomial supported on an active variable set `S` whose
   multilinear normal form `mlPoly` vanishes decomposes as a sum of multiples of
   `X u ^ 2 - X u` (`u ∈ S`) of total degree at most its own degree. Thus, once every squared
   polynomial has multilinear degree at most `b`, multilinearizing all bases immediately yields a
   refutation of degree at most `2 b + k`.
2. **Split-parity order-unit cone absorption:** for any `v ∈ S` and any polynomial `P` of degree
   at most `2 r` on `S \ {v}`, rewriting `P` in the `±1` basis `Z u = 1 - 2 X u` and splitting
   each odd-support set `U = U₁ ⊔ U₂` (`#U₁, #U₂ ≤ r`) gives
   `C (|c| / 2) * (Z U₁ ± Z U₂)² * (1 - X v) ≡ (|c| ± c Z U) * (1 - X v)` modulo
   `boolAxiomsOn S R` within exact formal degree `2 r + 1`.
3. **Asymmetric `(2 r - 1, 2 r + 1) ↦ 2 r + 1` degree lifting:** multiplying a degree-`(2 r - 1)`
   refutation at `X v = 0` by `(1 - X v)²` derives `-(1 - X v)` in degree `2 r + 1`, while
   lifting a degree-`(2 r + 1)` refutation at `X v = 1` incurs **zero** degree increase on the
   unhit branch by absorbing the `(1 - X v) * R` remainder (`deg R ≤ 2 r`) via step 2.
4. **Greedy hit-tree induction:** double-counting heavy multilinear monomials (`degree > b`)
   selects a variable `v ∈ S` killed in at least a `b / N` fraction under `X v = 0` (cost `+2`
   degree) while `X v = 1` preserves the count over `N - 1` variables (cost `+0` degree).

Composing the size–degree tradeoff with Schoenebeck's linear `0/1` `SOS.Psatz` degree lower bound
on 3-uniform boundary-expander `3-XOR` formulas
(`CslibFrontier/Logics/Propositional/Algebraic/SumOfSquares/ThreeXORSeparation.lean`) yields this
library's first **unconditional `2 ^ Ω(n)` Sum-of-Squares / Positivstellensatz monomial-size lower
bounds on sparse `3-CNFs`** together with an **unconditional exponential separation between
`O(n)`-size `NS(𝔽₂)` / `O(n²)`-size `PC(𝔽₂)` and `2 ^ Ω(n)`-size `SoS`/`Psatz`**
(`exists_threeXOR_psatz_exp_size_and_pc_separation`). Composing with the `0/1` `SOS.Psatz` Tseitin
degree lower bound (`SOS.Psatz.minBalancedCut_le_of_tseitinFormula` in `SumOfSquares.Tseitin`)
likewise gives unconditional `2 ^ Ω(n)` `0/1` `SoS`/`Psatz` size lower bounds on expander Tseitin
formulas (`Tseitin.exp_edgeExpansion_le_of_psatz_refutableInMonomialSize`,
`CNF.exists_forall_psatz_refutableInMonomialSize_exp_le`). Because the explicit exponents carry
large constant denominators (`n / 2 ^ 102` for `3-XOR` and `n / (1920 * 10 ^ 14)` for Tseitin),
these lower bounds become non-trivial beyond `one_le_monomialSize` (exceeding `2`) once
`n ≥ 2 ^ 102 * ln 2` (`≈ 3.5 * 10 ^ 30`, e.g. `≥ 4` at `n = 2 ^ 103`) and
`n ≥ 1920 * 10 ^ 14 * ln 2` (`≈ 1.33 * 10 ^ 17`, e.g. `≥ 4` at `n = 384 * 10 ^ 15`), respectively.

## Main definitions

* `Cslib.Logic.PL.SOS.Psatz.Refutation.monomialSize`: total monomial count across the squared
  polynomials of a Positivstellensatz refutation.
* `Cslib.Logic.PL.SOS.Psatz.RefutableInMonomialSize`: existence of a `k`-factor Positivstellensatz
  refutation of bounded monomial size.

## Main results

* `Cslib.Logic.PL.SOS.Psatz.exists_refutableInDegree_le_of_refutableInMonomialSize`,
  `Cslib.Logic.PL.SOS.Psatz.exp_le_of_refutableInMonomialSize`: the Atserias–Hakoniemi
  size–degree tradeoff over every strictly ordered field [AtseriasHakoniemi2019].
* `Cslib.Logic.PL.SOS.Psatz.exists_cnf_refutableInDegree_le_of_refutableInMonomialSize`,
  `Cslib.Logic.PL.SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize`: CNF specialization.
* `Cslib.Logic.PL.exists_threeXOR_psatz_exp_size_and_pc_separation`: unconditional `2 ^ Ω(n)`
  `SoS`/`Psatz` monomial-size lower bound on sparse `3-CNFs` vs `O(n)` `NS(char = 2)` and
  `O(n²)` `PC(char = 2)` size.
* `Cslib.Logic.PL.Tseitin.exp_edgeExpansion_le_of_psatz_refutableInMonomialSize`,
  `Cslib.Logic.PL.CNF.exists_forall_psatz_refutableInMonomialSize_exp_le`: unconditional
  `2 ^ Ω(n)` `0/1` `SoS`/`Psatz` monomial-size lower bounds on expander Tseitin formulas.

## References

* [A. Atserias, T. Hakoniemi, *Size-Degree Trade-Offs for Sums-of-Squares and Positivstellensatz
  Proofs*, CCC 2019][AtseriasHakoniemi2019]
* [G. Schoenebeck, *Linear level Lasserre lower bounds for certain k-CSPs*, FOCS 2008]
  [Schoenebeck2008]
* [D. Grigoriev, *Linear lower bound on degrees of Positivstellensatz calculus proofs for the
  parity*][Grigoriev2001]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
-/

public section

namespace Cslib.Logic.PL

universe u

open Finset MvPolynomial Cslib.Logic.PL.Algebraic

namespace SOS.Psatz

/-! ### 1. Monomial size and box constraints -/

section SizeDefs

variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- The **total base-monomial size** of a Positivstellensatz refutation: the sum of the numbers of
nonzero monomials across all squared polynomials `t.base` of its summands. -/
@[expose] noncomputable def Refutation.monomialSize {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (r : Refutation I E d) : ℕ :=
  (r.summands.map fun t => t.base.support.card).sum

/-- The constraints `(I, E)` have a **`k`-factor Positivstellensatz refutation of monomial size
at most `s`**: a `Psatz.Refutation I E d` (of arbitrary degree `d`) whose summands each multiply
inequalities of total degree at most `k` and whose squared polynomials have total monomial size
at most `s`. Taking `k = 1` on `cnfIneqs φ` recovers standard Sum-of-Squares refutations
`∑ hᵢ gᵢ + ∑ cⱼ sⱼ² fⱼ + ∑ c'ₗ tₗ² = -1` [AtseriasHakoniemi2019]. -/
@[expose] def RefutableInMonomialSize (I E : Set (MvPolynomial σ R)) (k s : ℕ) : Prop :=
  ∃ d, ∃ r : Refutation I E d,
    (∀ t ∈ r.summands, ∑ f ∈ t.factors, f.totalDegree ≤ k) ∧ r.monomialSize ≤ s

theorem RefutableInMonomialSize.mono {I I' E E' : Set (MvPolynomial σ R)} {k k' s s' : ℕ}
    (h : RefutableInMonomialSize I E k s) (hI : I ⊆ I') (hE : E ⊆ E') (hk : k ≤ k') (hs : s ≤ s') :
    RefutableInMonomialSize I' E' k' s' := by
  obtain ⟨d, r, hrk, hrs⟩ := h
  refine ⟨d, { r with
    eqTerm_mem := fun p hp => hE (r.eqTerm_mem p hp)
    factors_subset := fun t ht => (r.factors_subset t ht).trans hI },
    fun t ht => (hrk t ht).trans hk, hrs.trans hs⟩

end SizeDefs

/-! ### 2. Multilinear reduction, restrictions, and cone calculus -/

section PrimalLiftRing

variable {V R : Type*} [CommRing R]

/-- A polynomial `p` is derivable in the degree-`d` Positivstellensatz cone of `(I, E)`. -/
private def ConeDeriv [LinearOrder R] (I E : Set (MvPolynomial V R)) (d : ℕ)
    (p : MvPolynomial V R) : Prop :=
  ∃ (eqTerms : List (MvPolynomial V R × MvPolynomial V R)) (summands : List (Summand V R)),
    (eqTerms.map fun q => q.1 * q.2).sum + (summands.map Summand.toPoly).sum = p ∧
    (∀ q ∈ eqTerms, q.2 ∈ E ∧ (q.1 * q.2).totalDegree ≤ d) ∧
    (∀ t ∈ summands, ↑t.factors ⊆ I ∧ 0 ≤ t.weight ∧ t.degree ≤ d)

private lemma ConeDeriv.refutableInDegree [LinearOrder R] {I E : Set (MvPolynomial V R)} {d : ℕ}
    (h : ConeDeriv I E d (-1)) : RefutableInDegree I E d := by
  obtain ⟨eqT, sums, heq, heqT, hsums⟩ := h
  exact refutableInDegree_iff.2 ⟨⟨eqT, sums, heq, fun p hp => (heqT p hp).1,
    fun p hp => (heqT p hp).2, fun t ht => (hsums t ht).1, fun t ht => (hsums t ht).2.1,
    fun t ht => (hsums t ht).2.2⟩⟩

private lemma ConeDeriv.zero [LinearOrder R] (I E : Set (MvPolynomial V R)) (d : ℕ) :
    ConeDeriv I E d 0 :=
  ⟨[], [], by simp, by simp, by simp⟩

private lemma ConeDeriv.add [LinearOrder R] {I E : Set (MvPolynomial V R)} {d : ℕ}
    {p q : MvPolynomial V R} (hp : ConeDeriv I E d p) (hq : ConeDeriv I E d q) :
    ConeDeriv I E d (p + q) := by
  obtain ⟨e₁, s₁, heq₁, he₁, hs₁⟩ := hp
  obtain ⟨e₂, s₂, heq₂, he₂, hs₂⟩ := hq
  refine ⟨e₁ ++ e₂, s₁ ++ s₂, ?_, ?_, ?_⟩
  · rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    linear_combination heq₁ + heq₂
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    exacts [he₁ x hx, he₂ x hx]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    exacts [hs₁ t ht, hs₂ t ht]

private lemma ConeDeriv.smul [LinearOrder R] [IsOrderedRing R] {I E : Set (MvPolynomial V R)}
    {d : ℕ} {c : R} (hc : 0 ≤ c) {p : MvPolynomial V R} (hp : ConeDeriv I E d p) :
    ConeDeriv I E d (C c * p) := by
  obtain ⟨eqT, sums, heq, heqT, hsums⟩ := hp
  refine ⟨eqT.map fun q => (C c * q.1, q.2),
    sums.map fun t => ⟨t.factors, c * t.weight, t.base⟩, ?_, ?_, ?_⟩
  · have h1 := map_scale_eqTerms (C c) eqT
    have h2 : ((sums.map fun t => ⟨t.factors, c * t.weight, t.base⟩).map Summand.toPoly).sum =
        C c * (sums.map Summand.toPoly).sum := by
      have haux : ∀ L : List (Summand V R),
          ((L.map fun t => ⟨t.factors, c * t.weight, t.base⟩).map Summand.toPoly).sum =
            C c * (L.map Summand.toPoly).sum := by
        intro L
        induction L with
        | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
        | cons t L ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
            Summand.toPoly_def, Summand.toPoly_def, map_mul]
          ring
      exact haux sums
    rw [h1, h2, ← mul_add, heq]
  · intro q hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    refine ⟨(heqT q₀ hq₀).1, ?_⟩
    rw [mul_assoc]
    total_degree [(heqT q₀ hq₀).2]
  · intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    refine ⟨(hsums t₀ ht₀).1, mul_nonneg hc (hsums t₀ ht₀).2.1, ?_⟩
    simpa only [Summand.degree_def] using (hsums t₀ ht₀).2.2

private lemma ConeDeriv.of_eqTerms [LinearOrder R] {I E : Set (MvPolynomial V R)} {d : ℕ}
    {L : List (MvPolynomial V R × MvPolynomial V R)}
    (hL : ∀ q ∈ L, q.2 ∈ E ∧ (q.1 * q.2).totalDegree ≤ d) :
    ConeDeriv I E d (L.map fun q => q.1 * q.2).sum :=
  ⟨L, [], by simp, hL, by simp⟩

private lemma ConeDeriv.of_summand [LinearOrder R] {I E : Set (MvPolynomial V R)} {d : ℕ}
    (t : Summand V R) (hfac : ↑t.factors ⊆ I) (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ d) :
    ConeDeriv I E d t.toPoly :=
  ⟨[], [t], by simp, by simp, fun t' ht' => by
    simp only [List.mem_singleton] at ht'; subst ht'; exact ⟨hfac, hw, hdeg⟩⟩

private lemma ConeDeriv.finset_sum [LinearOrder R] {ι : Type*} {I E : Set (MvPolynomial V R)}
    {d : ℕ} {t : Finset ι} {f : ι → MvPolynomial V R}
    (hf : ∀ i ∈ t, ConeDeriv I E d (f i)) : ConeDeriv I E d (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ConeDeriv.zero I E d
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ConeDeriv.list_sum [LinearOrder R] {I E : Set (MvPolynomial V R)} {d : ℕ}
    {L : List (MvPolynomial V R)} (hL : ∀ p ∈ L, ConeDeriv I E d p) :
    ConeDeriv I E d L.sum := by
  induction L with
  | nil => simp only [List.sum_nil]; exact ConeDeriv.zero I E d
  | cons p L ih =>
    rw [List.sum_cons]
    exact (hL p List.mem_cons_self).add (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

/-! ### 3. Split-parity order-unit cone absorption over any strictly ordered field -/

private noncomputable def pmVar (u : V) : MvPolynomial V R :=
  1 - C (2 : R) * X u

private lemma totalDegree_pmVar_le (u : V) : (pmVar (R := R) u).totalDegree ≤ 1 := by
  total_degree [pmVar]

private lemma pmVar_sq_sub_one (u : V) :
    (pmVar (R := R) u) ^ 2 - 1 = C (4 : R) * (X u ^ 2 - X u) := by
  unfold pmVar
  have h4 : (C (4 : R) : MvPolynomial V R) = C 2 ^ 2 := by rw [← map_pow]; norm_num
  have h2 : (C (4 : R) : MvPolynomial V R) = 2 * C 2 := by
    rw [show (2 : MvPolynomial V R) = C 2 from rfl, ← map_mul]; norm_num
  linear_combination (X u ^ 2) * h4.symm - X u * h2.symm

private noncomputable def pmProd (A : Finset V) : MvPolynomial V R :=
  ∏ u ∈ A, pmVar u

private lemma totalDegree_pmProd_le (A : Finset V) : (pmProd (R := R) A).totalDegree ≤ #A := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ u ∈ A, (pmVar (R := R) u).totalDegree
      ≤ ∑ _ ∈ A, 1 := Finset.sum_le_sum fun u _ => totalDegree_pmVar_le u
    _ = #A := by simp only [Finset.sum_const, smul_eq_mul, mul_one]

private lemma exists_eqTerms_pmProd_sq_sub_one {S : Finset V} {A : Finset V} (hAS : A ⊆ S) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (∀ q ∈ L, q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ 2 * #A) ∧
      (L.map fun q => q.1 * q.2).sum = (pmProd (R := R) A) ^ 2 - 1 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨[], by simp, ?_⟩
    simp only [pmProd, Finset.prod_empty, one_pow, sub_self, List.map_nil, List.sum_nil]
  | insert u A hu ih =>
    have hAsub : A ⊆ S := (Finset.subset_insert u A).trans hAS
    have huS : u ∈ S := hAS (Finset.mem_insert_self u A)
    obtain ⟨L, hL, hsum⟩ := ih hAsub
    have hcard : #(insert u A) = #A + 1 := Finset.card_insert_of_notMem hu
    have hid : (pmProd (R := R) (insert u A)) ^ 2 - 1 =
        ((pmProd (R := R) A) ^ 2 * C (4 : R)) * (X u ^ 2 - X u) + ((pmProd A) ^ 2 - 1) := by
      rw [pmProd, Finset.prod_insert hu, ← pmProd, mul_pow]
      linear_combination (pmProd (R := R) A) ^ 2 * pmVar_sq_sub_one (R := R) u
    refine ⟨((pmProd A) ^ 2 * C (4 : R), X u ^ 2 - X u) :: L, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · refine ⟨⟨u, huS, rfl⟩, ?_⟩
        dsimp only
        total_degree [totalDegree_pmProd_le (R := R) A, hcard]
      · exact ⟨(hL q hq').1, (hL q hq').2.trans (by omega)⟩
    · rw [List.map_cons, List.sum_cons, hsum, ← hid]

/-- Reducing a power product `∏ u ∈ m.support, pmVar u ^ m u` to `pmProd (oddSupport m)` modulo
`boolAxiomsOn S R` within degree `m.degree`. -/
private lemma exists_eqTerms_pmMonom_sub_oddSupport {S : Finset V} (m : V →₀ ℕ)
    (hmS : m.support ⊆ S) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (∀ q ∈ L, q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ m.degree) ∧
      (L.map fun q => q.1 * q.2).sum =
        (∏ u ∈ m.support, (pmVar (R := R) u) ^ m u) - pmProd (Finsupp.oddSupport m) := by
  classical
  have hrec : ∀ d : ℕ, ∀ m : V →₀ ℕ, m.degree ≤ d → m.support ⊆ S →
      ∃ L : List (MvPolynomial V R × MvPolynomial V R),
        (∀ q ∈ L, q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ m.degree) ∧
        (L.map fun q => q.1 * q.2).sum =
          (∏ u ∈ m.support, (pmVar (R := R) u) ^ m u) - pmProd (Finsupp.oddSupport m) := by
    intro d
    induction d with
    | zero =>
      intro m hmd _
      have hm0 : m = 0 := by
        ext u
        by_contra hu
        have hum : u ∈ m.support := Finsupp.mem_support_iff.mpr hu
        have hle : m u ≤ m.degree := by
          change m u ≤ ∑ w ∈ m.support, m w
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hum
        have : 1 ≤ m u := Nat.pos_of_ne_zero hu
        omega
      subst hm0
      refine ⟨[], by simp, ?_⟩
      simp only [Finsupp.support_zero, Finset.prod_empty, Finsupp.oddSupport_zero, pmProd,
        sub_self, List.map_nil, List.sum_nil]
    | succ d ih =>
      intro m hmd hmS
      by_cases hex : ∃ v ∈ m.support, 2 ≤ m v
      · obtain ⟨v, hv, hv2⟩ := hex
        let m' : V →₀ ℕ := m - Finsupp.single v 2
        have hm'sub : m'.support ⊆ m.support := fun u hu => by
          rw [Finsupp.mem_support_iff] at hu ⊢
          intro h0; apply hu; simp [m', h0]
        have hm'deg : m'.degree + 2 = m.degree := by
          have h1 := degree_tsub_single_one hv
          let m₁ := m - Finsupp.single v 1
          have hv1 : v ∈ m₁.support := by
            rw [Finsupp.mem_support_iff]; simp only [m₁, Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          have h2 := degree_tsub_single_one hv1
          have heq : m' = m₁ - Finsupp.single v 1 := by
            ext u
            by_cases huv : u = v
            · subst huv; simp only [m', m₁, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
            · simp only [m', m₁, Finsupp.tsub_apply, Finsupp.single_eq_of_ne huv, Nat.sub_zero]
          rw [← heq] at h2
          dsimp only [m₁] at h2
          omega
        have hodd : Finsupp.oddSupport m' = Finsupp.oddSupport m := by
          ext u
          simp only [Finsupp.mem_oddSupport]
          by_cases huv : u = v
          · subst huv
            simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          · simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_of_ne huv, Nat.sub_zero]
        have hprod_eq : (∏ u ∈ m.support, (pmVar (R := R) u) ^ m u) -
            (∏ u ∈ m'.support, (pmVar (R := R) u) ^ m' u) =
            ((∏ u ∈ m'.support, (pmVar (R := R) u) ^ m' u) * C (4 : R)) * (X v ^ 2 - X v) := by
          have hpm' : ∏ u ∈ m'.support, (pmVar (R := R) u) ^ m' u =
              ∏ u ∈ m.support, (pmVar (R := R) u) ^ m' u :=
            Finset.prod_subset hm'sub fun u _ hu => by
              rw [Finsupp.notMem_support_iff.mp hu, pow_zero]
          rw [hpm', ← Finset.mul_prod_erase _ _ hv, ← Finset.mul_prod_erase _ _ hv]
          have hrest : ∏ u ∈ m.support.erase v, (pmVar (R := R) u) ^ m' u =
              ∏ u ∈ m.support.erase v, (pmVar (R := R) u) ^ m u :=
            Finset.prod_congr rfl fun u hu => by
              have hne : u ≠ v := (Finset.mem_erase.mp hu).1
              simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, Nat.sub_zero]
          rw [hrest]
          have hpow : (pmVar (R := R) v) ^ m v = (pmVar v) ^ 2 * (pmVar v) ^ m' v := by
            rw [← pow_add]
            congr 1
            simp only [m', Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          rw [hpow]
          linear_combination
            ((pmVar (R := R) v) ^ m' v * ∏ u ∈ m.support.erase v, (pmVar (R := R) u) ^ m u) *
              pmVar_sq_sub_one (R := R) v
        obtain ⟨L₁, hL₁, hsum₁⟩ := ih m' (by omega) (hm'sub.trans hmS)
        refine ⟨((∏ u ∈ m'.support, (pmVar (R := R) u) ^ m' u) * C (4 : R), X v ^ 2 - X v) :: L₁,
          ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine ⟨⟨v, hmS hv, rfl⟩, ?_⟩
            have hpd : (∏ u ∈ m'.support, (pmVar (R := R) u) ^ m' u).totalDegree ≤ m'.degree := by
              refine (totalDegree_finsetProd_le (g := fun u => m' u) fun u _ =>
                (totalDegree_pow_le (totalDegree_pmVar_le (R := R) u)).trans
                  (by rw [mul_one])).trans le_rfl
            dsimp only
            total_degree [hpd, hm'deg]
          · exact ⟨(hL₁ q hq').1, (hL₁ q hq').2.trans (by omega)⟩
        · rw [List.map_cons, List.sum_cons, hsum₁, hodd, ← hprod_eq]
          ring
      · push Not at hex
        have hodd : Finsupp.oddSupport m = m.support := by
          ext u
          rw [Finsupp.mem_oddSupport]
          constructor
          · intro h; exact Finsupp.mem_support_iff.mpr (by omega)
          · intro hu
            have h1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
            have h2 := hex u hu
            omega
        have hprod : ∏ u ∈ m.support, (pmVar (R := R) u) ^ m u = pmProd (Finsupp.oddSupport m) := by
          rw [hodd, pmProd]
          refine Finset.prod_congr rfl fun u hu => ?_
          have h1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
          have h2 := hex u hu
          have heq1 : m u = 1 := by omega
          rw [heq1, pow_one]
        rw [hprod, sub_self]
        exact ⟨[], by simp, rfl⟩
  exact hrec m.degree m le_rfl hmS

end PrimalLiftRing

section PrimalLiftField

variable {V R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Split-parity absorption of a single `±1` monomial `c * pmProd U * (1 - X v)` with `#U ≤ 2 * r`
into `C |c| * (1 - X v)` inside the degree-`(2 * r + 1)` cone! -/
private lemma coneDeriv_abs_sub_pmProd_mul_box
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} (hv : v ∈ S) {r : ℕ}
    {U : Finset V} (hUS : U ⊆ S) (hUcard : #U ≤ 2 * r) (c : R) :
    ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1)
      (C |c| * (1 - X v) - C c * pmProd U * (1 - X v)) := by
  classical
  let L := U.toList
  have hLlen : L.length = #U := Finset.length_toList U
  have hLnd : L.Nodup := Finset.nodup_toList U
  let U₁ : Finset V := (L.take (L.length / 2)).toFinset
  let U₂ : Finset V := (L.drop (L.length / 2)).toFinset
  have hdisj : Disjoint U₁ U₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [List.mem_toFinset] at hx₁ hx₂
    have hsp := List.nodup_append.mp (by rwa [List.take_append_drop] :
      (L.take (L.length / 2) ++ L.drop (L.length / 2)).Nodup)
    exact hsp.2.2 x hx₁ x hx₂ rfl
  have hunion : U₁ ∪ U₂ = U := by
    ext x
    simp only [U₁, U₂, Finset.mem_union, List.mem_toFinset, ← List.mem_append,
      List.take_append_drop, L, Finset.mem_toList]
  have hU₁sub : U₁ ⊆ S := (hunion ▸ Finset.subset_union_left).trans hUS
  have hU₂sub : U₂ ⊆ S := (hunion ▸ Finset.subset_union_right).trans hUS
  have hU₁card : #U₁ ≤ r := by
    refine (List.toFinset_card_le (L.take (L.length / 2))).trans ?_
    rw [List.length_take, hLlen]
    exact (Nat.min_le_left _ _).trans (by omega)
  have hU₂card : #U₂ ≤ r := by
    refine (List.toFinset_card_le (L.drop (L.length / 2))).trans ?_
    rw [List.length_drop, hLlen]
    omega
  let σ : R := if 0 ≤ c then -1 else 1
  have hσ_sq : σ ^ 2 = 1 := by
    dsimp only [σ]
    split_ifs <;> norm_num
  have hσ_mul : |c| * σ = -c := by
    dsimp only [σ]
    split_ifs with hc
    · rw [abs_of_nonneg hc]
      ring
    · rw [abs_of_neg (not_le.mp hc)]
      ring
  let base : MvPolynomial V R := pmProd U₁ + C σ * pmProd U₂
  have hbase_deg : base.totalDegree ≤ r := by
    total_degree [totalDegree_pmProd_le (R := R) U₁, totalDegree_pmProd_le (R := R) U₂,
      hU₁card, hU₂card]
  let t : Summand V R := ⟨{1 - X v}, |c| / 2, base⟩
  have ht_cone : ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1) t.toPoly := by
    refine ConeDeriv.of_summand t ?_ (div_nonneg (abs_nonneg c) (by norm_num)) ?_
    · intro f hf
      simp only [t, Finset.coe_singleton, Set.mem_singleton_iff] at hf
      subst hf
      exact Or.inr ⟨v, hv, Or.inr rfl⟩
    · simp only [t, Summand.degree_def, Finset.sum_singleton]
      have h1X := totalDegree_one_sub_X_le (R := R) v
      omega
  obtain ⟨L₁, hL₁, hsum₁⟩ := exists_eqTerms_pmProd_sq_sub_one (R := R) hU₁sub
  obtain ⟨L₂, hL₂, hsum₂⟩ := exists_eqTerms_pmProd_sq_sub_one (R := R) hU₂sub
  have hscale (L₀ : List (MvPolynomial V R × MvPolynomial V R))
      (hL₀ : ∀ q ∈ L₀, q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ 2 * r) :
      ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1)
        (C (-|c| / 2) * (1 - X v) * (L₀.map fun q => q.1 * q.2).sum) := by
    rw [← map_scale_eqTerms (C (-|c| / 2) * (1 - X v)) L₀]
    refine ConeDeriv.of_eqTerms fun q hq => ?_
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    refine ⟨(hL₀ q₀ hq₀).1, ?_⟩
    dsimp only
    rw [mul_assoc]
    total_degree [(hL₀ q₀ hq₀).2]
  have hc₁ := hscale L₁ fun q hq => ⟨(hL₁ q hq).1, (hL₁ q hq).2.trans (by omega)⟩
  have hc₂ := hscale L₂ fun q hq => ⟨(hL₂ q hq).1, (hL₂ q hq).2.trans (by omega)⟩
  have hprod_split : pmProd (R := R) U₁ * pmProd U₂ = pmProd U := by
    rw [pmProd, pmProd, pmProd, ← Finset.prod_union hdisj, hunion]
  have hcomb := (ht_cone.add hc₁).add hc₂
  have hid : t.toPoly + C (-|c| / 2) * (1 - X v) * (L₁.map fun q => q.1 * q.2).sum +
      C (-|c| / 2) * (1 - X v) * (L₂.map fun q => q.1 * q.2).sum =
      C |c| * (1 - X v) - C c * pmProd U * (1 - X v) := by
    rw [hsum₁, hsum₂]
    simp only [t, Summand.toPoly_def, Finset.prod_singleton, base]
    have hhalf2 : (C (|c| / 2) : MvPolynomial V R) * 2 = C |c| := by
      rw [show (2 : MvPolynomial V R) = C 2 from rfl, ← map_mul]
      exact congrArg C (by ring)
    have hneghalf : (C (-|c| / 2) : MvPolynomial V R) = -C (|c| / 2) := by
      rw [← map_neg]
      exact congrArg C (by ring)
    have hCσ2 : (C σ : MvPolynomial V R) ^ 2 = 1 := by
      rw [← map_pow, hσ_sq, map_one]
    have hCσc : (C |c| : MvPolynomial V R) * C σ = -C c := by
      rw [← map_mul, hσ_mul, map_neg]
    rw [hneghalf, ← hprod_split]
    linear_combination
      (pmProd (R := R) U₂ ^ 2 * C (|c| / 2) * (1 - X v)) * hCσ2 +
      ((1 - X v) + C σ * (pmProd U₁ * pmProd U₂) * (1 - X v)) * hhalf2 +
      ((pmProd U₁ * pmProd U₂) * (1 - X v)) * hCσc
  rwa [hid] at hcomb

/-- For ANY polynomial `P` with variables in `S \ {v}` and `P.totalDegree ≤ 2 * r`, there exists
`M ≥ 0` such that `C M * (1 - X v) - (1 - X v) * P` lies in the degree-`(2 * r + 1)` cone! -/
private lemma coneDeriv_mul_one_sub_X_of_notMem
    [DecidableEq V] {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} (hv : v ∈ S) {r : ℕ}
    {P : MvPolynomial V R} (hPS : P.vars ⊆ S.erase v) (hPdeg : P.totalDegree ≤ 2 * r) :
    ∃ M : R, 0 ≤ M ∧
      ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1)
        (C M * (1 - X v) - (1 - X v) * P) := by
  let fwd : MvPolynomial V R →ₐ[R] MvPolynomial V R :=
    MvPolynomial.aeval fun u => C (1 / 2 : R) * (1 - X u)
  let bwd : MvPolynomial V R →ₐ[R] MvPolynomial V R :=
    MvPolynomial.aeval fun u => pmVar u
  have hbwd_fwd (p : MvPolynomial V R) : bwd (fwd p) = p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp only [fwd, bwd, aeval_C, algebraMap_eq]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u hp =>
      simp only [map_mul, hp]
      congr 1
      simp only [fwd, bwd, aeval_X, map_mul, map_sub, map_one, aeval_C, algebraMap_eq, pmVar]
      have h12 : (C (1 / 2 : R) : MvPolynomial V R) * C (2 : R) = 1 := by
        rw [← map_mul]; norm_num
      linear_combination X u * h12
  let Q := fwd P
  have hQdeg : Q.totalDegree ≤ 2 * r :=
    (totalDegree_aeval_le (fun u => by total_degree) P).trans hPdeg
  have hQS : Q.vars ⊆ S.erase v := by
    refine (vars_aeval _ P).trans (Finset.biUnion_subset.2 fun u hu => ?_)
    refine (vars_mul _ _).trans (Finset.union_subset (by simp [vars_C]) ?_)
    refine (vars_sub_subset (p := 1) (q := X u)).trans (Finset.union_subset (by simp [vars_one]) ?_)
    exact (vars_X_subset u).trans (Finset.singleton_subset_iff.mpr (hPS hu))
  have hP_eq : P = ∑ m ∈ Q.support,
      C (Q.coeff m) * ∏ u ∈ m.support, (pmVar (R := R) u) ^ m u := by
    conv_lhs => rw [← hbwd_fwd P, show fwd P = Q from rfl, Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [bwd]
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  let M : R := ∑ m ∈ Q.support, |Q.coeff m|
  refine ⟨M, Finset.sum_nonneg fun m _ => abs_nonneg _, ?_⟩
  have hdiff : C M * (1 - X v) - (1 - X v) * P =
      ∑ m ∈ Q.support, (C |Q.coeff m| * (1 - X v) -
        (1 - X v) * (C (Q.coeff m) * ∏ u ∈ m.support, (pmVar (R := R) u) ^ m u)) := by
    rw [hP_eq, Finset.mul_sum, show C M = ∑ m ∈ Q.support, C |Q.coeff m| by
      dsimp only [M]; rw [map_sum], Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [hdiff]
  refine ConeDeriv.finset_sum fun m hm => ?_
  have hmdeg : m.degree ≤ 2 * r := (le_totalDegree hm).trans hQdeg
  have hmS : m.support ⊆ S :=
    (support_subset_vars_of_mem_support hm).trans (hQS.trans (Finset.erase_subset v S))
  have hoddS : Finsupp.oddSupport m ⊆ S := fun u hu =>
    hmS (Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_oddSupport.mp hu; omega))
  have hoddCard : #(Finsupp.oddSupport m) ≤ 2 * r :=
    (Finsupp.card_oddSupport_le_degree m).trans hmdeg
  have hc1 := coneDeriv_abs_sub_pmProd_mul_box (I₀ := I₀) hv hoddS hoddCard (Q.coeff m)
  obtain ⟨L, hL, hsum⟩ := exists_eqTerms_pmMonom_sub_oddSupport (R := R) m hmS
  have hc2 : ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1)
      ((-C (Q.coeff m) * (1 - X v)) * (L.map fun q => q.1 * q.2).sum) := by
    rw [← map_scale_eqTerms (-C (Q.coeff m) * (1 - X v)) L]
    refine ConeDeriv.of_eqTerms fun q hq => ?_
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    refine ⟨(hL q₀ hq₀).1, ?_⟩
    dsimp only
    rw [mul_assoc]
    total_degree [(hL q₀ hq₀).2, hmdeg]
  have hcomb := hc1.add hc2
  have hid : (C |Q.coeff m| * (1 - X v) -
        C (Q.coeff m) * pmProd (Finsupp.oddSupport m) * (1 - X v)) +
      (-C (Q.coeff m) * (1 - X v)) * (L.map fun q => q.1 * q.2).sum =
      C |Q.coeff m| * (1 - X v) -
        (1 - X v) * (C (Q.coeff m) * ∏ u ∈ m.support, (pmVar (R := R) u) ^ m u) := by
    rw [hsum]; ring
  rwa [hid] at hcomb

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Removing `X v` from `(1 - X v) * P` modulo `X v ^ 2 - X v` within degree `P.totalDegree + 1`. -/
private lemma exists_eqTerms_one_sub_X_mul_sub_restrict_false [DecidableEq V] {S : Finset V}
    {v : V} (hv : v ∈ S) (P : MvPolynomial V R) :
    ∃ L : List (MvPolynomial V R × MvPolynomial V R),
      (∀ q ∈ L, q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ P.totalDegree + 1) ∧
      (L.map fun q => q.1 * q.2).sum = (1 - X v) * (P - restrictPoly v false P) := by
  classical
  let t : Finset (V →₀ ℕ) := P.support.filter fun m => v ∈ m.support
  let L : List (MvPolynomial V R × MvPolynomial V R) :=
    t.toList.map fun m => (-monomial (m - Finsupp.single v 1) (P.coeff m), X v ^ 2 - X v)
  refine ⟨L, ?_, ?_⟩
  · intro q hq
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    have hmt := Finset.mem_toList.mp hm
    have hm_supp : m ∈ P.support := (Finset.mem_filter.mp hmt).1
    have hvm : v ∈ m.support := (Finset.mem_filter.mp hmt).2
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    have hdeg1 : (-monomial (m - Finsupp.single v 1) (P.coeff m)).totalDegree ≤
        (m - Finsupp.single v 1).degree := by
      rw [totalDegree_neg]; exact totalDegree_monomial_le _ _
    have hdeg2 : (X v ^ 2 - X v : MvPolynomial V R).totalDegree ≤ 2 :=
      Algebraic.totalDegree_boolAxiom_le v
    have hts := degree_tsub_single_one hvm
    have hle : m.degree ≤ P.totalDegree := le_totalDegree hm_supp
    exact (totalDegree_mul _ _).trans (by dsimp only; omega)
  · rw [List.map_map, Finset.sum_map_toList, one_sub_X_mul_sub_restrictPoly_false]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [Function.comp_def]
    rw [← mul_assoc, C_mul_monomial, mul_one, neg_mul]

/-- General `(1 - X v) * P` cone absorption for any `P` with `P.vars ⊆ S` and degree `≤ 2 * r`. -/
private lemma coneDeriv_mul_one_sub_X
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} (hv : v ∈ S) {r : ℕ}
    {P : MvPolynomial V R} (hPS : P.vars ⊆ S) (hPdeg : P.totalDegree ≤ 2 * r) :
    ∃ M : R, 0 ≤ M ∧
      ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1)
        (C M * (1 - X v) - (1 - X v) * P) := by
  classical
  obtain ⟨M, hM, hc1⟩ := coneDeriv_mul_one_sub_X_of_notMem (I₀ := I₀) hv
    ((vars_restrictPoly_subset v false P).trans (Finset.erase_subset_erase v hPS))
    ((totalDegree_restrictPoly_le v false P).trans hPdeg)
  obtain ⟨L, hL, hsum⟩ := exists_eqTerms_one_sub_X_mul_sub_restrict_false (R := R) hv P
  have hc2 : ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1)
      (-((1 - X v) * (P - restrictPoly v false P))) := by
    have hL' : ∀ q ∈ L.map fun q => (-q.1, q.2),
        q.2 ∈ boolAxiomsOn S R ∧ (q.1 * q.2).totalDegree ≤ 2 * r + 1 := by
      intro q hq
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      refine ⟨(hL q₀ hq₀).1, ?_⟩
      rw [neg_mul, totalDegree_neg]
      exact (hL q₀ hq₀).2.trans (by omega)
    have hsum' : ((L.map fun q => (-q.1, q.2)).map fun q => q.1 * q.2).sum =
        -(L.map fun q => q.1 * q.2).sum := by
      have h1 := map_scale_eqTerms (-1 : MvPolynomial V R) L
      simpa only [neg_one_mul] using h1
    rw [← hsum, ← hsum']
    exact ConeDeriv.of_eqTerms hL'
  refine ⟨M, hM, ?_⟩
  have hid : (C M * (1 - X v) - (1 - X v) * restrictPoly v false P) +
      -((1 - X v) * (P - restrictPoly v false P)) = C M * (1 - X v) - (1 - X v) * P := by ring
  rw [← hid]
  exact hc1.add hc2

/-! ### 4. Exact `(2 r - 1, 2 r + 1) ↦ 2 r + 1` asymmetric degree lifting -/

/-- Filtering constant factors out of a summand list when every factor is nonnegative if constant:
replaces each summand by `0` (dropped) if a `0` factor occurs, or absorbs positive constant factors
into `t.weight`, leaving only degree-`≥ 1` factors! -/
private lemma filter_nonconst_summands
    {I E : Set (MvPolynomial V R)} {d : ℕ} (r : Refutation I E d)
    (hnonneg : ∀ f ∈ I, f.totalDegree = 0 → 0 ≤ f.coeff 0) :
    ∃ sums' : List (Summand V R),
      (sums'.map Summand.toPoly).sum = (r.summands.map Summand.toPoly).sum ∧
      (∀ t ∈ sums', ↑t.factors ⊆ I ∧ 0 ≤ t.weight ∧ t.degree ≤ d ∧
        ∀ f ∈ t.factors, 1 ≤ f.totalDegree) := by
  classical
  have hsingle (t : Summand V R) (hfac : ↑t.factors ⊆ I) (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ d) :
      ∃ t' : Summand V R,
        t'.toPoly = t.toPoly ∧ ↑t'.factors ⊆ I ∧ 0 ≤ t'.weight ∧ t'.degree ≤ d ∧
        ∀ f ∈ t'.factors, 1 ≤ f.totalDegree := by
    let consts := t.factors.filter fun f => f.totalDegree = 0
    let nonconsts := t.factors.filter fun f => f.totalDegree ≠ 0
    let cprod : R := ∏ f ∈ consts, f.coeff 0
    have hcprod_nn : 0 ≤ cprod := Finset.prod_nonneg fun f hf =>
      hnonneg f (hfac (Finset.mem_filter.mp hf).1) (Finset.mem_filter.mp hf).2
    have hsplit : ∏ f ∈ t.factors, f = C cprod * ∏ f ∈ nonconsts, f := by
      rw [← Finset.prod_filter_mul_prod_filter_not t.factors (fun f => f.totalDegree = 0)]
      congr 1
      dsimp only [cprod, consts]
      rw [map_prod]
      exact Finset.prod_congr rfl fun f hf =>
        totalDegree_eq_zero_iff_eq_C.mp (Finset.mem_filter.mp hf).2
    refine ⟨⟨nonconsts, t.weight * cprod, t.base⟩, ?_, ?_, mul_nonneg hw hcprod_nn, ?_, ?_⟩
    · simp only [Summand.toPoly_def, hsplit, map_mul]; ring
    · exact (Finset.coe_subset.mpr (Finset.filter_subset _ _)).trans hfac
    · refine le_trans ?_ hdeg
      simp only [Summand.degree_def]
      exact Nat.add_le_add_left
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
    · intro f hf
      have hne := (Finset.mem_filter.mp hf).2
      omega
  have hlist : ∀ L : List (Summand V R),
      (∀ t ∈ L, ↑t.factors ⊆ I ∧ 0 ≤ t.weight ∧ t.degree ≤ d) →
      ∃ L' : List (Summand V R),
        (L'.map Summand.toPoly).sum = (L.map Summand.toPoly).sum ∧
        (∀ t ∈ L', ↑t.factors ⊆ I ∧ 0 ≤ t.weight ∧ t.degree ≤ d ∧
          ∀ f ∈ t.factors, 1 ≤ f.totalDegree) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], rfl, by simp⟩
    | cons t L ih =>
      intro hL
      obtain ⟨t', ht'eq, ht'fac, ht'w, ht'deg, ht'pos⟩ :=
        hsingle t (hL t List.mem_cons_self).1 (hL t List.mem_cons_self).2.1
          (hL t List.mem_cons_self).2.2
      obtain ⟨L', hL'eq, hL'prop⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
      refine ⟨t' :: L', by simp only [List.map_cons, List.sum_cons, ht'eq, hL'eq], ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      exacts [⟨ht'fac, ht'w, ht'deg, ht'pos⟩, hL'prop s hs']
  exact hlist r.summands fun t ht => ⟨r.factors_subset t ht, r.weight_nonneg t ht, r.degree_le t ht⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Telescoping product lift for the hit branch (`X v = 0`): for any finite set of affine
polynomials `f` (`f.totalDegree ≤ 1`), `(1 - X v)^2 * (∏ f ∈ T, restrictPoly v false f)` equals
`(1 - X v)^2 * (∏ f ∈ T, f)` plus `(Q * (X v ^ 2 - X v))` of total degree `≤ #T + 2`. -/
private lemma exists_hit_prod_diff [DecidableEq V] {T : Finset (MvPolynomial V R)}
    (hT : ∀ f ∈ T, f.totalDegree ≤ 1) (v : V) :
    ∃ Q : MvPolynomial V R,
      (Q * (X v ^ 2 - X v)).totalDegree ≤ #T + 2 ∧
      (1 - X v) ^ 2 * (∏ f ∈ T, restrictPoly v false f) =
        (1 - X v) ^ 2 * (∏ f ∈ T, f) + Q * (X v ^ 2 - X v) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | insert f T hfT ih =>
    obtain ⟨Q', hQ'deg, hQ'eq⟩ := ih fun g hg => hT g (Finset.mem_insert_of_mem hg)
    have hf1 : f.totalDegree ≤ 1 := hT f (Finset.mem_insert_self f T)
    have hsub := affine_sub_restrict_false hf1 v
    set a := f.coeff (Finsupp.single v 1)
    have hstep : (1 - X v) ^ 2 * restrictPoly v false f =
        (1 - X v) ^ 2 * f + (C a * (1 - X v)) * (X v ^ 2 - X v) := by
      linear_combination -(1 - X v) ^ 2 * hsub
    have hcard : #(insert f T) = #T + 1 := Finset.card_insert_of_notMem hfT
    let Q := f * Q' + C a * (1 - X v) * (∏ g ∈ T, restrictPoly v false g)
    refine ⟨Q, ?_, ?_⟩
    · have hprod_deg : (∏ g ∈ T, restrictPoly v false g).totalDegree ≤ #T :=
        (totalDegree_finsetProd_le_card_mul fun g hg =>
          (totalDegree_restrictPoly_le v false g).trans
            (hT g (Finset.mem_insert_of_mem hg))).trans_eq (mul_one _)
      have hrew : Q * (X v ^ 2 - X v) =
          f * (Q' * (X v ^ 2 - X v)) +
            C a * (1 - X v) * (∏ g ∈ T, restrictPoly v false g) * (X v ^ 2 - X v) := by
        dsimp only [Q]
        ring
      rw [hrew, hcard]
      total_degree [hf1, hQ'deg, hprod_deg]
    · rw [Finset.prod_insert hfT, Finset.prod_insert hfT]
      dsimp only [Q]
      linear_combination (∏ g ∈ T, restrictPoly v false g) * hstep + f * hQ'eq

omit [IsStrictOrderedRing R] in
/-- Lifting a factor set `F` of positive-degree restricted polynomials along preimages `liftF`
preserves injectivity, degree-sum bounds, and the restricted product. -/
private lemma lift_factors_spec [DecidableEq V] {I : Set (MvPolynomial V R)} {v : V} {γ : Bool}
    {F : Finset (MvPolynomial V R)} {liftF : MvPolynomial V R → MvPolynomial V R}
    (hlift : ∀ g ∈ F, liftF g ∈ I ∧ (liftF g).totalDegree ≤ 1 ∧ restrictPoly v γ (liftF g) = g)
    (hpos : ∀ g ∈ F, 1 ≤ g.totalDegree) :
    ((F.image liftF : Finset (MvPolynomial V R)) : Set (MvPolynomial V R)) ⊆ I ∧
    (∀ f ∈ F.image liftF, f.totalDegree ≤ 1) ∧
    #(F.image liftF) = #F ∧
    #F ≤ ∑ g ∈ F, g.totalDegree ∧
    ∑ f ∈ F.image liftF, f.totalDegree ≤ ∑ g ∈ F, g.totalDegree ∧
    ∏ f ∈ F.image liftF, restrictPoly v γ f = ∏ g ∈ F, g := by
  classical
  have hinj : Set.InjOn liftF (F : Set (MvPolynomial V R)) := fun g₁ hg₁ g₂ hg₂ heq => by
    rw [← (hlift g₁ hg₁).2.2, ← (hlift g₂ hg₂).2.2, heq]
  have hT_deg1 : ∀ f ∈ F.image liftF, f.totalDegree ≤ 1 := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact (hlift g hg).2.1
  have hT_card : #(F.image liftF) = #F := Finset.card_image_of_injOn hinj
  have hsum_deg_ge : #F ≤ ∑ g ∈ F, g.totalDegree := by
    calc #F = ∑ _ ∈ F, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ g ∈ F, g.totalDegree := Finset.sum_le_sum hpos
  refine ⟨fun f hf => ?_, hT_deg1, hT_card, hsum_deg_ge, ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    exact (hlift g hg).1
  · calc ∑ f ∈ F.image liftF, f.totalDegree ≤ ∑ _ ∈ F.image liftF, 1 := Finset.sum_le_sum hT_deg1
      _ = #(F.image liftF) := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ = #F := hT_card
      _ ≤ ∑ g ∈ F, g.totalDegree := hsum_deg_ge
  · rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun g hg => (hlift g hg).2.2

/-- **Hit branch (`X v = 0`)**: from a degree-`(2 * r - 1)` refutation at `X v = 0` (`r ≥ 1`),
derive `-(1 - X v)` in the degree-`(2 * r + 1)` cone of
`(I₀ ∪ boxIneqsOn S R, boolAxiomsOn S R)`. -/
private lemma coneDeriv_neg_one_sub_X_of_restrict_false
    [DecidableEq V] {I₀ : Set (MvPolynomial V R)} {S : Finset V}
    {v : V} (hv : v ∈ S) {r : ℕ} (hr : 1 ≤ r)
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1)
    (href : RefutableInDegree ((restrictPoly v false '' I₀) ∪ boxIneqsOn (S.erase v) R)
      (boolAxiomsOn (S.erase v) R) (2 * r - 1)) :
    ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1) (-(1 - X v)) := by
  classical
  let I := I₀ ∪ boxIneqsOn S R
  let E := boolAxiomsOn S R
  let I' := (restrictPoly v false '' I₀) ∪ boxIneqsOn (S.erase v) R
  by_cases hneg : ∃ f ∈ I₀, (restrictPoly v false f).totalDegree = 0 ∧
      (restrictPoly v false f).coeff 0 < 0
  · obtain ⟨f, hfI₀, hf0, hfneg⟩ := hneg
    set c₀ := (restrictPoly v false f).coeff 0
    have hα_pos : 0 < -c₀ := by linarith
    have hfr_eq : restrictPoly v false f = C c₀ := totalDegree_eq_zero_iff_eq_C.mp hf0
    have hsub := affine_sub_restrict_false (hI₀ f hfI₀) v
    rw [hfr_eq] at hsub
    set a := f.coeff (Finsupp.single v 1)
    have hcomb : C (-c₀)⁻¹ * (1 - X v) * f + C (a * (-c₀)⁻¹) * (X v ^ 2 - X v) = -(1 - X v) := by
      have hinv : (C (-c₀)⁻¹ : MvPolynomial V R) * C c₀ = -1 := by
        rw [← map_mul, show (-c₀)⁻¹ * c₀ = -((-c₀)⁻¹ * (-c₀)) by ring,
          inv_mul_cancel₀ hα_pos.ne', map_neg, map_one]
      have hmul_a : (C (a * (-c₀)⁻¹) : MvPolynomial V R) = C (-c₀)⁻¹ * C a := by
        rw [← map_mul, mul_comm]
      rw [hmul_a]
      linear_combination (C (-c₀)⁻¹ * (1 - X v)) * hsub + (1 - X v) * hinv
    have hfac_sub : ↑({1 - X v, f} : Finset (MvPolynomial V R)) ⊆ I := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨v, hv, Or.inr rfl⟩
      · exact Or.inl hfI₀
    by_cases hfeq : f = 1 - X v
    · exfalso
      dsimp only [c₀] at hfneg
      rw [hfeq, map_sub, map_one, restrictPoly_X_eq] at hfneg
      simp at hfneg
      linarith [zero_lt_one (α := R)]
    · have ht_cone : ConeDeriv I E (2 * r + 1) (C (-c₀)⁻¹ * (1 - X v) * f) := by
        have ht_poly : (⟨{1 - X v, f}, (-c₀)⁻¹, 1⟩ : Summand V R).toPoly =
            C (-c₀)⁻¹ * (1 - X v) * f := by
          simp only [Summand.toPoly_def, one_pow, mul_one, Finset.prod_pair (Ne.symm hfeq)]
          ring
        rw [← ht_poly]
        refine ConeDeriv.of_summand ⟨{1 - X v, f}, (-c₀)⁻¹, 1⟩ hfac_sub
          (inv_nonneg.mpr hα_pos.le) ?_
        simp only [Summand.degree_def, totalDegree_one, mul_zero, zero_add,
          Finset.sum_pair (Ne.symm hfeq)]
        have h1 := totalDegree_one_sub_X_le (R := R) v
        have h2 := hI₀ f hfI₀
        omega
      have heq_cone : ConeDeriv I E (2 * r + 1) (C (a * (-c₀)⁻¹) * (X v ^ 2 - X v)) := by
        simpa only [List.map_singleton, List.sum_singleton] using
          ConeDeriv.of_eqTerms (I := I) (L := [(C (a * (-c₀)⁻¹), X v ^ 2 - X v)]) fun q hq => by
            simp only [List.mem_singleton] at hq
            subst hq
            refine ⟨⟨v, hv, rfl⟩, by dsimp only; total_degree⟩
      rw [← hcomb]
      exact ht_cone.add heq_cone
  · push Not at hneg
    have hI'_nn : ∀ g ∈ I', g.totalDegree = 0 → 0 ≤ g.coeff 0 :=
      restrictedIneqs_const_nonneg hneg
    obtain ⟨ref⟩ := refutableInDegree_iff.1 href
    obtain ⟨sums', hsums'_eq, hsums'_prop⟩ := filter_nonconst_summands ref hI'_nn
    have hpre : ∀ g : MvPolynomial V R, g ∈ I' →
        ∃ f ∈ I, f.totalDegree ≤ 1 ∧ restrictPoly v false f = g := fun g hg => by
      obtain ⟨f, hf, hrf⟩ := restrictedIneqs_exists_preimage g hg
      exact ⟨f, hf, hf.elim (hI₀ f) totalDegree_boxIneqsOn_le, hrf⟩
    let liftF (g : MvPolynomial V R) : MvPolynomial V R :=
      if hg : g ∈ I' then Classical.choose (hpre g hg) else 0
    have hlift_spec {g : MvPolynomial V R} (hg : g ∈ I') :
        liftF g ∈ I ∧ (liftF g).totalDegree ≤ 1 ∧ restrictPoly v false (liftF g) = g := by
      simp only [liftF, hg, ↓reduceDIte]
      exact Classical.choose_spec (hpre g hg)
    have heq_cone : ConeDeriv I E (2 * r + 1)
        ((1 - X v) ^ 2 * (ref.eqTerms.map fun p => p.1 * p.2).sum) := by
      rw [← map_scale_eqTerms ((1 - X v) ^ 2) ref.eqTerms]
      refine ConeDeriv.of_eqTerms fun q hq => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨u, hu, hpu⟩ := ref.eqTerm_mem p hp
      refine ⟨⟨u, Finset.mem_of_mem_erase hu, hpu⟩, ?_⟩
      dsimp only
      rw [mul_assoc]
      total_degree [ref.totalDegree_eqTerm_le p hp]
    have hsum_cone : ConeDeriv I E (2 * r + 1)
        ((1 - X v) ^ 2 * (sums'.map Summand.toPoly).sum) := by
      have hmul_sum : ∀ L : List (Summand V R),
          (1 - X v) ^ 2 * (L.map Summand.toPoly).sum =
            (L.map fun t => (1 - X v) ^ 2 * t.toPoly).sum := fun L => by
        induction L with
        | nil => simp
        | cons t L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
      rw [hmul_sum sums']
      refine ConeDeriv.list_sum fun p hp => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hfac, hw, hdeg, hpos⟩ := hsums'_prop t ht
      let T : Finset (MvPolynomial V R) := t.factors.image liftF
      obtain ⟨hT_sub, hT_deg1, hT_card, hsum_deg_ge, hT_sum_deg, hprod_eq⟩ :=
        lift_factors_spec (liftF := liftF) (fun g hg => hlift_spec (hfac hg)) hpos
      obtain ⟨Q, hQdeg, hQeq⟩ := exists_hit_prod_diff hT_deg1 v
      rw [hprod_eq] at hQeq
      let t_new : Summand V R := ⟨T, t.weight, (1 - X v) * t.base⟩
      have ht_new_cone : ConeDeriv I E (2 * r + 1) t_new.toPoly := by
        refine ConeDeriv.of_summand t_new hT_sub hw ?_
        simp only [t_new, T, Summand.degree_def]
        have hb : ((1 - X v) * t.base).totalDegree ≤ t.base.totalDegree + 1 := by total_degree
        simp only [Summand.degree_def] at hdeg
        omega
      have hQ_cone : ConeDeriv I E (2 * r + 1)
          ((C t.weight * t.base ^ 2 * Q) * (X v ^ 2 - X v)) := by
        simpa only [List.map_singleton, List.sum_singleton] using
          ConeDeriv.of_eqTerms (I := I)
            (L := [(C t.weight * t.base ^ 2 * Q, X v ^ 2 - X v)]) fun q hq => by
              simp only [List.mem_singleton] at hq
              subst hq
              refine ⟨⟨v, hv, rfl⟩, ?_⟩
              dsimp only
              rw [mul_assoc, mul_assoc]
              simp only [Summand.degree_def] at hdeg
              total_degree [hQdeg, hT_card, hsum_deg_ge, hdeg]
      have hident : (1 - X v) ^ 2 * t.toPoly =
          t_new.toPoly + (C t.weight * t.base ^ 2 * Q) * (X v ^ 2 - X v) := by
        simp only [Summand.toPoly_def, t_new]
        linear_combination (C t.weight * t.base ^ 2) * hQeq
      rw [hident]
      exact ht_new_cone.add hQ_cone
    have hfix : ConeDeriv I E (2 * r + 1) (X v ^ 2 - X v) := by
      simpa only [List.map_singleton, List.sum_singleton, one_mul] using
        ConeDeriv.of_eqTerms (I := I) (L := [(1, X v ^ 2 - X v)]) fun q hq => by
          simp only [List.mem_singleton] at hq
          subst hq
          refine ⟨⟨v, hv, rfl⟩, by dsimp only; total_degree⟩
    have hall := (heq_cone.add hsum_cone).add hfix
    have hfin : (1 - X v) ^ 2 * (ref.eqTerms.map fun p => p.1 * p.2).sum +
        (1 - X v) ^ 2 * (sums'.map Summand.toPoly).sum + (X v ^ 2 - X v) = -(1 - X v) := by
      rw [← mul_add, hsums'_eq, ref.eq]
      ring
    rwa [hfin] at hall

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Telescoping product difference for the unhit branch (`X v = 1`): for any finite set of affine
polynomials `f` (`f.totalDegree ≤ 1` and `f.vars ⊆ S`),
`(∏ f ∈ T, f) - (∏ f ∈ T, restrictPoly v true f) = (1 - X v) * Q` with `Q.vars ⊆ S` and
`Q.totalDegree + 1 ≤ #T` (for `T.Nonempty`, or `Q = 0` for `T = ∅`). -/
private lemma exists_unhit_prod_diff [DecidableEq V] {S : Finset V}
    {T : Finset (MvPolynomial V R)} (hT : ∀ f ∈ T, f.totalDegree ≤ 1 ∧ f.vars ⊆ S) (v : V) :
    ∃ Q : MvPolynomial V R,
      Q.vars ⊆ S ∧
      (T = ∅ → Q = 0) ∧
      (T.Nonempty → Q.totalDegree + 1 ≤ #T) ∧
      (∏ f ∈ T, f) - (∏ f ∈ T, restrictPoly v true f) = (1 - X v) * Q := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp [vars_0], fun _ => rfl,
      fun h => absurd h Finset.not_nonempty_empty, by simp⟩
  | insert f T hfT ih =>
    obtain ⟨Q', hQ'S, hQ'emp, hQ'ne, hQ'eq⟩ := ih fun g hg => hT g (Finset.mem_insert_of_mem hg)
    have hf1 := (hT f (Finset.mem_insert_self f T)).1
    have hfS := (hT f (Finset.mem_insert_self f T)).2
    have hsub := affine_sub_restrict_true hf1 v
    set a := f.coeff (Finsupp.single v 1)
    let Q := -C a * (∏ g ∈ T, g) + restrictPoly v true f * Q'
    have hQS : Q.vars ⊆ S := by
      refine (vars_add_subset _ _).trans (Finset.union_subset ?_ ?_)
      · refine (vars_mul _ _).trans (Finset.union_subset (by simp [vars_neg, vars_C]) ?_)
        exact (vars_prod _).trans (Finset.biUnion_subset.2 fun g hg =>
          (hT g (Finset.mem_insert_of_mem hg)).2)
      · refine (vars_mul _ _).trans (Finset.union_subset ?_ hQ'S)
        exact (vars_restrictPoly_subset v true f).trans
          ((Finset.erase_subset v _).trans hfS)
    have hcard : #(insert f T) = #T + 1 := Finset.card_insert_of_notMem hfT
    have hQdeg : Q.totalDegree + 1 ≤ #(insert f T) := by
      have hprod_deg : (∏ g ∈ T, g).totalDegree ≤ #T :=
        (totalDegree_finsetProd_le_card_mul fun g hg =>
          (hT g (Finset.mem_insert_of_mem hg)).1).trans_eq (mul_one _)
      have hd2 : (restrictPoly v true f * Q').totalDegree ≤ #T := by
        rcases T.eq_empty_or_nonempty with rfl | hTne
        · rw [hQ'emp rfl, mul_zero, totalDegree_zero]
          exact Nat.zero_le _
        · have h1 := (totalDegree_restrictPoly_le v true f).trans hf1
          have h2 := hQ'ne hTne
          total_degree [h1, h2]
      have hQle : Q.totalDegree ≤ #T := by
        dsimp only [Q]
        total_degree [hprod_deg, hd2]
      omega
    refine ⟨Q, hQS, fun h => absurd h ((Finset.insert_nonempty f T).ne_empty), fun _ => hQdeg, ?_⟩
    rw [Finset.prod_insert hfT, Finset.prod_insert hfT]
    dsimp only [Q]
    linear_combination (∏ g ∈ T, g) * hsub + restrictPoly v true f * hQ'eq

/-- **Unhit branch (`X v = 1`, ZERO degree loss!)**: from a degree-`(2 * r + 1)` refutation at
`X v = 1` (`r ≥ 1`), derive `-1 + C M * (1 - X v)` (for some `M ≥ 0`) in the degree-`(2 * r + 1)`
cone of `(I₀ ∪ boxIneqsOn S R, boolAxiomsOn S R)`. -/
private lemma coneDeriv_neg_one_add_mul_of_restrict_true
    [DecidableEq V] {I₀ : Set (MvPolynomial V R)} {S : Finset V}
    {v : V} (hv : v ∈ S) {r : ℕ} (hr : 1 ≤ r)
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ S)
    (href : RefutableInDegree ((restrictPoly v true '' I₀) ∪ boxIneqsOn (S.erase v) R)
      (boolAxiomsOn (S.erase v) R) (2 * r + 1)) :
    ∃ M : R, 0 ≤ M ∧
      ConeDeriv (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1)
        (-1 + C M * (1 - X v)) := by
  classical
  let I := I₀ ∪ boxIneqsOn S R
  let E := boolAxiomsOn S R
  let I' := (restrictPoly v true '' I₀) ∪ boxIneqsOn (S.erase v) R
  by_cases hneg : ∃ f ∈ I₀, (restrictPoly v true f).totalDegree = 0 ∧
      (restrictPoly v true f).coeff 0 < 0
  · obtain ⟨f, hfI₀, hf0, hfneg⟩ := hneg
    set c₀ := (restrictPoly v true f).coeff 0
    have hα_pos : 0 < -c₀ := by linarith
    have hsub := affine_sub_restrict_true (hI₀ f hfI₀).1 v
    rw [totalDegree_eq_zero_iff_eq_C.mp hf0] at hsub
    set a := f.coeff (Finsupp.single v 1)
    have hinv : (C (-c₀)⁻¹ : MvPolynomial V R) * C c₀ = -1 := by
      rw [← map_mul, show (-c₀)⁻¹ * c₀ = -((-c₀)⁻¹ * (-c₀)) by ring,
        inv_mul_cancel₀ hα_pos.ne', map_neg, map_one]
    have hsing {g : MvPolynomial V R} {w : R} (hg : g ∈ I) (hgdeg : g.totalDegree ≤ 1)
        (hw : 0 ≤ w) : ConeDeriv I E (2 * r + 1) (C w * g) := by
      have hpoly : (⟨{g}, w, 1⟩ : Summand V R).toPoly = C w * g := by
        simp only [Summand.toPoly_def, one_pow, mul_one, Finset.prod_singleton]
      rw [← hpoly]
      exact ConeDeriv.of_summand ⟨{g}, w, 1⟩ (by simpa using hg) hw
        (by simp only [Summand.degree_def, totalDegree_one, mul_zero, zero_add,
          Finset.sum_singleton]; omega)
    have ht_f := hsing (Or.inl hfI₀) (hI₀ f hfI₀).1 (inv_nonneg.mpr hα_pos.le)
    by_cases ha : 0 ≤ a
    · refine ⟨0, le_rfl, ?_⟩
      have ht_box := hsing (Or.inr ⟨v, hv, Or.inr rfl⟩) (totalDegree_one_sub_X_le v)
        (mul_nonneg ha (inv_nonneg.mpr hα_pos.le))
      have hcomb : C (-c₀)⁻¹ * f + C (a * (-c₀)⁻¹) * (1 - X v) = -1 + C 0 * (1 - X v) := by
        rw [show (C (a * (-c₀)⁻¹) : MvPolynomial V R) = C (-c₀)⁻¹ * C a by
          rw [← map_mul, mul_comm], map_zero, zero_mul, add_zero]
        linear_combination C (-c₀)⁻¹ * hsub + hinv
      rw [← hcomb]
      exact ht_f.add ht_box
    · refine ⟨-a * (-c₀)⁻¹, mul_nonneg (by linarith) (inv_nonneg.mpr hα_pos.le), ?_⟩
      have hcomb : C (-c₀)⁻¹ * f = -1 + C (-a * (-c₀)⁻¹) * (1 - X v) := by
        rw [show (-a * (-c₀)⁻¹ : R) = -((-c₀)⁻¹ * a) by ring, map_neg, map_mul]
        linear_combination C (-c₀)⁻¹ * hsub + hinv
      rwa [← hcomb]
  · push Not at hneg
    obtain ⟨ref⟩ := refutableInDegree_iff.1 href
    obtain ⟨sums', hsums'_eq, hsums'_prop⟩ :=
      filter_nonconst_summands ref (restrictedIneqs_const_nonneg hneg)
    have hpre : ∀ g : MvPolynomial V R, g ∈ I' →
        ∃ f ∈ I, f.totalDegree ≤ 1 ∧ f.vars ⊆ S ∧ restrictPoly v true f = g := fun g hg => by
      obtain ⟨f, hf, hrf⟩ := restrictedIneqs_exists_preimage g hg
      exact ⟨f, hf, hf.elim (fun h => (hI₀ f h).1) totalDegree_boxIneqsOn_le,
        hf.elim (fun h => (hI₀ f h).2) vars_subset_of_mem_boxIneqsOn, hrf⟩
    let liftF (g : MvPolynomial V R) : MvPolynomial V R :=
      if hg : g ∈ I' then Classical.choose (hpre g hg) else 0
    have hlift_spec {g : MvPolynomial V R} (hg : g ∈ I') :
        liftF g ∈ I ∧ (liftF g).totalDegree ≤ 1 ∧ (liftF g).vars ⊆ S ∧
          restrictPoly v true (liftF g) = g := by
      simp only [liftF, hg, ↓reduceDIte]
      exact Classical.choose_spec (hpre g hg)
    let projS : MvPolynomial V R →ₐ[R] MvPolynomial V R :=
      MvPolynomial.aeval fun u => if u ∈ S then X u else 0
    have hproj_deg (p : MvPolynomial V R) : (projS p).totalDegree ≤ p.totalDegree :=
      totalDegree_aeval_le (fun u => by split_ifs <;> total_degree) p
    have hproj_supp (p : MvPolynomial V R) : (projS p).vars ⊆ S := by
      refine (vars_aeval _ p).trans (Finset.biUnion_subset.2 fun u _ => ?_)
      split_ifs with hu
      · exact (vars_X_subset u).trans (Finset.singleton_subset_iff.mpr hu)
      · simp [vars_0]
    have hproj_eq_of_supp {p : MvPolynomial V R} (hp : p.vars ⊆ S) : projS p = p :=
      aeval_ite_mem_eq_self p (Finset.coe_subset.mpr hp)
    have hbool_supp {g : MvPolynomial V R} (hg : g ∈ boolAxiomsOn (S.erase v) R) :
        g ∈ E ∧ g.vars ⊆ S := by
      obtain ⟨u, hu, rfl⟩ := hg
      have huS := Finset.mem_of_mem_erase hu
      refine ⟨⟨u, huS, rfl⟩, (vars_sub_subset (p := X u ^ 2) (q := X u)).trans
        (Finset.union_subset ((vars_pow _ _).trans ((vars_X_subset u).trans
          (Finset.singleton_subset_iff.mpr huS)))
          ((vars_X_subset u).trans (Finset.singleton_subset_iff.mpr huS)))⟩
    have hproj_eqTerms : ConeDeriv I E (2 * r + 1)
        (projS (ref.eqTerms.map fun p => p.1 * p.2).sum) := by
      have hrew : projS (ref.eqTerms.map fun p => p.1 * p.2).sum =
          ((ref.eqTerms.map fun p => (projS p.1, p.2)).map fun q => q.1 * q.2).sum := by
        rw [map_list_sum, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply, map_mul,
          hproj_eq_of_supp (hbool_supp (ref.eqTerm_mem p hp)).2]
      rw [hrew]
      refine ConeDeriv.of_eqTerms fun q hq => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨hpE, hpS⟩ := hbool_supp (ref.eqTerm_mem p hp)
      refine ⟨hpE, ?_⟩
      dsimp only
      rw [← hproj_eq_of_supp hpS, ← map_mul]
      exact (hproj_deg _).trans (ref.totalDegree_eqTerm_le p hp)
    have hsum_lift : ∀ L : List (Summand V R),
        (∀ t ∈ L, ↑t.factors ⊆ I' ∧ 0 ≤ t.weight ∧ t.degree ≤ 2 * r + 1 ∧
          ∀ g ∈ t.factors, 1 ≤ g.totalDegree) →
        ∃ M : R, 0 ≤ M ∧
          ConeDeriv I E (2 * r + 1) (projS (L.map Summand.toPoly).sum + C M * (1 - X v)) := by
      intro L
      induction L with
      | nil =>
        intro _
        refine ⟨0, le_rfl, ?_⟩
        simp only [List.map_nil, List.sum_nil, map_zero, zero_mul, add_zero]
        exact ConeDeriv.zero I E _
      | cons t L ih =>
        intro hL
        obtain ⟨hfac, hw, hdeg, hpos⟩ := hL t List.mem_cons_self
        obtain ⟨M_rest, hM_rest, hc_rest⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
        let T : Finset (MvPolynomial V R) := t.factors.image liftF
        obtain ⟨hT_sub, hT_deg1, hT_card, hsum_deg_ge, hT_sum_deg, hprod_eq⟩ :=
          lift_factors_spec (liftF := liftF) (fun g hg =>
            ⟨(hlift_spec (hfac hg)).1, (hlift_spec (hfac hg)).2.1,
              (hlift_spec (hfac hg)).2.2.2⟩) hpos
        have hT_prop : ∀ f ∈ T, f.totalDegree ≤ 1 ∧ f.vars ⊆ S := fun f hf => by
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
          exact ⟨(hlift_spec (hfac hg)).2.1, (hlift_spec (hfac hg)).2.2.1⟩
        have hproj_prod : projS (∏ g ∈ t.factors, g) = ∏ g ∈ t.factors, g := by
          refine hproj_eq_of_supp ((vars_prod _).trans (Finset.biUnion_subset.2 fun g hg => ?_))
          rw [← (hlift_spec (hfac hg)).2.2.2]
          exact (vars_restrictPoly_subset v true _).trans
            ((Finset.erase_subset v _).trans (hlift_spec (hfac hg)).2.2.1)
        obtain ⟨Q, hQS, hQemp, hQne, hQeq⟩ := exists_unhit_prod_diff hT_prop v
        rw [hprod_eq] at hQeq
        let s' := projS t.base
        have hs'_deg : s'.totalDegree ≤ t.base.totalDegree := hproj_deg t.base
        let t_new : Summand V R := ⟨T, t.weight, s'⟩
        have ht_new_cone : ConeDeriv I E (2 * r + 1) t_new.toPoly :=
          ConeDeriv.of_summand t_new hT_sub hw
            (by simp only [t_new, T, Summand.degree_def] at hdeg ⊢; omega)
        let P_err : MvPolynomial V R := C t.weight * s' ^ 2 * Q
        have hP_supp : P_err.vars ⊆ S :=
          (vars_mul _ _).trans (Finset.union_subset
            ((vars_mul _ _).trans (Finset.union_subset (by simp [vars_C])
              ((vars_pow _ _).trans (hproj_supp t.base)))) hQS)
        have hP_deg : P_err.totalDegree ≤ 2 * r := by
          rcases T.eq_empty_or_nonempty with hTemp | hTne
          · simp only [P_err, hQemp hTemp, mul_zero, totalDegree_zero, Nat.zero_le]
          · have hQ1 := hQne hTne
            simp only [Summand.degree_def] at hdeg
            dsimp only [T] at hQ1
            dsimp only [P_err]
            total_degree [hs'_deg, hQ1, hT_card, hsum_deg_ge, hdeg]
        obtain ⟨M_t, hM_t, hc_t⟩ := coneDeriv_mul_one_sub_X (I₀ := I₀) hv hP_supp hP_deg
        have hcomb_t : t_new.toPoly + (C M_t * (1 - X v) - (1 - X v) * P_err) =
            projS t.toPoly + C M_t * (1 - X v) := by
          have hproj_t : projS t.toPoly = C t.weight * s' ^ 2 * ∏ g ∈ t.factors, g := by
            simp only [Summand.toPoly_def, map_mul, map_pow, projS, aeval_C, algebraMap_eq, s']
            rw [hproj_prod]
          rw [hproj_t]
          simp only [t_new, Summand.toPoly_def, P_err]
          linear_combination (C t.weight * s' ^ 2) * hQeq
        refine ⟨M_t + M_rest, add_nonneg hM_t hM_rest, ?_⟩
        have htot : (projS t.toPoly + C M_t * (1 - X v)) +
            (projS (L.map Summand.toPoly).sum + C M_rest * (1 - X v)) =
            projS ((t :: L).map Summand.toPoly).sum + C (M_t + M_rest) * (1 - X v) := by
          simp only [List.map_cons, List.sum_cons, map_add]
          ring
        rw [← htot, ← hcomb_t]
        exact (ht_new_cone.add hc_t).add hc_rest
    obtain ⟨M, hM, hc_sums⟩ := hsum_lift sums' hsums'_prop
    refine ⟨M, hM, ?_⟩
    have hfin : projS (ref.eqTerms.map fun p => p.1 * p.2).sum +
        (projS (sums'.map Summand.toPoly).sum + C M * (1 - X v)) = -1 + C M * (1 - X v) := by
      have h1 : projS (ref.eqTerms.map fun p => p.1 * p.2).sum +
          projS (sums'.map Summand.toPoly).sum = -1 := by
        rw [← map_add, hsums'_eq, ref.eq, map_neg, map_one]
      linear_combination h1
    rw [← hfin]
    exact hproj_eqTerms.add hc_sums

/-- **Exact `(2 * r - 1, 2 * r + 1) ↦ 2 * r + 1` asymmetric Positivstellensatz degree lifting**
over every strictly ordered field `R` (zero Hahn–Banach!). -/
private theorem refutableInDegree_of_restrict_bool_odd
    [DecidableEq V] {I₀ : Set (MvPolynomial V R)} {S : Finset V}
    {v : V} (hv : v ∈ S) {r : ℕ} (hr : 1 ≤ r)
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ S)
    (h0 : RefutableInDegree ((restrictPoly v false '' I₀) ∪ boxIneqsOn (S.erase v) R)
      (boolAxiomsOn (S.erase v) R) (2 * r - 1))
    (h1 : RefutableInDegree ((restrictPoly v true '' I₀) ∪ boxIneqsOn (S.erase v) R)
      (boolAxiomsOn (S.erase v) R) (2 * r + 1)) :
    RefutableInDegree (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * r + 1) := by
  have hc0 := coneDeriv_neg_one_sub_X_of_restrict_false hv hr (fun f hf => (hI₀ f hf).1) h0
  obtain ⟨M, hM, hc1⟩ := coneDeriv_neg_one_add_mul_of_restrict_true hv hr hI₀ h1
  have hcomb := hc1.add (hc0.smul hM)
  have hid : (-1 + C M * (1 - X v)) + C M * -(1 - X v) = -1 := by ring
  rw [hid] at hcomb
  exact hcomb.refutableInDegree

/-! ### 5. Greedy hit-tree induction and the Atserias–Hakoniemi size–degree tradeoff -/

/-- Auxiliary list-factored summand used during the restriction induction so that distinct factors
restricting to the same polynomial never collide before base-case square extraction. -/
private structure ListSummand (V R : Type*) [CommRing R] where
  factors : List (MvPolynomial V R)
  weight : R
  base : MvPolynomial V R

private noncomputable def ListSummand.toPoly (t : ListSummand V R) : MvPolynomial V R :=
  C t.weight * t.base ^ 2 * t.factors.prod

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Factor any list product `L.prod` as `e ^ 2 * ∏ f ∈ T, f` with `T ⊆ L` and
`2 * e.totalDegree + ∑ f ∈ T, f.totalDegree ≤ (L.map totalDegree).sum`. -/
private lemma exists_sq_mul_finset_prod (L : List (MvPolynomial V R)) :
    ∃ (e : MvPolynomial V R) (T : Finset (MvPolynomial V R)),
      (∀ f ∈ T, f ∈ L) ∧
      L.prod = e ^ 2 * ∏ f ∈ T, f ∧
      2 * e.totalDegree + ∑ f ∈ T, f.totalDegree ≤ (L.map totalDegree).sum := by
  classical
  induction L with
  | nil => exact ⟨1, ∅, by simp, by simp, by simp⟩
  | cons f L ih =>
    obtain ⟨e, T, hTL, hprod, hdeg⟩ := ih
    by_cases hfT : f ∈ T
    · refine ⟨f * e, T.erase f,
        fun g hg => List.mem_cons_of_mem f (hTL g (Finset.mem_of_mem_erase hg)),
        ?_, ?_⟩
      · rw [List.prod_cons, hprod, ← Finset.mul_prod_erase _ _ hfT]
        ring
      · have hfe : (f * e).totalDegree ≤ f.totalDegree + e.totalDegree := totalDegree_mul f e
        have hsum_er : ∑ g ∈ T.erase f, g.totalDegree + f.totalDegree = ∑ g ∈ T, g.totalDegree :=
          Finset.sum_erase_add T totalDegree hfT
        simp only [List.map_cons, List.sum_cons]
        omega
    · refine ⟨e, insert f T, fun g hg => ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hg with rfl | hg'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem f (hTL g hg')
      · rw [List.prod_cons, hprod, Finset.prod_insert hfT]
        ring
      · rw [Finset.sum_insert hfT, List.map_cons, List.sum_cons]
        omega

omit [IsStrictOrderedRing R] in
/-- Base case: if every squared base has multilinear degree at most `b`, then we immediately
obtain a degree-`(2 * b + k)` `Psatz.Refutation`. -/
private lemma refutableInDegree_of_wideMonoms_empty [DecidableEq V]
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {k b : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.vars ⊆ S)
    {sums : List (ListSummand V R)}
    (hfac : ∀ t ∈ sums, ∀ f ∈ t.factors, f ∈ I₀ ∪ boxIneqsOn S R)
    (hw : ∀ t ∈ sums, 0 ≤ t.weight)
    (hsupp : ∀ t ∈ sums, t.base.vars ⊆ S)
    (hk : ∀ t ∈ sums, (t.factors.map totalDegree).sum ≤ k)
    (hml : mlPoly (sums.map ListSummand.toPoly).sum = -1)
    (hempty : wideMonoms b (sums.map ListSummand.base) = ∅) :
    RefutableInDegree (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R) (2 * b + k) := by
  classical
  have hbase_deg : ∀ t ∈ sums, (mlPoly t.base).totalDegree ≤ b := fun t ht => by
    rw [totalDegree_le_iff_degree]
    intro m hm
    by_contra hgt
    push Not at hgt
    have hmem : m ∈ wideMonoms b (sums.map ListSummand.base) :=
      mem_wideMonoms.mpr ⟨⟨t.base, List.mem_map_of_mem ht, hm⟩, hgt⟩
    simp only [hempty, notMem_empty] at hmem
  have hconv : ∀ L : List (ListSummand V R),
      (∀ t ∈ L, ∀ f ∈ t.factors, f ∈ I₀ ∪ boxIneqsOn S R) →
      (∀ t ∈ L, 0 ≤ t.weight) →
      (∀ t ∈ L, t.base.vars ⊆ S) →
      (∀ t ∈ L, (t.factors.map totalDegree).sum ≤ k) →
      (∀ t ∈ L, (mlPoly t.base).totalDegree ≤ b) →
      ∃ out : List (Summand V R),
        (∀ t ∈ out, ↑t.factors ⊆ I₀ ∪ boxIneqsOn S R ∧ 0 ≤ t.weight ∧ t.degree ≤ 2 * b + k ∧
          t.toPoly.vars ⊆ S) ∧
        mlPoly (out.map Summand.toPoly).sum = mlPoly (L.map ListSummand.toPoly).sum := by
    intro L
    induction L with
    | nil => intro _ _ _ _ _; exact ⟨[], by simp, rfl⟩
    | cons t L ih =>
      intro hfacL hwL hsuppL hkL hdegL
      obtain ⟨out, hout, hout_ml⟩ := ih
        (fun s hs => hfacL s (List.mem_cons_of_mem _ hs))
        (fun s hs => hwL s (List.mem_cons_of_mem _ hs))
        (fun s hs => hsuppL s (List.mem_cons_of_mem _ hs))
        (fun s hs => hkL s (List.mem_cons_of_mem _ hs))
        (fun s hs => hdegL s (List.mem_cons_of_mem _ hs))
      obtain ⟨e, T, hTL, hprod, hTdeg⟩ := exists_sq_mul_finset_prod t.factors
      let t' : Summand V R := ⟨T, t.weight, mlPoly t.base * e⟩
      have ht'_fac : ↑t'.factors ⊆ I₀ ∪ boxIneqsOn S R := fun f hf =>
        hfacL t List.mem_cons_self f (hTL f hf)
      have ht'_deg : t'.degree ≤ 2 * b + k := by
        simp only [t', Summand.degree_def]
        have hbe := totalDegree_mul (mlPoly t.base) e
        have hdb := hdegL t List.mem_cons_self
        have hkt := hkL t List.mem_cons_self
        omega
      have hfac_supp : ∀ f ∈ t.factors, f.vars ⊆ S := fun f hf =>
        (hfacL t List.mem_cons_self f hf).elim (hI₀ f) vars_subset_of_mem_boxIneqsOn
      have ht'_poly_eq : t'.toPoly = C t.weight * (mlPoly t.base) ^ 2 * t.factors.prod := by
        simp only [t', Summand.toPoly_def, hprod]
        ring
      have ht'_supp : t'.toPoly.vars ⊆ S := by
        rw [ht'_poly_eq]
        refine (vars_mul _ _).trans (Finset.union_subset
          ((vars_mul _ _).trans (Finset.union_subset (by simp [vars_C])
            ((vars_pow _ _).trans ((vars_mlPoly_subset _).trans
              (hsuppL t List.mem_cons_self))))) ?_)
        have hprod_vars : ∀ fs : List (MvPolynomial V R), (∀ f ∈ fs, f.vars ⊆ S) →
            fs.prod.vars ⊆ S := fun fs => by
          induction fs with
          | nil => intro _; simp [vars_one]
          | cons f fs ihf =>
            intro hfs
            rw [List.prod_cons]
            exact (vars_mul _ _).trans (Finset.union_subset (hfs f List.mem_cons_self)
              (ihf fun g hg => hfs g (List.mem_cons_of_mem _ hg)))
        exact hprod_vars t.factors hfac_supp
      have ht'_ml : mlPoly t'.toPoly = mlPoly t.toPoly := by
        rw [ht'_poly_eq, ListSummand.toPoly]
        exact mlPoly_mul_mlPoly_sq (C t.weight) t.base t.factors.prod
      refine ⟨t' :: out, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        exacts [⟨ht'_fac, hwL t List.mem_cons_self, ht'_deg, ht'_supp⟩, hout s hs']
      · simp only [List.map_cons, List.sum_cons, mlPoly_add, ht'_ml, hout_ml]
  obtain ⟨out, hout, hout_ml⟩ := hconv sums hfac hw hsupp hk hbase_deg
  let Δ : MvPolynomial V R := (out.map Summand.toPoly).sum + 1
  have hΔ_ml : mlPoly Δ = 0 := by
    simp only [Δ, mlPoly_add, hout_ml, hml, mlPoly_one, neg_add_cancel]
  have hΔ_supp : Δ.vars ⊆ S := by
    refine (vars_add_subset _ _).trans (Finset.union_subset ?_ (by simp [vars_one]))
    have hsum_vars : ∀ L : List (Summand V R), (∀ t ∈ L, t.toPoly.vars ⊆ S) →
        (L.map Summand.toPoly).sum.vars ⊆ S := fun L => by
      induction L with
      | nil => intro _; simp [vars_0]
      | cons t L ih =>
        intro hL
        rw [List.map_cons, List.sum_cons]
        exact (vars_add_subset _ _).trans (Finset.union_subset
          (hL t List.mem_cons_self) (ih fun s hs => hL s (List.mem_cons_of_mem _ hs)))
    exact hsum_vars out fun t ht => (hout t ht).2.2.2
  have hΔ_deg : Δ.totalDegree ≤ 2 * b + k := by
    have hsum_deg : ∀ L : List (Summand V R), (∀ t ∈ L, t.degree ≤ 2 * b + k) →
        (L.map Summand.toPoly).sum.totalDegree ≤ 2 * b + k := fun L => by
      induction L with
      | nil => intro _; simp
      | cons t L ih =>
        intro hL
        rw [List.map_cons, List.sum_cons]
        exact totalDegree_add_le
          (t.totalDegree_toPoly_le.trans (hL t List.mem_cons_self))
          (ih fun s hs => hL s (List.mem_cons_of_mem _ hs))
    have hsd := hsum_deg out fun t ht => (hout t ht).2.2.1
    dsimp only [Δ]
    total_degree [hsd]
  obtain ⟨L, hL, hLsum⟩ := exists_eqTerms_of_mlPoly_eq_zero hΔ_supp hΔ_ml
  refine refutableInDegree_iff.2 ⟨⟨L.map fun p => (-p.1, p.2), out, ?_, ?_, ?_,
    fun t ht => (hout t ht).1, fun t ht => (hout t ht).2.1, fun t ht => (hout t ht).2.2.1⟩⟩
  · have hneg : ((L.map fun p => (-p.1, p.2)).map fun p => p.1 * p.2).sum =
        -(L.map fun p => p.1 * p.2).sum := by
      simpa only [neg_one_mul] using map_scale_eqTerms (-1 : MvPolynomial V R) L
    rw [hneg, hLsum]
    dsimp only [Δ]
    ring
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hL q hq).1
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [neg_mul, totalDegree_neg]
    exact (hL q hq).2.trans hΔ_deg

/-- Restricting a list of `ListSummand`s by `X v := γ` (`false` = 0, `true` = 1). -/
private noncomputable def restrictSums [DecidableEq V] (v : V) (γ : Bool)
    (sums : List (ListSummand V R)) : List (ListSummand V R) :=
  let zeroBox : MvPolynomial V R := if γ then 1 - X v else X v
  let oneBox : MvPolynomial V R := if γ then X v else 1 - X v
  (sums.filter fun t => decide (zeroBox ∉ t.factors)).map fun t =>
    ⟨(t.factors.filter fun f => decide (f ≠ oneBox)).map (restrictPoly v γ),
      t.weight, restrictPoly v γ t.base⟩

omit [IsStrictOrderedRing R] in
private lemma restrictSums_spec [DecidableEq V]
    {I₀ : Set (MvPolynomial V R)} {S : Finset V} {v : V} {k : ℕ} (γ : Bool)
    {sums : List (ListSummand V R)}
    (hfac : ∀ t ∈ sums, ∀ f ∈ t.factors, f ∈ I₀ ∪ boxIneqsOn S R)
    (hw : ∀ t ∈ sums, 0 ≤ t.weight)
    (hsupp : ∀ t ∈ sums, t.base.vars ⊆ S)
    (hk : ∀ t ∈ sums, (t.factors.map totalDegree).sum ≤ k)
    (hml : mlPoly (sums.map ListSummand.toPoly).sum = -1) :
    let sums' := restrictSums v γ sums
    (∀ t ∈ sums', ∀ f ∈ t.factors, f ∈ (restrictPoly v γ '' I₀) ∪ boxIneqsOn (S.erase v) R) ∧
    (∀ t ∈ sums', 0 ≤ t.weight) ∧
    (∀ t ∈ sums', t.base.vars ⊆ S.erase v) ∧
    (∀ t ∈ sums', (t.factors.map totalDegree).sum ≤ k) ∧
    mlPoly (sums'.map ListSummand.toPoly).sum = -1 ∧
    (∀ t ∈ sums', ∃ s ∈ sums, t.base = restrictPoly v γ s.base) := by
  classical
  dsimp only
  let zeroBox : MvPolynomial V R := if γ then 1 - X v else X v
  let oneBox : MvPolynomial V R := if γ then X v else 1 - X v
  have hzeroBox : restrictPoly v γ zeroBox = 0 := by
    cases γ <;> simp [zeroBox, restrictPoly_X_eq]
  have honeBox : restrictPoly v γ oneBox = 1 := by
    cases γ <;> simp [oneBox, restrictPoly_X_eq]
  have hprod_filt (fs : List (MvPolynomial V R)) :
      ((fs.filter fun f => decide (f ≠ oneBox)).map (restrictPoly v γ)).prod =
        (fs.map (restrictPoly v γ)).prod := by
    induction fs with
    | nil => simp
    | cons f fs ihf =>
      rw [List.filter_cons, List.map_cons, List.prod_cons]
      by_cases hf1 : f = oneBox
      · subst hf1
        rw [decide_eq_false (not_not.mpr rfl), ite_eq_right Bool.false_ne_true,
          honeBox, one_mul, ihf]
      · rw [decide_eq_true hf1, ite_eq_left rfl, List.map_cons, List.prod_cons, ihf]
  have hsum_eq : ((restrictSums v γ sums).map ListSummand.toPoly).sum =
      restrictPoly v γ (sums.map ListSummand.toPoly).sum := by
    have haux : ∀ L : List (ListSummand V R),
        ((restrictSums v γ L).map ListSummand.toPoly).sum =
          restrictPoly v γ (L.map ListSummand.toPoly).sum := fun L => by
      induction L with
      | nil => simp only [restrictSums, List.filter_nil, List.map_nil, List.sum_nil, map_zero]
      | cons t L ih =>
        unfold restrictSums at ih ⊢
        dsimp only at ih ⊢
        rw [List.filter_cons, List.map_cons, List.sum_cons, map_add, ← ih]
        by_cases hz : zeroBox ∈ t.factors
        · simp only [zeroBox, decide_eq_false (not_not.mpr hz), Bool.false_eq_true, ↓reduceIte]
          have ht0 : restrictPoly v γ t.toPoly = 0 := by
            rw [ListSummand.toPoly, map_mul, map_list_prod,
              List.prod_eq_zero (List.mem_map.mpr ⟨zeroBox, hz, hzeroBox⟩), mul_zero]
          rw [ht0, zero_add]
        · simp only [zeroBox, decide_eq_true hz, ↓reduceIte, List.map_cons, List.sum_cons]
          congr 1
          simp only [ListSummand.toPoly, map_mul, map_pow, restrictPoly, aeval_C, algebraMap_eq]
          congr 1
          rw [map_list_prod]
          exact hprod_filt t.factors
    exact haux sums
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht g hg
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hs_mem := (List.mem_filter.mp hs).1
    have hs_nz : zeroBox ∉ s.factors := of_decide_eq_true (List.mem_filter.mp hs).2
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    have hf_mem := (List.mem_filter.mp hf).1
    have hf_ne1 : f ≠ oneBox := of_decide_eq_true (List.mem_filter.mp hf).2
    rcases hfac s hs_mem f hf_mem with hfI₀ | ⟨u, huS, rfl | rfl⟩
    · exact Or.inl ⟨f, hfI₀, rfl⟩
    · have huv : u ≠ v := by rintro rfl; cases γ <;> [exact hs_nz hf_mem; exact hf_ne1 rfl]
      exact Or.inr ⟨u, Finset.mem_erase.mpr ⟨huv, huS⟩, Or.inl (restrictPoly_X_ne huv γ)⟩
    · have huv : u ≠ v := by rintro rfl; cases γ <;> [exact hf_ne1 rfl; exact hs_nz hf_mem]
      exact Or.inr ⟨u, Finset.mem_erase.mpr ⟨huv, huS⟩,
        Or.inr (by rw [map_sub, map_one, restrictPoly_X_ne huv γ])⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact hw s (List.mem_filter.mp hs).1
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (vars_restrictPoly_subset v γ _).trans
      (Finset.erase_subset_erase v (hsupp s (List.mem_filter.mp hs).1))
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have h1 : (((s.factors.filter fun f => decide (f ≠ oneBox)).map (restrictPoly v γ)).map
        totalDegree).sum ≤
        ((s.factors.filter fun f => decide (f ≠ oneBox)).map totalDegree).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun f _ => totalDegree_restrictPoly_le v γ f
    have h2 : ((s.factors.filter fun f => decide (f ≠ oneBox)).map totalDegree).sum ≤
        (s.factors.map totalDegree).sum :=
      ((List.filter_sublist).map totalDegree).sum_le_sum (fun _ _ => Nat.zero_le _)
    exact (h1.trans h2).trans (hk s (List.mem_filter.mp hs).1)
  · rw [hsum_eq]
    cases γ
    · rw [mlPoly_restrictPoly_false, hml, map_neg, map_one]
    · rw [mlPoly_restrictPoly_true, hml, map_neg, map_one]
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact ⟨s, (List.mem_filter.mp hs).1, rfl⟩

/-- **Core Atserias–Hakoniemi hit-tree induction**: instantiates the shared
`wideMonoms_hitTree_induction` engine with asymmetric `(2 r - 1, 2 r + 1) ↦ 2 r + 1` degree
lifting. -/
private theorem refutableInDegree_of_wideMonoms_mul_pow_lt [DecidableEq V]
    {N₀ b k h : ℕ} {S : Finset V} {I₀ : Set (MvPolynomial V R)}
    {sums : List (ListSummand V R)}
    (hSN₀ : S.card ≤ N₀)
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ S)
    (hfac : ∀ t ∈ sums, ∀ f ∈ t.factors, f ∈ I₀ ∪ boxIneqsOn S R)
    (hw : ∀ t ∈ sums, 0 ≤ t.weight)
    (hsupp : ∀ t ∈ sums, t.base.vars ⊆ S)
    (hk : ∀ t ∈ sums, (t.factors.map totalDegree).sum ≤ k)
    (hml : mlPoly (sums.map ListSummand.toPoly).sum = -1)
    (hlt : (wideMonoms b (sums.map ListSummand.base)).card * (N₀ - b) ^ h < N₀ ^ h) :
    RefutableInDegree (I₀ ∪ boxIneqsOn S R) (boolAxiomsOn S R)
      (2 * (b + (k + 1) / 2 + h) + 1) := by
  let Valid (S' : Finset V) (x : Set (MvPolynomial V R) × List (ListSummand V R)) : Prop :=
    (∀ f ∈ x.1, f.totalDegree ≤ 1 ∧ f.vars ⊆ S') ∧
    (∀ t ∈ x.2, ∀ f ∈ t.factors, f ∈ x.1 ∪ boxIneqsOn S' R) ∧
    (∀ t ∈ x.2, 0 ≤ t.weight) ∧
    (∀ t ∈ x.2, t.base.vars ⊆ S') ∧
    (∀ t ∈ x.2, (t.factors.map totalDegree).sum ≤ k) ∧
    mlPoly (x.2.map ListSummand.toPoly).sum = -1
  refine wideMonoms_hitTree_induction (Valid := Valid)
    (polys := fun x => x.2.map ListSummand.base)
    (Goal := fun S' x h' => RefutableInDegree (x.1 ∪ boxIneqsOn S' R) (boolAxiomsOn S' R)
      (2 * (b + (k + 1) / 2 + h') + 1))
    (d := b) (N₀ := N₀) (h := h) (S := S) (x := (I₀, sums))
    (fun hx p hp => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact hx.2.2.2.1 t ht)
    (fun hx hempty =>
      (refutableInDegree_of_wideMonoms_empty (fun f hf => (hx.1 f hf).2)
        hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2 hempty).mono
        Set.Subset.rfl Set.Subset.rfl (by omega))
    (fun {S' x v h'} hx hvS => ?_) hSN₀ ⟨hI₀, hfac, hw, hsupp, hk, hml⟩ hlt
  have hbr (γ : Bool) : Valid (S'.erase v) (restrictPoly v γ '' x.1, restrictSums v γ x.2) ∧
      ∀ q ∈ (restrictSums v γ x.2).map ListSummand.base,
        ∃ p ∈ x.2.map ListSummand.base, q = restrictPoly v γ p := by
    obtain ⟨hf', hw', hs', hk', hml', hb'⟩ :=
      restrictSums_spec γ hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
    refine ⟨⟨?_, hf', hw', hs', hk', hml'⟩, fun q hq => ?_⟩
    · rintro g ⟨f, hf, rfl⟩
      exact ⟨(totalDegree_restrictPoly_le v γ f).trans (hx.1 f hf).1,
        (vars_restrictPoly_subset v γ f).trans (Finset.erase_subset_erase v (hx.1 f hf).2)⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      obtain ⟨s, hs, htb⟩ := hb' t ht
      exact ⟨s.base, List.mem_map_of_mem hs, htb⟩
  exact ⟨(restrictPoly v false '' x.1, restrictSums v false x.2),
    (restrictPoly v true '' x.1, restrictSums v true x.2),
    (hbr false).1, (hbr false).2, (hbr true).1, (hbr true).2, fun href0 href1 => by
      let r : ℕ := b + (k + 1) / 2 + (h' + 1)
      have hr1 : 1 ≤ r := by dsimp only [r]; omega
      have hdeg0 : 2 * (b + (k + 1) / 2 + h') + 1 = 2 * r - 1 := by dsimp only [r]; omega
      rw [hdeg0] at href0
      exact refutableInDegree_of_restrict_bool_odd hvS hr1 hx.1 href0 href1⟩

/-- In a `Psatz.Refutation I (booleanAxioms V R) d`, not all squared bases can vanish at `0`. -/
private lemma not_forall_eval_zero_base
    {I : Set (MvPolynomial V R)} {d : ℕ} (r : Refutation I (booleanAxioms V R) d)
    (hzero : ∀ t ∈ r.summands, eval (fun _ : V => (0 : R)) t.base = 0) : False := by
  have hev := congrArg (eval (fun _ : V => (0 : R))) r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg, map_one] at hev
  have heq0 : (r.eqTerms.map (eval (fun _ : V => (0 : R)) ∘ fun p => p.1 * p.2)).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun p hp => by
      obtain ⟨v, hv⟩ := mem_booleanAxioms.1 (r.eqTerm_mem p hp)
      simp only [Function.comp_apply, map_mul, ← hv, map_sub, map_pow, eval_X, zero_pow two_ne_zero,
        sub_self, mul_zero])
  have hsum0 : (r.summands.map (eval (fun _ : V => (0 : R)) ∘ Summand.toPoly)).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun t ht => by
      simp only [Function.comp_apply, Summand.toPoly_def, map_mul, map_pow, hzero t ht,
        zero_pow two_ne_zero, mul_zero, zero_mul])
  rw [heq0, hsum0, add_zero] at hev
  linarith [zero_lt_one (α := R)]

/-- Every `Psatz.Refutation I (booleanAxioms V R) d` over a nontrivial strictly ordered ring uses
at least `1` base monomial (since `X v ^ 2 - X v` vanishes at `0`). -/
private lemma one_le_monomialSize
    {I : Set (MvPolynomial V R)} {d : ℕ} (r : Refutation I (booleanAxioms V R) d) :
    1 ≤ r.monomialSize := by
  by_contra h0
  have hsz : r.monomialSize = 0 := by omega
  refine not_forall_eval_zero_base r fun t ht => ?_
  have hzero : ∀ L : List (Summand V R), (L.map fun s => s.base.support.card).sum = 0 →
      ∀ s ∈ L, s.base = 0 := by
    intro L
    induction L with
    | nil => intro _ _ hs; simp at hs
    | cons s L ih =>
      intro hsum u hu
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hsum
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact support_eq_empty.mp (Finset.card_eq_zero.mp hsum.1)
      · exact ih hsum.2 u hu'
  rw [hzero r.summands hsz t ht, map_zero]

omit [IsStrictOrderedRing R] in
/-- Converting a `Psatz.Refutation` over `booleanAxioms V R` into `ListSummand`s preserves the
multilinear normal form `-1`. -/
private lemma mlPoly_toListSummands_eq_neg_one
    {I₀ : Set (MvPolynomial V R)} {d₀ : ℕ}
    (r : Refutation (I₀ ∪ boxIneqs V R) (booleanAxioms V R) d₀) :
    mlPoly ((r.summands.map fun t =>
      (⟨t.factors.toList, t.weight, t.base⟩ : ListSummand V R)).map ListSummand.toPoly).sum =
      -1 := by
  have hsums_poly :
      ((r.summands.map fun t =>
        (⟨t.factors.toList, t.weight, t.base⟩ : ListSummand V R)).map ListSummand.toPoly).sum =
        (r.summands.map Summand.toPoly).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp_apply, ListSummand.toPoly, Summand.toPoly_def, Finset.prod_toList]
  have h1 := congrArg mlPoly r.eq
  rw [mlPoly_add, mlPoly_list_sum, mlPoly_neg, mlPoly_one] at h1
  have heq0 : ((r.eqTerms.map fun p => p.1 * p.2).map mlPoly).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨v, hv⟩ := mem_booleanAxioms.1 (r.eqTerm_mem p hp)
      rw [← hv, mlPoly_mul_boolAxiom])
  rw [heq0, zero_add] at h1
  rwa [hsums_poly]

omit [IsStrictOrderedRing R] in
/-- On an empty variable set (`|V| = 0`), every `k`-factor Positivstellensatz refutation collapses
directly to degree `k` (via multilinearization to constants). -/
private lemma refutableInDegree_k_of_card_zero [Fintype V]
    {I₀ : Set (MvPolynomial V R)} {k s : ℕ}
    (hs : RefutableInMonomialSize (I₀ ∪ boxIneqs V R) (booleanAxioms V R) k s)
    (hV0 : Fintype.card V = 0) :
    RefutableInDegree (I₀ ∪ boxIneqs V R) (booleanAxioms V R) k := by
  classical
  obtain ⟨d₀, r, hrk, _⟩ := hs
  have href := refutableInDegree_of_wideMonoms_empty (S := Finset.univ) (k := k) (b := 0)
    (fun _ _ => Finset.subset_univ _)
    (fun t ht f hf => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      rw [boxIneqsOn_univ]
      exact r.factors_subset t₀ ht₀ (Finset.mem_toList.mp hf))
    (fun t ht => by obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht; exact r.weight_nonneg t₀ ht₀)
    (fun _ _ => Finset.subset_univ _)
    (fun t ht => by
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      rw [Finset.sum_map_toList]
      exact hrk t₀ ht₀)
    (mlPoly_toListSummands_eq_neg_one r)
    (wideMonoms_eq_empty_of_card_le (S := Finset.univ) (fun _ _ => Finset.subset_univ _)
      (by simp [hV0]))
  simpa only [boxIneqsOn_univ, boolAxiomsOn_univ, mul_zero, zero_add] using href

/-- **Atserias–Hakoniemi size–degree tradeoff** [AtseriasHakoniemi2019]: over every strictly
ordered field `R` (including `ℚ` and `ℝ`), if a system of affine inequalities `I₀` together with
the Boolean box constraints `boxIneqs V R` and Boolean axioms `booleanAxioms V R` has a `k`-factor
Positivstellensatz refutation of monomial size `s`, then it has a Positivstellensatz refutation of
degree at most `k + 4 √(|V| log s) + 6`. -/
theorem exists_refutableInDegree_le_of_refutableInMonomialSize [Fintype V]
    {I₀ : Set (MvPolynomial V R)} {k s : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1)
    (hs : RefutableInMonomialSize (I₀ ∪ boxIneqs V R) (booleanAxioms V R) k s) :
    ∃ d : ℕ, RefutableInDegree (I₀ ∪ boxIneqs V R) (booleanAxioms V R) d ∧
      (d : ℝ) ≤ k + 4 * √((Fintype.card V : ℝ) * Real.log s) + 6 := by
  classical
  obtain ⟨d₀, r, hrk, hrs⟩ := hs
  have hs1 : 1 ≤ s := (one_le_monomialSize r).trans hrs
  let sums : List (ListSummand V R) := r.summands.map fun t => ⟨t.factors.toList, t.weight, t.base⟩
  have hI₀_supp : ∀ f ∈ I₀, f.totalDegree ≤ 1 ∧ f.vars ⊆ Finset.univ :=
    fun f hf => ⟨hI₀ f hf, Finset.subset_univ _⟩
  have hfac : ∀ t ∈ sums, ∀ f ∈ t.factors,
      f ∈ I₀ ∪ boxIneqsOn (Finset.univ : Finset V) R := by
    intro t ht f hf
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    rw [boxIneqsOn_univ]
    exact r.factors_subset t₀ ht₀ (Finset.mem_toList.mp hf)
  have hw : ∀ t ∈ sums, 0 ≤ t.weight := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact r.weight_nonneg t₀ ht₀
  have hsupp : ∀ t ∈ sums, t.base.vars ⊆ Finset.univ := fun _ _ => Finset.subset_univ _
  have hk_sums : ∀ t ∈ sums, (t.factors.map totalDegree).sum ≤ k := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    rw [Finset.sum_map_toList]
    exact hrk t₀ ht₀
  have hml_sums : mlPoly (sums.map ListSummand.toPoly).sum = -1 :=
    mlPoly_toListSummands_eq_neg_one r
  have hwide_le : ∀ b : ℕ, (wideMonoms b (sums.map ListSummand.base)).card ≤ s := fun b => by
    refine (card_wideMonoms_le_sum_support b (sums.map ListSummand.base)).trans ?_
    simpa only [sums, Refutation.monomialSize, List.map_map, Function.comp_def] using hrs
  by_cases htriv : Fintype.card V = 0 ∨ s ≤ 1
  · rcases htriv with hV0 | hs1'
    · exact ⟨k, refutableInDegree_k_of_card_zero ⟨d₀, r, hrk, hrs⟩ hV0,
        by linarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * Real.log s)]⟩
    · have hzero_mem : (0 : V →₀ ℕ) ∈
          sums.foldr (fun t acc => (mlPoly t.base).support ∪ acc) ∅ := by
        by_contra h0
        refine not_forall_eval_zero_base r fun t ht => ?_
        have ht' : (⟨t.factors.toList, t.weight, t.base⟩ : ListSummand V R) ∈ sums :=
          List.mem_map.mpr ⟨t, ht, rfl⟩
        rw [← eval_zero_mlPoly]
        change eval (0 : V → R) (mlPoly t.base) = 0
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
        refine MvPolynomial.notMem_support_iff.mp fun hm0 => h0 ?_
        have hfold : ∀ L : List (ListSummand V R), ∀ u ∈ L,
            (0 : V →₀ ℕ) ∈ (mlPoly u.base).support →
            (0 : V →₀ ℕ) ∈ L.foldr (fun s acc => (mlPoly s.base).support ∪ acc) ∅ := by
          intro L
          induction L with
          | nil => intro _ hu; simp at hu
          | cons s L ih =>
            intro u hu hmu
            simp only [List.foldr_cons, Finset.mem_union]
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Or.inl hmu
            · exact Or.inr (ih u hu' hmu)
        exact hfold sums _ ht' hm0
      have hcard_all : (sums.foldr (fun t acc => (mlPoly t.base).support ∪ acc) ∅).card ≤ 1 := by
        refine le_trans ?_ (hrs.trans hs1')
        unfold Refutation.monomialSize
        dsimp only [sums]
        induction r.summands with
        | nil => simp
        | cons t L ih =>
          simp only [List.map_cons, List.foldr_cons, List.sum_cons]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_support_mlPoly_le t.base) ih)
      have hall_eq : sums.foldr (fun t acc => (mlPoly t.base).support ∪ acc) ∅ = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hzero_mem, fun m hm => by
          by_contra hne
          have h2 : 2 ≤ (sums.foldr (fun t acc => (mlPoly t.base).support ∪ acc) ∅).card := by
            have hsub : ({0, m} : Finset (V →₀ ℕ)) ⊆
                sums.foldr (fun t acc => (mlPoly t.base).support ∪ acc) ∅ := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            have h1 := Finset.card_le_card hsub
            rwa [Finset.card_pair (Ne.symm hne)] at h1
          omega⟩
      have hempty : wideMonoms 0 (sums.map ListSummand.base) = ∅ := by
        simp only [wideMonoms, List.foldr_map, hall_eq, Finset.filter_singleton]
        simp
      have href := refutableInDegree_of_wideMonoms_empty (fun f hf => (hI₀_supp f hf).2)
        hfac hw hsupp hk_sums hml_sums hempty
      rw [boxIneqsOn_univ, boolAxiomsOn_univ] at href
      refine ⟨2 * 0 + k, href, ?_⟩
      simp only [mul_zero, zero_add]
      linarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * Real.log s)]
  push Not at htriv
  obtain ⟨hVpos, hs2⟩ := htriv
  set N := Fintype.card V with hN_def
  set L : ℝ := (N : ℝ) * Real.log s with hL_def
  have hNpos : 0 < N := Nat.pos_of_ne_zero hVpos
  have hLpos : 0 < L := mul_pos (by exact_mod_cast hNpos) (Real.log_pos (by exact_mod_cast hs2))
  set b := ⌈√L⌉₊ with hb_def
  set h := ⌊L / b⌋₊ + 1 with hh_def
  have hsqrt : 0 < √L := Real.sqrt_pos.2 hLpos
  have hbpos : (0 : ℝ) < b := hsqrt.trans_le (Nat.le_ceil _)
  have hLb : L / b ≤ √L := by
    rw [div_le_iff₀ hbpos]
    calc L = √L * √L := (Real.mul_self_sqrt hLpos.le).symm
      _ ≤ √L * b := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hsqrt.le
  have hsbh : s * (N - b) ^ h < N ^ h := by
    rcases le_or_gt N b with hbN | hbN
    · rw [Nat.sub_eq_zero_of_le hbN, zero_pow (by omega), mul_zero]
      exact Nat.pow_pos hNpos
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hbh : L < b * h := by
      rw [← div_lt_iff₀' hbpos]
      exact_mod_cast Nat.lt_floor_add_one (L / b)
    have h1 : ((N - b : ℕ) : ℝ) = N * (1 - b / N) := by
      rw [Nat.cast_sub hbN.le]
      field_simp
    have hx0 : 0 ≤ 1 - (b : ℝ) / N := by
      rw [sub_nonneg, div_le_one hNR]
      exact_mod_cast hbN.le
    have hx1 : 1 - (b : ℝ) / N ≤ Real.exp (-((b : ℝ) / N)) := by
      linarith [Real.add_one_le_exp (-((b : ℝ) / N))]
    have hexp : ((N - b : ℕ) : ℝ) ^ h ≤ (N : ℝ) ^ h * Real.exp (h * -((b : ℝ) / N)) := by
      rw [h1, mul_pow, Real.exp_natCast_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx1 h) (by positivity)
    have hlt_exp : (s : ℝ) * Real.exp (h * -((b : ℝ) / N)) < 1 := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < s), ← Real.exp_add, Real.exp_lt_one_iff]
      have hdiv : Real.log s < (b : ℝ) * h / N := by
        rw [lt_div_iff₀ hNR]
        linarith
      have hneg : (h : ℝ) * -((b : ℝ) / N) = -((b : ℝ) * h / N) := by ring
      linarith
    have hR : (s : ℝ) * ((N - b : ℕ) : ℝ) ^ h < (N : ℝ) ^ h := by
      calc (s : ℝ) * ((N - b : ℕ) : ℝ) ^ h
          ≤ (s : ℝ) * ((N : ℝ) ^ h * Real.exp (h * -((b : ℝ) / N))) := by gcongr
        _ = (N : ℝ) ^ h * ((s : ℝ) * Real.exp (h * -((b : ℝ) / N))) := by ring
        _ < (N : ℝ) ^ h * 1 := mul_lt_mul_of_pos_left hlt_exp (by positivity)
        _ = (N : ℝ) ^ h := mul_one _
    exact_mod_cast hR
  have hlt_wide : (wideMonoms b (sums.map ListSummand.base)).card * (N - b) ^ h < N ^ h :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (hwide_le b)) hsbh
  have href := refutableInDegree_of_wideMonoms_mul_pow_lt (S := Finset.univ)
    (by simp [hN_def]) hI₀_supp hfac hw hsupp hk_sums hml_sums hlt_wide
  rw [boxIneqsOn_univ, boolAxiomsOn_univ] at href
  refine ⟨2 * (b + (k + 1) / 2 + h) + 1, href, ?_⟩
  have hb' : (b : ℝ) ≤ √L + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg L)).le
  have hh' : (h : ℝ) ≤ √L + 1 := by
    rw [hh_def, Nat.cast_add, Nat.cast_one]
    linarith [(Nat.floor_le (div_nonneg hLpos.le hbpos.le)).trans hLb]
  have hk2 : (2 * ((k + 1) / 2) : ℕ) ≤ k + 1 := by omega
  have hk2R : ((2 * ((k + 1) / 2) : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk2
  have hcast : ((2 * (b + (k + 1) / 2 + h) + 1 : ℕ) : ℝ) =
      2 * (b : ℝ) + ((2 * ((k + 1) / 2) : ℕ) : ℝ) + 2 * (h : ℝ) + 1 := by
    push_cast; ring
  linarith

/-- **Degree lower bounds imply exponential `SoS`/`Psatz` monomial-size lower bounds**
[AtseriasHakoniemi2019]: over every strictly ordered field `R`, if every Positivstellensatz
refutation of `(I₀ ∪ boxIneqs V R, booleanAxioms V R)` has degree at least `D ≥ k + 6`, then every
`k`-factor Positivstellensatz refutation has monomial size at least
`exp ((D - k - 6)² / (16 |V|))`. -/
theorem exp_le_of_refutableInMonomialSize [Fintype V]
    {I₀ : Set (MvPolynomial V R)} {k D s : ℕ}
    (hI₀ : ∀ f ∈ I₀, f.totalDegree ≤ 1)
    (hD : ∀ d, RefutableInDegree (I₀ ∪ boxIneqs V R) (booleanAxioms V R) d → D ≤ d)
    (hkD : k + 6 ≤ D)
    (hs : RefutableInMonomialSize (I₀ ∪ boxIneqs V R) (booleanAxioms V R) k s) :
    Real.exp (((D : ℝ) - k - 6) ^ 2 / (16 * Fintype.card V)) ≤ s := by
  obtain ⟨d, hd, hdle⟩ := exists_refutableInDegree_le_of_refutableInMonomialSize hI₀ hs
  have hDd : (D : ℝ) ≤ d := by exact_mod_cast hD d hd
  have hs1 : (1 : ℝ) ≤ s := by
    obtain ⟨_, r, -, hrs⟩ := hs
    exact_mod_cast (one_le_monomialSize r).trans hrs
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · exfalso
    have := hD k (refutableInDegree_k_of_card_zero hs hV0)
    omega
  have hlog_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg hs1
  have hkD' : (k : ℝ) + 6 ≤ D := by exact_mod_cast hkD
  rw [← Real.exp_log (by linarith : (0 : ℝ) < s), Real.exp_le_exp, div_le_iff₀ (by positivity)]
  have hdiff : (D : ℝ) - k - 6 ≤ 4 * √((Fintype.card V : ℝ) * Real.log s) := by linarith
  have hsq := pow_le_pow_left₀ (by linarith) hdiff 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  nlinarith

/-- **CNF specialization of the Atserias–Hakoniemi size–degree tradeoff**: over every strictly
ordered field `R`, any `k`-factor Positivstellensatz refutation of `(cnfIneqs φ, booleanAxioms)`
of monomial size `s` implies a refutation of degree at most `k + 4 √(|V| log s) + 6`. -/
theorem exists_cnf_refutableInDegree_le_of_refutableInMonomialSize [Fintype V] [DecidableEq V]
    {φ : CNF V} {k s : ℕ}
    (hs : RefutableInMonomialSize (cnfIneqs φ) (booleanAxioms V R) k s) :
    ∃ d : ℕ, RefutableInDegree (cnfIneqs φ) (booleanAxioms V R) d ∧
      (d : ℝ) ≤ k + 4 * √((Fintype.card V : ℝ) * Real.log s) + 6 := by
  rw [cnfIneqs_eq_clauseIneqs_union_boxIneqs] at hs ⊢
  refine exists_refutableInDegree_le_of_refutableInMonomialSize ?_ hs
  rintro _ ⟨c, _, rfl⟩
  exact c.toIneq.totalDegree_toPoly_le

/-- **CNF exponential `SoS`/`Psatz` monomial-size lower bound from degree**
[AtseriasHakoniemi2019]: if every Positivstellensatz refutation of `φ` needs degree `D ≥ k + 6`,
then every `k`-factor Positivstellensatz refutation of `φ` needs monomial size at least
`exp ((D - k - 6)² / (16 |V|))`. -/
theorem exp_le_of_cnf_refutableInMonomialSize [Fintype V] [DecidableEq V]
    {φ : CNF V} {k D s : ℕ}
    (hD : ∀ d, RefutableInDegree (cnfIneqs φ) (booleanAxioms V R) d → D ≤ d)
    (hkD : k + 6 ≤ D)
    (hs : RefutableInMonomialSize (cnfIneqs φ) (booleanAxioms V R) k s) :
    Real.exp (((D : ℝ) - k - 6) ^ 2 / (16 * Fintype.card V)) ≤ s := by
  rw [cnfIneqs_eq_clauseIneqs_union_boxIneqs] at hs
  refine exp_le_of_refutableInMonomialSize
    (I₀ := (fun c : Clause V => (c.toIneq.toPoly : MvPolynomial V R)) '' {c | c ∈ φ})
    (by rintro _ ⟨c, _, rfl⟩; exact c.toIneq.totalDegree_toPoly_le)
    (fun d hd => hD d (by rwa [cnfIneqs_eq_clauseIneqs_union_boxIneqs])) hkD hs

end PrimalLiftField

end SOS.Psatz

/-! ### 6. Unconditional `2^{Ω(n)}` sparse `3-CNF` `SoS` size LBs & `NS/PC(𝔽₂)` separation -/

/-- **Unconditional `2 ^ Ω(n)` Sum-of-Squares / Positivstellensatz monomial-size lower bound on
sparse `3-CNFs` and exponential separation from `NS(𝔽₂)` and `PC(𝔽₂)`**
[AtseriasHakoniemi2019], [Schoenebeck2008]: for every `n ≥ 2 ^ 53`, there is an unsatisfiable
3-uniform `3-XOR` `3-CNF` formula `xorCNF H b` of `4 * (n + 1)` clauses on `Fin n` such that:
1. Over every commutative ring `R` of characteristic `2`, `xorCNF H b` has a Nullstellensatz
   refutation of degree `≤ 3` and **linear** monomial size `≤ 32 * (n + 1)` (and over every
   nontrivial `[CharP R 2]` ring, a Polynomial Calculus refutation of degree `≤ 3` and quadratic
   monomial size `≤ (32 * (n + 1))² + 4 * (32 * (n + 1))`).
2. Over every strictly ordered field `R` (including `ℚ` and `ℝ`), every `k`-factor
   Positivstellensatz refutation of `(cnfIneqs (xorCNF H b), booleanAxioms (Fin n) R)` with
   `k ≤ n / 2 ^ 50` (in particular, every standard `k = 1` Sum-of-Squares refutation) requires
   monomial size at least `exp (n / 2 ^ 102)`. -/
theorem exists_threeXOR_psatz_exp_size_and_pc_separation (n : ℕ) (hn : 2 ^ 53 ≤ n) :
    ∃ (H : Fin (n + 1) → Finset (Fin n)) (b : Fin (n + 1) → Bool),
      (∀ e, #(H e) = 3) ∧
      (xorCNF H b).length = 4 * (n + 1) ∧
      (∀ c ∈ xorCNF H b, c.length = 3) ∧
      ¬ (xorCNF H b).Satisfiable ∧
      (∀ (R : Type u) [CommRing R] [CharP R 2],
        NS.RefutableInDegree ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) 3 ∧
        NS.RefutableInSize ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) (32 * (n + 1))) ∧
      (∀ (R : Type u) [CommRing R] [Nontrivial R] [CharP R 2],
        PC.RefutableInDegree ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R) 3 ∧
        PC.RefutableInSize ((xorCNF H b).toBoolPolys R ++ boolAxioms (Fin n) R)
          ((32 * (n + 1)) ^ 2 + 4 * (32 * (n + 1)))) ∧
      (∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (k s : ℕ),
        k ≤ n / 2 ^ 50 →
        SOS.Psatz.RefutableInMonomialSize
          (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R))
          (SOS.Psatz.booleanAxioms (Fin n) R) k s →
        Real.exp ((n : ℝ) / (2 ^ 102 : ℝ)) ≤ s) := by
  obtain ⟨H, b, hk3, hlen, hcl, hunsat, -, hNS, hPC, -, hPsatz⟩ :=
    exists_threeXOR_ns_pc_vs_sos_separation.{u} n (by omega)
  refine ⟨H, b, hk3, hlen, hcl, hunsat, hNS, hPC, fun R _ _ _ k s hk hs => ?_⟩
  set D : ℕ := n / 2 ^ 48 + 1 with hD_def
  have hD : ∀ d, SOS.Psatz.RefutableInDegree
      (SOS.Psatz.cnfIneqs (xorCNF H b) : Set (MvPolynomial (Fin n) R))
      (SOS.Psatz.booleanAxioms (Fin n) R) d → D ≤ d := by
    intro d hd
    by_contra hlt
    exact hPsatz R (hd.mono Set.Subset.rfl Set.Subset.rfl (by omega))
  have hkD : k + 6 ≤ D := by dsimp only [D]; omega
  have hsz := SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize hD hkD hs
  refine le_trans (Real.exp_le_exp.mpr ?_) hsz
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by simp
  rw [hcard]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hD_ge : (n : ℝ) / 2 ^ 48 ≤ D := by
    have : n ≤ 2 ^ 48 * D := by dsimp only [D]; omega
    cast_linarith
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 ^ 50 := by
    have : k * 2 ^ 50 ≤ n := by have := Nat.div_mul_le_self n (2 ^ 50); nlinarith
    cast_linarith
  have hx : (n : ℝ) / 2 ^ 49 ≤ (D : ℝ) - k - 6 := by cast_linarith
  have hsq := pow_le_pow_left₀ (by positivity) hx 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hident : (n : ℝ) * (16 * n) = ((n : ℝ) / 2 ^ 49) ^ 2 * (2 ^ 102 : ℝ) := by ring
  nlinarith

/-! ### 7. Bounded-degree Tseitin `0/1` `SOS.Psatz` exponential size lower bounds -/

private lemma card_pos_of_minBalancedCut_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hcut : 0 < Multigraph.minBalancedCut ends) :
    0 < Fintype.card E := by
  by_contra hE0
  have : IsEmpty E := Fintype.card_eq_zero_iff.mp (by omega)
  have hV2 : 2 ≤ Fintype.card V := by
    by_contra hlt2
    have := Fintype.card_le_one_iff_subsingleton.1 (by omega : Fintype.card V ≤ 1)
    rw [Multigraph.minBalancedCut_eq_zero_of_subsingleton] at hcut
    omega
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := (Fintype.card V + 2) / 3) (by simp only [Finset.card_univ]; omega)
  have hle := Multigraph.minBalancedCut_le_card_edgeCut ends
    (by omega : Fintype.card V ≤ 3 * #U) (by omega : 3 * #U ≤ 2 * Fintype.card V)
  have hemp : (Multigraph.edgeCut ends U).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
  omega

namespace Tseitin

/-- **Exponential `0/1` `SoS`/`Psatz` monomial-size lower bound for Tseitin CNF formulas on
rotation maps** [AtseriasHakoniemi2019], [Grigoriev2001]: over every strictly ordered field `R`,
for a rotation map `G` on `(V, D)` with `1 ≤ |D|` and
`(k + 7 : ℝ) + 1 ≤ h(G) * |V| / (6 * |D|)`, every `k`-factor Positivstellensatz refutation of
`CNF.tseitinFormula G.edgeEnds χ` has monomial size at least
`exp ((h(G) * |V| / (6 * |D|) - k - 8)² / (16 * |V| * |D|))`. -/
theorem exp_edgeExpansion_le_of_psatz_refutableInMonomialSize {V D : Type*} [Fintype V]
    [DecidableEq V] [Fintype D] [DecidableEq D] (G : RotationMap V D)
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (hD1 : 1 ≤ Fintype.card D) {χ : V → Bool} {k s : ℕ}
    (hG : (k : ℝ) + 8 ≤ G.edgeExpansion * Fintype.card V / (6 * Fintype.card D))
    (hs : SOS.Psatz.RefutableInMonomialSize
      (SOS.Psatz.cnfIneqs (CNF.tseitinFormula G.edgeEnds χ) : Set (MvPolynomial G.edges R))
      (SOS.Psatz.booleanAxioms G.edges R) k s) :
    Real.exp ((G.edgeExpansion * Fintype.card V / (6 * Fintype.card D) - k - 8) ^ 2 /
      (16 * Fintype.card V * Fintype.card D)) ≤ s := by
  have hh : 0 < G.edgeExpansion := lt_of_le_of_ne G.edgeExpansion_nonneg fun h => by
    rw [← h, zero_mul, zero_div] at hG
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hconn : (Multigraph.toSimpleGraph G.edgeEnds).Connected :=
    G.toSimpleGraph_edgeEnds ▸ G.connected_toSimpleGraph_of_edgeExpansion_pos hh
  have hcut := G.edgeExpansion_mul_card_div_three_le_minBalancedCut
  let Δ := Fintype.card D
  let D₀ : ℕ := Multigraph.minBalancedCut G.edgeEnds / (2 * Δ)
  have hD₀ : ∀ d, SOS.Psatz.RefutableInDegree
      (SOS.Psatz.cnfIneqs (CNF.tseitinFormula G.edgeEnds χ) : Set (MvPolynomial G.edges R))
      (SOS.Psatz.booleanAxioms G.edges R) d → D₀ ≤ d :=
    fun d hd => Nat.div_le_of_le_mul <|
      SOS.Psatz.minBalancedCut_le_of_tseitinFormula hconn G.card_incidence_edgeEnds_le hd
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast hD1
  have hD₀_ge : G.edgeExpansion * Fintype.card V / (6 * Δ) - 2 ≤ D₀ := by
    have hrem : (Multigraph.minBalancedCut G.edgeEnds : ℝ) <
        ((D₀ : ℝ) + 1) * (2 * Δ) := by
      exact_mod_cast (by
        have := Nat.lt_div_mul_add (a := Multigraph.minBalancedCut G.edgeEnds) (b := 2 * Δ)
          (by omega)
        dsimp only [D₀]; linarith : Multigraph.minBalancedCut G.edgeEnds < (D₀ + 1) * (2 * Δ))
    have hdiv_ge : (Multigraph.minBalancedCut G.edgeEnds : ℝ) / (2 * Δ) - 1 ≤ D₀ := by
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
    have hcut_div : G.edgeExpansion * Fintype.card V / (6 * Δ) ≤
        (Multigraph.minBalancedCut G.edgeEnds : ℝ) / (2 * Δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hkD : k + 6 ≤ D₀ := by
    have : (k : ℝ) + 6 ≤ D₀ := by linarith
    exact_mod_cast this
  have hsz := SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize hD₀ hkD hs
  refine le_trans (Real.exp_le_exp.mpr ?_) hsz
  have hcard : (Fintype.card G.edges : ℝ) ≤ Fintype.card V * Δ := by
    have h1 : Fintype.card G.edges ≤ Fintype.card V * Δ := by
      rw [Fintype.card_coe]; exact G.card_edges_le
    exact_mod_cast h1
  have hcut_pos : 0 < Multigraph.minBalancedCut G.edgeEnds := by
    have hposR : (0 : ℝ) < Multigraph.minBalancedCut G.edgeEnds := by
      have h1 : 0 < G.edgeExpansion * Fintype.card V / (6 * Δ) := by
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 := mul_pos h1 (show (0 : ℝ) < 2 * Δ by positivity)
      linarith [show G.edgeExpansion * Fintype.card V / (6 * Δ) * (2 * Δ) =
        G.edgeExpansion * Fintype.card V / 3 by field_simp; ring]
    exact_mod_cast hposR
  have hEpos : 0 < Fintype.card G.edges := card_pos_of_minBalancedCut_pos hcut_pos
  have hnum : (G.edgeExpansion * Fintype.card V / (6 * Δ) - k - 8) ^ 2 ≤
      ((D₀ : ℝ) - k - 6) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hVDpos : (0 : ℝ) < 16 * Fintype.card V * Δ := by cast_linarith
  calc (G.edgeExpansion * Fintype.card V / (6 * Δ) - k - 8) ^ 2 / (16 * Fintype.card V * Δ)
      ≤ ((D₀ : ℝ) - k - 6) ^ 2 / (16 * Fintype.card V * Δ) :=
        div_le_div_of_nonneg_right hnum hVDpos.le
    _ ≤ ((D₀ : ℝ) - k - 6) ^ 2 / (16 * Fintype.card G.edges) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

end Tseitin

namespace CNF

/-- **Unconditional `2 ^ Ω(n)` `0/1` `SoS`/`Psatz` monomial-size lower bound on constant-degree
expander Tseitin CNF formulas** [AtseriasHakoniemi2019], [Grigoriev2001]: for every
`n ≥ 5 * 10 ^ 8`, there is an unsatisfiable formula with at most `120 * n` variables and at most
`2 ^ 120 * n` clauses of length at most `120` whose `k`-factor Positivstellensatz refutations
(`k ≤ n / 10 ^ 7`, including standard `k = 1` Sum-of-Squares) over every strictly ordered field
`R` require monomial size at least `exp (n / (1920 * 10 ^ 14))`. -/
theorem exists_forall_psatz_refutableInMonomialSize_exp_le :
    ∀ n ≥ 5 * 10 ^ 8, ∃ m ≤ 120 * n, ∃ φ : CNF (Fin m),
      φ.length ≤ 2 ^ 120 * n ∧ (∀ c ∈ φ, c.length ≤ 120) ∧ ¬ φ.Satisfiable ∧
      ∀ (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (k s : ℕ),
        k ≤ n / 10 ^ 7 →
        SOS.Psatz.RefutableInMonomialSize
          (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial (Fin m) R))
          (SOS.Psatz.booleanAxioms (Fin m) R) k s →
        Real.exp ((n : ℝ) / (1920 * (10 ^ 7 : ℝ) ^ 2)) ≤ s := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, hm, ends, hdeg, hG, hcut⟩ := Multigraph.exists_expander n (by omega)
  let χ : Fin n → Bool := fun v => decide (v = 0)
  let φ : CNF (Fin m) := tseitinFormula ends χ
  have hodd : parityOn univ χ = true := by simp [χ, parityOn, Finset.filter_eq']
  refine ⟨m, hm, φ, ?_, fun c hc => length_le_of_mem_tseitinFormula hdeg hc,
    not_satisfiable_tseitinFormula hodd, fun R _ _ _ k s hk hs => ?_⟩
  · simpa only [Fintype.card_fin, mul_comm] using length_tseitinFormula_le (χ := χ) hdeg
  · set D₀ : ℕ := Multigraph.minBalancedCut ends / 240
    have hD₀ : ∀ d, SOS.Psatz.RefutableInDegree
        (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial (Fin m) R))
        (SOS.Psatz.booleanAxioms (Fin m) R) d → D₀ ≤ d :=
      fun d hd => Nat.div_le_of_le_mul <|
        SOS.Psatz.minBalancedCut_le_of_tseitinFormula hG hdeg hd
    have hcut_nat : n ≤ 18000 * Multigraph.minBalancedCut ends := by
      exact_mod_cast (by linarith : (n : ℝ) ≤ 18000 * Multigraph.minBalancedCut ends)
    have hD₀_ge_nat : n / 4320000 ≤ D₀ := by
      have h1 : n / 18000 ≤ Multigraph.minBalancedCut ends := by omega
      rw [show (4320000 : ℕ) = 18000 * 240 by decide, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right h1
    have hkD : k + 6 ≤ D₀ := by omega
    have hsz := SOS.Psatz.exp_le_of_cnf_refutableInMonomialSize hD₀ hkD hs
    refine le_trans (Real.exp_le_exp.mpr ?_) hsz
    have hm_pos : 0 < m := by
      simpa only [Fintype.card_fin] using
        card_pos_of_minBalancedCut_pos (ends := ends) (by omega)
    have hcard : (Fintype.card (Fin m) : ℝ) = m := by simp
    rw [hcard]
    have hD₀_R : (n : ℝ) / 4500000 - 3 ≤ D₀ := by
      have h1 : (n / 4320000 : ℕ) * 4320000 + 4320000 > n := by
        have := Nat.lt_div_mul_add (a := n) (b := 4320000) (by decide)
        omega
      cast_linarith
    have hkR : (k : ℝ) ≤ (n : ℝ) / 10 ^ 7 := by
      have : k * 10 ^ 7 ≤ n := by have := Nat.div_mul_le_self n (10 ^ 7); nlinarith
      cast_linarith
    have hx : (n : ℝ) / (10 ^ 7 : ℝ) ≤ (D₀ : ℝ) - k - 6 := by cast_linarith
    have hsq := pow_le_pow_left₀ (by positivity) hx 2
    have hmR : (m : ℝ) ≤ 120 * n := by exact_mod_cast hm
    have hmposR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) * (16 * m) ≤ 1920 * n ^ 2 := by nlinarith
    have h2 : 1920 * (n : ℝ) ^ 2 = ((n : ℝ) / 10 ^ 7) ^ 2 * (1920 * (10 ^ 7 : ℝ) ^ 2) := by ring
    nlinarith

end CNF
end Cslib.Logic.PL


