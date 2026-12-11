/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole

import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.SupportEval

/-!
# Sharp Nullstellensatz degree lower bound for `algFPHP`

This module proves that over every commutative ring `R` in which `(n.factorial : R) ≠ 0` (in
particular every `CharZero` ring such as `ℚ` or `ℤ`), with `n ≥ 1` holes and any number `m` of
pigeons, the algebraic functional pigeonhole system `algFPHP m n R` has no Nullstellensatz
refutation of degree at most `n` (`Cslib.Logic.PL.NS.not_refutableInDegree_algFPHP`).

The proof applies the Nullstellensatz design-functional method ([BeameEtAl1996];
[BeameRiis1998]; [BeameEtAl1998]) via `NS.supportEval`: a monomial whose support `ρ` is a partial
bijection on `Fin m × Fin n` receives weight `(n - ρ.card)!`, and conflicting supports receive
weight `0`. This linear functional maps `1` to `n! ≠ 0` while vanishing on every degree-`≤ n`
axiom multiple of `algFPHP m n R`.

## Main results

* `Cslib.Logic.PL.NS.not_refutableInDegree_algFPHP`: for `0 < n` and `(n.factorial : R) ≠ 0`,
  `¬ NS.RefutableInDegree (algFPHP m n R) n`.

## References

* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
* [P. Beame and S. Riis, *More on the Relative Strength of Counting Principles*][BeameRiis1998]
* [P. Beame, S. Cook, J. Edmonds, R. Impagliazzo, T. Pitassi, *The Relative Complexity of NP
  Search Problems*][BeameEtAl1998]
-/

public section

namespace Cslib.Logic.PL.NS

open MvPolynomial Cslib.Logic.PL.Algebraic

section AlgFPHPLowerBound

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- A finite set of `(pigeon, hole)` pairs is a partial matching if no two distinct pairs share a
pigeon or a hole. -/
private def IsFPHPMatch (ρ : Finset (Fin m × Fin n)) : Prop :=
  ∀ p ∈ ρ, ∀ q ∈ ρ, (p.1 = q.1 ∨ p.2 = q.2) → p = q

private noncomputable def fphpMatchWeight (n : ℕ) (R : Type*) [CommRing R]
    (ρ : Finset (Fin m × Fin n)) : R :=
  open scoped Classical in
  if IsFPHPMatch ρ then ((n - ρ.card).factorial : R) else 0

private theorem isFPHPMatch_empty : IsFPHPMatch (∅ : Finset (Fin m × Fin n)) :=
  fun _ hp => nomatch hp

private theorem isFPHPMatch_mono {ρ₁ ρ₂ : Finset (Fin m × Fin n)}
    (h : IsFPHPMatch ρ₂) (hsub : ρ₁ ⊆ ρ₂) : IsFPHPMatch ρ₁ :=
  fun p hp q hq hor => h p (hsub hp) q (hsub hq) hor

private theorem card_ran_eq_of_isFPHPMatch {ρ : Finset (Fin m × Fin n)} (hρ : IsFPHPMatch ρ) :
    (ρ.image Prod.snd).card = ρ.card :=
  Finset.card_image_of_injOn fun p hp q hq h => hρ p hp q hq (Or.inr h)

private theorem isFPHPMatch_insert_iff {ρ : Finset (Fin m × Fin n)} {i : Fin m} {j : Fin n}
    (hρ : IsFPHPMatch ρ) (hi : i ∉ ρ.image Prod.fst) :
    IsFPHPMatch (insert (i, j) ρ) ↔ j ∉ ρ.image Prod.snd := by
  constructor
  · intro hins hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hj
    have heq := hins (i, p.2) (Finset.mem_insert_self _ _) p (Finset.mem_insert_of_mem hp)
      (Or.inr rfl)
    exact hi (Finset.mem_image.2 ⟨p, hp, (Prod.mk.inj heq).1.symm⟩)
  · intro hj p hp q hq hor
    rcases Finset.mem_insert.1 hp with rfl | hp' <;>
    rcases Finset.mem_insert.1 hq with rfl | hq'
    · rfl
    · exact (hor.elim (fun h1 => hi (Finset.mem_image.2 ⟨q, hq', h1.symm⟩))
        (fun h2 => hj (Finset.mem_image.2 ⟨q, hq', h2.symm⟩))).elim
    · exact (hor.elim (fun h1 => hi (Finset.mem_image.2 ⟨p, hp', h1⟩))
        (fun h2 => hj (Finset.mem_image.2 ⟨p, hp', h2⟩))).elim
    · exact hρ p hp' q hq' hor

private theorem supportEval_fphp_pigeonPoly_mul_monomial (i : Fin m)
    {μ : (Fin m × Fin n) →₀ ℕ} (hdeg : μ.degree + 1 ≤ n) (c : R) :
    supportEval (fphpMatchWeight (m := m) n R) (algPHPPigeonPoly i * monomial μ c) = 0 := by
  classical
  have hmul : algPHPPigeonPoly i * monomial μ c =
      monomial μ c - ∑ j : Fin n, monomial (Finsupp.single (i, j) 1 + μ) c := by
    rw [algPHPPigeonPoly, sumEqOnePoly, sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by simp only [X, monomial_mul_monomial, one_mul]
  rw [hmul, map_sub, map_sum, supportEval_monomial]
  have hsum : ∑ j : Fin n, supportEval (fphpMatchWeight (m := m) n R)
        (monomial (Finsupp.single (i, j) 1 + μ) c) =
      c * ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [supportEval_monomial, support_add_single_eq one_ne_zero]
  rw [hsum, ← mul_sub]
  suffices h : fphpMatchWeight n R μ.support -
      ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) = 0 by
    rw [h, mul_zero]
  by_cases hρ : IsFPHPMatch μ.support
  · by_cases hi : i ∈ μ.support.image Prod.fst
    · obtain ⟨p, hp, hpi⟩ := Finset.mem_image.1 hi
      have hsingle : ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) =
          fphpMatchWeight n R μ.support := by
        rw [Finset.sum_eq_single p.2]
        · rw [show (i, p.2) = p from Prod.ext hpi.symm rfl, Finset.insert_eq_of_mem hp]
        · intro j _ hne
          rw [fphpMatchWeight]
          refine ite_eq_right fun hm => hne ?_
          exact (Prod.mk.inj (hm (i, j) (Finset.mem_insert_self _ _) p
            (Finset.mem_insert_of_mem hp) (Or.inl hpi.symm))).2
        · intro hnot
          exact absurd (Finset.mem_univ p.2) hnot
      rw [hsingle, sub_self]
    · have hcard_lt : μ.support.card < n :=
        lt_of_le_of_lt (card_support_le_degree μ) (by omega)
      have hsum_free : ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) =
          ∑ _j ∈ (Finset.univ : Finset (Fin n)) \ μ.support.image Prod.snd,
            ((n - (μ.support.card + 1)).factorial : R) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hins : IsFPHPMatch (insert (i, j) μ.support) :=
            (isFPHPMatch_insert_iff hρ hi).2 (Finset.mem_sdiff.1 hj).2
          have hnotmem : (i, j) ∉ μ.support := fun hmem =>
            hi (Finset.mem_image.2 ⟨(i, j), hmem, rfl⟩)
          rw [fphpMatchWeight, ite_eq_left hins, Finset.card_insert_of_notMem hnotmem]
        · intro j _ hnot
          have hjmem : j ∈ μ.support.image Prod.snd :=
            Classical.byContradiction fun hjnot =>
              hnot (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjnot⟩)
          rw [fphpMatchWeight, ite_eq_right fun hm => ((isFPHPMatch_insert_iff hρ hi).1 hm) hjmem]
      rw [hsum_free, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, card_ran_eq_of_isFPHPMatch hρ, fphpMatchWeight,
        ite_eq_left hρ, ← Nat.cast_mul,
        show (n - μ.support.card) * (n - (μ.support.card + 1)).factorial =
            (n - μ.support.card).factorial by
          rw [show n - μ.support.card = (n - (μ.support.card + 1)) + 1 by omega,
            Nat.factorial_succ],
        sub_self]
  · have hzero : ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) μ.support) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [fphpMatchWeight,
          ite_eq_right fun hm => hρ (isFPHPMatch_mono hm (Finset.subset_insert _ _))]
    rw [fphpMatchWeight, ite_eq_right hρ, hzero, sub_self]

private theorem one_le_totalDegree_algPHPPigeonPoly [Nontrivial R] (hn : 0 < n) (i : Fin m) :
    1 ≤ (algPHPPigeonPoly (m := m) (n := n) (R := R) i).totalDegree := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  have hcoeff : (algPHPPigeonPoly (m := m) (n := n) (R := R) i).coeff
      (Finsupp.single (i, j₀) 1) = -1 := by
    simp only [algPHPPigeonPoly, sumEqOnePoly, AddMonoidAlgebra.coeff_sub_apply, coeff_one,
      coeff_sum, coeff_X]
    have h0ne : (0 : (Fin m × Fin n) →₀ ℕ) ≠ Finsupp.single (i, j₀) 1 := fun h0 => by
      have := congrArg (fun s : (Fin m × Fin n) →₀ ℕ => s (i, j₀)) h0
      simp at this
    rw [ite_eq_right h0ne, zero_sub]
    congr 1
    rw [Finset.sum_eq_single j₀]
    · exact ite_eq_left rfl
    · intro j _ hne
      exact ite_eq_right fun heq =>
        hne (Prod.mk.inj (Finsupp.single_left_injective one_ne_zero heq)).2
    · intro hnot
      exact absurd (Finset.mem_univ j₀) hnot
  have hmem : Finsupp.single (i, j₀) 1 ∈
      (algPHPPigeonPoly (m := m) (n := n) (R := R) i).support := by
    rw [mem_support_iff, hcoeff]
    exact neg_ne_zero.2 one_ne_zero
  simpa only [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem

/-- **Sharp `n + 1` Nullstellensatz degree lower bound for `algFPHP`**: over every commutative ring
`R` in which `(n.factorial : R) ≠ 0` (in particular every `CharZero` ring such as `ℚ` or `ℤ`), for
`0 < n` holes and any number `m` of pigeons, `algFPHP m n R` admits no Nullstellensatz refutation
of degree at most `n`. -/
theorem not_refutableInDegree_algFPHP (hn : 0 < n) (hfac : (n.factorial : R) ≠ 0) :
    ¬ NS.RefutableInDegree (algFPHP m n R) n := by
  have : Nontrivial R := ⟨⟨(n.factorial : R), 0, hfac⟩⟩
  rintro ⟨P, hP, hdeg⟩
  rw [NS.degree_le_iff] at hdeg
  have hzero : supportEval (fphpMatchWeight (m := m) n R)
      (∑ k : Fin (algFPHP m n R).length, (algFPHP m n R).get k * P k) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hPk : P k = 0
    · rw [hPk, mul_zero, map_zero]
    · have hk_deg := hdeg k hPk
      rcases mem_algFPHP.1 (List.get_mem _ k) with hc | ⟨v, hv⟩
      · rcases mem_algFPHPConstraints.1 hc with ⟨i, hi⟩ | ⟨i, j, j', hjj', hfn⟩ |
            ⟨i, i', j, hii', hhl⟩
        · rw [← hi] at hk_deg ⊢
          have h1 := one_le_totalDegree_algPHPPigeonPoly (m := m) (n := n) (R := R) hn i
          classical
          rw [(P k).as_sum, Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun μ hμ => ?_
          have hμdeg : μ.degree ≤ (P k).totalDegree := MvPolynomial.le_totalDegree hμ
          exact supportEval_fphp_pigeonPoly_mul_monomial i (by omega) ((P k).coeff μ)
        · rw [← hfn]
          exact supportEval_X_mul_X_mul_eq_zero
            (fun S h₁ h₂ => by
              rw [fphpMatchWeight]
              exact ite_eq_right fun hm => hjj'.ne (Prod.mk.inj (hm _ h₁ _ h₂ (Or.inl rfl))).2)
            (P k)
        · rw [← hhl]
          exact supportEval_X_mul_X_mul_eq_zero
            (fun S h₁ h₂ => by
              rw [fphpMatchWeight]
              exact ite_eq_right fun hm => hii'.ne (Prod.mk.inj (hm _ h₁ _ h₂ (Or.inr rfl))).1)
            (P k)
      · rw [← hv]
        exact supportEval_boolAxiom_mul _ v (P k)
  rw [hP, supportEval_one, fphpMatchWeight, ite_eq_left isFPHPMatch_empty, Finset.card_empty,
    Nat.sub_zero] at hzero
  exact hfac hzero

end AlgFPHPLowerBound

end Cslib.Logic.PL.NS
