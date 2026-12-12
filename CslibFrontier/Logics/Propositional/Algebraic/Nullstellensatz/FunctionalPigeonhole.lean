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
# Nullstellensatz degree lower bound for `algFPHP`

This module proves an original ring-general Nullstellensatz degree lower bound for the algebraic
functional pigeonhole system `algFPHP m n R`: over every commutative ring `R` in which
`(n.factorial : R) ≠ 0` (in particular every `CharZero` ring such as `ℚ` or `ℤ`), with `n ≥ 1`
holes and any number `m` of pigeons, `algFPHP m n R` has no Nullstellensatz refutation of degree at
most `n` (`Cslib.Logic.PL.NS.not_refutableInDegree_algFPHP`), so any refutation requires degree at
least `n + 1`. (For `m ≤ n`, `algFPHP m n R` is satisfiable; no matching degree-`n + 1` upper bound
is proved here.)

The proof applies the Nullstellensatz design-functional method ([Beame and Riis, §8, Definition 8.2
& Lemma 8.3][BeameRiis1998]; cf. [Beame, Cook, Edmonds, Impagliazzo and Pitassi, §3.3 Definition 3.2
& §4 Lemma 13][BeameEtAl1998]) via `NS.supportEval`: a monomial whose support `ρ` is a partial
bijection on `Fin m × Fin n` receives weight `(n - ρ.card)!`, and conflicting supports receive
weight `0`. This linear functional maps `1` to `n! ≠ 0` while vanishing on every degree-`≤ n`
axiom multiple of `algFPHP m n R`.

## Main results

* `Cslib.Logic.PL.NS.not_refutableInDegree_algFPHP`: for `0 < n` and `(n.factorial : R) ≠ 0`,
  `¬ NS.RefutableInDegree (algFPHP m n R) n`.

## References

* [P. Beame and S. Riis, *More on the Relative Strength of Counting Principles*, DIMACS vol. 39,
  §8, Definition 8.2 & Lemma 8.3 (author copy pp. 15–16)][BeameRiis1998]
* [P. Beame, S. Cook, J. Edmonds, R. Impagliazzo, T. Pitassi, *The Relative Complexity of NP
  Search Problems*, J. Comput. Syst. Sci. 57(1), §3.3 Definition 3.2 & §4 Lemma 13 (author copy
  `NPsearch.ps`, pp. 18–21)][BeameEtAl1998]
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

private theorem fphpMatchWeight_balance (i : Fin m) {ρ : Finset (Fin m × Fin n)}
    (hcard_lt : ρ.card < n) :
    fphpMatchWeight n R ρ = ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) ρ) := by
  classical
  by_cases hρ : IsFPHPMatch ρ
  · by_cases hi : i ∈ ρ.image Prod.fst
    · obtain ⟨p, hp, hpi⟩ := Finset.mem_image.1 hi
      symm
      rw [Finset.sum_eq_single p.2]
      · rw [show (i, p.2) = p from Prod.ext hpi.symm rfl, Finset.insert_eq_of_mem hp]
      · intro j _ hne
        rw [fphpMatchWeight]
        exact ite_eq_right fun hm => hne (Prod.mk.inj (hm (i, j) (Finset.mem_insert_self _ _) p
          (Finset.mem_insert_of_mem hp) (Or.inl hpi.symm))).2
      · intro hnot; exact absurd (Finset.mem_univ p.2) hnot
    · have hsum_free : ∑ j : Fin n, fphpMatchWeight n R (insert (i, j) ρ) =
          ∑ _j ∈ (Finset.univ : Finset (Fin n)) \ ρ.image Prod.snd,
            ((n - (ρ.card + 1)).factorial : R) := by
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hnotmem : (i, j) ∉ ρ := fun hmem => hi (Finset.mem_image.2 ⟨(i, j), hmem, rfl⟩)
          have hins : IsFPHPMatch (insert (i, j) ρ) :=
            (isFPHPMatch_insert_iff hρ hi).2 (Finset.mem_sdiff.1 hj).2
          rw [fphpMatchWeight, ite_eq_left hins, Finset.card_insert_of_notMem hnotmem]
        · intro j _ hnot
          have hjmem : j ∈ ρ.image Prod.snd :=
            Classical.byContradiction fun hjnot =>
              hnot (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hjnot⟩)
          rw [fphpMatchWeight, ite_eq_right fun hm => ((isFPHPMatch_insert_iff hρ hi).1 hm) hjmem]
      rw [hsum_free, Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, card_ran_eq_of_isFPHPMatch hρ, fphpMatchWeight,
        ite_eq_left hρ, ← Nat.cast_mul]
      congr 1
      rw [show n - ρ.card = (n - (ρ.card + 1)) + 1 by omega, Nat.factorial_succ]
  · rw [fphpMatchWeight, ite_eq_right hρ]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [fphpMatchWeight,
        ite_eq_right fun hm => hρ (isFPHPMatch_mono hm (Finset.subset_insert _ _))]).symm

/-- **Nullstellensatz degree lower bound for `algFPHP`**: over every commutative ring `R` in which
`(n.factorial : R) ≠ 0` (in particular every `CharZero` ring such as `ℚ` or `ℤ`), for `0 < n`
holes and any number `m` of pigeons, `algFPHP m n R` admits no Nullstellensatz refutation of
degree at most `n` (so every refutation has degree at least `n + 1`). Proved by the
design-functional method ([BeameRiis1998, §8, Definition 8.2 & Lemma 8.3]) using the partial
matching weight `(n - ρ.card)!`. -/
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
          have h1 : (algPHPPigeonPoly (m := m) (n := n) (R := R) i).totalDegree = 1 :=
            totalDegree_sumEqOnePoly_eq_one ⟨⟨0, hn⟩, Finset.mem_univ _⟩
              fun _ _ _ _ h => (Prod.mk.inj h).2
          exact supportEval_sumEqOnePoly_mul_eq_zero (s := Finset.univ) (v := fun j => (i, j))
            (fun _ hlt => fphpMatchWeight_balance i hlt) (by omega)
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
