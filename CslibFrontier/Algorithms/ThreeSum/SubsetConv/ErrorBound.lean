/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ThreeSum.SubsetConv.Hashing
public import CslibFrontier.Algorithms.ThreeSum.ThreeSets
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Algorithms.ThreeSum.ChanHe.Collisions
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Associated

/-!
# Probabilistic error and expected-work analysis for §2.2 subset-convolution 3SUM

Finite-probability completeness, amplification, and expected-work analysis for the hashing
reduction from integer 3SUM to ranked subset convolution in [ChanItakuraMaYu2026], §2.2 (pp. 7–9;
a step toward Theorem 2.3 tracked in #4667).

This module analyzes the pure finite randomized experiment (`oneRound`, `amplified`) over the
dyadic prime window `primeWindow d = (2^d, 2^(d + 1)] ∩ Primes` and independent uniform affine
scramblings `HashParams p`. It does **not** yet compile the outer loop into a standalone
randomized Word-RAM program (open in #4667); the per-trial convolution cost `trialConvWork` is
six times the verified Word-RAM `TrimmedYates.program` bound from `executesList_trialInstance`.

## Main definitions

* `Cslib.Algorithms.ThreeSum.SubsetConv.falsePairs`: colliding non-sum pairs
  `L = {(a', b') ∈ A × B | p ∣ a' + b' - c ∧ a' + b' ≠ c}`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.GoodPrime`: the goodness threshold
  `4 * |L| * C(2t, t) ≤ p - 1` of [ChanItakuraMaYu2026], §2.2, eq. (1).
* `Cslib.Algorithms.ThreeSum.SubsetConv.primeWindow`: the dyadic prime window `(2^d, 2^(d + 1)]`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.singleTrialProb`: lower bound
  `(3 / 4) * C(d, 2t) * C(2t, t) / 2^(2d + 2)` on the single-trial detection probability for a good
  prime.
* `Cslib.Algorithms.ThreeSum.SubsetConv.oneRound`, `amplified`: finite `PMF (Finset ℤ)` models of
  one prime round (`μ` hash trials) and `R` amplified independent rounds.
* `Cslib.Algorithms.ThreeSum.SubsetConv.roundBadWork`, `trialConvWork`: bad-bucket pair work and
  the six-call `TrimmedYates.program` instruction budget per trial.

## Main results

* `Cslib.Algorithms.ThreeSum.SubsetConv.sum_card_activeC`: exact average active query count
  `E[|C*|] = C(d, 2t) / p * |C|`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.card_fiber_tau_ne_zero_le`,
  `card_trialAccepts_ge_of_goodPrime`: Equations (1) and (2) of [ChanItakuraMaYu2026], §2.2, p. 8.
* `Cslib.Algorithms.ThreeSum.SubsetConv.two_pow_le_three_mul_card_primeWindow`,
  `sum_card_heavy_primeWindow_mul_le`, `sum_card_falsePairs_primeWindow_mul_le`,
  `card_not_goodPrime_mul_le`: dyadic prime-window density, divisor counting, expected bad elements
  and false pairs, and Markov bound for `GoodPrime`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.mem_sumset_of_mem_amplified`,
  `prob_miss_oneRound_le`, `prob_miss_amplified_le`, `prob_error_amplified_le`: zero false
  positives and amplified simultaneous correctness across all `c ∈ C`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.expectedRoundWork_le`: exact finite expectation bound on
  bad-bucket pair work plus `μ` trials of `trialConvWork` per round.

## References

* [T. M. Chan, R. Itakura, Z. Ma, Y. Yu, *3SUM Made Simpler (Without Matrix Multiplication),
  k-SUM Hypothesis Refuted for Odd k, and Real 3SUM/APSP Derandomized*][ChanItakuraMaYu2026],
  §2.2, pp. 7–9.
-/

public section

namespace Cslib.Algorithms.ThreeSum.SubsetConv

open Finset Cslib.Algorithms.ThreeSum Cslib.Algorithms.ThreeSum.ChanHe
open Cslib.Algorithms.WordRAM.TrimmedYates Cslib.Probability.PMF
open scoped ENNReal

/-! ### Exact counting over `HashParams p` -/

/-- For prime `p`, fixed `c : ℤ`, and target residue `z : ZMod p`, exactly `p * (p - 1)` triples
in `HashParams p` satisfy `hashC h c = z.val`. -/
theorem card_hashC_eq {p : ℕ} [NeZero p] (hp : p.Prime) (c : ℤ) (z : ZMod p) :
    #(Finset.univ.filter fun h : HashParams p => hashC h c = z.val) = p * (p - 1) := by
  have hbij :
      #(Finset.univ.filter fun h : HashParams p => hashC h c = z.val) =
        #(Finset.univ : Finset ((ZMod p)ˣ × ZMod p)) := by
    symm
    refine Finset.card_bij
      (fun q _ => (⟨q.1, q.2, z - (c : ZMod p) * q.1.val - q.2⟩ : HashParams p))
      (fun q _ => ?_) (fun q₁ _ q₂ _ h => ?_) (fun h hh => ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [hashC]
      congr 1
      ring
    · rcases q₁ with ⟨x₁, a₁⟩
      rcases q₂ with ⟨x₂, a₂⟩
      cases h
      rfl
    · refine ⟨(h.xi, h.alpha), Finset.mem_univ _, ?_⟩
      have hz : (c : ZMod p) * h.xi.val + h.alpha + h.beta = z :=
        ZMod.val_injective p (Finset.mem_filter.mp hh).2
      cases h
      simp only [HashParams.mk.injEq, true_and]
      linear_combination -hz
  rw [hbij, Finset.card_univ, Fintype.card_prod, ZMod.card_units_eq_totient,
    Nat.totient_prime hp, ZMod.card, mul_comm]

/-- **Exact sum of active query counts** ([ChanItakuraMaYu2026], §2.2, p. 8):
over all `(p - 1) * p^2` triples `h`, `∑ h, |C*(h)| = p * (p - 1) * C(d, 2t) * |C|`, so
`E[|C*|] = C(d, 2t) / p * |C|`. -/
theorem sum_card_activeC {p d t : ℕ} [NeZero p] (hp : p.Prime) (hdp : 2 ^ d < p) (C : Finset ℤ) :
    ∑ h : HashParams p, #(activeC p d t h C) = p * (p - 1) * d.choose (2 * t) * #C := by
  have hswap :
      ∑ h : HashParams p, #(activeC p d t h C) =
        ∑ c ∈ C, #(Finset.univ.filter fun h : HashParams p =>
          hashC h c < 2 ^ d ∧ #(bitSet d (hashC h c)) = 2 * t) := by
    simp only [activeC, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hterm : ∀ c ∈ C,
      #(Finset.univ.filter fun h : HashParams p =>
        hashC h c < 2 ^ d ∧ #(bitSet d (hashC h c)) = 2 * t) =
        p * (p - 1) * d.choose (2 * t) := by
    intro c _
    let sets := (Finset.univ : Finset (Fin d)).powersetCard (2 * t)
    have heq :
        (Finset.univ.filter fun h : HashParams p =>
          hashC h c < 2 ^ d ∧ #(bitSet d (hashC h c)) = 2 * t) =
          sets.biUnion fun Z =>
            Finset.univ.filter fun h : HashParams p =>
              hashC h c = ((setMask Z : ℕ) : ZMod p).val := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, sets,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · rintro ⟨hlt, hcard⟩
        refine ⟨bitSet d (hashC h c), hcard, ?_⟩
        rw [ZMod.val_natCast_of_lt ((setMask_lt _).trans hdp), setMask_bitSet hlt]
      · rintro ⟨Z, hZ, heq⟩
        rw [ZMod.val_natCast_of_lt ((setMask_lt Z).trans hdp)] at heq
        rw [heq, bitSet_setMask]
        exact ⟨setMask_lt Z, hZ⟩
    rw [heq, Finset.card_biUnion]
    · calc
        ∑ Z ∈ sets, #(Finset.univ.filter fun h : HashParams p =>
            hashC h c = ((setMask Z : ℕ) : ZMod p).val)
            = ∑ _Z ∈ sets, p * (p - 1) :=
              Finset.sum_congr rfl fun Z _ => card_hashC_eq hp c (setMask Z : ZMod p)
        _ = #sets * (p * (p - 1)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = p * (p - 1) * d.choose (2 * t) := by
              rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_comm]
    · intro Z₁ _ Z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro h h₁ h₂
      have e1 := (Finset.mem_filter.mp h₁).2
      have e2 := (Finset.mem_filter.mp h₂).2
      rw [ZMod.val_natCast_of_lt ((setMask_lt Z₁).trans hdp)] at e1
      rw [ZMod.val_natCast_of_lt ((setMask_lt Z₂).trans hdp)] at e2
      exact hne (setMask_injective (e1.symm.trans e2))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Pairwise uniformity of `(hashA h a, hashB h b)`: for any `a, b : ℤ` and `x, y : ZMod p`,
exactly `p - 1` triples satisfy `hashA h a = x.val ∧ hashB h b = y.val`. -/
theorem card_hashA_hashB_eq {p : ℕ} [NeZero p] (hp : p.Prime) (a b : ℤ) (x y : ZMod p) :
    #(Finset.univ.filter fun h : HashParams p =>
      hashA h a = x.val ∧ hashB h b = y.val) = p - 1 := by
  have hbij :
      #(Finset.univ.filter fun h : HashParams p =>
        hashA h a = x.val ∧ hashB h b = y.val) =
        #(Finset.univ : Finset (ZMod p)ˣ) := by
    symm
    refine Finset.card_bij
      (fun xi _ => (⟨xi, x - (a : ZMod p) * xi.val, y - (b : ZMod p) * xi.val⟩ : HashParams p))
      (fun xi _ => ?_) (fun xi₁ _ xi₂ _ h => ?_) (fun h hh => ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩ <;>
        (dsimp only [hashA, hashB]; congr 1; ring)
    · cases h
      rfl
    · refine ⟨h.xi, Finset.mem_univ _, ?_⟩
      obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hh).2
      have hx' : (a : ZMod p) * h.xi.val + h.alpha = x := ZMod.val_injective p hx
      have hy' : (b : ZMod p) * h.xi.val + h.beta = y := ZMod.val_injective p hy
      cases h
      simp only [HashParams.mk.injEq, true_and]
      exact ⟨by linear_combination -hx', by linear_combination -hy'⟩
  rw [hbij, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp]

/-- **3-wise independence bound** ([ChanItakuraMaYu2026], §2.2, p. 8): when `a' ≢ a (mod p)`, at
most one triple `(ξ, α, β) ∈ HashParams p` hits any prescribed `(x, y, z)` at `(a, b, a')`. -/
theorem card_hashA_hashB_hashA'_le {p : ℕ} [NeZero p] (hp : p.Prime) {a b a' : ℤ}
    (hndvd : ¬(p : ℤ) ∣ a' - a) (x y z : ZMod p) :
    #(Finset.univ.filter fun h : HashParams p =>
      hashA h a = x.val ∧ hashB h b = y.val ∧ hashA h a' = z.val) ≤ 1 := by
  refine Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ => ?_
  obtain ⟨hx₁, hy₁, hz₁⟩ := (Finset.mem_filter.mp hh₁).2
  obtain ⟨hx₂, hy₂, hz₂⟩ := (Finset.mem_filter.mp hh₂).2
  have ex₁ : (a : ZMod p) * h₁.xi.val + h₁.alpha = x := ZMod.val_injective p hx₁
  have ex₂ : (a : ZMod p) * h₂.xi.val + h₂.alpha = x := ZMod.val_injective p hx₂
  have ey₁ : (b : ZMod p) * h₁.xi.val + h₁.beta = y := ZMod.val_injective p hy₁
  have ey₂ : (b : ZMod p) * h₂.xi.val + h₂.beta = y := ZMod.val_injective p hy₂
  have ez₁ : (a' : ZMod p) * h₁.xi.val + h₁.alpha = z := ZMod.val_injective p hz₁
  have ez₂ : (a' : ZMod p) * h₂.xi.val + h₂.alpha = z := ZMod.val_injective p hz₂
  let δ : ℤ := (h₁.xi.val.val : ℤ) - (h₂.xi.val.val : ℤ)
  have hδ : (δ : ZMod p) = h₁.xi.val - h₂.xi.val := by
    simp [δ]
  have hmul : (((a' - a) * δ : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hδ]
    linear_combination (ez₁ - ez₂) - (ex₁ - ex₂)
  have hdvd_prod : (p : ℤ) ∣ (a' - a) * δ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmul
  have hdvd_nat : p ∣ (a' - a).natAbs * δ.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp hdvd_prod
  have hdvd_δ : (p : ℤ) ∣ δ := by
    rcases hp.dvd_mul.mp hdvd_nat with hL | hR
    · exact absurd (Int.natCast_dvd.mpr hL) hndvd
    · exact Int.natCast_dvd.mpr hR
  have hxi_val : h₁.xi.val = h₂.xi.val := by
    have h0 : (δ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd δ p).mpr hdvd_δ
    rw [hδ] at h0
    exact sub_eq_zero.mp h0
  have hxi : h₁.xi = h₂.xi := Units.ext hxi_val
  have halpha : h₁.alpha = h₂.alpha := by linear_combination (ex₁ - ex₂) - (a : ZMod p) * hxi_val
  have hbeta : h₁.beta = h₂.beta := by linear_combination (ey₁ - ey₂) - (b : ZMod p) * hxi_val
  cases h₁; cases h₂
  simp only [HashParams.mk.injEq] at hxi halpha hbeta ⊢
  exact ⟨hxi, halpha, hbeta⟩

/-! ### False pairs and Equations (1)–(2) of §2.2 -/

/-- Colliding non-sum pairs `L = {(a', b') ∈ A × B | p ∣ a' + b' - c ∧ a' + b' ≠ c}`
([ChanItakuraMaYu2026], §2.2, p. 8). -/
@[expose] def falsePairs (p : ℕ) (A B : Finset ℤ) (c : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ B).filter fun ab => (p : ℤ) ∣ ab.1 + ab.2 - c ∧ ab.1 + ab.2 ≠ c

/-- When `c = a + b` with both `a` and `b` light modulo `p`, every `(a', b') ∈ falsePairs p A B c`
has `a' ≢ a (mod p)`. -/
theorem not_dvd_of_mem_falsePairs {p : ℕ} {A B : Finset ℤ} {a b c a' b' : ℤ}
    (ha : a ∈ A) (hb : b ∈ B) (hab : a + b = c)
    (haL : a ∉ heavy A p) (hbL : b ∉ heavy B p)
    (hmem : (a', b') ∈ falsePairs p A B c) : ¬(p : ℤ) ∣ a' - a := by
  intro hdvd
  obtain ⟨hab', hsum_dvd, hsum_ne⟩ := Finset.mem_filter.mp hmem
  obtain ⟨ha', hb'⟩ := Finset.mem_product.mp hab'
  rcases eq_or_ne a' a with rfl | haa'
  · have hbb' : b' ≠ b := fun h => hsum_ne (by omega)
    refine hbL (Finset.mem_filter.mpr ⟨hb, b', hb', hbb', ?_⟩)
    have : b - b' = -(a' + b' - c) := by omega
    rw [this]
    exact dvd_neg.mpr hsum_dvd
  · refine haL (Finset.mem_filter.mpr ⟨ha, a', ha', haa', ?_⟩)
    have : a - a' = -(a' - a) := by ring
    rw [this]
    exact dvd_neg.mpr hdvd

/-- Prime `p` is good for query `c` relative to `(A, B, t)` when `4 * |L| * C(2t, t) ≤ p - 1`
([ChanItakuraMaYu2026], §2.2, eq. (1), p. 8). -/
@[expose] def GoodPrime (p t : ℕ) (A B : Finset ℤ) (c : ℤ) : Prop :=
  4 * #(falsePairs p A B c) * (2 * t).choose t ≤ p - 1

instance instDecidableGoodPrime (p t : ℕ) (A B : Finset ℤ) (c : ℤ) :
    Decidable (GoodPrime p t A B c) := by
  unfold GoodPrime
  infer_instance

/-- **Equation (1) of [ChanItakuraMaYu2026], §2.2 (p. 8)**: conditioned on `hashA h a = setMask X`
and `hashB h b = setMask Y` for disjoint `X, Y` of size `t`, the number of triples with `τ(c) ≠ 0`
is at most `|L| * C(2t, t)`. -/
theorem card_fiber_tau_ne_zero_le {p d t : ℕ} [NeZero p] (hp : p.Prime) (hdp : 2 ^ d < p)
    {A B : Finset ℤ} {a b c : ℤ} (ha : a ∈ A) (hb : b ∈ B) (hab : a + b = c)
    (haL : a ∉ heavy A p) (hbL : b ∉ heavy B p)
    {X Y : Finset (Fin d)} (hX : #X = t) (hY : #Y = t) (hdj : Disjoint X Y) :
    #(Finset.univ.filter fun h : HashParams p =>
      hashA h a = setMask X ∧ hashB h b = setMask Y ∧ tau p d t h A B c ≠ 0) ≤
      #(falsePairs p A B c) * (2 * t).choose t := by
  let S := falsePairs p A B c ×ˢ (X ∪ Y).powersetCard t
  have hsub :
      (Finset.univ.filter fun h : HashParams p =>
        hashA h a = setMask X ∧ hashB h b = setMask Y ∧ tau p d t h A B c ≠ 0) ⊆
        S.biUnion fun q =>
          Finset.univ.filter fun h : HashParams p =>
            hashA h a = ((setMask X : ℕ) : ZMod p).val ∧
            hashB h b = ((setMask Y : ℕ) : ZMod p).val ∧
            hashA h q.1.1 = ((setMask q.2 : ℕ) : ZMod p).val := by
    intro h hh
    obtain ⟨hha, hhb, htau⟩ := (Finset.mem_filter.mp hh).2
    have hhc : hashC h c = setMask (X ∪ Y) := by
      have hlt : setMask X + setMask Y < p := by
        rw [← setMask_union_of_disjoint hdj]
        exact (setMask_lt _).trans hdp
      rw [← hab, ← hashA_add_hashB_mod, hha, hhb, Nat.mod_eq_of_lt hlt,
        setMask_union_of_disjoint hdj]
    have hex : ∃ ab' ∈ matchingPairs p d t h A B c, ab'.1 + ab'.2 ≠ c := by
      by_contra hall
      push Not at hall
      refine htau (Finset.sum_eq_zero fun ab' hab' => ?_)
      rw [hall ab' hab', sub_self, zero_pow two_ne_zero]
    obtain ⟨⟨a', b'⟩, hab', hne⟩ := hex
    obtain ⟨hmem_ab', hdj', hunion'⟩ := Finset.mem_filter.mp hab'
    obtain ⟨ha'act, hb'act⟩ := Finset.mem_product.mp hmem_ab'
    obtain ⟨ha'sdiff, ha'lt, ha'card⟩ := Finset.mem_filter.mp ha'act
    obtain ⟨hb'sdiff, hb'lt, _⟩ := Finset.mem_filter.mp hb'act
    have hdvd : (p : ℤ) ∣ a' + b' - c :=
      (disjoint_union_bitSet_iff_dvd hdp h ha'lt hb'lt (hhc ▸ setMask_lt _) hdj').mp hunion'
    have hLmem : (a', b') ∈ falsePairs p A B c :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_sdiff.mp ha'sdiff).1, (Finset.mem_sdiff.mp hb'sdiff).1⟩, hdvd, hne⟩
    have hX'sub : bitSet d (hashA h a') ⊆ X ∪ Y := by
      rw [← bitSet_setMask (X ∪ Y), ← hhc, ← hunion']
      exact Finset.subset_union_left
    refine Finset.mem_biUnion.mpr ⟨((a', b'), bitSet d (hashA h a')),
      Finset.mem_product.mpr ⟨hLmem, Finset.mem_powersetCard.mpr ⟨hX'sub, ha'card⟩⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ZMod.val_natCast_of_lt ((setMask_lt X).trans hdp),
      ZMod.val_natCast_of_lt ((setMask_lt Y).trans hdp),
      ZMod.val_natCast_of_lt ((setMask_lt _).trans hdp),
      setMask_bitSet ha'lt]
    exact ⟨hha, hhb, rfl⟩
  calc
    #(Finset.univ.filter fun h : HashParams p =>
        hashA h a = setMask X ∧ hashB h b = setMask Y ∧ tau p d t h A B c ≠ 0)
        ≤ #(S.biUnion fun q =>
            Finset.univ.filter fun h : HashParams p =>
              hashA h a = ((setMask X : ℕ) : ZMod p).val ∧
              hashB h b = ((setMask Y : ℕ) : ZMod p).val ∧
              hashA h q.1.1 = ((setMask q.2 : ℕ) : ZMod p).val) := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ S, #(Finset.univ.filter fun h : HashParams p =>
            hashA h a = ((setMask X : ℕ) : ZMod p).val ∧
            hashB h b = ((setMask Y : ℕ) : ZMod p).val ∧
            hashA h q.1.1 = ((setMask q.2 : ℕ) : ZMod p).val) := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ S, 1 := Finset.sum_le_sum fun q hq =>
          card_hashA_hashB_hashA'_le hp
            (not_dvd_of_mem_falsePairs ha hb hab haL hbL (Finset.mem_product.mp hq).1) _ _ _
    _ = #S := by simp
    _ = #(falsePairs p A B c) * (2 * t).choose t := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_union_of_disjoint hdj,
            hX, hY, two_mul]

/-- Conditional on `hashA h a = setMask X` and `hashB h b = setMask Y` (disjoint of size `t`),
every triple with `τ(c) = 0` accepts `c`. -/
private theorem trialAccepts_of_fiber {p d t : ℕ} (hdp : 2 ^ d < p) {h : HashParams p}
    {A B : Finset ℤ} {a b c : ℤ} (ha : a ∈ A) (hb : b ∈ B) (hab : a + b = c)
    (haL : a ∉ heavy A p) (hbL : b ∉ heavy B p)
    {X Y : Finset (Fin d)} (hX : #X = t) (hY : #Y = t) (hdj : Disjoint X Y)
    (hha : hashA h a = setMask X) (hhb : hashB h b = setMask Y)
    (htau : tau p d t h A B c = 0) : trialAccepts p d t h A B c := by
  have : NeZero p := ⟨(lt_trans (Nat.two_pow_pos d) hdp).ne'⟩
  have hhc : hashC h c = setMask (X ∪ Y) := by
    have hlt : setMask X + setMask Y < p := by
      rw [← setMask_union_of_disjoint hdj]
      exact (setMask_lt _).trans hdp
    rw [← hab, ← hashA_add_hashB_mod, hha, hhb, Nat.mod_eq_of_lt hlt,
      setMask_union_of_disjoint hdj]
  have ha_act : a ∈ activeA p d t h A :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, haL⟩, hha ▸ setMask_lt X, by
      rw [hha, bitSet_setMask, hX]⟩
  have hb_act : b ∈ activeB p d t h B :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbL⟩, hhb ▸ setMask_lt Y, by
      rw [hhb, bitSet_setMask, hY]⟩
  have hab_match : (a, b) ∈ matchingPairs p d t h A B c :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha_act, hb_act⟩, by
      rw [hha, hhb, hhc, bitSet_setMask, bitSet_setMask, bitSet_setMask]
      exact ⟨hdj, rfl⟩⟩
  refine ⟨hhc ▸ setMask_lt _, ?_, Finset.card_pos.mpr ⟨(a, b), hab_match⟩, htau⟩
  rw [hhc, bitSet_setMask, Finset.card_union_of_disjoint hdj, hX, hY, two_mul]

/-- **Equation (2) of [ChanItakuraMaYu2026], §2.2 (p. 8)**: for a good prime `p > 2^d` and any
light witness `a + b = c`, at least `(3 / 4) * C(d, 2t) * C(2t, t) * (p - 1)` triples in
`HashParams p` accept `c`. -/
theorem card_trialAccepts_ge_of_goodPrime {p d t : ℕ} [NeZero p] (hp : p.Prime) (hdp : 2 ^ d < p)
    {A B : Finset ℤ} {a b c : ℤ} (ha : a ∈ A) (hb : b ∈ B) (hab : a + b = c)
    (haL : a ∉ heavy A p) (hbL : b ∉ heavy B p) (hgood : GoodPrime p t A B c) :
    3 * d.choose (2 * t) * (2 * t).choose t * (p - 1) ≤
      4 * #(Finset.univ.filter fun h : HashParams p => trialAccepts p d t h A B c) := by
  let P : Finset (Σ _ : Finset (Fin d), Finset (Fin d)) :=
    ((Finset.univ : Finset (Fin d)).powersetCard (2 * t)).sigma fun Z => Z.powersetCard t
  let fiber (q : Σ _ : Finset (Fin d), Finset (Fin d)) : Finset (HashParams p) :=
    Finset.univ.filter fun h : HashParams p =>
      hashA h a = setMask q.2 ∧ hashB h b = setMask (q.1 \ q.2) ∧ trialAccepts p d t h A B c
  have hsub : P.biUnion fiber ⊆
      Finset.univ.filter fun h : HashParams p => trialAccepts p d t h A B c := by
    intro h hh
    obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.mp hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.2.2⟩
  have hdisj : (P : Set _).PairwiseDisjoint fiber := by
    intro q₁ hq₁ q₂ hq₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro h h₁ h₂
    obtain ⟨hX₁, hY₁, -⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨hX₂, hY₂, -⟩ := (Finset.mem_filter.mp h₂).2
    have hXeq : q₁.2 = q₂.2 := setMask_injective (hX₁.symm.trans hX₂)
    have hYeq : q₁.1 \ q₁.2 = q₂.1 \ q₂.2 := setMask_injective (hY₁.symm.trans hY₂)
    have hsub₁ : q₁.2 ⊆ q₁.1 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq₁).2).1
    have hsub₂ : q₂.2 ⊆ q₂.1 := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq₂).2).1
    have hZeq : q₁.1 = q₂.1 := by
      rw [← Finset.union_sdiff_of_subset hsub₁, ← Finset.union_sdiff_of_subset hsub₂, hYeq, hXeq]
    exact hne (Sigma.ext hZeq (heq_of_eq hXeq))
  have hfiber_lb : ∀ q ∈ P, 3 * (p - 1) ≤ 4 * #(fiber q) := by
    intro q hq
    obtain ⟨hZ, hX⟩ := Finset.mem_sigma.mp hq
    have hZcard : #q.1 = 2 * t := (Finset.mem_powersetCard.mp hZ).2
    obtain ⟨hXsub, hXcard⟩ := Finset.mem_powersetCard.mp hX
    have hYcard : #(q.1 \ q.2) = t := by
      rw [Finset.card_sdiff_of_subset hXsub, hZcard, hXcard]
      omega
    have hdj : Disjoint q.2 (q.1 \ q.2) := disjoint_sdiff_self_right
    let E := Finset.univ.filter fun h : HashParams p =>
      hashA h a = setMask q.2 ∧ hashB h b = setMask (q.1 \ q.2)
    have hEcard : #E = p - 1 := by
      simpa only [E, ZMod.val_natCast_of_lt ((setMask_lt q.2).trans hdp),
        ZMod.val_natCast_of_lt ((setMask_lt (q.1 \ q.2)).trans hdp)] using
        card_hashA_hashB_eq hp a b (setMask q.2 : ZMod p) (setMask (q.1 \ q.2) : ZMod p)
    have hbad := card_fiber_tau_ne_zero_le hp hdp ha hb hab haL hbL hXcard hYcard hdj
    have hpart : E ⊆ fiber q ∪ Finset.univ.filter (fun h : HashParams p =>
        hashA h a = setMask q.2 ∧ hashB h b = setMask (q.1 \ q.2) ∧ tau p d t h A B c ≠ 0) := by
      intro h hh
      obtain ⟨hha, hhb⟩ := (Finset.mem_filter.mp hh).2
      by_cases htau : tau p d t h A B c = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hha, hhb,
          trialAccepts_of_fiber hdp ha hb hab haL hbL hXcard hYcard hdj hha hhb htau⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hha, hhb, htau⟩)
    have hle : p - 1 ≤ #(fiber q) + #(falsePairs p A B c) * (2 * t).choose t := by
      calc
        p - 1 = #E := hEcard.symm
        _ ≤ #(fiber q ∪ _) := Finset.card_le_card hpart
        _ ≤ #(fiber q) + _ := Finset.card_union_le _ _
        _ ≤ #(fiber q) + #(falsePairs p A B c) * (2 * t).choose t := Nat.add_le_add_left hbad _
    have hg : 4 * (#(falsePairs p A B c) * (2 * t).choose t) ≤ p - 1 := by
      simpa [GoodPrime, mul_assoc] using hgood
    omega
  have hPcard : #P = d.choose (2 * t) * (2 * t).choose t := by
    rw [Finset.card_sigma]
    calc
      ∑ Z ∈ (Finset.univ : Finset (Fin d)).powersetCard (2 * t), #(Z.powersetCard t)
          = ∑ _Z ∈ (Finset.univ : Finset (Fin d)).powersetCard (2 * t), (2 * t).choose t :=
            Finset.sum_congr rfl fun Z hZ => by
              rw [Finset.card_powersetCard, (Finset.mem_powersetCard.mp hZ).2]
      _ = d.choose (2 * t) * (2 * t).choose t := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
  calc
    3 * d.choose (2 * t) * (2 * t).choose t * (p - 1)
        = #P * (3 * (p - 1)) := by rw [hPcard]; ring
    _ = ∑ _q ∈ P, 3 * (p - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ q ∈ P, 4 * #(fiber q) := Finset.sum_le_sum hfiber_lb
    _ = 4 * ∑ q ∈ P, #(fiber q) := (Finset.mul_sum _ _ _).symm
    _ = 4 * #(P.biUnion fiber) := by rw [Finset.card_biUnion hdisj]
    _ ≤ 4 * #(Finset.univ.filter fun h : HashParams p => trialAccepts p d t h A B c) :=
          Nat.mul_le_mul_left 4 (Finset.card_le_card hsub)

/-! ### Dyadic prime-window density, divisor counting, and Markov bound -/

/-- The dyadic prime window `(2^d, 2^(d + 1)]` ([ChanItakuraMaYu2026], §2.2, p. 7). -/
@[expose] def primeWindow (d : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 ^ d) (2 ^ (d + 1))).filter Nat.Prime

theorem prime_of_mem_primeWindow {d p : ℕ} (hp : p ∈ primeWindow d) : p.Prime :=
  (Finset.mem_filter.mp hp).2

theorem two_pow_lt_of_mem_primeWindow {d p : ℕ} (hp : p ∈ primeWindow d) : 2 ^ d < p :=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1

theorem le_two_pow_succ_of_mem_primeWindow {d p : ℕ} (hp : p ∈ primeWindow d) :
    p ≤ 2 ^ (d + 1) :=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2

private theorem not_prime_two_pow {k : ℕ} (hk : 2 ≤ k) : ¬(2 ^ k).Prime := by
  intro hp
  have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hgt : 2 < 2 ^ k := calc
    2 < 4 := by decide
    _ = 2 ^ 2 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.two_pos hk
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega

/-- For `d ≥ 2`, `(2^d, 2^(d + 1)]` and `[2^d, 2^(d + 1))` contain the same primes. -/
theorem primeWindow_eq_Ico {d : ℕ} (hd : 2 ≤ d) :
    primeWindow d = (Finset.Ico (2 ^ d) (2 ^ (d + 1))).filter Nat.Prime := by
  ext p
  simp only [primeWindow, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlt, hle⟩, hp⟩
    refine ⟨⟨hlt.le, lt_of_le_of_ne hle fun heq => not_prime_two_pow (by omega) (heq ▸ hp)⟩, hp⟩
  · rintro ⟨⟨hle, hlt⟩, hp⟩
    refine ⟨⟨lt_of_le_of_ne hle fun heq => not_prime_two_pow hd (heq.symm ▸ hp), hlt.le⟩, hp⟩

/-- **Prime density in `(2^d, 2^(d + 1)]`**: for `d ≥ 2`, `2^d ≤ 3 * (d + 1) * #(primeWindow d)`,
by `Nat.two_pow_sub_one_le_three_mul_card_primes`. -/
theorem two_pow_le_three_mul_card_primeWindow {d : ℕ} (hd : 2 ≤ d) :
    2 ^ d ≤ 3 * (d + 1) * #(primeWindow d) := by
  rw [primeWindow_eq_Ico hd]
  simpa only [Nat.add_sub_cancel] using
    Nat.two_pow_sub_one_le_three_mul_card_primes (n := d + 1) (by omega)

theorem primeWindow_nonempty {d : ℕ} (hd : 2 ≤ d) : (primeWindow d).Nonempty := by
  refine Finset.card_pos.mp ?_
  have h := two_pow_le_three_mul_card_primeWindow hd
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  by_contra h0
  have hzero : #(primeWindow d) = 0 := by omega
  rw [hzero, mul_zero] at h
  omega

/-- **Dyadic prime-divisor bound** ([ChanItakuraMaYu2026], §2.2, p. 7): a nonzero integer `z` with
`|z| ≤ M` has at most `(log₂ M) / d` prime divisors in `(2^d, 2^(d + 1)]`. -/
theorem card_filter_dvd_primeWindow_mul_le {d M : ℕ} {z : ℤ} (hz : z ≠ 0) (hM : |z| ≤ (M : ℤ)) :
    #((primeWindow d).filter fun p : ℕ => (p : ℤ) ∣ z) * d ≤ Nat.log 2 M := by
  set S := (primeWindow d).filter fun p : ℕ => (p : ℤ) ∣ z
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · rw [h0, zero_mul]
    exact Nat.zero_le _
  have hdvd : (∏ p ∈ S, p) ∣ z.natAbs :=
    Finset.prod_primes_dvd z.natAbs
      (fun p hp => (prime_of_mem_primeWindow (Finset.mem_filter.mp hp).1).prime)
      (fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp hp).2)
  have hnatAbs_le : z.natAbs ≤ M := by
    exact_mod_cast (by simpa [Int.natCast_natAbs] using hM : (z.natAbs : ℤ) ≤ (M : ℤ))
  have hprod_le : ∏ p ∈ S, p ≤ M :=
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd).trans hnatAbs_le
  have hpow_le : 2 ^ (#S * d) ≤ ∏ p ∈ S, p := by
    calc
      2 ^ (#S * d) = ∏ _p ∈ S, 2 ^ d := by rw [Finset.prod_const, ← pow_mul, mul_comm]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp =>
            (two_pow_lt_of_mem_primeWindow (Finset.mem_filter.mp hp).1).le
  exact Nat.le_log_of_pow_le Nat.one_lt_two (hpow_le.trans hprod_le)

/-- **Expected bad elements in `primeWindow d`** ([ChanItakuraMaYu2026], §2.2, p. 7):
`(∑ p ∈ primeWindow d, #(heavy S p)) * d ≤ #S^2 * log₂(2U)` for `Bdd U S`. -/
theorem sum_card_heavy_primeWindow_mul_le {d U : ℕ} {S : Finset ℤ} (hS : Bdd U S) :
    (∑ p ∈ primeWindow d, #(heavy S p)) * d ≤ #S ^ 2 * Nat.log 2 (2 * U) := by
  calc
    (∑ p ∈ primeWindow d, #(heavy S p)) * d
        ≤ (∑ p ∈ primeWindow d, coll S p) * d :=
          Nat.mul_le_mul_right d (Finset.sum_le_sum fun p _ => card_heavy_le_coll S p)
    _ = (∑ ab ∈ S.offDiag, #((primeWindow d).filter fun p : ℕ => (p : ℤ) ∣ ab.1 - ab.2)) * d := by
          congr 1
          simp_rw [coll, Finset.card_filter]
          exact Finset.sum_comm
    _ = ∑ ab ∈ S.offDiag, #((primeWindow d).filter fun p : ℕ => (p : ℤ) ∣ ab.1 - ab.2) * d :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ _ab ∈ S.offDiag, Nat.log 2 (2 * U) := by
          refine Finset.sum_le_sum fun ab hab => ?_
          obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
          exact card_filter_dvd_primeWindow_mul_le (sub_ne_zero.mpr hne)
            ((abs_sub ab.1 ab.2).trans (by
              have := hS ab.1 ha
              have := hS ab.2 hb
              push_cast
              linarith))
    _ = #S.offDiag * Nat.log 2 (2 * U) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ #S ^ 2 * Nat.log 2 (2 * U) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Finset.offDiag_card, sq]
          exact Nat.sub_le _ _

/-- **Expected false pairs in `primeWindow d`** ([ChanItakuraMaYu2026], §2.2, p. 8):
`(∑ p ∈ primeWindow d, #(falsePairs p A B c)) * d ≤ (#A * #B) * log₂(3U)`. -/
theorem sum_card_falsePairs_primeWindow_mul_le {d U : ℕ} {A B : Finset ℤ} {c : ℤ}
    (hA : Bdd U A) (hB : Bdd U B) (hc : |c| ≤ (U : ℤ)) :
    (∑ p ∈ primeWindow d, #(falsePairs p A B c)) * d ≤ (#A * #B) * Nat.log 2 (3 * U) := by
  let D := (A ×ˢ B).filter fun ab => ab.1 + ab.2 ≠ c
  have hrewrite :
      ∑ p ∈ primeWindow d, #(falsePairs p A B c) =
        ∑ p ∈ primeWindow d, #(D.filter fun ab => (p : ℤ) ∣ ab.1 + ab.2 - c) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    ext ab
    simp only [falsePairs, D, Finset.mem_filter]
    tauto
  calc
    (∑ p ∈ primeWindow d, #(falsePairs p A B c)) * d
        = (∑ ab ∈ D, #((primeWindow d).filter fun p : ℕ => (p : ℤ) ∣ ab.1 + ab.2 - c)) * d := by
          rw [hrewrite]
          congr 1
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
    _ = ∑ ab ∈ D, #((primeWindow d).filter fun p : ℕ => (p : ℤ) ∣ ab.1 + ab.2 - c) * d :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ _ab ∈ D, Nat.log 2 (3 * U) := by
          refine Finset.sum_le_sum fun ab hab => ?_
          obtain ⟨habAB, hne⟩ := Finset.mem_filter.mp hab
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp habAB
          refine card_filter_dvd_primeWindow_mul_le (sub_ne_zero.mpr hne) ?_
          have h1 : |ab.1 + ab.2 - c| ≤ |ab.1| + |ab.2| + |c| := by
            linarith [abs_sub (ab.1 + ab.2) c, abs_add_le ab.1 ab.2]
          have := hA ab.1 ha
          have := hB ab.2 hb
          push_cast
          linarith
    _ = #D * Nat.log 2 (3 * U) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (#A * #B) * Nat.log 2 (3 * U) := by
          refine Nat.mul_le_mul_right _ ?_
          exact (Finset.card_filter_le (A ×ˢ B) _).trans_eq (Finset.card_product A B)

/-- **Markov bound for `GoodPrime`** ([ChanItakuraMaYu2026], §2.2, p. 8): if
`12 * K * (d + 1) * (#A * #B) * C(2t, t) * log₂(3U) ≤ d * 2^(2d)`, then at most a `1 / K`
fraction of primes in `primeWindow d` fail `GoodPrime p t A B c`. -/
theorem card_not_goodPrime_mul_le {d t U K : ℕ} (hd : 2 ≤ d)
    {A B : Finset ℤ} {c : ℤ} (hA : Bdd U A) (hB : Bdd U B) (hc : |c| ≤ (U : ℤ))
    (hcond : 12 * K * (d + 1) * (#A * #B) * (2 * t).choose t * Nat.log 2 (3 * U) ≤
      d * 2 ^ (2 * d)) :
    #((primeWindow d).filter fun p => ¬GoodPrime p t A B c) * K ≤ #(primeWindow d) := by
  set bad := (primeWindow d).filter fun p => ¬GoodPrime p t A B c
  have hbad_sum :
      #bad * 2 ^ d ≤ ∑ p ∈ primeWindow d, 4 * #(falsePairs p A B c) * (2 * t).choose t := by
    calc
      #bad * 2 ^ d = ∑ _p ∈ bad, 2 ^ d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ bad, 4 * #(falsePairs p A B c) * (2 * t).choose t := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hpW, hng⟩ := Finset.mem_filter.mp hp
            have hlt : 2 ^ d < p := two_pow_lt_of_mem_primeWindow hpW
            unfold GoodPrime at hng
            omega
      _ ≤ ∑ p ∈ primeWindow d, 4 * #(falsePairs p A B c) * (2 * t).choose t :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hfalse := sum_card_falsePairs_primeWindow_mul_le (d := d) hA hB hc
  have hdens := two_pow_le_three_mul_card_primeWindow hd
  have hpos : 0 < 3 * (d + 1) * d * 2 ^ d := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    3 * (d + 1) * d * 2 ^ d * (#bad * K)
        = 3 * K * (d + 1) * ((#bad * 2 ^ d) * d) := by ring
    _ ≤ 3 * K * (d + 1) *
          ((∑ p ∈ primeWindow d, 4 * #(falsePairs p A B c) * (2 * t).choose t) * d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right d hbad_sum)
    _ = 12 * K * (d + 1) * (2 * t).choose t *
          ((∑ p ∈ primeWindow d, #(falsePairs p A B c)) * d) := by
          have hpull :
              ∑ p ∈ primeWindow d, 4 * #(falsePairs p A B c) * (2 * t).choose t =
                4 * (2 * t).choose t * ∑ p ∈ primeWindow d, #(falsePairs p A B c) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
          rw [hpull]
          ring
    _ ≤ 12 * K * (d + 1) * (2 * t).choose t * ((#A * #B) * Nat.log 2 (3 * U)) :=
          Nat.mul_le_mul_left _ hfalse
    _ = 12 * K * (d + 1) * (#A * #B) * (2 * t).choose t * Nat.log 2 (3 * U) := by ring
    _ ≤ d * 2 ^ (2 * d) := hcond
    _ = d * 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]; ring
    _ ≤ d * 2 ^ d * (3 * (d + 1) * #(primeWindow d)) := Nat.mul_le_mul_left _ hdens
    _ = 3 * (d + 1) * d * 2 ^ d * #(primeWindow d) := by ring

/-! ### Finite randomized experiment, amplification, and expected work -/

/-- Lower bound on the single-trial detection probability for a good prime in `primeWindow d`
([ChanItakuraMaYu2026], §2.2, eq. (2), p. 8). -/
@[expose] noncomputable def singleTrialProb (d t : ℕ) : ℝ :=
  (3 / 4 : ℝ) * ((d.choose (2 * t) * (2 * t).choose t : ℕ) : ℝ) / ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2

theorem singleTrialProb_nonneg (d t : ℕ) : 0 ≤ singleTrialProb d t := by
  unfold singleTrialProb
  positivity

/-- One outer prime round with `μ` independent uniform hash trials: samples `p ∈ primeWindow d`
and `hs : Fin μ → HashParams p`, reporting every `c ∈ C` accepted by `badAccepts` or by at least
one trial `trialAccepts`. -/
@[expose] noncomputable def oneRound (d t μ : ℕ) (hd : 2 ≤ d) (A B C : Finset ℤ) :
    PMF (Finset ℤ) :=
  letI : Nonempty {p // p ∈ primeWindow d} :=
    let ⟨p, hp⟩ := primeWindow_nonempty hd
    ⟨⟨p, hp⟩⟩
  (uniformOfFintype {p // p ∈ primeWindow d}).bind fun p =>
    letI : NeZero p.val := ⟨(prime_of_mem_primeWindow p.property).ne_zero⟩
    letI : Nonempty (HashParams p.val) := ⟨⟨1, 0, 0⟩⟩
    (uniformOfFintype (Fin μ → HashParams p.val)).map fun hs =>
      C.filter fun c =>
        badAccepts p.val A B c ∨ ∃ i : Fin μ, trialAccepts p.val d t (hs i) A B c

/-- `R` independent repetitions of `oneRound`, taking the union of reported queries. -/
@[expose] noncomputable def amplified (d t μ : ℕ) (hd : 2 ≤ d) (A B C : Finset ℤ) :
    ℕ → PMF (Finset ℤ)
  | 0 => PMF.pure ∅
  | R + 1 =>
    (oneRound d t μ hd A B C).bind fun S₁ =>
      (amplified d t μ hd A B C R).map fun S₂ => S₁ ∪ S₂

/-- **Zero false positives for `oneRound`**: every reported element belongs to `C ∩ (A + B)`. -/
theorem mem_sumset_of_mem_oneRound {d t μ : ℕ} {hd : 2 ≤ d} {A B C S : Finset ℤ}
    (hS : S ∈ (oneRound d t μ hd A B C).support) {c : ℤ} (hc : c ∈ S) :
    c ∈ C ∧ ∃ a ∈ A, ∃ b ∈ B, a + b = c := by
  simp only [oneRound, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hS
  obtain ⟨p, -, hs, -, rfl⟩ := hS
  obtain ⟨hcC, hacc⟩ := Finset.mem_filter.mp hc
  refine ⟨hcC, ?_⟩
  rcases hacc with hbad | ⟨i, htr⟩
  · exact exists_sum_of_badAccepts hbad
  · exact exists_sum_of_trialAccepts htr

/-- **Zero false positives for `amplified`**: every reported element in the support belongs to
`C ∩ (A + B)`. -/
theorem mem_sumset_of_mem_amplified {d t μ R : ℕ} {hd : 2 ≤ d} {A B C S : Finset ℤ}
    (hS : S ∈ (amplified d t μ hd A B C R).support) {c : ℤ} (hc : c ∈ S) :
    c ∈ C ∧ ∃ a ∈ A, ∃ b ∈ B, a + b = c := by
  induction R generalizing S with
  | zero =>
    simp only [amplified, PMF.support_pure, Set.mem_singleton_iff] at hS
    subst hS
    exact absurd hc (Finset.notMem_empty c)
  | succ R ih =>
    simp only [amplified, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hS
    obtain ⟨S₁, hS₁, S₂, hS₂, rfl⟩ := hS
    rcases Finset.mem_union.mp hc with hc₁ | hc₂
    · exact mem_sumset_of_mem_oneRound hS₁ hc₁
    · exact ih hS₂ hc₂

/-- Product-space failure bound for `μ` i.i.d. uniform trials. -/
private theorem toOuterMeasure_pi_all_fail_toReal {α : Type*} [Fintype α] [Nonempty α]
    (μ : ℕ) (P : α → Prop) [DecidablePred P] :
    ((uniformOfFintype (Fin μ → α)).toOuterMeasure {f | ∀ i, ¬P (f i)}).toReal =
      (((Finset.univ.filter fun x : α => ¬P x).card : ℝ) / Fintype.card α) ^ μ := by
  rw [toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have heq :
      (Finset.univ.filter fun f : Fin μ → α => f ∈ {f | ∀ i, ¬P (f i)}) =
        Fintype.piFinset fun _ : Fin μ => Finset.univ.filter fun x : α => ¬P x := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow, ← div_pow]

/-- **Single-round per-query miss bound** ([ChanItakuraMaYu2026], §2.2, p. 9): under the Markov
good-prime condition (`K = 10`) and `exp (-μ * singleTrialProb d t) ≤ 1 / 10`, any `c ∈ C ∩ (A + B)`
is missed by `oneRound` with probability at most `1 / 5`. -/
theorem prob_miss_oneRound_le {d t μ U : ℕ} (hd : 2 ≤ d) {A B C : Finset ℤ}
    (hA : Bdd U A) (hB : Bdd U B) {c : ℤ} (hcC : c ∈ C) (hcU : |c| ≤ (U : ℤ))
    (hsum : ∃ a ∈ A, ∃ b ∈ B, a + b = c)
    (hmarkov : 120 * (d + 1) * (#A * #B) * (2 * t).choose t * Nat.log 2 (3 * U) ≤
      d * 2 ^ (2 * d))
    (htrials : Real.exp (-(μ : ℝ) * singleTrialProb d t) ≤ 1 / 10) :
    ((oneRound d t μ hd A B C).toOuterMeasure {S | c ∉ S}).toReal ≤ 1 / 5 := by
  have : Nonempty {p // p ∈ primeWindow d} :=
    let ⟨p, hp⟩ := primeWindow_nonempty hd
    ⟨⟨p, hp⟩⟩
  let goodSet : Set {p // p ∈ primeWindow d} := {p | GoodPrime p.val t A B c}
  have hstep :
      ∀ p ∈ (uniformOfFintype {p // p ∈ primeWindow d}).support, p ∈ goodSet →
        letI : NeZero p.val := ⟨(prime_of_mem_primeWindow p.property).ne_zero⟩
        letI : Nonempty (HashParams p.val) := ⟨⟨1, 0, 0⟩⟩
        (((uniformOfFintype (Fin μ → HashParams p.val)).map fun hs =>
            C.filter fun c' => badAccepts p.val A B c' ∨
              ∃ i : Fin μ, trialAccepts p.val d t (hs i) A B c').toOuterMeasure
            {S | c ∉ S}).toReal ≤ 1 / 10 := by
    intro p _ hpgood
    have : NeZero p.val := ⟨(prime_of_mem_primeWindow p.property).ne_zero⟩
    have : Nonempty (HashParams p.val) := ⟨⟨1, 0, 0⟩⟩
    have hp_prime : p.val.Prime := prime_of_mem_primeWindow p.property
    have hdp : 2 ^ d < p.val := two_pow_lt_of_mem_primeWindow p.property
    have hp_le : p.val ≤ 2 ^ (d + 1) := le_two_pow_succ_of_mem_primeWindow p.property
    rw [PMF.toOuterMeasure_map_apply]
    by_cases hbad : badAccepts p.val A B c
    · have hempty :
          ((fun hs : Fin μ → HashParams p.val =>
              C.filter fun c' => badAccepts p.val A B c' ∨
                ∃ i, trialAccepts p.val d t (hs i) A B c') ⁻¹' {S | c ∉ S}) = ∅ := by
        ext hs
        simp [hcC, hbad]
      rw [hempty, MeasureTheory.OuterMeasureClass.measure_empty]
      norm_num
    · obtain ⟨a, ha, b, hb, hab⟩ := hsum
      have haL : a ∉ heavy A p.val := fun h => hbad (Or.inl ⟨a, h, b, hb, hab⟩)
      have hbL : b ∉ heavy B p.val := fun h => hbad (Or.inr ⟨a, ha, b, h, hab⟩)
      have hpre :
          ((fun hs : Fin μ → HashParams p.val =>
              C.filter fun c' => badAccepts p.val A B c' ∨
                ∃ i, trialAccepts p.val d t (hs i) A B c') ⁻¹' {S | c ∉ S}) =
            {hs | ∀ i, ¬trialAccepts p.val d t (hs i) A B c} := by
        ext hs
        simp [hcC, hbad]
      rw [hpre, toOuterMeasure_pi_all_fail_toReal μ
        (P := fun h : HashParams p.val => trialAccepts p.val d t h A B c)]
      have hacc := card_trialAccepts_ge_of_goodPrime hp_prime hdp ha hb hab haL hbL hpgood
      have hcard := card_hashParams p.val hp_prime
      have hcard_pos : (0 : ℝ) < (Fintype.card (HashParams p.val) : ℝ) := by
        rw [hcard]
        exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt hp_prime.one_lt) (pow_pos hp_prime.pos 2)
      have hfail_card :
          ((Finset.univ.filter fun h : HashParams p.val =>
              ¬trialAccepts p.val d t h A B c).card : ℝ) / Fintype.card (HashParams p.val) ≤
            1 - singleTrialProb d t := by
        have hcomp :
            #(Finset.univ.filter fun h : HashParams p.val => ¬trialAccepts p.val d t h A B c) +
              #(Finset.univ.filter fun h : HashParams p.val => trialAccepts p.val d t h A B c) =
              Fintype.card (HashParams p.val) := by
          rw [add_comm]
          simpa using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (HashParams p.val)))
            (p := fun h => trialAccepts p.val d t h A B c)
        have hq_le :
            singleTrialProb d t ≤
              (#(Finset.univ.filter fun h : HashParams p.val =>
                  trialAccepts p.val d t h A B c) : ℝ) / Fintype.card (HashParams p.val) := by
          rw [le_div_iff₀ hcard_pos, hcard]
          unfold singleTrialProb
          have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast hp_prime.pos
          have hp_leR : (p.val : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by exact_mod_cast hp_le
          have haccR :
              (3 : ℝ) * ((d.choose (2 * t) * (2 * t).choose t : ℕ) : ℝ) *
                  ((p.val - 1 : ℕ) : ℝ) ≤
                4 * (#(Finset.univ.filter fun h : HashParams p.val =>
                  trialAccepts p.val d t h A B c) : ℝ) := by
            exact_mod_cast (by simpa [mul_assoc] using hacc)
          calc
            (3 / 4 : ℝ) * ((d.choose (2 * t) * (2 * t).choose t : ℕ) : ℝ) /
                ((2 ^ (d + 1) : ℕ) : ℝ) ^ 2 * (((p.val - 1) * p.val ^ 2 : ℕ) : ℝ)
                ≤ (3 / 4 : ℝ) * ((d.choose (2 * t) * (2 * t).choose t : ℕ) : ℝ) /
                    (p.val : ℝ) ^ 2 * (((p.val - 1 : ℕ) : ℝ) * (p.val : ℝ) ^ 2) := by
                  push_cast
                  gcongr
            _ = (3 / 4 : ℝ) * ((d.choose (2 * t) * (2 * t).choose t : ℕ) : ℝ) *
                  ((p.val - 1 : ℕ) : ℝ) := by
                  field_simp [hp_pos.ne']
            _ ≤ (#(Finset.univ.filter fun h : HashParams p.val =>
                  trialAccepts p.val d t h A B c) : ℝ) := by linarith
        have hcompR :
            (#(Finset.univ.filter fun h : HashParams p.val =>
                ¬trialAccepts p.val d t h A B c) : ℝ) +
              (#(Finset.univ.filter fun h : HashParams p.val =>
                trialAccepts p.val d t h A B c) : ℝ) = Fintype.card (HashParams p.val) := by
          exact_mod_cast hcomp
        rw [le_div_iff₀ hcard_pos] at hq_le
        rw [div_le_iff₀ hcard_pos]
        linarith
      have h1sub : 1 - singleTrialProb d t ≤ Real.exp (-singleTrialProb d t) := by
        linarith [Real.add_one_le_exp (-singleTrialProb d t)]
      calc
        (((Finset.univ.filter fun h : HashParams p.val =>
            ¬trialAccepts p.val d t h A B c).card : ℝ) / Fintype.card (HashParams p.val)) ^ μ
            ≤ (Real.exp (-singleTrialProb d t)) ^ μ :=
              pow_le_pow_left₀ (by positivity) (hfail_card.trans h1sub) μ
        _ = Real.exp (-(μ : ℝ) * singleTrialProb d t) := by
              rw [← Real.exp_natCast_mul]
              ring_nf
        _ ≤ 1 / 10 := htrials
  have hbind := toOuterMeasure_bind_failure_toReal_le
    (uniformOfFintype {p // p ∈ primeWindow d}) _ goodSet {S | c ∉ S}
    (by norm_num : (0 : ℝ) ≤ 1 / 10) hstep
  have hbad_prob :
      ((uniformOfFintype {p // p ∈ primeWindow d}).toOuterMeasure goodSetᶜ).toReal ≤
        1 / 10 := by
    rw [toOuterMeasure_uniformOfFintype_toReal, Fintype.card_coe]
    have hcard_eq :
        #(Finset.univ.filter fun p : {p // p ∈ primeWindow d} => p ∈ goodSetᶜ) =
          #((primeWindow d).filter fun p => ¬GoodPrime p t A B c) := by
      refine Finset.card_bij (fun p _ => p.val)
        (fun p hp => Finset.mem_filter.mpr ⟨p.property, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    rw [hcard_eq]
    have hmk := card_not_goodPrime_mul_le (K := 10) hd hA hB hcU
      (by simpa [mul_assoc] using hmarkov)
    have hWpos : (0 : ℝ) < (#(primeWindow d) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (primeWindow_nonempty hd)
    rw [div_le_iff₀ hWpos]
    have hmkR : (#((primeWindow d).filter fun p => ¬GoodPrime p t A B c) : ℝ) * 10 ≤
        (#(primeWindow d) : ℝ) := by exact_mod_cast hmk
    linarith
  have hround_le : ((oneRound d t μ hd A B C).toOuterMeasure {S | c ∉ S}).toReal ≤
      ((uniformOfFintype {p // p ∈ primeWindow d}).toOuterMeasure goodSetᶜ).toReal + 1 / 10 :=
    hbind
  linarith

/-- **Per-query amplified miss bound**: `R` independent rounds reduce the per-query miss
probability to at most `(1 / 5)^R`. -/
theorem prob_miss_amplified_le {d t μ R U : ℕ} (hd : 2 ≤ d) {A B C : Finset ℤ}
    (hA : Bdd U A) (hB : Bdd U B) {c : ℤ} (hcC : c ∈ C) (hcU : |c| ≤ (U : ℤ))
    (hsum : ∃ a ∈ A, ∃ b ∈ B, a + b = c)
    (hmarkov : 120 * (d + 1) * (#A * #B) * (2 * t).choose t * Nat.log 2 (3 * U) ≤
      d * 2 ^ (2 * d))
    (htrials : Real.exp (-(μ : ℝ) * singleTrialProb d t) ≤ 1 / 10) :
    ((amplified d t μ hd A B C R).toOuterMeasure {S | c ∉ S}).toReal ≤ (1 / 5 : ℝ) ^ R := by
  have hone : (oneRound d t μ hd A B C).toOuterMeasure {S | c ∉ S} ≤ ENNReal.ofReal (1 / 5) :=
    (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by norm_num)).mpr
      (prob_miss_oneRound_le hd hA hB hcC hcU hsum hmarkov htrials)
  have henn :
      (amplified d t μ hd A B C R).toOuterMeasure {S | c ∉ S} ≤ (ENNReal.ofReal (1 / 5)) ^ R := by
    induction R with
    | zero =>
      simp only [amplified, pow_zero]
      exact toOuterMeasure_le_one _ _
    | succ R ih =>
      rw [pow_succ']
      refine toOuterMeasure_bind_le_mul_ennreal (oneRound d t μ hd A B C)
        (fun S₁ => (amplified d t μ hd A B C R).map fun S₂ => S₁ ∪ S₂)
        {S | c ∉ S} {S | c ∉ S} hone (fun S₁ _ hS₁ => ?_) (fun S₁ _ hS₁ => ?_)
      · rw [PMF.toOuterMeasure_map_apply]
        have hcS₁ : c ∉ S₁ := hS₁
        have hpre : ((fun S₂ => S₁ ∪ S₂) ⁻¹' {S | c ∉ S}) = {S₂ | c ∉ S₂} := by
          ext S₂
          simp [Finset.mem_union, hcS₁]
        rw [hpre]
        exact ih
      · rw [PMF.toOuterMeasure_map_apply]
        have hcS₁ : c ∈ S₁ := by simpa using hS₁
        have hempty : ((fun S₂ => S₁ ∪ S₂) ⁻¹' {S | c ∉ S}) = ∅ := by
          ext S₂
          simp [hcS₁]
        rw [hempty, MeasureTheory.OuterMeasureClass.measure_empty]
  have hfin : (ENNReal.ofReal (1 / 5 : ℝ)) ^ R ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  calc
    ((amplified d t μ hd A B C R).toOuterMeasure {S | c ∉ S}).toReal
        ≤ ((ENNReal.ofReal (1 / 5 : ℝ)) ^ R).toReal := ENNReal.toReal_mono hfin henn
    _ = (1 / 5 : ℝ) ^ R := by rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]

/-- **Simultaneous correctness across all queries `c ∈ C`** ([ChanItakuraMaYu2026], §2.2, p. 9):
`amplified` fails to output the exact sumset intersection `{c ∈ C | ∃ a ∈ A, ∃ b ∈ B, a + b = c}`
with probability at most `#C * (1 / 5)^R`. -/
theorem prob_error_amplified_le {d t μ R U : ℕ} (hd : 2 ≤ d) {A B C : Finset ℤ}
    (hA : Bdd U A) (hB : Bdd U B) (hC : Bdd U C)
    (hmarkov : 120 * (d + 1) * (#A * #B) * (2 * t).choose t * Nat.log 2 (3 * U) ≤
      d * 2 ^ (2 * d))
    (htrials : Real.exp (-(μ : ℝ) * singleTrialProb d t) ≤ 1 / 10) :
    ((amplified d t μ hd A B C R).toOuterMeasure
        {S | S ≠ C.filter fun c => ∃ a ∈ A, ∃ b ∈ B, a + b = c}).toReal ≤
      (#C : ℝ) * (1 / 5 : ℝ) ^ R := by
  let exactAns := C.filter fun c => ∃ a ∈ A, ∃ b ∈ B, a + b = c
  have hsub :
      ((amplified d t μ hd A B C R).support ∩ {S | S ≠ exactAns}) ⊆
        ⋃ c ∈ exactAns, {S | c ∉ S} := by
    intro S ⟨hsupp, hne⟩
    have hSsub : S ⊆ exactAns := fun c hc =>
      let ⟨hcC, hsum⟩ := mem_sumset_of_mem_amplified hsupp hc
      Finset.mem_filter.mpr ⟨hcC, hsum⟩
    have hnot : ¬exactAns ⊆ S := fun h => hne (Finset.Subset.antisymm hSsub h)
    obtain ⟨c, hcE, hcnotS⟩ := Finset.not_subset.mp hnot
    exact Set.mem_biUnion hcE hcnotS
  have hmeas_eq :
      (amplified d t μ hd A B C R).toOuterMeasure {S | S ≠ exactAns} =
        (amplified d t μ hd A B C R).toOuterMeasure
          ((amplified d t μ hd A B C R).support ∩ {S | S ≠ exactAns}) := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun S => ?_
    by_cases hs : S ∈ (amplified d t μ hd A B C R).support
    · by_cases hne : S ≠ exactAns <;> simp [hs, hne]
    · have h0 : amplified d t μ hd A B C R S = 0 := by simpa [PMF.mem_support_iff] using hs
      simp [hs, h0]
  rw [hmeas_eq]
  have hunion :
      ((amplified d t μ hd A B C R).toOuterMeasure
          ((amplified d t μ hd A B C R).support ∩ {S | S ≠ exactAns})).toReal ≤
        (#exactAns : ℝ) * (1 / 5 : ℝ) ^ R := by
    refine toOuterMeasure_toReal_le_card_mul (amplified d t μ hd A B C R) exactAns
      (fun c => {S | c ∉ S}) (fun S hS => by
        obtain ⟨c, hc, hmem⟩ := Set.mem_iUnion₂.mp (hsub hS)
        exact ⟨c, hc, hmem⟩) (fun c hc => ?_)
    obtain ⟨hcC, hsum⟩ := Finset.mem_filter.mp hc
    exact prob_miss_amplified_le hd hA hB hcC (hC c hcC) hsum hmarkov htrials
  have hcard_le : (#exactAns : ℝ) ≤ (#C : ℝ) := by
    exact_mod_cast Finset.card_filter_le C _
  exact hunion.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))

/-! ### Expected bad-bucket pair work and `TrimmedYates.program` convolution budget per round -/

/-- Number of bad-bucket candidate pairs `|Abad| * |B| + |A| * |Bbad|` checked for prime `p`. -/
@[expose] def roundBadWork (p : ℕ) (A B : Finset ℤ) : ℕ :=
  #(heavy A p) * #B + #A * #(heavy B p)

/-- Six-call Word-RAM instruction budget for computing `σ(c)` and `τ(c)` in one trial via
`executesList_trialInstance` ([ChanItakuraMaYu2026], Theorems 2.2–2.3). -/
@[expose] def trialConvWork (p d t s : ℕ) (h : HashParams p) (A B C : Finset ℤ) : ℕ :=
  6 * (250 * (d + 1) ^ 2 *
    (#(activeA p d t h A) + #(activeB p d t h B) + lowCount d s +
      #(activeC p d t h C) * highCount (2 * t) s))

/-- **Expected bad-bucket and convolution work per round** ([ChanItakuraMaYu2026], §2.2, pp. 7–8):
averaging `roundBadWork` over `p ∈ primeWindow d` and `μ` trials of `trialConvWork` over uniform
`h : HashParams p` yields the exact Theorem 2.3 + Theorem 2.2 work bound. -/
theorem expectedRoundWork_le {d t s μ U : ℕ} (hd : 2 ≤ d) {A B C : Finset ℤ}
    (hA : Bdd U A) (hB : Bdd U B) :
    (∑ p : {p // p ∈ primeWindow d},
        letI : NeZero p.val := ⟨(prime_of_mem_primeWindow p.property).ne_zero⟩
        (roundBadWork p.val A B : ℝ) +
          (μ : ℝ) * ((∑ h : HashParams p.val, (trialConvWork p.val d t s h A B C : ℝ)) /
            (Fintype.card (HashParams p.val) : ℝ))) / (#(primeWindow d) : ℝ) ≤
      (3 * ((d + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * U) : ℝ) / ((d : ℝ) * (2 ^ d : ℝ))) *
        ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2) +
      1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) *
        ((#A : ℝ) + (#B : ℝ) + (lowCount d s : ℝ) +
          ((d.choose (2 * t) : ℝ) / (2 ^ d : ℝ)) * (#C : ℝ) * (highCount (2 * t) s : ℝ)) := by
  have hWpos : (0 : ℝ) < (#(primeWindow d) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (primeWindow_nonempty hd)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_pos : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
  -- Split the sum into the bad-bucket part and the convolution part.
  rw [Finset.sum_add_distrib, add_div]
  refine add_le_add ?_ ?_
  · -- Part 1: average bad-bucket pair work over `primeWindow d`.
    have hsum_eq :
        ∑ p : {p // p ∈ primeWindow d}, (roundBadWork p.val A B : ℝ) =
          (∑ p ∈ primeWindow d, (#(heavy A p) : ℝ)) * (#B : ℝ) +
            (#A : ℝ) * (∑ p ∈ primeWindow d, (#(heavy B p) : ℝ)) := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (primeWindow d)
        (fun p => (roundBadWork p A B : ℝ))]
      simp only [roundBadWork, Nat.cast_add, Nat.cast_mul, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum]
    rw [hsum_eq]
    have hheavyA : (∑ p ∈ primeWindow d, (#(heavy A p) : ℝ)) * (d : ℝ) ≤
        (#A : ℝ) ^ 2 * (Nat.log 2 (2 * U) : ℝ) := by
      exact_mod_cast sum_card_heavy_primeWindow_mul_le (d := d) hA
    have hheavyB : (∑ p ∈ primeWindow d, (#(heavy B p) : ℝ)) * (d : ℝ) ≤
        (#B : ℝ) ^ 2 * (Nat.log 2 (2 * U) : ℝ) := by
      exact_mod_cast sum_card_heavy_primeWindow_mul_le (d := d) hB
    have hdens : (2 ^ d : ℝ) ≤ 3 * ((d + 1 : ℕ) : ℝ) * (#(primeWindow d) : ℝ) := by
      exact_mod_cast two_pow_le_three_mul_card_primeWindow hd
    rw [div_le_iff₀ hWpos]
    have hcomb :
        ((∑ p ∈ primeWindow d, (#(heavy A p) : ℝ)) * (#B : ℝ) +
          (#A : ℝ) * (∑ p ∈ primeWindow d, (#(heavy B p) : ℝ))) * (d : ℝ) ≤
        ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2) * (Nat.log 2 (2 * U) : ℝ) := by
      nlinarith
    have hdiv_d :
        (∑ p ∈ primeWindow d, (#(heavy A p) : ℝ)) * (#B : ℝ) +
          (#A : ℝ) * (∑ p ∈ primeWindow d, (#(heavy B p) : ℝ)) ≤
        ((Nat.log 2 (2 * U) : ℝ) / (d : ℝ)) *
          ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]
      linarith
    have hratio : (1 : ℝ) ≤ 3 * ((d + 1 : ℕ) : ℝ) * (#(primeWindow d) : ℝ) / (2 ^ d : ℝ) :=
      (one_le_div h2d_pos).mpr hdens
    calc
      (∑ p ∈ primeWindow d, (#(heavy A p) : ℝ)) * (#B : ℝ) +
          (#A : ℝ) * (∑ p ∈ primeWindow d, (#(heavy B p) : ℝ))
          ≤ ((Nat.log 2 (2 * U) : ℝ) / (d : ℝ)) *
              ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2) * 1 := by linarith
      _ ≤ ((Nat.log 2 (2 * U) : ℝ) / (d : ℝ)) *
            ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2) *
            (3 * ((d + 1 : ℕ) : ℝ) * (#(primeWindow d) : ℝ) / (2 ^ d : ℝ)) := by
            gcongr
      _ = 3 * ((d + 1 : ℕ) : ℝ) * (Nat.log 2 (2 * U) : ℝ) / ((d : ℝ) * (2 ^ d : ℝ)) *
            ((#A : ℝ) ^ 2 * (#B : ℝ) + (#A : ℝ) * (#B : ℝ) ^ 2) * (#(primeWindow d) : ℝ) := by
            field_simp [hd_pos.ne', h2d_pos.ne']
  · -- Part 2: average `μ` trials of `trialConvWork` for each `p ∈ primeWindow d`.
    let Bnd : ℝ :=
      1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) *
        ((#A : ℝ) + (#B : ℝ) + (lowCount d s : ℝ) +
          ((d.choose (2 * t) : ℝ) / (2 ^ d : ℝ)) * (#C : ℝ) * (highCount (2 * t) s : ℝ))
    have hterm : ∀ p : {p // p ∈ primeWindow d},
        letI : NeZero p.val := ⟨(prime_of_mem_primeWindow p.property).ne_zero⟩
        (μ : ℝ) * ((∑ h : HashParams p.val, (trialConvWork p.val d t s h A B C : ℝ)) /
          (Fintype.card (HashParams p.val) : ℝ)) ≤ Bnd := by
      intro p
      have : NeZero p.val := ⟨(prime_of_mem_primeWindow p.property).ne_zero⟩
      have hp_prime : p.val.Prime := prime_of_mem_primeWindow p.property
      have hdp : 2 ^ d < p.val := two_pow_lt_of_mem_primeWindow p.property
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := by exact_mod_cast hp_prime.pos
      have hp1_pos : (0 : ℝ) < ((p.val - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hp_prime.one_lt
      have hcard :
          (Fintype.card (HashParams p.val) : ℝ) = ((p.val - 1 : ℕ) : ℝ) * (p.val : ℝ) ^ 2 := by
        exact_mod_cast card_hashParams p.val hp_prime
      have hcard_pos : (0 : ℝ) < (Fintype.card (HashParams p.val) : ℝ) := by
        rw [hcard]; positivity
      have hsum_le :
          ∑ h : HashParams p.val, (trialConvWork p.val d t s h A B C : ℝ) ≤
            1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
              ((Fintype.card (HashParams p.val) : ℝ) *
                  ((#A : ℝ) + (#B : ℝ) + (lowCount d s : ℝ)) +
                (∑ h : HashParams p.val, (#(activeC p.val d t h C) : ℝ)) *
                  (highCount (2 * t) s : ℝ)) := by
        have hpt : ∀ h : HashParams p.val,
            (trialConvWork p.val d t s h A B C : ℝ) ≤
              1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
                ((#A : ℝ) + (#B : ℝ) + (lowCount d s : ℝ) +
                  (#(activeC p.val d t h C) : ℝ) * (highCount (2 * t) s : ℝ)) := by
          intro h
          have hA_le : (#(activeA p.val d t h A) : ℝ) ≤ (#A : ℝ) := by
            exact_mod_cast
              (Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.sdiff_subset)
          have hB_le : (#(activeB p.val d t h B) : ℝ) ≤ (#B : ℝ) := by
            exact_mod_cast
              (Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.sdiff_subset)
          unfold trialConvWork
          push_cast
          nlinarith
        calc
          ∑ h : HashParams p.val, (trialConvWork p.val d t s h A B C : ℝ)
              ≤ ∑ h : HashParams p.val, 1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
                  ((#A : ℝ) + (#B : ℝ) + (lowCount d s : ℝ) +
                    (#(activeC p.val d t h C) : ℝ) * (highCount (2 * t) s : ℝ)) :=
                Finset.sum_le_sum fun h _ => hpt h
          _ = 1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
                ((Fintype.card (HashParams p.val) : ℝ) *
                    ((#A : ℝ) + (#B : ℝ) + (lowCount d s : ℝ)) +
                  (∑ h : HashParams p.val, (#(activeC p.val d t h C) : ℝ)) *
                    (highCount (2 * t) s : ℝ)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, Finset.sum_mul]
      have hCsum :
          ∑ h : HashParams p.val, (#(activeC p.val d t h C) : ℝ) =
            (p.val : ℝ) * ((p.val - 1 : ℕ) : ℝ) * (d.choose (2 * t) : ℝ) * (#C : ℝ) := by
        exact_mod_cast sum_card_activeC hp_prime hdp C
      have hCavg :
          (∑ h : HashParams p.val, (#(activeC p.val d t h C) : ℝ)) /
            (Fintype.card (HashParams p.val) : ℝ) ≤
            ((d.choose (2 * t) : ℝ) / (2 ^ d : ℝ)) * (#C : ℝ) := by
        rw [hCsum, hcard]
        have heq :
            (p.val : ℝ) * ((p.val - 1 : ℕ) : ℝ) * (d.choose (2 * t) : ℝ) * (#C : ℝ) /
              (((p.val - 1 : ℕ) : ℝ) * (p.val : ℝ) ^ 2) =
            ((d.choose (2 * t) : ℝ) / (p.val : ℝ)) * (#C : ℝ) := by
          field_simp [hp_pos.ne', hp1_pos.ne']
        rw [heq]
        have h2d_le_p : (2 ^ d : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hdp.le
        gcongr
      calc
        (μ : ℝ) * ((∑ h : HashParams p.val, (trialConvWork p.val d t s h A B C : ℝ)) /
            (Fintype.card (HashParams p.val) : ℝ))
            ≤ (μ : ℝ) * (1500 * ((d + 1 : ℕ) : ℝ) ^ 2 *
                ((Fintype.card (HashParams p.val) : ℝ) *
                    ((#A : ℝ) + (#B : ℝ) + (lowCount d s : ℝ)) +
                  (∑ h : HashParams p.val, (#(activeC p.val d t h C) : ℝ)) *
                    (highCount (2 * t) s : ℝ)) / (Fintype.card (HashParams p.val) : ℝ)) := by
              gcongr
        _ = 1500 * ((d + 1 : ℕ) : ℝ) ^ 2 * (μ : ℝ) *
              ((#A : ℝ) + (#B : ℝ) + (lowCount d s : ℝ) +
                ((∑ h : HashParams p.val, (#(activeC p.val d t h C) : ℝ)) /
                  (Fintype.card (HashParams p.val) : ℝ)) * (highCount (2 * t) s : ℝ)) := by
              field_simp [hcard_pos.ne']
        _ ≤ Bnd := by
              dsimp only [Bnd]
              gcongr
    calc
      (∑ p : {p // p ∈ primeWindow d},
          letI : NeZero p.val := ⟨(prime_of_mem_primeWindow p.property).ne_zero⟩
          (μ : ℝ) * ((∑ h : HashParams p.val, (trialConvWork p.val d t s h A B C : ℝ)) /
            (Fintype.card (HashParams p.val) : ℝ))) / (#(primeWindow d) : ℝ)
          ≤ (∑ _p : {p // p ∈ primeWindow d}, Bnd) / (#(primeWindow d) : ℝ) := by
            gcongr with p _
            exact hterm p
      _ = Bnd := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hWpos.ne']

end Cslib.Algorithms.ThreeSum.SubsetConv
