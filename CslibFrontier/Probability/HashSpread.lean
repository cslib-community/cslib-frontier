/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.RandomColoring
public import CslibFrontier.Probability.EntropyConcentration
import CslibFrontier.Probability.PMF

/-!
# A hash that spreads every conditional law

The hashing step of the proof of [OpenAI2026HamiltonianPermanent, Theorem 5.1] (equation (5.2)):
for a joint law `R` of a start and a destination on finite sets, and `θ ≥ 0`, let `δ` be the mass of
the pairs whose conditional probability (given the start) exceeds `θ`. Then some map `b` from
destinations to a set `A` of `q` colors, and some set `B` of starts of mass at least
`1 - 2δ - 8θq²`, give every color conditional probability at least `1/(4q)` from every start in
`B` (`Cslib.Probability.PMF.exists_hash_spread`).

The proof is the paper's: the starts whose small atoms (conditional probability at most `θ`) carry
less than half their conditional mass have mass at most `2δ` by Markov's inequality, and a random
coloring spreads the small atoms of all but an `8θq²` fraction of the others evenly
(`Cslib.Probability.Coloring.exists_coloring`).

## Main results

* `Cslib.Probability.PMF.exists_hash_spread`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Theorem 5.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.Probability.PMF

variable {S T : Type} [Fintype S] [Fintype T]

/-- **A hash that spreads every conditional law**: for a joint law `R` of a start and a destination
and `θ ≥ 0`, some map `b` into `q` colors and some set `B` of starts of mass at least
`1 - 2δ - 8θq²` give every color conditional probability at least `1/(4q)` from every start in `B`,
where `δ` is the mass of the pairs of conditional probability above `θ`. -/
theorem exists_hash_spread (R : _root_.PMF (S × T)) {A : Type} [Fintype A] [DecidableEq A]
    [Nonempty A] {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ (b : T → A) (B : Finset S),
      1 - 2 * (∑ pair : S × T, if θ < (conditionalSnd R pair.1 pair.2).toReal then
          (R pair).toReal else 0) - 8 * θ * (Fintype.card A : ℝ) ^ 2 ≤
        ∑ s ∈ B, ((R.map Prod.fst) s).toReal ∧
      ∀ s ∈ B, ∀ a, 1 / (4 * Fintype.card A) ≤
        ∑ t ∈ univ.filter (fun t => b t = a), (conditionalSnd R s t).toReal := by
  classical
  set π : S → ℝ := fun s => ((R.map Prod.fst) s).toReal with hπ
  set c : S → T → ℝ := fun s t => (conditionalSnd R s t).toReal with hc
  set q : ℝ := ((Fintype.card A : ℕ) : ℝ) with hq
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast Fintype.card_pos
  have hπ0 : ∀ s, 0 ≤ π s := fun s => ENNReal.toReal_nonneg
  have hc0 : ∀ s t, 0 ≤ c s t := fun s t => ENNReal.toReal_nonneg
  have hcsum : ∀ s, ∑ t, c s t = 1 := fun s => Cslib.Probability.PMF.sum_toReal _
  have hπsum : ∑ s, π s = 1 := Cslib.Probability.PMF.sum_toReal _
  have hjoint : ∀ s t, (R (s, t)).toReal = π s * c s t := fun s t => by
    rw [← marginal_mul_conditionalSnd R s t, ENNReal.toReal_mul]
  -- The small atoms.
  set p : S → T → ℝ := fun s t => if c s t ≤ θ then c s t else 0 with hp
  have hp0 : ∀ s t, 0 ≤ p s t := fun s t => by simp only [hp]; split_ifs <;> simp [hc0 s t]
  have hpθ : ∀ s t, p s t ≤ θ := fun s t => by simp only [hp]; split_ifs with h <;> linarith
  set δ := ∑ pair : S × T, if θ < c pair.1 pair.2 then (R pair).toReal else 0 with hδ
  -- The mass of the large atoms is the weighted deficit of the small ones.
  have hlarge : ∀ s, ∑ t, (if θ < c s t then c s t else 0) = 1 - ∑ t, p s t := fun s => by
    rw [← hcsum s, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    simp only [hp]
    split_ifs with h1 h2 <;> linarith
  have hδeq : δ = ∑ s, π s * (1 - ∑ t, p s t) := by
    rw [hδ, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [← hlarge s, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [hjoint]
    split_ifs <;> ring
  -- The starts with at least half their mass on small atoms.
  set U₀ := univ.filter fun s => 1 / 2 ≤ ∑ t, p s t with hU₀
  have hout : ∑ s ∈ univ.filter (fun s => ¬ 1 / 2 ≤ ∑ t, p s t), π s ≤ 2 * δ := by
    rw [hδeq, mul_sum]
    calc ∑ s ∈ univ.filter (fun s => ¬ 1 / 2 ≤ ∑ t, p s t), π s
        ≤ ∑ s ∈ univ.filter (fun s => ¬ 1 / 2 ≤ ∑ t, p s t), 2 * (π s * (1 - ∑ t, p s t)) :=
          sum_le_sum fun s hs => by
            rw [mem_filter] at hs
            nlinarith [hπ0 s, hs.2]
      _ ≤ ∑ s, 2 * (π s * (1 - ∑ t, p s t)) := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => ?_
          have : ∑ t, p s t ≤ 1 := by
            rw [← hcsum s]
            exact sum_le_sum fun t _ => by simp only [hp]; split_ifs <;> linarith [hc0 s t]
          nlinarith [hπ0 s]
  obtain ⟨b, hb⟩ := Coloring.exists_coloring (A := A) π hπ0 p hp0 hθ hpθ U₀ fun s hs =>
    (mem_filter.1 hs).2
  set B := U₀.filter fun s => ¬ ∃ a, Coloring.weight (p s) a b <
    (∑ t, p s t) / (2 * Fintype.card A) with hB
  refine ⟨b, B, ?_, fun s hs a => ?_⟩
  · -- The mass of `B`.
    have hsplit1 := sum_filter_add_sum_filter_not univ (fun s => 1 / 2 ≤ ∑ t, p s t) π
    have hsplit2 := sum_filter_add_sum_filter_not U₀ (fun s => ¬ ∃ a, Coloring.weight (p s) a b <
      (∑ t, p s t) / (2 * Fintype.card A)) π
    have hbad : ∑ s ∈ U₀.filter (fun s => ¬ ¬ ∃ a, Coloring.weight (p s) a b <
        (∑ t, p s t) / (2 * Fintype.card A)), π s ≤ 8 * θ * q ^ 2 := by
      have hU₀π : ∑ s ∈ U₀, π s ≤ 1 := by
        rw [← hπsum]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => hπ0 s
      calc ∑ s ∈ U₀.filter (fun s => ¬ ¬ ∃ a, Coloring.weight (p s) a b <
            (∑ t, p s t) / (2 * Fintype.card A)), π s
          = ∑ s ∈ U₀, π s * (if ∃ a, Coloring.weight (p s) a b <
            (∑ t, p s t) / (2 * Fintype.card A) then 1 else 0) := by
            rw [sum_filter]
            refine sum_congr rfl fun s _ => ?_
            simp only [not_not]
            split_ifs <;> ring
        _ ≤ 8 * θ * q ^ 2 * ∑ s ∈ U₀, π s := hb
        _ ≤ 8 * θ * q ^ 2 := by
            have : 0 ≤ 8 * θ * q ^ 2 := by positivity
            nlinarith
    rw [hπsum] at hsplit1
    linarith
  · -- Every color gets at least `1/(4q)`.
    rw [hB, mem_filter] at hs
    have hgood : ¬ Coloring.weight (p s) a b < (∑ t, p s t) / (2 * Fintype.card A) :=
      fun h => hs.2 ⟨a, h⟩
    have hhalf : 1 / 2 ≤ ∑ t, p s t := (mem_filter.1 hs.1).2
    have hw : Coloring.weight (p s) a b ≤ ∑ t ∈ univ.filter (fun t => b t = a), c s t := by
      rw [Coloring.weight, sum_filter]
      refine sum_le_sum fun t _ => ?_
      simp only [Coloring.ind, hp]
      split_ifs <;> linarith [hc0 s t]
    have h4 : 1 / (4 * q) ≤ (∑ t, p s t) / (2 * Fintype.card A) := by
      rw [← hq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith [not_lt.1 hgood]

/-- **The hash for independent copies**: for a joint law `J` of a start and a destination label,
with positive masses at least `2^{-b}` and conditional entropy `H`, and `r` independent copies,
some map from destination tuples to `𝔽₂^k` with `k ≤ rH/4`, and some set of start tuples of mass
at least `1 - 2 exp(-r H² / (8 b²)) - 8 · 2^{-rH/4}`, give every color conditional probability at
least `1/(4 · 2^k)` from every start tuple in the set. -/
theorem exists_hash_pi {U L : Type} [Finite U] [Fintype L] (J : _root_.PMF (U × L)) {b : ℝ}
    (hb : 0 < b) (hmass : ∀ pair ∈ J.support, (2 : ℝ) ^ (-b) ≤ (J pair).toReal) (r k : ℕ)
    (hr : 0 < r) (hk : (k : ℝ) ≤ r * conditionalEntropy J / 4) :
    let R := (pi fun _ : Fin r => J).map fun o => (fun i => (o i).1, fun i => (o i).2)
    ∃ (hash : (Fin r → L) → (Fin k → Bool)) (B : Finset (Fin r → U)),
      1 - 2 * Real.exp (-(r * conditionalEntropy J ^ 2) / (8 * b ^ 2)) -
          8 * (2 : ℝ) ^ (-(r * conditionalEntropy J / 4)) ≤
        ∑ s ∈ B, ((R.map Prod.fst) s).toReal ∧
      ∀ s ∈ B, ∀ a, 1 / (4 * 2 ^ k) ≤
        ∑ t ∈ univ.filter (fun t => hash t = a), (conditionalSnd R s t).toReal := by
  intro R
  classical
  let _ := Fintype.ofFinite U
  set H := conditionalEntropy J with hH
  have hH0 : 0 ≤ H := conditionalEntropy_nonneg J
  set θ : ℝ := (2 : ℝ) ^ (-(r * H - r * H / 4)) with hθ
  obtain ⟨hash, B, hB, hcol⟩ := exists_hash_spread R (A := Fin k → Bool) (θ := θ) (by positivity)
  refine ⟨hash, B, le_trans ?_ hB, fun s hs a => ?_⟩
  · -- The large atoms, by concentration.
    have hconc := pi_conditional_mass_gt (fun _ : Fin r => J) hb.le (fun _ pair hp => hmass pair hp)
      (ε := r * H / 4) (by positivity)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hconc
    have hδ : (∑ pair : (Fin r → U) × (Fin r → L), if θ < (conditionalSnd R pair.1 pair.2).toReal
        then (R pair).toReal else 0) ≤ Real.exp (-(r * H ^ 2) / (8 * b ^ 2)) := by
      refine le_trans (le_of_eq ?_) (hconc.trans (le_of_eq ?_))
      · rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun x _ => by
          simp only [Set.indicator]
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top]
        refine sum_congr rfl fun pair _ => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq, hθ]
        split_ifs <;> rfl
      · congr 1
        field_simp
        ring
    have hq : ((Fintype.card (Fin k → Bool) : ℕ) : ℝ) = 2 ^ k := by simp
    have hθq : 8 * θ * ((Fintype.card (Fin k → Bool) : ℕ) : ℝ) ^ 2 ≤
        8 * (2 : ℝ) ^ (-(r * H / 4)) := by
      rw [hq, hθ]
      have h2k : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * (k : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        push_cast; ring_nf
      rw [h2k, mul_assoc, ← Real.rpow_add (by norm_num)]
      gcongr
      · norm_num
      · linarith
    linarith
  · have h := hcol s hs a
    simpa using h

end Cslib.Probability.PMF
