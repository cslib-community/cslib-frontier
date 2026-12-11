/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Fractional block sensitivity and marginal stability

The fractional block sensitivity `fbs_x(f)` of a Boolean function `f` at a point `x` is the value of
the linear relaxation of block sensitivity: the largest total weight of nonnegative weights on the
sensitive blocks of `f` at `x` with total weight at most `1` through each coordinate
([BrownCohenIrvingPiliourasChenLiXun2026, Definition A.6]). A Boolean function is `ρ`-stable at `z`
when moving every marginal of its input by at most `ε` changes its value with probability at most
`ρ ε` ([BrownCohenIrvingPiliourasChenLiXun2026, Definition 5.3]). The two are the same condition
(`isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le`,
[BrownCohenIrvingPiliourasChenLiXun2026, Observation A.7]).

## Deviations from the source

* The weights of a packing are indexed by all blocks and vanish off the sensitive ones; the source
  indexes them by sensitive blocks only. It is the same program. The empty block, which the source
  excludes, is never sensitive.
* The fractional block sensitivity is a real supremum over packings; no linear-programming duality
  is used.
* Stability quantifies over `ε : ℝ≥0∞`, including `0` and `⊤`, where the source has real `ε > 0`,
  and it is stated for any Boolean function and one point, where the source applies it to the node
  functions of a recursive decomposition. Neither change alters the notion.

## Main definitions

* `Cslib.QueryComplexity.fractionalBlockSensitivityAt`,
  `Cslib.QueryComplexity.fractionalBlockSensitivity`: `fbs_x(f)` and `fbs(f)`.
* `Cslib.QueryComplexity.IsMarginallyClose`: the set `D_ε(z)` of distributions whose marginals are
  `ε`-close to `z`.
* `Cslib.QueryComplexity.IsMarginallyStableAt`: `ρ`-stability at a point.

## Main results

* `Cslib.QueryComplexity.isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le`:
  [BrownCohenIrvingPiliourasChenLiXun2026, Observation A.7].
* `Cslib.QueryComplexity.blockSensitivityAt_le_fractionalBlockSensitivityAt`,
  `Cslib.QueryComplexity.blockSensitivity_le_fractionalBlockSensitivity`: block sensitivity, the
  integral program, is at most its relaxation, `bs_x(f) ≤ fbs_x(f)` and `bs(f) ≤ fbs(f)`.
* `Cslib.QueryComplexity.fractionalBlockSensitivityAt_le_certificateComplexityAt`,
  `Cslib.QueryComplexity.fractionalBlockSensitivity_le_certificateComplexity`:
  `fbs_x(f) ≤ C(f, x)` and `fbs(f) ≤ C(f)`.

The bound `fbs_x(f) ≤ n` (`fractionalBlockSensitivityAt_le_card`) is what makes the supremum
finite.

## References

* [J. Brown-Cohen, G. Irving, G. Piliouras, L. Chen, J. Li, Z. Xun, *Avoiding obfuscation with
  prover-estimator debate*][BrownCohenIrvingPiliourasChenLiXun2026]
-/

public section

open scoped ENNReal NNReal

namespace Cslib.QueryComplexity

open BitString

variable {n : ℕ}

/-- A fractional packing of sensitive blocks of `f` at `x`: nonnegative weights on blocks, zero off
the sensitive blocks, with total weight at most `1` through each coordinate. These are the feasible
points of the linear program of [BrownCohenIrvingPiliourasChenLiXun2026, Definition A.6]. -/
@[expose] def IsFractionalBlockPacking (f : BooleanFunction n) (x : BitString n)
    (w : Block n → ℝ) : Prop :=
  (∀ B, 0 ≤ w B) ∧ (∀ B, ¬ IsSensitiveBlock f x B → w B = 0) ∧
    ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B ≤ 1

/-- The fractional block sensitivity of `f` at `x`, `fbs_x(f)`: the largest total weight of a
fractional packing of sensitive blocks. -/
noncomputable def fractionalBlockSensitivityAt (f : BooleanFunction n) (x : BitString n) : ℝ :=
  ⨆ w : {w : Block n → ℝ // IsFractionalBlockPacking f x w}, ∑ B, w.val B

private theorem isFractionalBlockPacking_zero (f : BooleanFunction n) (x : BitString n) :
    IsFractionalBlockPacking f x 0 :=
  ⟨fun _ => le_rfl, fun _ _ => rfl, fun _ => by simp⟩

private theorem sum_filter_mem_subset_eq (S : Finset (Fin n)) (w : Block n → ℝ) :
    ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B =
      ∑ B, ((B ∩ S).card : ℝ) * w B := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.inter_comm]

/-- A packing has total weight at most the size of any certificate for `f` at `x`: every sensitive
block meets the certificate in at least one coordinate. -/
theorem sum_le_card_of_isCertificate {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockPacking f x w) {S : Finset (Fin n)}
    (hS : IsCertificate f x S) : ∑ B, w B ≤ S.card := by
  calc ∑ B, w B ≤ ∑ B, ((B ∩ S).card : ℝ) * w B := by
        refine Finset.sum_le_sum fun B _ => ?_
        by_cases hB : IsSensitiveBlock f x B
        · have h1 : (1 : ℝ) ≤ (B ∩ S).card := by
            exact_mod_cast (sensitiveBlock_inter_nonempty hB hS).card_pos
          exact le_mul_of_one_le_left (hw.1 B) h1
        · simp [hw.2.1 B hB]
    _ = ∑ i ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B :=
        (sum_filter_mem_subset_eq S w).symm
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw.2.2 i
    _ = S.card := by simp

/-- A packing has total weight at most `n`, so the supremum that defines `fbs_x(f)` is finite. -/
theorem sum_le_card_of_isFractionalBlockPacking {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockPacking f x w) : ∑ B, w B ≤ n := by
  simpa using sum_le_card_of_isCertificate hw (isCertificate_univ f x)

private theorem bddAbove_range_sum (f : BooleanFunction n) (x : BitString n) :
    BddAbove (Set.range fun w : {w : Block n → ℝ // IsFractionalBlockPacking f x w} =>
      ∑ B, w.val B) :=
  ⟨n, by rintro _ ⟨w, rfl⟩; exact sum_le_card_of_isFractionalBlockPacking w.property⟩

private instance (f : BooleanFunction n) (x : BitString n) :
    Nonempty {w : Block n → ℝ // IsFractionalBlockPacking f x w} :=
  ⟨⟨0, isFractionalBlockPacking_zero f x⟩⟩

/-- Any feasible fractional block packing bounds `fbs_x(f)` from below by its total weight. -/
theorem sum_le_fractionalBlockSensitivityAt {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFractionalBlockPacking f x w) :
    ∑ B, w B ≤ fractionalBlockSensitivityAt f x :=
  le_ciSup (f := fun w : {w : Block n → ℝ // IsFractionalBlockPacking f x w} => ∑ B, w.val B)
    (bddAbove_range_sum f x) ⟨w, hw⟩

/-- `fbs_x(f)` is nonnegative. -/
theorem fractionalBlockSensitivityAt_nonneg (f : BooleanFunction n) (x : BitString n) :
    0 ≤ fractionalBlockSensitivityAt f x := by
  simpa using sum_le_fractionalBlockSensitivityAt (isFractionalBlockPacking_zero f x)

/-- Block sensitivity is the integral version of the same program. -/
theorem blockSensitivityAt_le_fractionalBlockSensitivityAt (f : BooleanFunction n)
    (x : BitString n) : (blockSensitivityAt f x : ℝ) ≤ fractionalBlockSensitivityAt f x := by
  have hne : (sensitiveFamilies f x).Nonempty :=
    ⟨∅, by simp [IsSensitiveFamily]⟩
  obtain ⟨F, hF, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [mem_sensitiveFamilies] at hF
  have hw : IsFractionalBlockPacking f x fun B => if B ∈ F then 1 else 0 := by
    refine ⟨fun B => by dsimp only; split_ifs <;> norm_num, fun B hB => ?_, fun i => ?_⟩
    · simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun hBF => hB (hF.1 B hBF)
    · rw [Finset.sum_boole]
      have : ((Finset.univ.filter fun B : Block n => i ∈ B).filter (· ∈ F)).card ≤ 1 := by
        refine Finset.card_le_one.2 fun P hP Q hQ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
        by_contra hPQ
        exact Finset.disjoint_left.1 (hF.2 hP.2 hQ.2 hPQ) hP.1 hQ.1
      exact_mod_cast this
  have := sum_le_fractionalBlockSensitivityAt hw
  rw [Finset.sum_boole] at this
  rw [blockSensitivityAt, hsup]
  simpa using this

/-- Pointwise certificate bound: `fbs_x(f) ≤ C(f, x)`. -/
theorem fractionalBlockSensitivityAt_le_certificateComplexityAt (f : BooleanFunction n)
    (x : BitString n) : fractionalBlockSensitivityAt f x ≤ certificateComplexityAt f x := by
  obtain ⟨S, hS, hcard⟩ := exists_isCertificate_card_eq f x
  rw [← hcard]
  exact ciSup_le fun w => sum_le_card_of_isCertificate w.property hS

/-- `fbs_x(f)` is at most the number of coordinates. -/
theorem fractionalBlockSensitivityAt_le_card (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ n :=
  ciSup_le fun w => sum_le_card_of_isFractionalBlockPacking w.property

/-- The fractional block sensitivity of `f`, `fbs(f) = max_x fbs_x(f)`
([BrownCohenIrvingPiliourasChenLiXun2026, Definition A.6]). -/
@[expose] noncomputable def fractionalBlockSensitivity (f : BooleanFunction n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fractionalBlockSensitivityAt f)

theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivity (f : BooleanFunction n)
    (x : BitString n) : fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivity f :=
  Finset.le_sup' (fractionalBlockSensitivityAt f) (Finset.mem_univ x)

/-- `bs(f) ≤ fbs(f)`. -/
theorem blockSensitivity_le_fractionalBlockSensitivity (f : BooleanFunction n) :
    (blockSensitivity f : ℝ) ≤ fractionalBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (blockSensitivityAt f)
  rw [blockSensitivity, hx]
  exact (blockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x)

/-- `fbs(f) ≤ C(f)`. -/
theorem fractionalBlockSensitivity_le_certificateComplexity (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ certificateComplexity f :=
  Finset.sup'_le _ _ fun x _ =>
    (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
      (by exact_mod_cast certificateComplexityAt_le_certificateComplexity f x)

/-- A sensitive block makes `fbs_x(f)` at least `1`. -/
theorem one_le_fractionalBlockSensitivityAt {f : BooleanFunction n} {x : BitString n}
    {B : Block n} (hB : IsSensitiveBlock f x B) : 1 ≤ fractionalBlockSensitivityAt f x := by
  have h := card_le_blockSensitivityAt (f := f) (x := x) (F := {B})
    ⟨fun B' hB' => Finset.mem_singleton.1 hB' ▸ hB, by simp⟩
  rw [Finset.card_singleton] at h
  exact (by exact_mod_cast h : (1 : ℝ) ≤ blockSensitivityAt f x).trans
    (blockSensitivityAt_le_fractionalBlockSensitivityAt f x)

/-- `fbs_x(f)` is `0` exactly when `f` has no sensitive block at `x`, and is at least `1` otherwise
(`one_le_fractionalBlockSensitivityAt`). -/
theorem fractionalBlockSensitivityAt_eq_zero_iff (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x = 0 ↔ ∀ B : Block n, ¬ IsSensitiveBlock f x B := by
  refine ⟨fun h B hB => by linarith [one_le_fractionalBlockSensitivityAt hB], fun h => ?_⟩
  refine le_antisymm (ciSup_le fun w => ?_) (fractionalBlockSensitivityAt_nonneg f x)
  simp [w.property.2.1 _ (h _)]

/-- `p ∈ D_ε(z)` of [BrownCohenIrvingPiliourasChenLiXun2026, Definition 5.3]: under `p`, each
coordinate differs from the one of `z` with probability at most `ε`. -/
@[expose] def IsMarginallyClose (z : BitString n) (ε : ℝ≥0∞) (p : PMF (BitString n)) : Prop :=
  ∀ i : Fin n, p.toOuterMeasure {z' | z' i ≠ z i} ≤ ε

/-- `f` is `ρ`-stable at `z` ([BrownCohenIrvingPiliourasChenLiXun2026, Definition 5.3], for one node
function and one point): moving every marginal of the input by at most `ε` changes the value of `f`
with probability at most `ρ * ε`. -/
@[expose] def IsMarginallyStableAt (ρ : ℝ≥0) (f : BooleanFunction n) (z : BitString n) : Prop :=
  ∀ (ε : ℝ≥0∞) (p : PMF (BitString n)), IsMarginallyClose z ε p →
    p.toOuterMeasure {z' | f z' ≠ f z} ≤ ρ * ε

/-- Stability with a constant gives stability with every larger constant. -/
theorem IsMarginallyStableAt.mono {ρ ρ' : ℝ≥0} {f : BooleanFunction n} {z : BitString n}
    (h : IsMarginallyStableAt ρ f z) (hρ : ρ ≤ ρ') : IsMarginallyStableAt ρ' f z :=
  fun ε p hp => (h ε p hp).trans (mul_le_mul_left (by exact_mod_cast hρ) ε)

private theorem flipBlock_ne_iff {B : Block n} {z : BitString n} {i : Fin n} :
    flipBlock B z i ≠ z i ↔ i ∈ B := by
  by_cases hi : i ∈ B <;> simp [hi]

/-- Blocks correspond to points: a block `B` to `z` with `B` flipped. -/
private def flipEquiv (z : BitString n) : Block n ≃ BitString n where
  toFun B := flipBlock B z
  invFun z' := Finset.univ.filter fun i => z' i ≠ z i
  left_inv B := by
    ext i
    simpa using flipBlock_ne_iff
  right_inv z' := flipBlock_filter_ne z z'

private theorem toOuterMeasure_eq_sum (p : PMF (BitString n)) (z : BitString n)
    (T : Set (BitString n)) :
    p.toOuterMeasure T = ∑ B : Block n, T.indicator p (flipBlock B z) := by
  rw [PMF.toOuterMeasure_apply_fintype]
  exact (Equiv.sum_comp (flipEquiv z) (T.indicator p)).symm

/-- The probability that coordinate `i` differs from the one of `z`, as a sum over the blocks
through `i`. -/
private theorem toOuterMeasure_ne_eq_sum (p : PMF (BitString n)) (z : BitString n) (i : Fin n) :
    p.toOuterMeasure {z' | z' i ≠ z i} =
      ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), p (flipBlock B z) := by
  rw [toOuterMeasure_eq_sum p z, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases hi : i ∈ B
  · rw [ite_eq_left hi, Set.indicator_of_mem (by simpa [flipBlock_ne_iff] using hi)]
  · rw [ite_eq_right hi, Set.indicator_of_notMem (by simpa [flipBlock_ne_iff] using hi)]

/-- Real weights with coordinate loads at most `c` and support in the sensitive blocks have total
weight at most `c` times the fractional block sensitivity. -/
private theorem sum_le_mul_of_forall {f : BooleanFunction n} {x : BitString n}
    {v : Block n → ℝ} {c : ℝ} (hc : 0 ≤ c) (hv0 : ∀ B, 0 ≤ v B)
    (hvs : ∀ B, ¬ IsSensitiveBlock f x B → v B = 0)
    (hvi : ∀ i : Fin n, ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), v B ≤ c) :
    ∑ B, v B ≤ fractionalBlockSensitivityAt f x * c := by
  rcases hc.eq_or_lt with rfl | hc
  · have hv : ∀ B, v B = 0 := fun B => by
      by_cases hB : IsSensitiveBlock f x B
      · obtain ⟨i, hi⟩ := hB.nonempty
        have := (Finset.single_le_sum (fun B _ => hv0 B)
          (Finset.mem_filter.2 ⟨Finset.mem_univ B, hi⟩)).trans (hvi i)
        exact le_antisymm this (hv0 B)
      · exact hvs B hB
    simp [hv]
  · have hw : IsFractionalBlockPacking f x fun B => v B / c := by
      refine ⟨fun B => div_nonneg (hv0 B) hc.le, fun B hB => by simp [hvs B hB], fun i => ?_⟩
      rw [← Finset.sum_div, div_le_one hc]
      exact hvi i
    have := sum_le_fractionalBlockSensitivityAt hw
    rw [← Finset.sum_div, div_le_iff₀ hc] at this
    exact this

/-- **[BrownCohenIrvingPiliourasChenLiXun2026, Observation A.7].** `f` is `ρ`-stable at `z` if and
only if its fractional block sensitivity at `z` is at most `ρ`. The source states it for the node
functions of a recursive decomposition and real `ε > 0`; here `f` is any Boolean function and
`ε : ℝ≥0∞`. -/
theorem isMarginallyStableAt_iff_fractionalBlockSensitivityAt_le {ρ : ℝ≥0} {f : BooleanFunction n}
    {z : BitString n} : IsMarginallyStableAt ρ f z ↔ fractionalBlockSensitivityAt f z ≤ ρ := by
  constructor
  · intro h
    refine ciSup_le fun w => ?_
    obtain ⟨w, hw⟩ := w
    change ∑ B, w B ≤ ρ
    rcases (Finset.sum_nonneg fun B _ => hw.1 B : 0 ≤ ∑ B, w B).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact ρ.coe_nonneg
    set W := ∑ B, w B with hW
    have hsumB : ∑ B, ENNReal.ofReal (w B / W) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ => div_nonneg (hw.1 B) hpos.le),
        ← Finset.sum_div, div_self hpos.ne', ENNReal.ofReal_one]
    have hsum : ∑ z', ENNReal.ofReal (w ((flipEquiv z).symm z') / W) = 1 := by
      rw [← Equiv.sum_comp (flipEquiv z)]
      simpa only [Equiv.symm_apply_apply] using hsumB
    set q := PMF.ofFintype _ hsum
    have hq (B : Block n) : q (flipBlock B z) = ENNReal.ofReal (w B / W) := by
      rw [PMF.ofFintype_apply]
      change ENNReal.ofReal (w ((flipEquiv z).symm (flipEquiv z B)) / W) = _
      rw [Equiv.symm_apply_apply]
    have hclose : IsMarginallyClose z (ENNReal.ofReal (1 / W)) q := by
      intro i
      rw [toOuterMeasure_ne_eq_sum q z i]
      calc ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), q (flipBlock B z)
          = ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), ENNReal.ofReal (w B / W) :=
            Finset.sum_congr rfl fun B _ => hq B
        _ = ENNReal.ofReal ((∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), w B) / W) := by
            rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg
              (fun B _ => div_nonneg (hw.1 B) hpos.le)]
        _ ≤ ENNReal.ofReal (1 / W) :=
            ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hw.2.2 i) hpos.le)
    have hflip : q.toOuterMeasure {z' | f z' ≠ f z} = 1 := by
      rw [toOuterMeasure_eq_sum q z]
      calc ∑ B : Block n, ({z' | f z' ≠ f z} : Set (BitString n)).indicator q (flipBlock B z)
          = ∑ B : Block n, ENNReal.ofReal (w B / W) := by
            refine Finset.sum_congr rfl fun B _ => ?_
            by_cases hB : IsSensitiveBlock f z B
            · rw [Set.indicator_of_mem hB, hq]
            · rw [Set.indicator_of_notMem hB, hw.2.1 B hB]
              simp
        _ = 1 := hsumB
    have := h _ q hclose
    rw [hflip, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ρ.coe_nonneg,
      ENNReal.one_le_ofReal, mul_one_div, one_le_div hpos] at this
    exact this
  · intro h ε p hp
    by_cases hε : ε = ⊤
    · subst hε
      by_cases hρ : ρ = 0
      · subst hρ
        have h0 : fractionalBlockSensitivityAt f z = 0 :=
          le_antisymm (by simpa using h) (fractionalBlockSensitivityAt_nonneg f z)
        have hns := (fractionalBlockSensitivityAt_eq_zero_iff f z).1 h0
        rw [toOuterMeasure_eq_sum p z, Finset.sum_eq_zero fun B _ => Set.indicator_of_notMem
          (show flipBlock B z ∉ {z' | f z' ≠ f z} from hns B) p]
        exact bot_le
      · rw [ENNReal.mul_top (by exact_mod_cast hρ)]
        exact le_top
    set S : Set (BitString n) := {z' | f z' ≠ f z}
    set v : Block n → ℝ := fun B => S.indicator (fun x => (p x).toReal) (flipBlock B z)
    have hvi (i : Fin n) :
        ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), v B ≤ ε.toReal := by
      calc ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), v B
          ≤ ∑ B ∈ Finset.univ.filter (fun B : Block n => i ∈ B), (p (flipBlock B z)).toReal :=
            Finset.sum_le_sum fun B _ => by
              ennreal_to_real using Set.indicator_le_self S p (flipBlock B z)
        _ = (p.toOuterMeasure {z' | z' i ≠ z i}).toReal := by
            rw [toOuterMeasure_ne_eq_sum p z i]
            ennreal_to_real
        _ ≤ ε.toReal := by ennreal_to_real using hp i
    have hv := sum_le_mul_of_forall (f := f) (x := z) (v := v) ENNReal.toReal_nonneg
      (fun B => Set.indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _)
      (fun B hB => by simp [v, Set.indicator_of_notMem (show flipBlock B z ∉ S from hB)]) hvi
    have hle : ∑ B, v B ≤ ρ * ε.toReal :=
      hv.trans (mul_le_mul_of_nonneg_right h ENNReal.toReal_nonneg)
    rw [toOuterMeasure_eq_sum p z]
    ennreal_to_real
    exact hle

end Cslib.QueryComplexity
