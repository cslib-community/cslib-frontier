/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.LowerBound.FreeGeometry
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Parametric `AC⁰` Lower Bound for the Goldreich–Tal Trilinear Function

This module proves the finite parametric lower bound of [Li and Zhong][LiZhong2026] (following
[Chukhin et al.][Chukhin2026]): under explicit inequalities coupling circuit depth `d ≥ 3`,
switching parameter `s`, CNF width `b`, Stage-2 survival probability `p`, difference-multiplicity
threshold `D₀`, and moment order `t`, any unbounded fan-in Boolean circuit of AND/OR-depth at
most `d` computing `goldreichTal n` must satisfy `2 ^ s < 4 * C.size`.

The proof combines:
1. **Lifting and projecting** partial assignments and CNFs between the `(x, y)` coordinates
   `Fin (2 * (n / 4))` and the full input `Fin n` (`liftPA`, `projPA`, `projCNF`).
2. **Correlation extension to `cnfMass`**: averaging over support coordinates via a free-coordinate
   swap involution extends simultaneous correlation bounds on restricted width-`b` CNFs to all
   real functions weighted by `cnfMass b`.
3. **Top-gate stripping and monochromatic covers**: stripping leading negations from the output
   gate yields a cover of a `≥ 1 / 4`-dense target set of `goldreichTal` by depth-`(d - 1)` wires.
4. **Four-event probabilistic method**: under uniform `z`, uniform Stage-1 restriction `ρ₁`, and
   independent Stage-2 restriction `ρ₂ ~ R_p`, avoiding Stage-1 switching failure (`≤ 1 / 4`),
   bad free geometry (`≤ 1 / 100`), bad `z` correlation (`≤ 1 / 100`), and excessive total CNF
   mass (`≤ 1 / 100`) contradicts the monochromatic cover lower bound.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.stage1FreeCount`: surviving free coordinates
  `(2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3)` after `d - 3` switching stages.
* `Cslib.Circuits.Boolean.AC0ShortPointList.stage2ExpectedFree`: expected surviving free count
  `p * stage1FreeCount n d s`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.stage2TargetFree`: floor `⌊stage2ExpectedFree / 4⌋₊`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.pointListBound`: short point-list size upper bound
  `2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.LowerBoundParams`: `Prop`-valued structure bundling
  the finite parameter inequalities for `size_ge_of_computes_goldreichTal_params`.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.size_ge_of_computes_goldreichTal_params`:
  finite parametric size lower bound `2 ^ s < 4 * C.size` for any AND/OR-depth-`d` circuit
  computing `goldreichTal n`.

## Implementation notes

* The finite parameter inequalities are bundled in the `Prop`-valued structure `LowerBoundParams`
  using the reducible abbreviations `stage1FreeCount`, `stage2ExpectedFree`, `stage2TargetFree`,
  and `pointListBound`, keeping both the probabilistic-method proof here and its asymptotic
  instantiation in `LowerBound.lean` free of repeated inline arithmetic expressions.
* The free-coordinate swap averaging identity (`trilinearCorr_cnfInd_eq_avg_outside`) is isolated
  as a standalone lemma so `abs_trilinearCorr_cnfInd_le_of_forall_restrict` reduces to a direct
  triangle-inequality calculation.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [O. Goldreich, A. Tal, *Matrix rigidity of random Toeplitz matrices*][GoldreichTal2018]
* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL Finset

/-! ### Finite parametric regime -/

/-- Surviving free coordinates after `d - 3` stages of Håstad's switching lemma on the
`2 * (n / 4)` `(x, y)`-coordinates. -/
abbrev stage1FreeCount (n d s : ℕ) : ℕ :=
  (2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3)

/-- Expected number of surviving free coordinates `p * N` after both restriction stages. -/
noncomputable abbrev stage2ExpectedFree (n d s : ℕ) (p : ℝ) : ℝ :=
  p * (stage1FreeCount n d s : ℝ)

/-- Target free-coordinate lower bound `⌊p * N / 4⌋₊` passed to the trilinear correlation bound. -/
noncomputable abbrev stage2TargetFree (n d s : ℕ) (p : ℝ) : ℕ :=
  ⌊stage2ExpectedFree n d s p / 4⌋₊

/-- Upper bound `2 ^ (1000 * b) * (b * (⌊log₂(2 * mMax + 1)⌋ + 1) + 1)` on the point-list size
from `exists_pointList_partition` at parameter `C = 1000`. -/
abbrev pointListBound (b mMax : ℕ) : ℕ :=
  2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)

/-- Admissible finite parameter regime for the depth-`d` `AC⁰` lower bound against
`goldreichTal n` ([Li and Zhong][LiZhong2026]). -/
structure LowerBoundParams (n d s b D₀ t : ℕ) (p : ℝ) : Prop where
  /-- Constant circuit depth `d ≥ 3`. -/
  depth_ge : 3 ≤ d
  /-- Nonempty `(x, y)` block size `a = n / 4 ≥ 1`. -/
  block_pos : 1 ≤ n / 4
  /-- Switching shallowness parameter `s ≥ 2`. -/
  shallow_ge : 2 ≤ s
  /-- Target CNF width `b ≥ 1`. -/
  width_pos : 1 ≤ b
  /-- Target CNF width does not exceed the Stage-1 width `s`. -/
  width_le : b ≤ s
  /-- Difference-multiplicity threshold `D₀ ≥ 1`. -/
  diffMult_pos : 1 ≤ D₀
  /-- Moment order `t ≥ 1` for the Toeplitz kernel bound. -/
  moment_pos : 1 ≤ t
  /-- Stage-1 switching condition ensuring `s` free coordinates remain after `d - 3` rounds. -/
  stage1_cond : s * (16 * s + 1) ^ (d - 3) ≤ (2 * (n / 4)) / 17
  /-- Positive Stage-2 survival probability `p > 0`. -/
  prob_pos : 0 < p
  /-- Stage-2 survival probability satisfies Chukhin's mass-transfer threshold
  `p ≤ b / (64 * s)`. -/
  prob_le : p ≤ (b : ℝ) / (64 * (s : ℝ))
  /-- Expected surviving free coordinates `m = p * N` satisfy `m ≥ 20000`. -/
  expectedFree_ge : 20000 ≤ stage2ExpectedFree n d s p
  /-- Second-moment shift bound `3 * m² ≤ 2 * a * D₀` controlling difference multiplicity. -/
  diffMult_sq : 3 * (stage2ExpectedFree n d s p) ^ 2 ≤ 2 * ((n / 4 : ℕ) : ℝ) * (D₀ : ℝ)
  /-- Union-bound slack `400 * a ≤ 2 ^ D₀` across all positive shifts `Δ < a`. -/
  diffMult_pow : 400 * (n / 4) ≤ 2 ^ D₀
  /-- Moment order satisfies `4 * t ≤ r`. -/
  four_mul_moment_le : 4 * t ≤ stage2TargetFree n d s p
  /-- Moment order and difference multiplicity satisfy `t * (2 * D₀) ≤ r`. -/
  moment_mul_diffMult_le : t * (2 * D₀) ≤ stage2TargetFree n d s p
  /-- Simultaneous bad-`z` union-bound tail is at most `1 / 100`. -/
  badZ_tail :
    (2 : ℝ) ^ (6 * stage2TargetFree n d s p *
        pointListBound b (6 * stage2TargetFree n d s p)) *
      ((t : ℝ) + 1) *
      (2 : ℝ) ^ (-((t : ℝ) * (stage2TargetFree n d s p : ℝ)) / 8) ≤ 1 / 100
  /-- Final monochromatic-cover contradiction tail `101 * (n + 2 ^ s) * 2 ^ (-r / 30) < 1 / 4`. -/
  contra_tail :
    101 * ((n : ℝ) + (2 : ℝ) ^ s) *
      (2 : ℝ) ^ (-((stage2TargetFree n d s p : ℝ) / 30)) < 1 / 4

/-! ### Lifting, merging, and projecting partial assignments and CNFs -/

section LiftProj

variable (n : ℕ)

/-- Lift a partial assignment `ρ` on the `(x, y)` coordinates `Fin (2 * (n / 4))` to `Fin n` by
fixing the `z` coordinates `[2a, 4a)` to `z` and any trailing coordinates `[4a, n)` to `false`. -/
private def liftPA (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) : PartialAssignment (Fin n) :=
  fun k =>
    if h1 : k.val < 2 * (n / 4) then ρ ⟨k.val, h1⟩
    else if h2 : k.val < 4 * (n / 4) then some (z ⟨k.val - 2 * (n / 4), by omega⟩)
    else some false

/-- Restrict a partial assignment on `Fin n` to the first `2 * (n / 4)` coordinates. -/
private def projPA (θ : PartialAssignment (Fin n)) :
    PartialAssignment (Fin (2 * (n / 4))) :=
  fun i => θ ⟨i.val, by omega⟩

/-- Embed `w : BitString (2 * (n / 4))` into `BitString n`, padding coordinates `≥ 2 * (n / 4)`
with `false`. -/
private def liftBit (w : BitString (2 * (n / 4))) : BitString n :=
  fun k => if h : k.val < 2 * (n / 4) then w ⟨k.val, h⟩ else false

/-- Partial assignment on `Fin n` leaving `[0, 2 * (n / 4))` free and fixing `[2 * (n / 4), n)`
to `false`. -/
private def projMask : PartialAssignment (Fin n) :=
  fun k => if k.val < 2 * (n / 4) then none else some false

/-- Project a CNF on `Fin n` to `Fin (2 * (n / 4))` by substituting `false` for all variables
with index `≥ 2 * (n / 4)`. -/
private def projCNF (H : CNF (Fin n)) : CNF (Fin (2 * (n / 4))) :=
  (H.restrictBy (projMask n)).map fun c => c.filterMap fun l =>
    if h : l.1.val < 2 * (n / 4) then some (⟨l.1.val, h⟩, l.2) else none

private theorem projPA_liftPA (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) : projPA n (liftPA n z ρ) = ρ := by
  funext i
  simp only [projPA, liftPA, dite_eq_left i.isLt]

private theorem liftPA_extends {n : ℕ} {z : BitString (2 * (n / 4))}
    {ρ ρ' : PartialAssignment (Fin (2 * (n / 4)))} (h : ρ'.Extends ρ) :
    (liftPA n z ρ').Extends (liftPA n z ρ) := by
  intro k b hk
  simp only [liftPA] at hk ⊢
  split_ifs at hk ⊢ with h1 h2
  · exact h ⟨k.val, h1⟩ b hk
  · exact hk
  · exact hk

private theorem liftPA_projPA_of_extends {n : ℕ} {z : BitString (2 * (n / 4))}
    {ρ : PartialAssignment (Fin (2 * (n / 4)))} {θ : PartialAssignment (Fin n)}
    (h : θ.Extends (liftPA n z ρ)) : liftPA n z (projPA n θ) = θ := by
  funext k
  simp only [liftPA, projPA]
  split_ifs with h1 h2
  · rfl
  · exact (h k (z ⟨k.val - 2 * (n / 4), by omega⟩) (by
      simp only [liftPA, dite_eq_right h1, dite_eq_left h2])).symm
  · exact (h k false (by
      simp only [liftPA, dite_eq_right h1, dite_eq_right h2])).symm

private theorem projPA_extends_of_extends {n : ℕ} {z : BitString (2 * (n / 4))}
    {ρ : PartialAssignment (Fin (2 * (n / 4)))} {θ : PartialAssignment (Fin n)}
    (h : θ.Extends (liftPA n z ρ)) : (projPA n θ).Extends ρ := by
  intro i b hi
  refine h ⟨i.val, by omega⟩ b ?_
  simp only [liftPA, dite_eq_left i.isLt]
  exact hi

private theorem card_free_liftPA (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) :
    #(liftPA n z ρ).free = #ρ.free := by
  let emb : Fin (2 * (n / 4)) ↪ Fin n :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hfree : (liftPA n z ρ).free = ρ.free.map emb := by
    ext k
    simp only [PartialAssignment.mem_free, mem_map, emb, liftPA]
    split_ifs with h1 h2
    · refine ⟨fun hk => ⟨⟨k.val, h1⟩, hk, rfl⟩, fun ⟨i, hi, heq⟩ => ?_⟩
      have hi_eq : (⟨k.val, h1⟩ : Fin (2 * (n / 4))) = i := Fin.ext (Fin.mk.inj heq).symm
      rwa [hi_eq]
    · refine ⟨by simp, fun ⟨i, _, heq⟩ => ?_⟩
      have hi_lt := i.isLt
      have hval := Fin.mk.inj heq
      omega
    · refine ⟨by simp, fun ⟨i, _, heq⟩ => ?_⟩
      have hi_lt := i.isLt
      have hval := Fin.mk.inj heq
      omega
  rw [hfree, card_map]

private theorem card_filter_extensions_liftPA (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) (ℓ' : ℕ)
    (P : PartialAssignment (Fin n) → Prop) [DecidablePred P] :
    #{ρ' ∈ ρ.extensions ℓ' | P (liftPA n z ρ')} =
      #{θ ∈ (liftPA n z ρ).extensions ℓ' | P θ} := by
  refine card_nbij' (liftPA n z) (projPA n) (fun ρ' hρ' => ?_) (fun θ hθ => ?_)
    (fun ρ' _ => projPA_liftPA n z ρ') (fun θ hθ => ?_)
  · obtain ⟨hmem, hP⟩ := mem_filter.1 hρ'
    obtain ⟨hext, hfree⟩ := PartialAssignment.mem_extensions.1 hmem
    exact mem_filter.2 ⟨PartialAssignment.mem_extensions.2
      ⟨liftPA_extends hext, (card_free_liftPA n z ρ').trans hfree⟩, hP⟩
  · obtain ⟨hmem, hP⟩ := mem_filter.1 hθ
    obtain ⟨hext, hfree⟩ := PartialAssignment.mem_extensions.1 hmem
    have hl : liftPA n z (projPA n θ) = θ := liftPA_projPA_of_extends hext
    refine mem_filter.2 ⟨PartialAssignment.mem_extensions.2
      ⟨projPA_extends_of_extends hext, ?_⟩, hl.symm ▸ hP⟩
    rw [← card_free_liftPA n z (projPA n θ), hl, hfree]
  · exact liftPA_projPA_of_extends (PartialAssignment.mem_extensions.1 (mem_filter.1 hθ).1).1

private theorem fill_liftPA_mergePA (z : BitString (2 * (n / 4)))
    (ρ₁ ρ₂ : PartialAssignment (Fin (2 * (n / 4)))) (w : BitString (2 * (n / 4))) :
    (liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w) =
      (liftPA n z ρ₁).fill (liftBit n (ρ₂.fill w)) := by
  funext k
  simp only [PartialAssignment.fill, liftPA, mergePA, liftBit]
  split_ifs with h1 h2
  · cases h : ρ₁ ⟨k.val, h1⟩ with
    | some b => rfl
    | none => rfl
  · rfl
  · rfl

private theorem goldreichTal_fill_liftPA (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) (w : BitString (2 * (n / 4))) :
    goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) =
      decide (trilinearSum (n / 4)
        (fun i => ρ.fill w ⟨i.val, by omega⟩)
        (fun j => ρ.fill w ⟨n / 4 + j.val, by omega⟩) z = 1) := by
  unfold goldreichTal
  congr 1
  congr 1
  unfold trilinearSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hz : (liftPA n z ρ).fill (liftBit n w) ⟨2 * (n / 4) + (i.val + j.val), by omega⟩ =
      z ⟨i.val + j.val, by omega⟩ := by
    have h1 : ¬ (2 * (n / 4) + (i.val + j.val) < 2 * (n / 4)) := by omega
    have h2 : 2 * (n / 4) + (i.val + j.val) < 4 * (n / 4) := by omega
    simp only [PartialAssignment.fill, liftPA, dite_eq_right h1, dite_eq_left h2, Option.getD_some]
    congr 1
    refine Fin.ext ?_
    dsimp only
    omega
  have hx : (liftPA n z ρ).fill (liftBit n w) ⟨i.val, by omega⟩ =
      ρ.fill w ⟨i.val, by omega⟩ := by
    have h1 : i.val < 2 * (n / 4) := by omega
    simp only [PartialAssignment.fill, liftPA, liftBit, dite_eq_left h1]
  have hy : (liftPA n z ρ).fill (liftBit n w) ⟨n / 4 + j.val, by omega⟩ =
      ρ.fill w ⟨n / 4 + j.val, by omega⟩ := by
    have h1 : n / 4 + j.val < 2 * (n / 4) := by omega
    simp only [PartialAssignment.fill, liftPA, liftBit, dite_eq_left h1]
  simp only [hz, hx, hy]

private theorem eval_projCNF (H : CNF (Fin n)) (w : BitString (2 * (n / 4))) :
    (projCNF n H).eval w = H.eval (liftBit n w) := by
  have hfill : (projMask n).fill (liftBit n w) = liftBit n w := by
    funext k
    simp only [PartialAssignment.fill, projMask, liftBit]
    split_ifs <;> rfl
  rw [← hfill, ← CNF.eval_restrictBy_fill, Bool.eq_iff_iff, projCNF, CNF.eval_map_eq_true_iff,
    CNF.eval_eq_true_iff]
  refine forall₂_congr fun c hc => ?_
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l', hl', hev⟩
    obtain ⟨l, hlc, hmap⟩ := List.mem_filterMap.1 hl'
    by_cases hlt : l.1.val < 2 * (n / 4)
    · simp only [dite_eq_left hlt, Option.some.injEq] at hmap
      subst hmap
      exact ⟨l, hlc, by simpa only [liftBit, dite_eq_left hlt] using hev⟩
    · simp [hlt] at hmap
  · rintro ⟨l, hlc, hev⟩
    have hnone := CNF.eq_none_of_mem_restrictBy hc hlc
    have hlt : l.1.val < 2 * (n / 4) := by
      by_contra hge
      simp [projMask, hge] at hnone
    exact ⟨(⟨l.1.val, hlt⟩, l.2), List.mem_filterMap.2 ⟨l, hlc, by simp [hlt]⟩,
      by simpa only [liftBit, dite_eq_left hlt] using hev⟩

private theorem length_le_of_mem_projCNF {n s : ℕ} {H : CNF (Fin n)}
    (hH : ∀ c ∈ H, c.length ≤ s) {c' : Clause (Fin (2 * (n / 4)))} (hc' : c' ∈ projCNF n H) :
    c'.length ≤ s := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  exact (List.length_filterMap_le _ c).trans (CNF.length_le_of_mem_restrictBy hH c hc)

end LiftProj

/-! ### Extending simultaneous CNF correlation from restricted CNFs to all CNFs and `cnfMass` -/

section Correlation

variable {a b : ℕ} {ρ : PartialAssignment (Fin (2 * a))} {z : BitString (2 * a)}

/-- Replacing coordinates outside `ρ.free` does not change `ρ.fill`. -/
private theorem fill_piecewise_free (w u : BitString (2 * a)) :
    ρ.fill (ρ.free.piecewise w u) = ρ.fill w := by
  funext i
  cases hρ : ρ i with
  | none =>
    have hi : i ∈ ρ.free := PartialAssignment.mem_free.2 hρ
    simp [PartialAssignment.fill, hρ, hi]
  | some c =>
    simp [PartialAssignment.fill, hρ]

/-- Restricting `J` outside `ρ.free` by `u` and then by `ρ` evaluates `J` at
`ρ.free.piecewise w u`. -/
private theorem eval_restrictBy_outside_restrictBy (J : CNF (Fin (2 * a)))
    (u w : BitString (2 * a)) :
    ((J.restrictBy (PartialAssignment.outside ρ.free u)).restrictBy ρ).eval w =
      J.eval (ρ.free.piecewise w u) := by
  rw [CNF.eval_restrictBy_fill, CNF.eval_restrictBy_fill]
  congr 1
  funext i
  by_cases hi : i ∈ ρ.free
  · have hρi : ρ i = none := PartialAssignment.mem_free.1 hi
    simp [PartialAssignment.fill, PartialAssignment.outside, hi, hρi]
  · simp [PartialAssignment.fill, PartialAssignment.outside, hi]

/-- Exact averaging identity: `trilinearCorr ρ z (cnfInd J)` equals the average over all
outside assignments `u` of
`trilinearCorr ρ z (cnfInd ((J.restrictBy (outside ρ.free u)).restrictBy ρ))`. -/
private theorem trilinearCorr_cnfInd_eq_avg_outside (J : CNF (Fin (2 * a))) :
    trilinearCorr ρ z (cnfInd J) =
      (∑ u : BitString (2 * a),
        trilinearCorr ρ z
          (cnfInd ((J.restrictBy (PartialAssignment.outside ρ.free u)).restrictBy ρ))) /
        (2 : ℝ) ^ (2 * a) := by
  let S := ρ.free
  -- Swap involution on `(w, u)` that exchanges coordinates outside `S = ρ.free`.
  let swap : BitString (2 * a) × BitString (2 * a) ≃ BitString (2 * a) × BitString (2 * a) :=
    { toFun := fun p => (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
      invFun := fun p => (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
      left_inv := fun ⟨w, u⟩ => Prod.ext (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
        (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
      right_inv := fun ⟨w, u⟩ => Prod.ext (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
        (funext fun i => by by_cases hi : i ∈ S <;> simp [hi]) }
  have hstep :
      ∑ p : BitString (2 * a) × BitString (2 * a),
        signVal (bitEquiv (trilinearSum a
          (fun i => ρ.fill p.1 ⟨i.val, by omega⟩)
          (fun j => ρ.fill p.1 ⟨a + j.val, by omega⟩) z)) *
          cnfInd J (S.piecewise p.1 p.2) =
      ∑ p : BitString (2 * a) × BitString (2 * a),
        signVal (bitEquiv (trilinearSum a
          (fun i => ρ.fill p.1 ⟨i.val, by omega⟩)
          (fun j => ρ.fill p.1 ⟨a + j.val, by omega⟩) z)) * cnfInd J p.1 := by
    refine Fintype.sum_equiv swap _ _ fun p => ?_
    dsimp only [swap, Equiv.coe_fn_mk]
    rw [fill_piecewise_free]
  have hsum_eq :
      ∑ u : BitString (2 * a), ∑ w : BitString (2 * a),
        signVal (bitEquiv (trilinearSum a
          (fun i => ρ.fill w ⟨i.val, by omega⟩)
          (fun j => ρ.fill w ⟨a + j.val, by omega⟩) z)) *
          cnfInd ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ) w =
      (2 : ℝ) ^ (2 * a) *
        ∑ w : BitString (2 * a),
          signVal (bitEquiv (trilinearSum a
            (fun i => ρ.fill w ⟨i.val, by omega⟩)
            (fun j => ρ.fill w ⟨a + j.val, by omega⟩) z)) * cnfInd J w := by
    have hpair_lhs :
        ∑ u : BitString (2 * a), ∑ w : BitString (2 * a),
          signVal (bitEquiv (trilinearSum a
            (fun i => ρ.fill w ⟨i.val, by omega⟩)
            (fun j => ρ.fill w ⟨a + j.val, by omega⟩) z)) *
            cnfInd ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ) w =
        ∑ p : BitString (2 * a) × BitString (2 * a),
          signVal (bitEquiv (trilinearSum a
            (fun i => ρ.fill p.1 ⟨i.val, by omega⟩)
            (fun j => ρ.fill p.1 ⟨a + j.val, by omega⟩) z)) *
            cnfInd J (S.piecewise p.1 p.2) := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
      simp only [cnfInd, S, eval_restrictBy_outside_restrictBy]
    rw [hpair_lhs, hstep, Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold trilinearCorr
  rw [← Finset.sum_div, hsum_eq]
  have hpos : (2 : ℝ) ^ (2 * a) ≠ 0 := by positivity
  field_simp [hpos]

/-- Averaging over support coordinates via `trilinearCorr_cnfInd_eq_avg_outside` shows that a
simultaneous correlation bound against all restricted width-`b` CNFs `J.restrictBy ρ` implies
the exact same bound against every unrestricted width-`b` CNF `J`. -/
private theorem abs_trilinearCorr_cnfInd_le_of_forall_restrict {δ : ℝ}
    (hδ : ∀ J : CNF (Fin (2 * a)), (∀ c ∈ J, c.length ≤ b) →
      |trilinearCorr ρ z (cnfInd (J.restrictBy ρ))| ≤ δ)
    (J : CNF (Fin (2 * a))) (hJ : ∀ c ∈ J, c.length ≤ b) :
    |trilinearCorr ρ z (cnfInd J)| ≤ δ := by
  rw [trilinearCorr_cnfInd_eq_avg_outside J, abs_div,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * a)), div_le_iff₀ (by positivity)]
  calc |∑ u : BitString (2 * a),
        trilinearCorr ρ z
          (cnfInd ((J.restrictBy (PartialAssignment.outside ρ.free u)).restrictBy ρ))|
      ≤ ∑ u : BitString (2 * a),
          |trilinearCorr ρ z
            (cnfInd ((J.restrictBy (PartialAssignment.outside ρ.free u)).restrictBy ρ))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : BitString (2 * a), δ := sum_le_sum fun u _ =>
        hδ _ (CNF.length_le_of_mem_restrictBy hJ)
    _ = δ * (2 : ℝ) ^ (2 * a) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

private theorem abs_trilinearCorr_le_cnfMass_mul (hb : 1 ≤ b) {δ : ℝ}
    (hδ : ∀ J : CNF (Fin (2 * a)), (∀ c ∈ J, c.length ≤ b) →
      |trilinearCorr ρ z (cnfInd (J.restrictBy ρ))| ≤ δ)
    (f : BitString (2 * a) → ℝ) :
    |trilinearCorr ρ z f| ≤ (cnfMass b f).toReal * δ := by
  let g (w : BitString (2 * a)) : ℝ :=
    signVal (bitEquiv (trilinearSum a
      (fun i => ρ.fill w ⟨i.val, by omega⟩)
      (fun j => ρ.fill w ⟨a + j.val, by omega⟩) z)) / (2 : ℝ) ^ (2 * a)
  have heq (h : BitString (2 * a) → ℝ) : trilinearCorr ρ z h = ∑ w, g w * h w := by
    sum_ring [trilinearCorr, g]
  have hδ_nn : 0 ≤ δ :=
    (abs_nonneg _).trans (hδ [] fun _ hc => by simp at hc)
  have hbound := abs_sum_mul_le_cnfMass_mul hb g f fun J hJ => by
    rw [← heq (cnfInd J)]
    exact abs_trilinearCorr_cnfInd_le_of_forall_restrict hδ J hJ
  rw [heq f]
  have hfin : cnfMass b f ≠ ⊤ := cnfMass_ne_top hb f
  ennreal_to_real using hbound

end Correlation

/-! ### Top-gate stripping and monochromatic cover lower bound -/

section TopGateAndCover

/-- Bias-to-density lower bound: if `|trilinearCorr ρ z (fun _ => 1)| ≤ 1 / 2`, then at least a
`1 / 4` fraction of `w` satisfies `goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget`. -/
private theorem one_quarter_le_target_density {n : ℕ}
    {ρ : PartialAssignment (Fin (2 * (n / 4)))} {z : BitString (2 * (n / 4))} (bTarget : Bool)
    (hconst : |trilinearCorr ρ z (fun _ => 1)| ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤
      (∑ w : BitString (2 * (n / 4)),
        if goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (2 * (n / 4)) := by
  let T (w : BitString (2 * (n / 4))) : Bool := goldreichTal n ((liftPA n z ρ).fill (liftBit n w))
  have hsignT (w : BitString (2 * (n / 4))) :
      signVal (T w) = signVal (bitEquiv (trilinearSum (n / 4)
        (fun i => ρ.fill w ⟨i.val, by omega⟩)
        (fun j => ρ.fill w ⟨n / 4 + j.val, by omega⟩) z)) := by
    dsimp only [T]
    rw [goldreichTal_fill_liftPA]
    rfl
  have hlin (w : BitString (2 * (n / 4))) :
      (if T w = bTarget then (1 : ℝ) else 0) = (1 + signVal bTarget * signVal (T w)) / 2 := by
    cases T w <;> cases bTarget <;> simp [signVal]
  have hZpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (n / 4)) := by positivity
  have hsumT : (∑ w : BitString (2 * (n / 4)), if T w = bTarget then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (2 * (n / 4)) =
      (1 + signVal bTarget * trilinearCorr ρ z (fun _ => 1)) / 2 := by
    simp_rw [hlin, ← Finset.sum_div, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    unfold trilinearCorr
    simp_rw [mul_one, ← hsignT]
    field_simp [hZpos.ne']
  rw [hsumT]
  have hsb : |signVal bTarget| = 1 := by cases bTarget <;> simp [signVal]
  have habs : |signVal bTarget * trilinearCorr ρ z (fun _ => 1)| ≤ 1 / 2 := by
    rw [abs_mul, hsb, one_mul]
    exact hconst
  linarith [(abs_le.1 habs).1]

/-- Single monochromatic piece bound: if `(H.eval w != pol) = trig` implies `T w = bTarget`, then
its density is bounded by `(1 + (cnfMass b (cnfInd H)).toReal) * κ`. -/
private theorem monochromatic_piece_density_le {n b : ℕ} (hb : 1 ≤ b)
    {ρ : PartialAssignment (Fin (2 * (n / 4)))} {z : BitString (2 * (n / 4))} {κ : ℝ}
    (hκ0 : 0 ≤ κ)
    (hcorr_all : ∀ f : BitString (2 * (n / 4)) → ℝ,
      |trilinearCorr ρ z f| ≤ (cnfMass b f).toReal * κ)
    (H : CNF (Fin (2 * (n / 4)))) (pol bTarget trig : Bool)
    (hmono : ∀ w : BitString (2 * (n / 4)), (H.eval w != pol) = trig →
      goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget) :
    (∑ w : BitString (2 * (n / 4)), if (H.eval w != pol) = trig then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (2 * (n / 4)) ≤
      (1 + (cnfMass b (cnfInd H)).toReal) * κ := by
  let T (w : BitString (2 * (n / 4))) : Bool := goldreichTal n ((liftPA n z ρ).fill (liftBit n w))
  let g (w : BitString (2 * (n / 4))) : ℝ := if (H.eval w != pol) = trig then 1 else 0
  have hsignT (w : BitString (2 * (n / 4))) :
      signVal (T w) = signVal (bitEquiv (trilinearSum (n / 4)
        (fun i => ρ.fill w ⟨i.val, by omega⟩)
        (fun j => ρ.fill w ⟨n / 4 + j.val, by omega⟩) z)) := by
    dsimp only [T]
    rw [goldreichTal_fill_liftPA]
    rfl
  -- Monochromaticity turns the density of `g` into `|trilinearCorr ρ z g|`.
  have heq_corr : (∑ w : BitString (2 * (n / 4)), g w) / (2 : ℝ) ^ (2 * (n / 4)) =
      |trilinearCorr ρ z g| := by
    have hsign_eq : (∑ w : BitString (2 * (n / 4)), signVal (T w) * g w) =
        signVal bTarget * ∑ w : BitString (2 * (n / 4)), g w := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun w _ => ?_
      dsimp only [g]
      split_ifs with hev
      · dsimp only [T]
        rw [hmono w hev]
      · ring
    unfold trilinearCorr
    simp_rw [← hsignT, hsign_eq, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * (n / 4)))]
    have hsb : |signVal bTarget| = 1 := by cases bTarget <;> simp [signVal]
    have hnn : 0 ≤ ∑ w : BitString (2 * (n / 4)), g w := by
      refine Finset.sum_nonneg fun w _ => ?_
      dsimp only [g]
      split_ifs <;> norm_num
    rw [hsb, one_mul, abs_of_nonneg hnn]
  -- Either `g = cnfInd H` or `g = 1 - cnfInd H`, so
  -- `(cnfMass b g).toReal ≤ 1 + (cnfMass b (cnfInd H)).toReal`.
  have hmass_g : (cnfMass b g).toReal ≤ 1 + (cnfMass b (cnfInd H)).toReal := by
    by_cases hpol : pol = !trig
    · have hg : g = cnfInd H := funext fun w => by
        dsimp only [g, cnfInd]
        rw [hpol]
        cases H.eval w <;> cases trig <;> simp
      rw [hg]
      linarith
    · have hpol' : pol = trig := by cases h1 : pol <;> cases h2 : trig <;> simp_all
      have hg : g = fun w => cnfInd ([] : CNF (Fin (2 * (n / 4)))) w - cnfInd H w :=
        funext fun w => by
        dsimp only [g, cnfInd]
        have hnil : CNF.eval w ([] : CNF (Fin (2 * (n / 4)))) = true := rfl
        rw [hpol', hnil]
        cases hEv : H.eval w <;> cases hTr : trig <;> simp
      rw [hg]
      have hfin₁ : cnfMass b (cnfInd ([] : CNF (Fin (2 * (n / 4))))) ≠ ⊤ := cnfMass_ne_top hb _
      have hfin₂ : cnfMass b (cnfInd H) ≠ ⊤ := cnfMass_ne_top hb _
      have hsub := cnfMass_sub_le (b := b) (cnfInd ([] : CNF (Fin (2 * (n / 4))))) (cnfInd H)
      have h1 := cnfMass_widthCNF_le_one (b := b) (H := ([] : CNF (Fin (2 * (n / 4)))))
        (fun c hc => by simp at hc)
      ennreal_to_real at hsub h1
      linarith
  calc (∑ w : BitString (2 * (n / 4)), g w) / (2 : ℝ) ^ (2 * (n / 4))
      = |trilinearCorr ρ z g| := heq_corr
    _ ≤ (cnfMass b g).toReal * κ := hcorr_all g
    _ ≤ (1 + (cnfMass b (cnfInd H)).toReal) * κ := mul_le_mul_of_nonneg_right hmass_g hκ0

/-- Monochromatic cover lower bound: if a target value `bTarget` of `T_a(·, z)|_ρ` is covered by
monochromatic pieces `(evalU u w = trig u)` computed by `H_u` up to polarity `pol_u`, then
`1 / 4 ≤ (#U + ∑ u ∈ U, (cnfMass b (cnfInd (H_u u))).toReal) * 2 ^ (-r / 30)`. -/
private theorem one_quarter_le_monochromatic_cover {n b r : ℕ} {ι : Type*}
    (hb : 1 ≤ b) (hr : 1250 ≤ r)
    {ρ : PartialAssignment (Fin (2 * (n / 4)))} {z : BitString (2 * (n / 4))}
    (hcorr : ∀ H : CNF (Fin (2 * (n / 4))), (∀ c ∈ H, c.length ≤ b) →
      |trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)))
    (U : Finset ι) (H : ι → CNF (Fin (2 * (n / 4)))) (pol : ι → Bool)
    (bTarget : Bool) (trig : ι → Bool)
    (hcov : ∀ w : BitString (2 * (n / 4)),
      goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget →
      ∃ u ∈ U, ((H u).eval w != pol u) = trig u)
    (hmono : ∀ u ∈ U, ∀ w : BitString (2 * (n / 4)),
      ((H u).eval w != pol u) = trig u →
      goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget) :
    (1 / 4 : ℝ) ≤
      ((#U : ℝ) + ∑ u ∈ U, (cnfMass b (cnfInd (H u))).toReal) * (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
  classical
  set κ : ℝ := (2 : ℝ) ^ (-((r : ℝ) / 30))
  have hκ0 : 0 ≤ κ := by positivity
  have hcorr_all : ∀ f : BitString (2 * (n / 4)) → ℝ,
      |trilinearCorr ρ z f| ≤ (cnfMass b f).toReal * κ :=
    abs_trilinearCorr_le_cnfMass_mul hb hcorr
  have hconst : |trilinearCorr ρ z (fun _ => 1)| ≤ 1 / 2 := by
    have h1 := hcorr_all (cnfInd ([] : CNF (Fin (2 * (n / 4)))))
    have hcm : (cnfMass b (cnfInd ([] : CNF (Fin (2 * (n / 4)))))).toReal ≤ 1 := by
      ennreal_to_real using
        cnfMass_widthCNF_le_one (b := b) (H := ([] : CNF (Fin (2 * (n / 4)))))
          (fun c hc => by simp at hc)
    have heq : cnfInd ([] : CNF (Fin (2 * (n / 4)))) = fun _ => 1 := funext fun w => by
      simp [cnfInd, CNF.eval]
    rw [heq] at h1 hcm
    have hκ_half : κ ≤ 1 / 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_linarith : -((r : ℝ) / 30) ≤ -1)).trans
        (by norm_num)
    exact h1.trans (by nlinarith only [hcm, hκ0, hκ_half])
  have hcov_sum :
      (∑ w : BitString (2 * (n / 4)),
        if goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (2 * (n / 4)) ≤
      ∑ u ∈ U, (∑ w : BitString (2 * (n / 4)),
        if ((H u).eval w != pol u) = trig u then (1 : ℝ) else 0) / (2 : ℝ) ^ (2 * (n / 4)) := by
    rw [← Finset.sum_div, Finset.sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
    split_ifs with hTw
    · obtain ⟨u, hu, hev⟩ := hcov w hTw
      have h1 := single_le_sum (s := U)
        (f := fun u => if ((H u).eval w != pol u) = trig u then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
      rwa [ite_eq_left hev] at h1
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc (1 / 4 : ℝ)
      ≤ _ := one_quarter_le_target_density bTarget hconst
    _ ≤ ∑ u ∈ U, (1 + (cnfMass b (cnfInd (H u))).toReal) * κ :=
        hcov_sum.trans (sum_le_sum fun u hu =>
          monochromatic_piece_density_le hb hκ0 hcorr_all (H u) (pol u) bTarget (trig u)
            (hmono u hu))
    _ = ((#U : ℝ) + ∑ u ∈ U, (cnfMass b (cnfInd (H u))).toReal) * κ := by
        rw [← Finset.sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]

/-- Strip leading `.not` gates from a wire `w` to expose either a wire of AND/OR-depth `≤ d - 1`
or a conjunction/disjunction gate of AND/OR-depth `≤ d`. -/
private theorem strip_leading_nots {n g d : ℕ} (p : Program Unbounded.signature n g)
    (w : Wire n g) (hw : p.wireDepthsWith Unbounded.andOrCost w ≤ d) :
    ∃ (w' : Wire n g) (pol : Bool),
      p.wireDepthsWith Unbounded.andOrCost w' ≤ d ∧
      (∀ x, p.trace Unbounded.interpretation x w = (p.trace Unbounded.interpretation x w' != pol)) ∧
      (p.wireDepthsWith Unbounded.andOrCost w' ≤ d - 1 ∨
        ∃ k : Fin g, w' = .gate k ∧ (p.lines k).op ≠ .not) := by
  refine p.wire_induction
    (P := fun w => p.wireDepthsWith Unbounded.andOrCost w ≤ d →
      ∃ (w' : Wire n g) (pol : Bool),
        p.wireDepthsWith Unbounded.andOrCost w' ≤ d ∧
        (∀ x, p.trace Unbounded.interpretation x w =
          (p.trace Unbounded.interpretation x w' != pol)) ∧
        (p.wireDepthsWith Unbounded.andOrCost w' ≤ d - 1 ∨
          ∃ k : Fin g, w' = .gate k ∧ (p.lines k).op ≠ .not))
    (fun i _ => ⟨.input i, false, by simp, fun x => by simp, Or.inl (by simp)⟩)
    (fun k ih hk => ?_) w hw
  by_cases hop : (p.lines k).op = .not
  · have harg_le :
        p.wireDepthsWith Unbounded.andOrCost ((p.lines k).wires ⟨0, by simp [hop]⟩) ≤ d :=
      (Nat.le_add_right _ _).trans
        ((p.wireDepthsWith_lines_add_le Unbounded.andOrCost k _).trans hk)
    obtain ⟨w', pol, hw', hev, hcase⟩ := ih ⟨0, by simp [hop]⟩ harg_le
    refine ⟨w', !pol, hw', fun x => ?_, hcase⟩
    rw [p.trace_gate, Unbounded.interpretation_of_op_eq_not hop, hev x]
    cases p.trace Unbounded.interpretation x w' <;> cases pol <;> rfl
  · exact ⟨.gate k, false, hk, fun x => by simp, Or.inr ⟨k, rfl, hop⟩⟩

/-- Every finset of wires in a `g`-gate circuit on `n` inputs has cardinality at most `n + g`. -/
private theorem card_finset_wire_le {n g : ℕ} (S : Finset (Wire n g)) : #S ≤ n + g := by
  refine (card_le_univ S).trans ?_
  let heq : Wire n g ≃ Fin n ⊕ Fin g :=
    { toFun := fun w => match w with | .input i => .inl i | .gate k => .inr k
      invFun := fun s => match s with | .inl i => .input i | .inr k => .gate k
      left_inv := fun w => by cases w <;> rfl
      right_inv := fun s => by cases s <;> rfl }
  rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Strip leading negations from the output wire of `C` to obtain a set `U` of at most `n + C.size`
wires of AND/OR-depth `≤ d - 1`, a target output bit `bTarget`, and a trigger bit `trig` such that
`goldreichTal n x = bTarget` iff at least one wire `u ∈ U` evaluates to `trig`. -/
private theorem exists_top_wire_cover {n d : ℕ} {C : Circuit Unbounded.signature n 1}
    (hC_depth : C.depthWith Unbounded.andOrCost ≤ d)
    (hC_comp : C.Computes Unbounded.interpretation (single (goldreichTal n))) :
    ∃ (U : Finset (Wire n C.size)) (bTarget trig : Bool),
      #U ≤ n + C.size ∧
      (∀ u ∈ U, C.program.wireDepthsWith Unbounded.andOrCost u ≤ d - 1) ∧
      ∀ x : BitString n,
        (goldreichTal n x = bTarget ↔
          ∃ u ∈ U, C.program.trace Unbounded.interpretation x u = trig) := by
  classical
  obtain ⟨wTop, polTop, hwTop_d, hwTop_ev, hwTop_case⟩ :=
    strip_leading_nots C.program (C.outputs 0)
      ((C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hC_depth)
  have hT_eq (x : BitString n) :
      goldreichTal n x = (C.program.trace Unbounded.interpretation x wTop != polTop) := by
    have hc := congrFun (hC_comp x) 0
    dsimp only [single] at hc
    exact hc.symm.trans (hwTop_ev x)
  rcases hwTop_case with hle | ⟨kTop, rfl, hop⟩
  · -- Degenerate case: output already has AND/OR-depth `≤ d - 1`.
    refine ⟨{wTop}, true, !polTop, card_finset_wire_le _, fun u hu => ?_, fun x => ?_⟩
    · rw [mem_singleton.1 hu]
      exact hle
    · rw [hT_eq x]
      simp only [mem_singleton, exists_eq_left]
      cases C.program.trace Unbounded.interpretation x wTop <;> cases polTop <;> simp
  · -- Top gate is an `.and` or `.or` gate; its input wires all have AND/OR-depth `≤ d - 1`.
    have hdepth : ∀ u ∈ univ.image (C.program.lines kTop).wires,
        C.program.wireDepthsWith Unbounded.andOrCost u ≤ d - 1 := by
      intro u hu
      obtain ⟨idx, -, rfl⟩ := mem_image.1 hu
      have hlt := C.program.wireDepthsWith_lines_add_le Unbounded.andOrCost kTop idx
      rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
      change C.program.depthsWith Unbounded.andOrCost kTop ≤ d at hwTop_d
      omega
    have hgate (bGate : Bool)
        (hiff : ∀ f : Fin (C.program.lines kTop).op.arity → Bool,
          Unbounded.interpretation (C.program.lines kTop).op f = bGate ↔ ∃ idx, f idx = bGate) :
        ∃ (U : Finset (Wire n C.size)) (bTarget trig : Bool),
          #U ≤ n + C.size ∧
          (∀ u ∈ U, C.program.wireDepthsWith Unbounded.andOrCost u ≤ d - 1) ∧
          ∀ x : BitString n,
            (goldreichTal n x = bTarget ↔
              ∃ u ∈ U, C.program.trace Unbounded.interpretation x u = trig) := by
      refine ⟨univ.image (C.program.lines kTop).wires, bGate != polTop, bGate,
        card_finset_wire_le _, hdepth, fun x => ?_⟩
      have hbne : (C.program.trace Unbounded.interpretation x (.gate kTop) != polTop) =
          (bGate != polTop) ↔
          C.program.trace Unbounded.interpretation x (.gate kTop) = bGate := by
        cases C.program.trace Unbounded.interpretation x (.gate kTop) <;>
          cases bGate <;> cases polTop <;> simp
      rw [hT_eq x, hbne, C.program.trace_gate, hiff]
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨idx, h⟩ => ⟨_, ⟨idx, rfl⟩, h⟩, fun ⟨_, ⟨idx, rfl⟩, h⟩ => ⟨idx, h⟩⟩
    cases hop_eq : (C.program.lines kTop).op with
    | not => exact absurd hop_eq hop
    | or ar =>
      refine hgate true ?_
      rw [hop_eq]
      intro f
      simp [Unbounded.interpretation_or]
    | and ar =>
      refine hgate false ?_
      rw [hop_eq]
      intro f
      simp [Unbounded.interpretation_and]

end TopGateAndCover

/-! ### Stage-1 switching, four-event union bound, and finite parametric lower bound -/

section ProductMeasureAndEvents

/-- Multi-stage switching lemma on `Fin (2 * (n / 4))` with coordinates `≥ 2 * (n / 4)` fixed to
`z` and `false`: specializes `Unbounded.two_pow_mul_card_filter_exists_not_shallow_le_depthWith_map`
to `liftPA n z`. -/
private theorem two_pow_mul_card_filter_exists_not_shallow_liftPA {n g s e : ℕ}
    {p : Program Unbounded.signature n g} (z : BitString (2 * (n / 4))) (hs : 2 ≤ s)
    (hn : s * (16 * s + 1) ^ e ≤ (2 * (n / 4)) / 17) (i : ℕ) (hi : i ≤ e) :
    2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin (2 * (n / 4)))
          ((2 * (n / 4)) / 17 / (16 * s + 1) ^ i) |
        ∃ k, p.depthsWith Unbounded.andOrCost k ≤ i + 1 ∧
          ¬ Shallow s (liftPA n z ρ) fun x => p.eval Unbounded.interpretation x k} ≤
      #{k | (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ i + 1} *
        #(PartialAssignment.withFree (Fin (2 * (n / 4)))
          ((2 * (n / 4)) / 17 / (16 * s + 1) ^ i)) :=
  Unbounded.two_pow_mul_card_filter_exists_not_shallow_le_depthWith_map (liftPA n z)
    (card_filter_extensions_liftPA n z) hs hn i hi

/-- Weighted product-measure union bound on `BitString (2 * a) × W × PartialAssignment`:
if four bad events `B₁, B₂, B₃, B₄` have total `μ`-mass strictly below `1`, some triple avoids all
four. -/
private theorem exists_good_triple_of_four_bounds {a : ℕ}
    (W : Finset (PartialAssignment (Fin (2 * a))))
    (μ : BitString (2 * a) → PartialAssignment (Fin (2 * a)) →
      PartialAssignment (Fin (2 * a)) → ℝ)
    (hμ_nn : ∀ z ρ₁ ρ₂, 0 ≤ μ z ρ₁ ρ₂)
    (hμ_sum : ∑ z : BitString (2 * a), ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      μ z ρ₁ ρ₂ = 1)
    (B₁ B₂ B₃ B₄ : BitString (2 * a) → PartialAssignment (Fin (2 * a)) →
      PartialAssignment (Fin (2 * a)) → Prop)
    [∀ z ρ₁ ρ₂, Decidable (B₁ z ρ₁ ρ₂)] [∀ z ρ₁ ρ₂, Decidable (B₂ z ρ₁ ρ₂)]
    [∀ z ρ₁ ρ₂, Decidable (B₃ z ρ₁ ρ₂)] [∀ z ρ₁ ρ₂, Decidable (B₄ z ρ₁ ρ₂)]
    {c₁ c₂ c₃ c₄ : ℝ} (hlt : c₁ + c₂ + c₃ + c₄ < 1)
    (h1 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if B₁ z ρ₁ ρ₂ then μ z ρ₁ ρ₂ else 0) ≤ c₁)
    (h2 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if B₂ z ρ₁ ρ₂ then μ z ρ₁ ρ₂ else 0) ≤ c₂)
    (h3 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if B₃ z ρ₁ ρ₂ then μ z ρ₁ ρ₂ else 0) ≤ c₃)
    (h4 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if B₄ z ρ₁ ρ₂ then μ z ρ₁ ρ₂ else 0) ≤ c₄) :
    ∃ z : BitString (2 * a), ∃ ρ₁ ∈ W, ∃ ρ₂ : PartialAssignment (Fin (2 * a)),
      ¬ B₁ z ρ₁ ρ₂ ∧ ¬ B₂ z ρ₁ ρ₂ ∧ ¬ B₃ z ρ₁ ρ₂ ∧ ¬ B₄ z ρ₁ ρ₂ := by
  by_contra hall
  push Not at hall
  have hcover (z : BitString (2 * a)) (ρ₁ : PartialAssignment (Fin (2 * a))) (hρ₁ : ρ₁ ∈ W)
      (ρ₂ : PartialAssignment (Fin (2 * a))) :
      μ z ρ₁ ρ₂ ≤
        (if B₁ z ρ₁ ρ₂ then μ z ρ₁ ρ₂ else 0) + (if B₂ z ρ₁ ρ₂ then μ z ρ₁ ρ₂ else 0) +
        (if B₃ z ρ₁ ρ₂ then μ z ρ₁ ρ₂ else 0) + (if B₄ z ρ₁ ρ₂ then μ z ρ₁ ρ₂ else 0) := by
    have hw := hμ_nn z ρ₁ ρ₂
    have hnn : ∀ (P : Prop) [Decidable P], 0 ≤ if P then μ z ρ₁ ρ₂ else 0 := fun _ _ => by
      split_ifs <;> linarith
    by_cases hb1 : B₁ z ρ₁ ρ₂
    · simp only [hb1, ↓reduceIte]
      linarith [hnn (B₂ z ρ₁ ρ₂), hnn (B₃ z ρ₁ ρ₂), hnn (B₄ z ρ₁ ρ₂)]
    · by_cases hb2 : B₂ z ρ₁ ρ₂
      · simp only [hb2, ↓reduceIte]
        linarith [hnn (B₁ z ρ₁ ρ₂), hnn (B₃ z ρ₁ ρ₂), hnn (B₄ z ρ₁ ρ₂)]
      · by_cases hb3 : B₃ z ρ₁ ρ₂
        · simp only [hb3, ↓reduceIte]
          linarith [hnn (B₁ z ρ₁ ρ₂), hnn (B₂ z ρ₁ ρ₂), hnn (B₄ z ρ₁ ρ₂)]
        · have hb4 : B₄ z ρ₁ ρ₂ := hall z ρ₁ hρ₁ ρ₂ hb1 hb2 hb3
          simp only [hb4, ↓reduceIte]
          linarith [hnn (B₁ z ρ₁ ρ₂), hnn (B₂ z ρ₁ ρ₂), hnn (B₃ z ρ₁ ρ₂)]
  have hle := sum_le_sum fun z (_ : z ∈ univ) =>
    sum_le_sum fun ρ₁ (hρ₁ : ρ₁ ∈ W) =>
      sum_le_sum fun ρ₂ (_ : ρ₂ ∈ univ) => hcover z ρ₁ hρ₁ ρ₂
  simp_rw [sum_add_distrib] at hle
  rw [hμ_sum] at hle
  linarith

/-- Event-3 helper: any restriction `ρ` satisfying `GoodGeom m D₀ ρ` admits a `Bad` set of
`z`-strings of fraction `≤ 1 / 100` outside which every width-`b` CNF has correlation
`≤ 2 ^ (-r / 30)`. -/
private theorem exists_badZ_of_goodGeom {a b D₀ t r : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm_ge : 20000 ≤ m) (hr_ge : 1250 ≤ r) (hr_le : (r : ℝ) ≤ m / 4)
    (hr_gt : m / 4 - 1 < (r : ℝ)) (ht4 : 4 * t ≤ r) (htD : t * (2 * D₀) ≤ r)
    (hbad_z : (2 : ℝ) ^ (6 * r * pointListBound b (6 * r)) * ((t : ℝ) + 1) *
      (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) ≤ 1 / 100)
    {ρ : PartialAssignment (Fin (2 * a))} (hG : GoodGeom m D₀ ρ) :
    ∃ Bad : Finset (BitString (2 * a)),
      (#Bad : ℝ) / (2 : ℝ) ^ (2 * a) ≤ 1 / 100 ∧
      ∀ z : BitString (2 * a), z ∉ Bad →
        ∀ H : CNF (Fin (2 * a)), (∀ c ∈ H, c.length ≤ b) →
          |trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
  have hx_lo : m / 2 - m / 5 < (#(freeX ρ) : ℝ) := by linarith only [(abs_lt.1 hG.freeX_close).1]
  have hx_hi : (#(freeX ρ) : ℝ) < m / 2 + m / 5 := by linarith only [(abs_lt.1 hG.freeX_close).2]
  have hy_lo : m / 2 - m / 5 < (#(freeY ρ) : ℝ) := by linarith only [(abs_lt.1 hG.freeY_close).1]
  have hy_hi : (#(freeY ρ) : ℝ) < m / 2 + m / 5 := by linarith only [(abs_lt.1 hG.freeY_close).2]
  have hrx : r ≤ #(freeX ρ) := by
    exact_mod_cast (show (r : ℝ) ≤ (#(freeX ρ) : ℝ) by linarith only [hr_le, hx_lo, hm_ge])
  have hry : r ≤ #(freeY ρ) := by
    exact_mod_cast (show (r : ℝ) ≤ (#(freeY ρ) : ℝ) by linarith only [hr_le, hy_lo, hm_ge])
  have hmfree : #ρ.free ≤ 6 * r := by
    rw [card_free_eq_add_freeX_freeY]
    exact_mod_cast (show ((#(freeX ρ) + #(freeY ρ) : ℕ) : ℝ) ≤ ((6 * r : ℕ) : ℝ) by
      cast_linarith)
  obtain ⟨Bad, hBad_card, hBad_corr⟩ :=
    exists_bad_z_widthCNF_le ht hrx hry (by omega) hmfree ht4 (htD.trans hry) hG.diffMult_le
  refine ⟨Bad, hBad_card.trans (le_trans ?_ hbad_z), hBad_corr⟩
  have hL_le : pointListBound b #ρ.free ≤ pointListBound b (6 * r) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 1)
  have hprod_le : #ρ.free * pointListBound b #ρ.free ≤ (6 * r) * pointListBound b (6 * r) :=
    Nat.mul_le_mul hmfree hL_le
  gcongr
  exact one_le_two

/-- Event-3 total measure bound: averaging a `≤ 1 / 100` bad `z`-fraction over `(ρ₁, ρ₂)` under
the product measure `rpWeight p ρ₂ / (2 ^ (2 * a) * #W)` gives total mass `≤ 1 / 100`. -/
private theorem sum_badZ_event_le {a : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W : Finset (PartialAssignment (Fin (2 * a)))) (hWpos : (0 : ℝ) < (#W : ℝ))
    (G : PartialAssignment (Fin (2 * a)) → Prop) [DecidablePred G]
    (BadZ : PartialAssignment (Fin (2 * a)) → Finset (BitString (2 * a)))
    (hBad : ∀ ρ, G ρ → (#(BadZ ρ) : ℝ) / (2 : ℝ) ^ (2 * a) ≤ 1 / 100) :
    ∑ z : BitString (2 * a), ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        (if G (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂) then
          rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) else 0) ≤ 1 / 100 := by
  have hswap :
      ∑ z : BitString (2 * a), ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
          (if G (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂) then
            rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) else 0) =
      (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        rpWeight p ρ₂ *
          (if G (mergePA ρ₁ ρ₂) then (#(BadZ (mergePA ρ₁ ρ₂)) : ℝ) / (2 : ℝ) ^ (2 * a) else 0)) /
        (#W : ℝ) := by
    trans ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)), ∑ z : BitString (2 * a),
        (if G (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂) then
          rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) else 0)
    · rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => Finset.sum_comm
    · rw [Finset.sum_div]
      refine sum_congr rfl fun ρ₁ _ => ?_
      rw [Finset.sum_div]
      refine sum_congr rfl fun ρ₂ _ => ?_
      by_cases hG : G (mergePA ρ₁ ρ₂)
      · simp only [hG, true_and, ↓reduceIte, ← Finset.sum_filter, sum_const, nsmul_eq_mul]
        have hcard : #(univ.filter fun z => z ∈ BadZ (mergePA ρ₁ ρ₂)) =
            #(BadZ (mergePA ρ₁ ρ₂)) := by
          congr 1
          ext z
          simp
        rw [hcard]
        ring
      · simp only [hG, false_and, ↓reduceIte, sum_const_zero, mul_zero, zero_div]
  rw [hswap, div_le_iff₀ hWpos]
  calc ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        rpWeight p ρ₂ *
          (if G (mergePA ρ₁ ρ₂) then (#(BadZ (mergePA ρ₁ ρ₂)) : ℝ) / (2 : ℝ) ^ (2 * a) else 0)
      ≤ ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)), rpWeight p ρ₂ * (1 / 100 : ℝ) :=
        sum_le_sum fun ρ₁ _ => sum_le_sum fun ρ₂ _ =>
          mul_le_mul_of_nonneg_left (by
            split_ifs with hG
            · exact hBad _ hG
            · norm_num) (rpWeight_nonneg hp0 hp1 ρ₂)
    _ = 1 / 100 * (#W : ℝ) := by
        rw [sum_congr rfl fun _ _ => by rw [← Finset.sum_mul, sum_rpWeight p, one_mul],
          sum_const, nsmul_eq_mul, mul_comm]

/-- Event-4 per-`(z, ρ₁)` Markov bound: if each `u ∈ U` is computed by a width-`≤ s` CNF
`wireCNF u` and `#U ≤ B` with `B > 0`, then under `ρ₂ ~ R_p` the probability that
`∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂))).toReal > 100 * B` is at most
`1 / 100`. -/
private theorem sum_rpWeight_markov_cnfMass_le {m b s : ℕ} {ι : Type*} {p B : ℝ}
    (hb : 1 ≤ b) (hbs : b ≤ s) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_le : p ≤ (b : ℝ) / (64 * (s : ℝ)))
    (hB_pos : 0 < B) (U : Finset ι) (hU : (#U : ℝ) ≤ B)
    (wireCNF : ι → CNF (Fin m)) (hw : ∀ u ∈ U, ∀ c ∈ wireCNF u, c.length ≤ s) :
    ∑ ρ₂ : PartialAssignment (Fin m),
        (if 100 * B < ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂))).toReal then
          rpWeight p ρ₂ else 0) ≤ 1 / 100 := by
  have hsum_exp : ∑ ρ₂ : PartialAssignment (Fin m),
      rpWeight p ρ₂ * ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂))).toReal ≤ B := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ u ∈ U, ∑ ρ₂ : PartialAssignment (Fin m),
          rpWeight p ρ₂ * (cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂))).toReal
        ≤ ∑ _u ∈ U, (1 : ℝ) := sum_le_sum fun u hu => by
          have hle := expect_cnfMass_restrict_le_one_of_le hb hbs hp0 hp_le _ (hw u hu)
          have hfin : ∀ ρ₂, cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂)) ≠ ⊤ :=
            fun _ => cnfMass_ne_top hb _
          have hnn : ∀ ρ₂ : PartialAssignment (Fin m), 0 ≤ rpWeight p ρ₂ := rpWeight_nonneg hp0 hp1
          ennreal_to_real using hle
      _ = (#U : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ B := hU
  have hmarkov : (100 * B) * ∑ ρ₂ : PartialAssignment (Fin m),
        (if 100 * B < ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂))).toReal then
          rpWeight p ρ₂ else 0) ≤
      ∑ ρ₂ : PartialAssignment (Fin m),
        rpWeight p ρ₂ * ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂))).toReal := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun ρ₂ _ => ?_
    have hnn := rpWeight_nonneg hp0 hp1 ρ₂
    split_ifs with hgt
    · nlinarith only [hnn, hgt]
    · rw [mul_zero]
      exact mul_nonneg hnn (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  nlinarith only [hmarkov, hsum_exp, hB_pos]

/-- Product-measure expectation bound by conditioning on `z`: if for every `z` the conditional
`(ρ₁, ρ₂)`-sum of `P z ρ₁ ρ₂` is at most `c * #W`, then the total probability under
`rpWeight p ρ₂ / (2 ^ (2 * a) * #W)` is at most `c`. -/
private theorem sum_prodMeasure_le_of_forall_z {a : ℕ} {p c : ℝ}
    (W : Finset (PartialAssignment (Fin (2 * a)))) (hWpos : (0 : ℝ) < (#W : ℝ))
    (P : BitString (2 * a) → PartialAssignment (Fin (2 * a)) →
      PartialAssignment (Fin (2 * a)) → Prop) [∀ z ρ₁ ρ₂, Decidable (P z ρ₁ ρ₂)]
    (hc : ∀ z, ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      (if P z ρ₁ ρ₂ then rpWeight p ρ₂ else 0) ≤ c * (#W : ℝ)) :
    ∑ z : BitString (2 * a), ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      (if P z ρ₁ ρ₂ then rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) else 0) ≤ c := by
  have hZpos : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := by positivity
  calc _ ≤ ∑ _z : BitString (2 * a), c / (2 : ℝ) ^ (2 * a) := sum_le_sum fun z _ => by
        have heq : (∑ ρ₁ ∈ W, ∑ ρ₂, if P z ρ₁ ρ₂ then
              rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) else 0) =
            (∑ ρ₁ ∈ W, ∑ ρ₂, if P z ρ₁ ρ₂ then rpWeight p ρ₂ else 0) /
              ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) := by
          sum_ring [ite_div, zero_div]
        rw [heq, div_le_div_iff₀ (by positivity) hZpos]
        nlinarith only [hc z, hZpos]
    _ = c := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ hZpos.ne']

/-- Event-1 Stage-1 switching failure bound: when `4 * C.size ≤ 2 ^ s`, for every `z`, at most
a `1 / 4` fraction of `ρ₁ ∈ withFree (Fin (2 * (n / 4))) (stage1FreeCount n d s)` fails to make
all depth-`(d - 2)` gates `s`-shallow. -/
private theorem sum_stage1_bad_le {n d s : ℕ} {p : ℝ} (hd : 3 ≤ d) (hs : 2 ≤ s)
    (hN_cond : s * (16 * s + 1) ^ (d - 3) ≤ (2 * (n / 4)) / 17)
    {C : Circuit Unbounded.signature n 1} (hsmall : 4 * C.size ≤ 2 ^ s)
    (z : BitString (2 * (n / 4))) :
    ∑ ρ₁ ∈ PartialAssignment.withFree (Fin (2 * (n / 4))) (stage1FreeCount n d s),
      ∑ ρ₂ : PartialAssignment (Fin (2 * (n / 4))),
      (if ∃ k : Fin C.size, C.program.depthsWith Unbounded.andOrCost k ≤ d - 2 ∧
            ¬ Shallow s (liftPA n z ρ₁) fun x => C.program.eval Unbounded.interpretation x k
        then rpWeight p ρ₂ else 0) ≤
      (1 / 4 : ℝ) *
        (#(PartialAssignment.withFree (Fin (2 * (n / 4))) (stage1FreeCount n d s)) : ℝ) := by
  let W := PartialAssignment.withFree (Fin (2 * (n / 4))) (stage1FreeCount n d s)
  let Bad1 (ρ₁ : PartialAssignment (Fin (2 * (n / 4)))) : Prop :=
    ∃ k : Fin C.size, C.program.depthsWith Unbounded.andOrCost k ≤ d - 2 ∧
      ¬ Shallow s (liftPA n z ρ₁) fun x => C.program.eval Unbounded.interpretation x k
  have hsw := two_pow_mul_card_filter_exists_not_shallow_liftPA (p := C.program) z hs
    hN_cond (d - 3) le_rfl
  have hd3 : d - 3 + 1 = d - 2 := by omega
  rw [hd3] at hsw
  have hnat : 4 * #{ρ₁ ∈ W | Bad1 ρ₁} ≤ #W := by
    have h1 : 2 ^ s * #{ρ₁ ∈ W | Bad1 ρ₁} ≤ C.size * #W :=
      hsw.trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (by simp)))
    have h3 : 4 * (2 ^ s * #{ρ₁ ∈ W | Bad1 ρ₁}) ≤ 2 ^ s * #W :=
      (Nat.mul_le_mul_left 4 h1).trans
        (by calc 4 * (C.size * #W) = (4 * C.size) * #W := by ring
          _ ≤ 2 ^ s * #W := Nat.mul_le_mul_right _ hsmall)
    exact Nat.le_of_mul_le_mul_left (c := 2 ^ s) (by linarith) (by positivity)
  have hinner (ρ₁ : PartialAssignment (Fin (2 * (n / 4)))) :
      (∑ ρ₂ : PartialAssignment (Fin (2 * (n / 4))), if Bad1 ρ₁ then rpWeight p ρ₂ else 0) =
      if Bad1 ρ₁ then 1 else 0 := by
    by_cases h : Bad1 ρ₁ <;> simp [h, sum_rpWeight]
  change ∑ ρ₁ ∈ W, ∑ ρ₂, (if Bad1 ρ₁ then rpWeight p ρ₂ else 0) ≤ (1 / 4 : ℝ) * (#W : ℝ)
  simp_rw [hinner, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
  cast_linarith

private theorem sum_prodMeasure_eq_one {a : ℕ} {p : ℝ}
    (W : Finset (PartialAssignment (Fin (2 * a)))) (hWpos : (0 : ℝ) < (#W : ℝ)) :
    ∑ _z : BitString (2 * a), ∑ _ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ)) = 1 := by
  simp_rw [← Finset.sum_div, sum_rpWeight p, sum_const, nsmul_eq_mul, mul_one, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hden : (2 : ℝ) ^ (2 * a) * (#W : ℝ) ≠ 0 := by positivity
  field_simp [hden]

private theorem exists_projCNF_of_wire_depth_le {n d s : ℕ} {C : Circuit Unbounded.signature n 1}
    {z : BitString (2 * (n / 4))} {ρ₁ : PartialAssignment (Fin (2 * (n / 4)))}
    (hd : 3 ≤ d) (hs : 2 ≤ s)
    (hshallow : ∀ k : Fin C.size, C.program.depthsWith Unbounded.andOrCost k ≤ d - 2 →
      Shallow s (liftPA n z ρ₁) fun x => C.program.eval Unbounded.interpretation x k)
    (u : Wire n C.size) (hu : C.program.wireDepthsWith Unbounded.andOrCost u ≤ d - 1) :
    ∃ (H : CNF (Fin (2 * (n / 4)))) (pol : Bool), (∀ c ∈ H, c.length ≤ s) ∧
      ∀ (ρ₂ : PartialAssignment (Fin (2 * (n / 4)))) (w : BitString (2 * (n / 4))),
        C.program.trace Unbounded.interpretation
          ((liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w)) u =
          ((H.restrictBy ρ₂).eval w != pol) := by
  obtain ⟨Hn, pol, hHn, hev⟩ := exists_cnf_of_wire_depth_le (j := d - 2) hs hshallow u (by omega)
  exact ⟨projCNF n Hn, pol, fun c hc => length_le_of_mem_projCNF hHn hc, fun ρ₂ w => by
    rw [fill_liftPA_mergePA, hev (liftBit n (ρ₂.fill w)), CNF.eval_restrictBy_fill, eval_projCNF]⟩

/-- **Finite parametric lower bound** for depth-`d` circuits computing `goldreichTal n`
([Li and Zhong][LiZhong2026]): under `LowerBoundParams n d s b D₀ t p`, any circuit of
AND/OR-depth at most `d` computing `goldreichTal n` satisfies `2 ^ s < 4 * C.size`. -/
theorem size_ge_of_computes_goldreichTal_params {n d s b D₀ t : ℕ} {p : ℝ}
    (hp : LowerBoundParams n d s b D₀ t p)
    {C : Circuit Unbounded.signature n 1}
    (hC_depth : C.depthWith Unbounded.andOrCost ≤ d)
    (hC_comp : C.Computes Unbounded.interpretation (single (goldreichTal n))) :
    2 ^ s < 4 * C.size := by
  classical
  by_contra hsmall
  push Not at hsmall
  set a : ℕ := n / 4
  set N : ℕ := stage1FreeCount n d s
  set m : ℝ := stage2ExpectedFree n d s p
  set r : ℕ := stage2TargetFree n d s p
  set W : Finset (PartialAssignment (Fin (2 * a))) := PartialAssignment.withFree (Fin (2 * a)) N
  -- Derived parameter positivity and cardinality bounds.
  have ha := hp.block_pos
  have hs := hp.shallow_ge
  have hbs := hp.width_le
  have hp0 := hp.prob_pos
  have hN_ge_s : s ≤ N := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hp.stage1_cond
  have hN_le : N ≤ 2 * a := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hp1 : p ≤ 1 := hp.prob_le.trans ((div_le_one (by positivity)).2 (by cast_linarith))
  have hWpos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.2 (by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hN_le) (by positivity))
  have hr_ge : 1250 ≤ r := Nat.le_floor (by linarith [hp.expectedFree_ge])
  -- Phase 1: strip leading negations from the output wire to obtain a depth-`(d - 1)` cover `U`.
  obtain ⟨U, bTarget, trig, hU_card, hU_depth, hU_iff⟩ := exists_top_wire_cover hC_depth hC_comp
  -- Phase 2: define the product measure on `(z, ρ₁, ρ₂)` and bound the four bad events.
  let μ_tot (_ : BitString (2 * a)) (_ : PartialAssignment (Fin (2 * a)))
      (ρ₂ : PartialAssignment (Fin (2 * a))) : ℝ :=
    rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ))
  have hμ_sum : ∑ z : BitString (2 * a), ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      μ_tot z ρ₁ ρ₂ = 1 := sum_prodMeasure_eq_one W hWpos
  -- Event 1: Stage-1 switching fails for some depth-`(d - 2)` gate (`≤ 1 / 4`).
  let Bad1 (z : BitString (2 * a)) (ρ₁ : PartialAssignment (Fin (2 * a))) : Prop :=
    ∃ k : Fin C.size, C.program.depthsWith Unbounded.andOrCost k ≤ d - 2 ∧
      ¬ Shallow s (liftPA n z ρ₁) fun x => C.program.eval Unbounded.interpretation x k
  have hE1 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if Bad1 z ρ₁ then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 4 :=
    sum_prodMeasure_le_of_forall_z W hWpos (fun z ρ₁ _ => Bad1 z ρ₁) fun z =>
      sum_stage1_bad_le hp.depth_ge hs hp.stage1_cond hsmall z
  -- Event 2: merged restriction `mergePA ρ₁ ρ₂` fails `GoodGeom` (`≤ 1 / 100`).
  have hE2 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂,
      (if ¬ GoodGeom m D₀ (mergePA ρ₁ ρ₂) then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 100 :=
    sum_prodMeasure_le_of_forall_z W hWpos (fun _ ρ₁ ρ₂ => ¬ GoodGeom m D₀ (mergePA ρ₁ ρ₂))
      fun _ => (div_le_iff₀ hWpos).1
        (joint_prob_not_goodGeom_le ha (by omega) hN_le
          hp.diffMult_pos hp0.le hp1 hp.expectedFree_ge hp.diffMult_sq hp.diffMult_pow)
  -- Event 3: good geometry holds, but `z` lies in the bad-correlation set `BadZ` (`≤ 1 / 100`).
  have hGood_bad (ρ : PartialAssignment (Fin (2 * a))) (hG : GoodGeom m D₀ ρ) :=
    exists_badZ_of_goodGeom hp.moment_pos hp.expectedFree_ge hr_ge (Nat.floor_le (by positivity))
      (by linarith [Nat.lt_floor_add_one (m / 4)]) hp.four_mul_moment_le
      hp.moment_mul_diffMult_le hp.badZ_tail hG
  let BadZ (ρ : PartialAssignment (Fin (2 * a))) : Finset (BitString (2 * a)) :=
    if hG : GoodGeom m D₀ ρ then (hGood_bad ρ hG).choose else ∅
  have hBadZ_spec (ρ : PartialAssignment (Fin (2 * a))) (hG : GoodGeom m D₀ ρ) := by
    have hB : BadZ ρ = (hGood_bad ρ hG).choose := by simp only [BadZ, dite_eq_left hG]
    simpa only [← hB] using (hGood_bad ρ hG).choose_spec
  have hE3 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂,
      (if GoodGeom m D₀ (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂) then μ_tot z ρ₁ ρ₂ else 0) ≤
      1 / 100 :=
    sum_badZ_event_le hp0.le hp1 W hWpos (GoodGeom m D₀) BadZ fun ρ hG => (hBadZ_spec ρ hG).1
  -- Event 4: Stage-1 succeeds, but total restricted width-`b` CNF mass exceeds
  -- `100 * (n + C.size)` (`≤ 1 / 100`).
  have hcnf_of_good (z : BitString (2 * a)) (ρ₁ : PartialAssignment (Fin (2 * a)))
      (h1 : ¬ Bad1 z ρ₁) (u : Wire n C.size) (hu : u ∈ U) :=
    exists_projCNF_of_wire_depth_le hp.depth_ge hs
      (fun k hk => not_not.1 fun hdeep => h1 ⟨k, hk, hdeep⟩) u (hU_depth u hu)
  let wireCNF z ρ₁ u :=
    if h : ¬ Bad1 z ρ₁ ∧ u ∈ U then (hcnf_of_good z ρ₁ h.1 u h.2).choose else []
  let wirePol z ρ₁ u :=
    if h : ¬ Bad1 z ρ₁ ∧ u ∈ U then (hcnf_of_good z ρ₁ h.1 u h.2).choose_spec.choose else false
  have hwire_spec z ρ₁ (h1 : ¬ Bad1 z ρ₁) u (hu : u ∈ U) := by
    have h := (hcnf_of_good z ρ₁ h1 u hu).choose_spec.choose_spec
    have hP : wirePol z ρ₁ u = (hcnf_of_good z ρ₁ h1 u hu).choose_spec.choose := by
      simp only [wirePol, dite_eq_left (And.intro h1 hu)]
    have hC : wireCNF z ρ₁ u = (hcnf_of_good z ρ₁ h1 u hu).choose := by
      simp only [wireCNF, dite_eq_left (And.intro h1 hu)]
    rwa [← hP, ← hC] at h
  let Bad4 z ρ₁ ρ₂ : Prop := ¬ Bad1 z ρ₁ ∧
    100 * ((n : ℝ) + (C.size : ℝ)) <
      ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF z ρ₁ u).restrictBy ρ₂))).toReal
  have hE4 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if Bad4 z ρ₁ ρ₂ then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 100 :=
    sum_prodMeasure_le_of_forall_z W hWpos Bad4 fun z => by
      refine (sum_le_sum fun ρ₁ _ => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
      by_cases h1 : Bad1 z ρ₁
      · exact (Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => h.1 h1).le.trans (by norm_num)
      · simpa only [Bad4, h1, not_false_eq_true, true_and] using
          sum_rpWeight_markov_cnfMass_le hp.width_pos hbs hp0.le hp1 hp.prob_le
            (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 (by omega)) (Nat.cast_nonneg _)) U
            (by exact_mod_cast hU_card) (wireCNF z ρ₁) fun u hu => (hwire_spec z ρ₁ h1 u hu).1
  -- Phase 3: select a triple `(z, ρ₁, ρ₂)` avoiding all four bad events and derive a contradiction.
  obtain ⟨z, ρ₁, -, ρ₂, hnot1, hnot2, hnot3, hnot4⟩ := exists_good_triple_of_four_bounds W μ_tot
    (fun _ _ ρ₂ => div_nonneg (rpWeight_nonneg hp0.le hp1 ρ₂) (by positivity)) hμ_sum
    (fun z ρ₁ _ => Bad1 z ρ₁) (fun _ ρ₁ ρ₂ => ¬ GoodGeom m D₀ (mergePA ρ₁ ρ₂))
    (fun z ρ₁ ρ₂ => GoodGeom m D₀ (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂)) Bad4
    (by norm_num) hE1 hE2 hE3 hE4
  have hG : GoodGeom m D₀ (mergePA ρ₁ ρ₂) := not_not.1 hnot2
  have hsum_mass : ∑ u ∈ U, (cnfMass b (cnfInd ((wireCNF z ρ₁ u).restrictBy ρ₂))).toReal ≤
      100 * ((n : ℝ) + (C.size : ℝ)) := not_lt.1 fun hlt => hnot4 ⟨hnot1, hlt⟩
  have hmc := one_quarter_le_monochromatic_cover hp.width_pos hr_ge
    ((hBadZ_spec _ hG).2 z fun hz => hnot3 ⟨hG, hz⟩)
    U (fun u => (wireCNF z ρ₁ u).restrictBy ρ₂) (fun u => wirePol z ρ₁ u) bTarget (fun _ => trig)
    (fun w hw => by
      obtain ⟨u, hu, htr⟩ := (hU_iff ((liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w))).1 hw
      exact ⟨u, hu, ((hwire_spec z ρ₁ hnot1 u hu).2 ρ₂ w).symm.trans htr⟩)
    (fun u hu w hev => (hU_iff ((liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w))).2
      ⟨u, hu, ((hwire_spec z ρ₁ hnot1 u hu).2 ρ₂ w).trans hev⟩)
  have hC_le : C.size ≤ 2 ^ s := by omega
  exact not_lt_of_ge
    (hmc.trans (mul_le_mul_of_nonneg_right (by cast_linarith) (by positivity))) hp.contra_tail

end ProductMeasureAndEvents

end Cslib.Circuits.Boolean.AC0ShortPointList
