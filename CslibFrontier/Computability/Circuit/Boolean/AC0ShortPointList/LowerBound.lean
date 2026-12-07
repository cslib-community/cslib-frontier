/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stronger Constant-Depth Circuit Lower Bounds via Short Point Lists

This module combines the three engines of [Li and Zhong][LiZhong2026] (following
[Chukhin et al.][Chukhin2026]):

1. **Short point-list decomposition** (`Decomposition.lean`, `exists_pointList_partition`),
2. **Width-`b` CNF mass transfer under random restrictions** (`MassTransfer.lean`,
   `expect_cnfMass_restrict_le_one`), and
3. **Simultaneous trilinear correlation hardness** (`TrilinearHardness.lean`,
   `exists_bad_z_widthCNF_le`)

with `d - 2` stages of Håstad's switching lemma
(`CslibFrontier.Computability.Circuit.Boolean.Hastad` and
`CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp`) to prove that
for **every constant depth `d ≥ 3`**, any unbounded fan-in Boolean circuit of AND/OR-depth at most
`d` (negations free) computing the explicit Goldreich–Tal trilinear function
`goldreichTal n` must have size at least
`2 ^ (c_d * (n * log n) ^ (1 / (d - 1)))`
for all sufficiently large `n`, breaking Håstad's `2 ^ Ω(n ^ (1 / (d - 1)))` parity barrier at
every constant depth `d ≥ 3` ([Li and Zhong][LiZhong2026]).

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_two_rpow_le_size_goldreichTal_depthWith`:
  for every `d ≥ 3`, there exists `c > 0` such that eventually every circuit of AND/OR-depth at
  most `d` computing `goldreichTal n` has size at least `2 ^ (c * (n * log n) ^ (1 / (d - 1)))`.
* `Cslib.Circuits.Boolean.AC0ShortPointList.exists_two_rpow_le_size_goldreichTal_depth`:
  the same bound when depth counts negations.
* `Cslib.Circuits.Boolean.AC0ShortPointList.goldreichTal_notMem_AC0`: `goldreichTal ∉ AC0`.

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

/-! ### Lifting, merging, and projecting partial assignments and CNFs -/

/-- Lift a partial assignment `ρ` on the `(x, y)` coordinates `Fin (2 * (n / 4))` to `Fin n` by
fixing the `z` coordinates `[2a, 4a)` to `z` and any trailing coordinates `[4a, n)` to `false`. -/
private def liftPA (n : ℕ) (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) : PartialAssignment (Fin n) :=
  fun k =>
    if h1 : k.val < 2 * (n / 4) then ρ ⟨k.val, h1⟩
    else if h2 : k.val < 4 * (n / 4) then some (z ⟨k.val - 2 * (n / 4), by omega⟩)
    else some false

/-- Restrict a partial assignment on `Fin n` to the first `2 * (n / 4)` coordinates. -/
private def projPA (n : ℕ) (θ : PartialAssignment (Fin n)) :
    PartialAssignment (Fin (2 * (n / 4))) :=
  fun i => θ ⟨i.val, by omega⟩

/-- Embed `w : BitString (2 * (n / 4))` into `BitString n`, padding coordinates `≥ 2 * (n / 4)`
with `false`. -/
private def liftBit (n : ℕ) (w : BitString (2 * (n / 4))) : BitString n :=
  fun k => if h : k.val < 2 * (n / 4) then w ⟨k.val, h⟩ else false

/-- Partial assignment on `Fin n` leaving `[0, 2 * (n / 4))` free and fixing `[2 * (n / 4), n)`
to `false`. -/
private def projMask (n : ℕ) : PartialAssignment (Fin n) :=
  fun k => if k.val < 2 * (n / 4) then none else some false

/-- Project a CNF on `Fin n` to `Fin (2 * (n / 4))` by substituting `false` for all variables
with index `≥ 2 * (n / 4)`. -/
private def projCNF (n : ℕ) (H : CNF (Fin n)) : CNF (Fin (2 * (n / 4))) :=
  (H.restrictBy (projMask n)).map fun c => c.filterMap fun l =>
    if h : l.1.val < 2 * (n / 4) then some (⟨l.1.val, h⟩, l.2) else none

private theorem projPA_liftPA (n : ℕ) (z : BitString (2 * (n / 4)))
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
  exact h ⟨i.val, by omega⟩ b (by simp only [liftPA, dite_eq_left i.isLt]; exact hi)

private theorem card_free_liftPA (n : ℕ) (z : BitString (2 * (n / 4)))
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
    · exact ⟨by simp, fun ⟨i, _, heq⟩ => by have := i.isLt; have := Fin.mk.inj heq; omega⟩
    · exact ⟨by simp, fun ⟨i, _, heq⟩ => by have := i.isLt; have := Fin.mk.inj heq; omega⟩
  rw [hfree, card_map]

private theorem card_filter_extensions_liftPA (n : ℕ) (z : BitString (2 * (n / 4)))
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

private theorem card_extensions_liftPA (n : ℕ) (z : BitString (2 * (n / 4)))
    (ρ : PartialAssignment (Fin (2 * (n / 4)))) (ℓ' : ℕ) :
    #(ρ.extensions ℓ') = #((liftPA n z ρ).extensions ℓ') := by
  simpa using card_filter_extensions_liftPA n z ρ ℓ' (fun _ => True)

private theorem free_mergePA {m : ℕ} (ρ₁ ρ₂ : PartialAssignment (Fin m)) :
    (mergePA ρ₁ ρ₂).free = ρ₁.free ∩ ρ₂.free := by
  ext i
  simp only [PartialAssignment.mem_free, mem_inter, mergePA]
  cases h : ρ₁ i <;> simp

private theorem fill_liftPA_mergePA (n : ℕ) (z : BitString (2 * (n / 4)))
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

private theorem goldreichTal_fill_liftPA (n : ℕ) (z : BitString (2 * (n / 4)))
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
    exact Fin.ext (by dsimp; omega)
  have hx : (liftPA n z ρ).fill (liftBit n w) ⟨i.val, by omega⟩ =
      ρ.fill w ⟨i.val, by omega⟩ := by
    have h1 : i.val < 2 * (n / 4) := by omega
    simp only [PartialAssignment.fill, liftPA, liftBit, dite_eq_left h1]
  have hy : (liftPA n z ρ).fill (liftBit n w) ⟨n / 4 + j.val, by omega⟩ =
      ρ.fill w ⟨n / 4 + j.val, by omega⟩ := by
    have h1 : n / 4 + j.val < 2 * (n / 4) := by omega
    simp only [PartialAssignment.fill, liftPA, liftBit, dite_eq_left h1]
  simp only [hz, hx, hy]

private theorem eval_projCNF (n : ℕ) (H : CNF (Fin n)) (w : BitString (2 * (n / 4))) :
    (projCNF n H).eval w = H.eval (liftBit n w) := by
  have hfill : (projMask n).fill (liftBit n w) = liftBit n w := by
    funext k
    simp only [PartialAssignment.fill, projMask, liftBit]
    split_ifs <;> rfl
  rw [← hfill, ← eval_restrictBy_fill, Bool.eq_iff_iff, projCNF, CNF.eval_map_eq_true_iff,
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

/-! ### Extending simultaneous CNF correlation from restricted CNFs to all CNFs and `cnfMass` -/

/-- Averaging over support coordinates via the free-coordinate swap involution shows that a
simultaneous correlation bound against all restricted width-`b` CNFs `J.restrictBy ρ` implies
the exact same bound against every unrestricted width-`b` CNF `J`. -/
private theorem abs_trilinearCorr_cnfInd_le_of_forall_restrict {a b : ℕ}
    {ρ : PartialAssignment (Fin (2 * a))} {z : BitString (2 * a)} {δ : ℝ}
    (hδ : ∀ J : CNF (Fin (2 * a)), (∀ c ∈ J, c.length ≤ b) →
      |trilinearCorr ρ z (cnfInd (J.restrictBy ρ))| ≤ δ)
    (J : CNF (Fin (2 * a))) (hJ : ∀ c ∈ J, c.length ≤ b) :
    |trilinearCorr ρ z (cnfInd J)| ≤ δ := by
  let S := ρ.free
  let swap : BitString (2 * a) × BitString (2 * a) ≃ BitString (2 * a) × BitString (2 * a) :=
    { toFun := fun p => (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
      invFun := fun p => (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
      left_inv := fun ⟨w, u⟩ => Prod.ext (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
        (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
      right_inv := fun ⟨w, u⟩ => Prod.ext (funext fun i => by by_cases hi : i ∈ S <;> simp [hi])
        (funext fun i => by by_cases hi : i ∈ S <;> simp [hi]) }
  have hfill_pw (w u : BitString (2 * a)) : ρ.fill (S.piecewise w u) = ρ.fill w := by
    funext i
    cases hρ : ρ i with
    | none =>
      have hi : i ∈ S := PartialAssignment.mem_free.2 hρ
      simp [PartialAssignment.fill, hρ, hi]
    | some c =>
      simp [PartialAssignment.fill, hρ]
  have heval_out (u w : BitString (2 * a)) :
      ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ).eval w =
        J.eval (S.piecewise w u) := by
    rw [eval_restrictBy_fill, eval_restrictBy_fill]
    congr 1
    funext i
    by_cases hi : i ∈ S
    · have hρi : ρ i = none := PartialAssignment.mem_free.1 hi
      simp [PartialAssignment.fill, PartialAssignment.outside, hi, hρi]
    · simp [PartialAssignment.fill, PartialAssignment.outside, hi]
  have havg : trilinearCorr ρ z (cnfInd J) =
      (∑ u : BitString (2 * a),
        trilinearCorr ρ z
          (cnfInd ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ))) /
        (2 : ℝ) ^ (2 * a) := by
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
        rw [hfill_pw]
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
        simp only [cnfInd, heval_out]
      rw [hpair_lhs, hstep, Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    unfold trilinearCorr
    rw [← Finset.sum_div, hsum_eq]
    have hpos : (2 : ℝ) ^ (2 * a) ≠ 0 := by positivity
    field_simp [hpos]
  rw [havg, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * a)),
    div_le_iff₀ (by positivity)]
  calc |∑ u : BitString (2 * a),
        trilinearCorr ρ z (cnfInd ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ))|
      ≤ ∑ u : BitString (2 * a),
          |trilinearCorr ρ z
            (cnfInd ((J.restrictBy (PartialAssignment.outside S u)).restrictBy ρ))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : BitString (2 * a), δ := sum_le_sum fun u _ =>
        hδ _ (CNF.length_le_of_mem_restrictBy hJ)
    _ = δ * (2 : ℝ) ^ (2 * a) := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

private theorem abs_trilinearCorr_le_cnfMass_mul {a b : ℕ} (hb : 1 ≤ b)
    {ρ : PartialAssignment (Fin (2 * a))} {z : BitString (2 * a)} {δ : ℝ}
    (hδ : ∀ J : CNF (Fin (2 * a)), (∀ c ∈ J, c.length ≤ b) →
      |trilinearCorr ρ z (cnfInd (J.restrictBy ρ))| ≤ δ)
    (f : BitString (2 * a) → ℝ) :
    |trilinearCorr ρ z f| ≤ cnfMass b f * δ := by
  let g (w : BitString (2 * a)) : ℝ :=
    signVal (bitEquiv (trilinearSum a
      (fun i => ρ.fill w ⟨i.val, by omega⟩)
      (fun j => ρ.fill w ⟨a + j.val, by omega⟩) z)) / (2 : ℝ) ^ (2 * a)
  have heq (h : BitString (2 * a) → ℝ) : trilinearCorr ρ z h = ∑ w, g w * h w := by
    unfold trilinearCorr
    rw [Finset.sum_div]
    refine sum_congr rfl fun w _ => ?_
    dsimp only [g]
    ring
  rw [heq f]
  exact abs_sum_mul_le_cnfMass_mul hb g f fun J hJ => by
    rw [← heq (cnfInd J)]
    exact abs_trilinearCorr_cnfInd_le_of_forall_restrict hδ J hJ

/-! ### Stage 1: `d - 2` switching stages on `liftPA n z ρ` -/

private theorem two_pow_mul_card_filter_extensions_liftPA_le {n g s k j ℓ' : ℕ}
    {p : Program Unbounded.signature n g} (z : BitString (2 * (n / 4)))
    {ρ : PartialAssignment (Fin (2 * (n / 4)))}
    (hk : 1 ≤ k) (hks : k + 1 ≤ s) (hsℓ' : s ≤ ℓ') (hℓ : (16 * k + 1) * ℓ' ≤ #ρ.free)
    (hgood : ∀ k', p.depthsWith Unbounded.andOrCost k' ≤ j →
      Shallow (k + 1) (liftPA n z ρ) fun x => p.eval Unbounded.interpretation x k') :
    2 ^ s * #{ρ' ∈ ρ.extensions ℓ' | ∃ k', p.depthsWith Unbounded.andOrCost k' ≤ j + 1 ∧
        ¬ Shallow s (liftPA n z ρ') fun x => p.eval Unbounded.interpretation x k'} ≤
      #{k' | (p.lines k').op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k' = j + 1} *
        #(ρ.extensions ℓ') := by
  set T : Finset (Fin g) :=
    {k' | (p.lines k').op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k' = j + 1}
  have hsub : {ρ' ∈ ρ.extensions ℓ' | ∃ k', p.depthsWith Unbounded.andOrCost k' ≤ j + 1 ∧
      ¬ Shallow s (liftPA n z ρ') fun x => p.eval Unbounded.interpretation x k'} ⊆
      T.biUnion fun k' => {ρ' ∈ ρ.extensions ℓ' |
        ¬ Shallow s (liftPA n z ρ') fun x => p.eval Unbounded.interpretation x k'} := by
    intro ρ' hρ'
    obtain ⟨hext, k₀, hk₀, hdeep⟩ := mem_filter.1 hρ'
    have hext' : (liftPA n z ρ').Extends (liftPA n z ρ) :=
      liftPA_extends (PartialAssignment.mem_extensions.1 hext).1
    by_contra hnot
    refine hdeep (Unbounded.shallow_trace_of_forall_ne_not (by omega) (j := j + 1)
      (fun k' hop hk' => ?_) (.gate k₀) hk₀)
    by_cases hk'j : p.depthsWith Unbounded.andOrCost k' ≤ j
    · exact ((hgood k' hk'j).of_le hks).mono hext'
    · by_contra hdeep'
      exact hnot (mem_biUnion.2 ⟨k', mem_filter.2 ⟨mem_univ _, hop, by omega⟩,
        mem_filter.2 ⟨hext, hdeep'⟩⟩)
  calc 2 ^ s * #{ρ' ∈ ρ.extensions ℓ' | ∃ k', p.depthsWith Unbounded.andOrCost k' ≤ j + 1 ∧
        ¬ Shallow s (liftPA n z ρ') fun x => p.eval Unbounded.interpretation x k'}
      ≤ 2 ^ s * ∑ k' ∈ T, #{ρ' ∈ ρ.extensions ℓ' |
          ¬ Shallow s (liftPA n z ρ') fun x => p.eval Unbounded.interpretation x k'} :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ k' ∈ T, 2 ^ s * #{ρ' ∈ ρ.extensions ℓ' |
          ¬ Shallow s (liftPA n z ρ') fun x => p.eval Unbounded.interpretation x k'} :=
        mul_sum _ _ _
    _ ≤ ∑ _k' ∈ T, #(ρ.extensions ℓ') := sum_le_sum fun k' hk' => by
        obtain ⟨hop, hdk⟩ := (mem_filter.1 hk').2
        have hcf := card_filter_extensions_liftPA n z ρ ℓ'
          (fun θ => ¬ Shallow s θ fun x => p.eval Unbounded.interpretation x k')
        rw [hcf, card_extensions_liftPA n z ρ ℓ']
        have hgate : (fun x => p.eval Unbounded.interpretation x k') = fun x =>
            Unbounded.interpretation (p.lines k').op fun a =>
              p.trace Unbounded.interpretation x ((p.lines k').wires a) :=
          funext fun x => (p.lines_eval Unbounded.interpretation x k').symm
        rw [hgate]
        refine Unbounded.two_pow_mul_card_filter_not_shallow_le_of_ne_not hop (fun a => ?_)
          hsℓ' (by rw [card_free_liftPA]; exact hℓ)
        have hlt := p.wireDepthsWith_lines_add_le Unbounded.andOrCost k' a
        rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hlt
        cases hw : (p.lines k').wires a with
        | input i => exact shallow_proj (by omega) (liftPA n z ρ) i
        | gate k'' =>
          rw [hw, Program.wireDepthsWith_gateWire] at hlt
          exact hgood k'' (by omega)
    _ = #T * #(ρ.extensions ℓ') := by rw [sum_const, smul_eq_mul]

/-- Multi-stage switching lemma on `Fin (2 * (n / 4))` with coordinates `≥ 2 * (n / 4)` fixed to
`z` and `false`: after `i + 1` stages leaving `ℓ = (2a) / 17 / (16s + 1)^i` free coordinates, at
most a `g / 2^s` fraction of `withFree (Fin (2a)) ℓ` leaves some gate of AND/OR-depth `≤ i + 1`
not `s`-shallow. -/
private theorem two_pow_mul_card_filter_exists_not_shallow_liftPA {n g s e : ℕ}
    {p : Program Unbounded.signature n g} (z : BitString (2 * (n / 4))) (hs : 2 ≤ s)
    (hn : s * (16 * s + 1) ^ e ≤ (2 * (n / 4)) / 17) (i : ℕ) (hi : i ≤ e) :
    2 ^ s * #{ρ ∈ PartialAssignment.withFree (Fin (2 * (n / 4)))
          ((2 * (n / 4)) / 17 / (16 * s + 1) ^ i) |
        ∃ k, p.depthsWith Unbounded.andOrCost k ≤ i + 1 ∧
          ¬ Shallow s (liftPA n z ρ) fun x => p.eval Unbounded.interpretation x k} ≤
      #{k | (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ i + 1} *
        #(PartialAssignment.withFree (Fin (2 * (n / 4)))
          ((2 * (n / 4)) / 17 / (16 * s + 1) ^ i)) := by
  have hsm : s ≤ (2 * (n / 4)) / 17 / (16 * s + 1) ^ i :=
    Nat.le_div_pow_of_mul_pow_le (by omega) hi hn
  induction i with
  | zero =>
    rw [pow_zero, Nat.div_one] at hsm ⊢
    refine PartialAssignment.mul_card_filter_withFree_le (B := fun _ => False) (G := 0)
      (H := #{k | (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k = 0 + 1})
      (Nat.div_le_self _ 17) le_rfl (by simp) (fun ρ hρ _ => ?_) ?_
    · refine two_pow_mul_card_filter_extensions_liftPA_le z (k := 1) (j := 0) le_rfl hs hsm
        (by rw [PartialAssignment.mem_withFree.1 hρ]; omega) fun k' hk' =>
          Unbounded.shallow_two_trace_of_wireDepthsWith_eq_zero (liftPA n z ρ) (.gate k')
            (Nat.le_zero.1 hk')
    · rw [zero_add]
      exact card_le_card fun k hk => by simp only [mem_filter, mem_univ, true_and] at hk ⊢; grind
  | succ i ih =>
    have ih := ih (by omega) (Nat.le_div_pow_of_mul_pow_le (by omega) (by omega) hn)
    set ℓ := (2 * (n / 4)) / 17 / (16 * s + 1) ^ i
    set ℓ' := (2 * (n / 4)) / 17 / (16 * s + 1) ^ (i + 1)
    have hℓ : (16 * s + 1) * ℓ' ≤ ℓ := Nat.mul_div_pow_succ_le ((2 * (n / 4)) / 17) _ i
    have hℓn : ℓ ≤ 2 * (n / 4) := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hℓ'ℓ : ℓ' ≤ ℓ := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hℓ
    have hG : #{k | (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ i + 1} +
        #{k | (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k = i + 1 + 1} ≤
        #{k | (p.lines k).op ≠ .not ∧ p.depthsWith Unbounded.andOrCost k ≤ i + 1 + 1} := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun k _ h₁ h₂ => by omega)]
      refine card_le_card fun k hk => ?_
      simp only [mem_union, mem_filter, mem_univ, true_and] at hk ⊢; grind
    refine PartialAssignment.mul_card_filter_withFree_le hℓ'ℓ hℓn ih (fun ρ hρ hb => ?_) hG
    refine two_pow_mul_card_filter_extensions_liftPA_le z (k := s - 1) (j := i + 1) (by omega)
      (by omega) hsm ?_ fun k' hk' => ?_
    · exact PartialAssignment.mem_withFree.1 hρ ▸ (Nat.mul_le_mul_right _ (by omega)).trans hℓ
    · rw [Nat.sub_add_cancel (by omega)]
      exact not_not.1 fun hdeep => hb ⟨k', hk', hdeep⟩

/-! ### Event 2: Free-coordinate geometry of `mergePA ρ₁ ρ₂` -/

/-- Exact marginal probability under `R_p` that all coordinates in `S` remain free. -/
private theorem sum_rpWeight_subset {M : ℕ} {p : ℝ} (S : Finset (Fin M)) :
    ∑ ρ ∈ univ.filter (fun ρ : PartialAssignment (Fin M) => S ⊆ ρ.free),
        rpWeight p ρ = p ^ #S := by
  have hfilt : (univ.filter fun ρ : PartialAssignment (Fin M) => S ⊆ ρ.free) =
      univ.filter fun ρ : PartialAssignment (Fin M) => ∀ i ∈ S, ρ i = none := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, subset_iff, PartialAssignment.mem_free]
  simpa only [rpProb, hfilt] using rpProb_all_free_eq_pow p S

/-- Counting restrictions in `withFree (Fin M) N` leaving a given subset `S` free. -/
private theorem card_filter_withFree_subset {M N : ℕ} (S : Finset (Fin M)) (hSN : #S ≤ N) :
    #{ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} =
      (M - #S).choose (N - #S) * 2 ^ (M - N) := by
  let T : Finset (Finset (Fin M)) := ((univ : Finset (Fin M)).powersetCard N).filter (S ⊆ ·)
  rw [card_eq_sum_card_fiberwise (f := PartialAssignment.free) (t := T) fun ρ hρ => by
    obtain ⟨hW, hS⟩ := mem_filter.1 hρ
    exact mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, PartialAssignment.mem_withFree.1 hW⟩,
      hS⟩]
  have hfib (F : Finset (Fin M)) (hF : F ∈ T) :
      #{ρ ∈ (PartialAssignment.withFree (Fin M) N).filter (fun ρ => S ⊆ ρ.free) | ρ.free = F} =
        2 ^ (M - N) := by
    obtain ⟨hFp, hSF⟩ := mem_filter.1 hF
    have heq : {ρ ∈ (PartialAssignment.withFree (Fin M) N).filter (fun ρ => S ⊆ ρ.free) |
        ρ.free = F} = {ρ ∈ PartialAssignment.withFree (Fin M) N | ρ.free = F} := by
      ext ρ
      simp only [mem_filter]
      exact ⟨fun ⟨⟨hW, _⟩, hfree⟩ => ⟨hW, hfree⟩, fun ⟨hW, hfree⟩ => ⟨⟨hW, hfree ▸ hSF⟩, hfree⟩⟩
    rw [heq]
    have hcard := PartialAssignment.card_filter_extensions_free_eq
      (PartialAssignment.empty : PartialAssignment (Fin M)) N
      (by rwa [PartialAssignment.free_empty])
    simpa only [PartialAssignment.free_empty, card_univ, Fintype.card_fin] using hcard
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  have hT : #T = (M - #S).choose (N - #S) := by
    have h := card_filter_powersetCard_subset S (univ : Finset (Fin M)) N (subset_univ S) hSN
    simpa [T, card_univ, Fintype.card_fin] using h
  rw [hT]

/-- Exact `k = 1` inclusion probability for `withFree (Fin M) N`. -/
private theorem card_filter_withFree_singleton_div {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hNM : N ≤ M) (i : Fin M) :
    (#{ρ ∈ PartialAssignment.withFree (Fin M) N | ({i} : Finset (Fin M)) ⊆ ρ.free} : ℝ) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) = (N : ℝ) / (M : ℝ) := by
  rw [card_filter_withFree_subset {i} (by simpa using hN),
    PartialAssignment.card_withFree, Fintype.card_fin, card_singleton]
  have hposW : (0 : ℝ) < (M.choose N : ℝ) * (2 : ℝ) ^ (M - N) := by
    have : 0 < M.choose N := Nat.choose_pos hNM
    positivity
  have hstep : M * (M - 1).choose (N - 1) = N * M.choose N := by
    have h := Nat.add_one_mul_choose_eq (M - 1) (N - 1)
    rw [Nat.sub_add_cancel hM, Nat.sub_add_cancel hN] at h
    linarith
  have hstepR : (M : ℝ) * ((M - 1).choose (N - 1) : ℝ) = (N : ℝ) * (M.choose N : ℝ) := by
    exact_mod_cast hstep
  push_cast
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hC0 : (M.choose N : ℝ) ≠ 0 := by
    have : 0 < M.choose N := Nat.choose_pos hNM
    positivity
  have h20 : (2 : ℝ) ^ (M - N) ≠ 0 := by positivity
  field_simp [hM0, hC0, h20]
  linarith

/-- Negative-correlation upper bound on subset inclusion probability in `withFree (Fin M) N`:
for every `S : Finset (Fin M)`, `Pr[S ⊆ ρ.free] ≤ (N / M) ^ #S`. -/
private theorem card_filter_withFree_subset_div_le {M N : ℕ} (hM : 1 ≤ M) (hNM : N ≤ M)
    (S : Finset (Fin M)) :
    (#{ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} : ℝ) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤ ((N : ℝ) / (M : ℝ)) ^ #S := by
  by_cases hSN : #S ≤ N
  · rw [card_filter_withFree_subset S hSN, PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    have h20 : (2 : ℝ) ^ (M - N) ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ h20]
    suffices ∀ k : ℕ, k ≤ N →
        (((M - k).choose (N - k) : ℕ) : ℝ) / (M.choose N : ℝ) ≤ ((N : ℝ) / (M : ℝ)) ^ k from
      this #S hSN
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero]
      have : (0 : ℝ) < (M.choose N : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hNM)
      rw [div_self this.ne']
    | succ k ih =>
      intro hkN
      have hMk : 1 ≤ M - k := by omega
      have hNk : 1 ≤ N - k := by omega
      have hstep : (M - k) * (M - (k + 1)).choose (N - (k + 1)) =
          (N - k) * (M - k).choose (N - k) := by
        have h := Nat.add_one_mul_choose_eq (M - (k + 1)) (N - (k + 1))
        have h1 : M - (k + 1) + 1 = M - k := by omega
        have h2 : N - (k + 1) + 1 = N - k := by omega
        rw [h1, h2] at h
        linarith
      have hstepR : ((M - k : ℕ) : ℝ) * ((M - (k + 1)).choose (N - (k + 1)) : ℝ) =
          ((N - k : ℕ) : ℝ) * ((M - k).choose (N - k) : ℝ) := by
        exact_mod_cast hstep
      have hratio : ((N - k : ℕ) : ℝ) / ((M - k : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnat : (N - k) * M ≤ N * (M - k) := by
          have hkM : k ≤ M := by omega
          have h1 : (N - k) * M + k * M = N * M := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : N * (M - k) + N * k = N * M := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hkM]
          have h3 : N * k ≤ k * M := by
            rw [mul_comm N k]
            exact Nat.mul_le_mul_left k hNM
          omega
        exact_mod_cast hnat
      have hMk_pos : (0 : ℝ) < ((M - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      have hC_pos : (0 : ℝ) < (M.choose N : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hNM)
      have heq : (((M - (k + 1)).choose (N - (k + 1)) : ℕ) : ℝ) / (M.choose N : ℝ) =
          (((N - k : ℕ) : ℝ) / ((M - k : ℕ) : ℝ)) *
            ((((M - k).choose (N - k) : ℕ) : ℝ) / (M.choose N : ℝ)) := by
        field_simp [hMk_pos.ne', hC_pos.ne']
        linarith
      rw [heq, pow_succ']
      exact mul_le_mul hratio (ih (by omega)) (by positivity) (by positivity)
  · have hempty : {ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro ρ hρ
      obtain ⟨hW, hS⟩ := mem_filter.1 hρ
      have hle : #S ≤ #ρ.free := card_le_card hS
      rw [PartialAssignment.mem_withFree.1 hW] at hle
      omega
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    positivity

private theorem joint_prob_subset_eq {M N : ℕ} {p : ℝ} (S : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
      ∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) =
      (#{ρ₁ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ₁.free} : ℝ) * p ^ #S := by
  have hinner (ρ₁ : PartialAssignment (Fin M)) :
      (∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) =
      if S ⊆ ρ₁.free then p ^ #S else 0 := by
    by_cases h1 : S ⊆ ρ₁.free
    · simp only [free_mergePA, subset_inter_iff, h1, true_and, ↓reduceIte,
        ← Finset.sum_filter, sum_rpWeight_subset]
    · simp only [free_mergePA, subset_inter_iff, h1, false_and, ↓reduceIte, sum_const_zero]
  simp_rw [hinner, ← Finset.sum_filter, sum_const, nsmul_eq_mul]

/-- Joint marginal probability for `S ⊆ (mergePA ρ₁ ρ₂).free` under uniform `ρ₁ ∈ withFree M N`
and `ρ₂ ~ R_p`: at most `(p * N / M) ^ #S`, and exact equality when `#S = 1`. -/
private theorem joint_prob_subset_le {M N : ℕ} (hM : 1 ≤ M) (hNM : N ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
    (S : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
      ∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤
      (p * (N : ℝ) / (M : ℝ)) ^ #S := by
  rw [joint_prob_subset_eq, mul_div_right_comm, mul_comm _ (p ^ #S), mul_div_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_left (card_filter_withFree_subset_div_le hM hNM S) (by positivity)

private theorem joint_prob_singleton_eq {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M)
    {p : ℝ} (i : Fin M) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
      ∑ ρ₂ : PartialAssignment (Fin M),
        if i ∈ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) = p * (N : ℝ) / (M : ℝ) := by
  simp_rw [← singleton_subset_iff (a := i)]
  rw [joint_prob_subset_eq, card_singleton, pow_one, mul_div_right_comm,
    card_filter_withFree_singleton_div hM hN hNM i]
  ring

/-- First moment of `#(A ∩ (mergePA ρ₁ ρ₂).free)` under uniform `ρ₁ ∈ withFree M N` and
`ρ₂ ~ R_p`: exact value `#A * (p * N / M)`. -/
private theorem joint_expect_card_inter_eq {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M)
    {p : ℝ} (A : Finset (Fin M)) :
    let W := PartialAssignment.withFree (Fin M) N
    (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) / (#W : ℝ) =
      (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) := by
  intro W
  have hcard (ρ : PartialAssignment (Fin M)) :
      (#(A ∩ ρ.free) : ℝ) = ∑ i ∈ A, if i ∈ ρ.free then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
  simp_rw [hcard, Finset.mul_sum]
  have hswap : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      ∑ i ∈ A, rpWeight p ρ₂ * if i ∈ (mergePA ρ₁ ρ₂).free then (1 : ℝ) else 0) =
      ∑ i ∈ A, ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        if i ∈ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 := by
    trans ∑ ρ₁ ∈ W, ∑ i ∈ A, ∑ ρ₂ : PartialAssignment (Fin M),
        if i ∈ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0
    · refine sum_congr rfl fun ρ₁ _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun ρ₂ _ => by split_ifs <;> ring
    · exact Finset.sum_comm
  rw [hswap, Finset.sum_div]
  calc ∑ i ∈ A, (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if i ∈ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) / (#W : ℝ)
      = ∑ _i ∈ A, (p * (N : ℝ) / (M : ℝ)) :=
        sum_congr rfl fun i _ => joint_prob_singleton_eq hM hN hNM i
    _ = (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) := by rw [sum_const, nsmul_eq_mul]

/-- Negative-correlation second-moment bound for `#(A ∩ (mergePA ρ₁ ρ₂).free)`:
`𝔼[X²] ≤ μ + μ²`, where `μ = #A * (p * N / M)`. -/
private theorem joint_expect_card_inter_sq_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M)
    {p : ℝ} (hp0 : 0 ≤ p) (A : Finset (Fin M)) :
    let W := PartialAssignment.withFree (Fin M) N
    let μ : ℝ := (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))
    (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) ^ 2) / (#W : ℝ) ≤
      μ + μ ^ 2 := by
  intro W μ
  let q : ℝ := p * (N : ℝ) / (M : ℝ)
  have hsq (ρ : PartialAssignment (Fin M)) :
      (#(A ∩ ρ.free) : ℝ) ^ 2 = (#(A ∩ ρ.free) : ℝ) +
        ∑ i ∈ A, ∑ j ∈ A.erase i, if ({i, j} : Finset (Fin M)) ⊆ ρ.free then (1 : ℝ) else 0 := by
    have h1 : (#(A ∩ ρ.free) : ℝ) = ∑ i ∈ A, if i ∈ ρ.free then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
    rw [h1, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase _ _ hi]
    congr 1
    · split_ifs <;> ring
    · refine sum_congr rfl fun j _ => ?_
      have hsub : ({i, j} : Finset (Fin M)) ⊆ ρ.free ↔ i ∈ ρ.free ∧ j ∈ ρ.free := by
        simp [insert_subset_iff]
      by_cases hi' : i ∈ ρ.free <;> by_cases hj' : j ∈ ρ.free <;> simp [hsub, hi', hj']
  simp_rw [hsq, mul_add, sum_add_distrib, add_div]
  rw [joint_expect_card_inter_eq hM hN hNM A]
  refine add_le_add le_rfl ?_
  have hoff_swap : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * ∑ i ∈ A, ∑ j ∈ A.erase i,
        if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then (1 : ℝ) else 0) =
      ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 := by
    simp_rw [Finset.mul_sum]
    trans ∑ ρ₁ ∈ W, ∑ i ∈ A, ∑ j ∈ A.erase i, ∑ ρ₂ : PartialAssignment (Fin M),
        if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0
    · refine sum_congr rfl fun ρ₁ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun ρ₂ _ => by split_ifs <;> ring
    · rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ => Finset.sum_comm
  rw [hoff_swap, Finset.sum_div]
  calc ∑ i ∈ A, (∑ j ∈ A.erase i, ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
          (#W : ℝ)
      = ∑ i ∈ A, ∑ j ∈ A.erase i, (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
          (#W : ℝ) := sum_congr rfl fun _ _ => Finset.sum_div _ _ _
    _ ≤ ∑ i ∈ A, ∑ _j ∈ A.erase i, q ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j hj => by
        have hle := joint_prob_subset_le hM hNM hp0 ({i, j} : Finset (Fin M))
        rwa [card_pair (mem_erase.1 hj).1.symm] at hle
    _ ≤ ∑ _i ∈ A, ∑ _j ∈ A, q ^ 2 :=
        sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset i A)
          fun _ _ _ => by positivity
    _ = μ ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]
        dsimp only [μ, q]
        ring

/-- Chebyshev concentration for `#(A ∩ (mergePA ρ₁ ρ₂).free)` around `μ = #A * (p * N / M)`:
by negative correlation `Var ≤ μ`, so `Pr[|X - μ| ≥ μ / 5] ≤ 25 / μ`. -/
private theorem joint_prob_abs_card_inter_ge_le {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hNM : N ≤ M)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin M))
    (hμ : 0 < (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) :
    let W := PartialAssignment.withFree (Fin M) N
    let μ : ℝ := (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))
    (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        if μ / 5 ≤ |(#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ| then rpWeight p ρ₂ else 0) /
        (#W : ℝ) ≤
      25 / μ := by
  intro W μ
  have hWpos : (0 : ℝ) < (#W : ℝ) := by
    have : 0 < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact Nat.mul_pos (Nat.choose_pos hNM) (by positivity)
    exact Nat.cast_pos.2 this
  have hEX : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) / (#W : ℝ) = μ :=
    joint_expect_card_inter_eq hM hN hNM (p := p) A
  have hEX2 : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) ^ 2) / (#W : ℝ) ≤ μ + μ ^ 2 :=
    joint_expect_card_inter_sq_le hM hN hNM hp0 A
  have htot : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M), rpWeight p ρ₂) / (#W : ℝ) = 1 := by
    simp_rw [sum_rpWeight p, sum_const, nsmul_eq_mul, mul_one, div_self hWpos.ne']
  have hvar : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2) / (#W : ℝ) ≤ μ := by
    have hexp : ∀ ρ₁ ρ₂, rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2 =
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) ^ 2 -
          2 * μ * (rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) +
          μ ^ 2 * rpWeight p ρ₂ := fun _ _ => by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, add_div, sub_div,
      mul_div_assoc, hEX, htot]
    linarith
  have hmarkov : (μ / 5) ^ 2 *
      ((∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if μ / 5 ≤ |(#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ| then
            rpWeight p ρ₂ else 0) / (#W : ℝ)) ≤
      (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2) / (#W : ℝ) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun ρ₁ _ => ?_) hWpos.le
    rw [Finset.mul_sum]
    refine sum_le_sum fun ρ₂ _ => ?_
    have hw : 0 ≤ rpWeight p ρ₂ := rpWeight_nonneg hp0 hp1 ρ₂
    split_ifs with hge
    · have hsq : (μ / 5) ^ 2 ≤ ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hge 2).trans_eq (sq_abs _)
      nlinarith
    · rw [mul_zero]
      exact mul_nonneg hw (sq_nonneg _)
  have hle := hmarkov.trans hvar
  rw [le_div_iff₀ hμ]
  have hμ2 : 0 < (μ / 5) ^ 2 := by positivity
  nlinarith

/-- Elementary Stirling-free binomial upper bound: `(a.choose k : ℝ) ≤ (3 * a / k) ^ k`. -/
private theorem choose_le_three_mul_div_pow (a : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (a.choose k : ℝ) ≤ (3 * (a : ℝ) / (k : ℝ)) ^ k := by
  have hfac : (k : ℝ) ^ k ≤ (k.factorial : ℝ) * (3 : ℝ) ^ k := by
    have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    have hexp : Real.exp (k : ℝ) ≤ (3 : ℝ) ^ k := by
      calc Real.exp (k : ℝ) = Real.exp ((k : ℕ) * (1 : ℝ)) := by ring_nf
        _ = (Real.exp 1) ^ k := Real.exp_natCast_mul k 1
        _ ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
    exact ((div_le_iff₀ hfac_pos).1 (h.trans hexp)).trans_eq (mul_comm _ _)
  have hdesc : (a.choose k : ℝ) * (k.factorial : ℝ) ≤ (a : ℝ) ^ k := by
    have hnat : a.choose k * k.factorial ≤ a ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow a k
    exact_mod_cast hnat
  have hbound : (a.choose k : ℝ) * (k : ℝ) ^ k ≤ (3 * (a : ℝ)) ^ k := by
    calc (a.choose k : ℝ) * (k : ℝ) ^ k
        ≤ (a.choose k : ℝ) * ((k.factorial : ℝ) * (3 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
      _ = ((a.choose k : ℝ) * (k.factorial : ℝ)) * (3 : ℝ) ^ k := by ring
      _ ≤ (a : ℝ) ^ k * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_right hdesc (by positivity)
      _ = (3 * (a : ℝ)) ^ k := by rw [mul_pow]; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  calc (a.choose k : ℝ)
      ≤ (3 * (a : ℝ)) ^ k / (k : ℝ) ^ k := (le_div_iff₀ (by positivity)).2 hbound
    _ = (3 * (a : ℝ) / (k : ℝ)) ^ k := (div_pow _ _ k).symm

/-- Parity-class disjoint pair extraction for `diffMult (freeY ρ) Δ`: pairs `{a + j, a + j + Δ}`
within a fixed parity class of `⌊j / Δ⌋` are pairwise disjoint of size `2`, and if
`2 * D₀ ≤ diffMult (freeY ρ) Δ` then one of the two parity classes contains a `D₀`-subset `T`
whose pair union is contained in `ρ.free`. -/
private theorem diffMult_parity_pairs {a Δ : ℕ} (hΔ1 : 1 ≤ Δ) :
    let P (b : ℕ) : Finset (Fin a) :=
      univ.filter fun j : Fin a => j.val + Δ < a ∧ (j.val / Δ) % 2 = b
    let pairSet (j : Fin a) : Finset (Fin (2 * a)) :=
      if h : j.val + Δ < a then {⟨a + j.val, by omega⟩, ⟨a + (j.val + Δ), by omega⟩} else ∅
    (∀ b j, j ∈ P b → #(pairSet j) = 2) ∧
    (∀ b {j₁ j₂}, j₁ ∈ P b → j₂ ∈ P b → j₁ ≠ j₂ → Disjoint (pairSet j₁) (pairSet j₂)) ∧
    ∀ (D₀ : ℕ) (ρ : PartialAssignment (Fin (2 * a))), 2 * D₀ ≤ diffMult (freeY ρ) Δ →
      ∃ b ∈ ({0, 1} : Finset ℕ), ∃ T ∈ (P b).powersetCard D₀, T.biUnion pairSet ⊆ ρ.free := by
  intro P pairSet
  refine ⟨fun b j hj => ?_, fun b j₁ j₂ h1 h2 hne => ?_, fun D₀ ρ hge => ?_⟩
  · have hlt : j.val + Δ < a := (mem_filter.1 hj).2.1
    simp only [pairSet, dite_eq_left hlt]
    refine card_pair fun hEq => ?_
    have := Fin.mk.inj hEq
    omega
  · obtain ⟨hlt1, hpar1⟩ := (mem_filter.1 h1).2
    obtain ⟨hlt2, hpar2⟩ := (mem_filter.1 h2).2
    simp only [pairSet, dite_eq_left hlt1, dite_eq_left hlt2]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have hneq_val : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    have h12 : j₁.val + Δ ≠ j₂.val := fun heq => by
      have hdiv : j₂.val / Δ = j₁.val / Δ + 1 := by rw [← heq, Nat.add_div_right _ (by omega)]
      omega
    have h21 : j₂.val + Δ ≠ j₁.val := fun heq => by
      have hdiv : j₁.val / Δ = j₂.val / Δ + 1 := by rw [← heq, Nat.add_div_right _ (by omega)]
      omega
    simp only [mem_insert, mem_singleton] at hk1 hk2
    rcases hk1 with rfl | rfl <;> rcases hk2 with hEq | hEq <;>
      have := Fin.mk.inj hEq <;> omega
  · let G := (freeY ρ).filter fun j : Fin a => ∃ h : j.val + Δ < a, ⟨j.val + Δ, h⟩ ∈ freeY ρ
    have hG_part : G = (G ∩ P 0) ∪ (G ∩ P 1) := by
      ext j
      simp only [mem_union, mem_inter, G, P, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hj, hlt, hjΔ⟩
        rcases Nat.mod_two_eq_zero_or_one (j.val / Δ) with h0 | h1
        · exact Or.inl ⟨⟨hj, hlt, hjΔ⟩, hlt, h0⟩
        · exact Or.inr ⟨⟨hj, hlt, hjΔ⟩, hlt, h1⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    have hsum : 2 * D₀ ≤ #(G ∩ P 0) + #(G ∩ P 1) :=
      hge.trans ((congrArg card hG_part).trans_le (card_union_le _ _))
    have hex_b : ∃ b ∈ ({0, 1} : Finset ℕ), D₀ ≤ #(G ∩ P b) := by
      by_cases h0 : D₀ ≤ #(G ∩ P 0)
      · exact ⟨0, by simp, h0⟩
      · exact ⟨1, by simp, by omega⟩
    obtain ⟨b, hb, hGb⟩ := hex_b
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hGb
    refine ⟨b, hb, T, mem_powersetCard.2 ⟨hTsub.trans inter_subset_right, hTcard⟩, fun k hk => ?_⟩
    obtain ⟨j, hjT, hkj⟩ := mem_biUnion.1 hk
    have hjG : j ∈ G := (mem_inter.1 (hTsub hjT)).1
    have hlt : j.val + Δ < a := (mem_filter.1 (mem_inter.1 (hTsub hjT)).2).2.1
    obtain ⟨hjY, _, hjΔY⟩ := mem_filter.1 hjG
    simp only [pairSet, dite_eq_left hlt, mem_insert, mem_singleton] at hkj
    rcases hkj with rfl | rfl
    · exact PartialAssignment.mem_free.2 (mem_filter.1 hjY).2
    · exact PartialAssignment.mem_free.2 (mem_filter.1 hjΔY).2

/-- For a fixed shift `1 ≤ Δ < a`, bounding `Pr[diffMult (freeY (mergePA ρ₁ ρ₂)) Δ ≥ 2 * D₀]`
by partitioning `{j | j + Δ < a}` into two parity classes of pairwise-disjoint pairs `{j, j + Δ}`
and union-bounding over `D₀`-subsets of each class. -/
private theorem joint_prob_diffMult_ge_le {a N D₀ : ℕ} (ha : 1 ≤ a) (hN : N ≤ 2 * a)
    (hD₀ : 1 ≤ D₀) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmD : 3 * (p * (N : ℝ)) ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ))
    {Δ : ℕ} (hΔ1 : 1 ≤ Δ) :
    let W := PartialAssignment.withFree (Fin (2 * a)) N
    (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if 2 * D₀ ≤ diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) /
        (#W : ℝ) ≤
      2 * (1 / 2 : ℝ) ^ D₀ := by
  intro W
  have hWpos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.2 (by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hN) (by positivity))
  let P (b : ℕ) : Finset (Fin a) :=
    univ.filter fun j : Fin a => j.val + Δ < a ∧ (j.val / Δ) % 2 = b
  let pairSet (j : Fin a) : Finset (Fin (2 * a)) :=
    if h : j.val + Δ < a then {⟨a + j.val, by omega⟩, ⟨a + (j.val + Δ), by omega⟩} else ∅
  obtain ⟨hpair_card, hpair_disj, hcover⟩ := diffMult_parity_pairs (a := a) hΔ1
  have hpoint (ρ₁ ρ₂ : PartialAssignment (Fin (2 * a))) :
      (if 2 * D₀ ≤ diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) ≤
      ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (P b).powersetCard D₀,
        if T.biUnion pairSet ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 := by
    have hw : 0 ≤ rpWeight p ρ₂ := rpWeight_nonneg hp0 hp1 ρ₂
    have hnn : ∀ T' : Finset (Fin a),
        0 ≤ if T'.biUnion pairSet ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 :=
      fun _ => by split_ifs <;> linarith
    split_ifs with hge
    · obtain ⟨b, hb, T, hT, hsub⟩ := hcover D₀ (mergePA ρ₁ ρ₂) hge
      have h1 := single_le_sum (s := (P b).powersetCard D₀) (fun T' _ => hnn T') hT
      rw [ite_eq_left hsub] at h1
      exact h1.trans (single_le_sum (s := ({0, 1} : Finset ℕ))
        (f := fun b => ∑ T' ∈ (P b).powersetCard D₀,
          if T'.biUnion pairSet ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0)
        (fun _ _ => Finset.sum_nonneg fun T' _ => hnn T') hb)
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun T' _ => hnn T'
  have hunion :
      (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if 2 * D₀ ≤ diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤
      ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (P b).powersetCard D₀,
        (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀) := by
    calc _ ≤ (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
            ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (P b).powersetCard D₀,
              if T.biUnion pairSet ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) / (#W : ℝ) :=
          div_le_div_of_nonneg_right
            (sum_le_sum fun ρ₁ _ => sum_le_sum fun ρ₂ _ => hpoint ρ₁ ρ₂) hWpos.le
      _ = ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (P b).powersetCard D₀,
            (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
              if T.biUnion pairSet ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
              (#W : ℝ) := by
          simp_rw [Finset.sum_div, Finset.sum_comm (s := univ) (t := ({0, 1} : Finset ℕ))]
          rw [Finset.sum_comm]
          exact sum_congr rfl fun b _ => by
            simp_rw [Finset.sum_comm (s := univ) (t := (P b).powersetCard D₀)]
            exact Finset.sum_comm
      _ ≤ _ := by
          refine sum_le_sum fun b _ => sum_le_sum fun T hT => ?_
          obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.1 hT
          have hcardU : #(T.biUnion pairSet) = 2 * D₀ := by
            rw [card_biUnion fun j₁ hj₁ j₂ hj₂ hne => hpair_disj b (hTsub hj₁) (hTsub hj₂) hne,
              sum_congr rfl fun j hj => hpair_card b j (hTsub hj), sum_const, smul_eq_mul,
              hTcard, mul_comm]
          have hle := joint_prob_subset_le (M := 2 * a) (N := N) (by omega) hN hp0
            (T.biUnion pairSet)
          simpa only [hcardU, Nat.cast_mul, Nat.cast_ofNat] using hle
  have hbase : (3 * (a : ℝ) / (D₀ : ℝ)) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ 2 ≤ 1 / 2 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 ha
    have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.2 (by omega)
    rw [show (3 * (a : ℝ) / (D₀ : ℝ)) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ 2 =
        3 * (p * (N : ℝ)) ^ 2 / (4 * (a : ℝ) * (D₀ : ℝ)) by
        field_simp [ha_pos.ne', hD0_pos.ne']
        ring,
      div_le_iff₀ (by positivity)]
    linarith
  refine hunion.trans ?_
  calc ∑ b ∈ ({0, 1} : Finset ℕ), ∑ _T ∈ (P b).powersetCard D₀,
          (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀)
      = ∑ b ∈ ({0, 1} : Finset ℕ),
          ((#(P b)).choose D₀ : ℝ) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀) :=
        sum_congr rfl fun _ _ => by rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ ∑ _b ∈ ({0, 1} : Finset ℕ), (1 / 2 : ℝ) ^ D₀ := sum_le_sum fun b _ => by
        have hch : ((#(P b)).choose D₀ : ℝ) ≤ (3 * (a : ℝ) / (D₀ : ℝ)) ^ D₀ := by
          have hPa : #(P b) ≤ a := (card_le_univ (P b)).trans (by rw [Fintype.card_fin])
          exact (Nat.cast_le.2 (Nat.choose_le_choose D₀ hPa)).trans
            (choose_le_three_mul_div_pow a hD₀)
        calc ((#(P b)).choose D₀ : ℝ) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀)
            ≤ (3 * (a : ℝ) / (D₀ : ℝ)) ^ D₀ * ((p * (N : ℝ) / (2 * (a : ℝ))) ^ 2) ^ D₀ := by
              rw [← pow_mul]
              exact mul_le_mul_of_nonneg_right hch (by positivity)
          _ = ((3 * (a : ℝ) / (D₀ : ℝ)) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ 2) ^ D₀ :=
              (mul_pow _ _ D₀).symm
          _ ≤ (1 / 2 : ℝ) ^ D₀ := pow_le_pow_left₀ (by positivity) hbase D₀
    _ = 2 * (1 / 2 : ℝ) ^ D₀ := by
        rw [sum_const, card_pair (by norm_num : (0 : ℕ) ≠ 1), nsmul_eq_mul]
        norm_num

/-- Good free-coordinate geometry for a combined restriction `ρ` on `Fin (2 * a)`: balanced `x`-
and `y`-free sets around `m / 2` and difference multiplicity at most `2 * D₀`. -/
private def goodGeom {a : ℕ} (m : ℝ) (D₀ : ℕ) (ρ : PartialAssignment (Fin (2 * a))) : Prop :=
  |(#(freeX ρ) : ℝ) - m / 2| < m / 5 ∧
  |(#(freeY ρ) : ℝ) - m / 2| < m / 5 ∧
  ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY ρ) Δ ≤ 2 * D₀

/-- Deviation bound for the free coordinates in either half (`freeX` or `freeY`) embedded via
`e : Fin a ↪ Fin (2 * a)`. -/
private theorem joint_prob_freeHalf_dev_le {a N : ℕ} (ha : 1 ≤ a) (hN1 : 1 ≤ N)
    (hN_le : N ≤ 2 * a) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_ge : 20000 ≤ p * (N : ℝ)) (e : Fin a ↪ Fin (2 * a)) :
    let W := PartialAssignment.withFree (Fin (2 * a)) N
    let m : ℝ := p * (N : ℝ)
    (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if (m / 2) / 5 ≤ |(#(univ.filter fun i : Fin a => (mergePA ρ₁ ρ₂) (e i) = none) : ℝ) -
          m / 2| then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / 400 := by
  intro W m
  let A : Finset (Fin (2 * a)) := univ.map e
  have hA_card : #A = a := by simp only [A, card_map, card_univ, Fintype.card_fin]
  have hcard_eq (ρ : PartialAssignment (Fin (2 * a))) :
      #(univ.filter fun i : Fin a => ρ (e i) = none) = #(A ∩ ρ.free) := by
    rw [← card_map e]
    congr 1
    ext k
    simp only [mem_map, mem_inter, A, mem_filter, mem_univ, true_and, PartialAssignment.mem_free]
    exact ⟨fun ⟨i, hi, heq⟩ => ⟨⟨i, heq⟩, heq ▸ hi⟩,
      fun ⟨⟨i, heq⟩, hi⟩ => ⟨i, heq ▸ hi, heq⟩⟩
  have hμA : (#A : ℝ) * (p * (N : ℝ) / ((2 * a : ℕ) : ℝ)) = m / 2 := by
    rw [hA_card]
    push_cast
    have ha0 : (a : ℝ) ≠ 0 := by positivity
    dsimp only [m]
    field_simp [ha0]
  have h := joint_prob_abs_card_inter_ge_le (M := 2 * a) (N := N) (by omega) hN1
    hN_le hp0 hp1 A (by rw [hμA]; linarith)
  simp only [hμA, ← hcard_eq] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

open scoped Classical in
/-- Event-2 probability bound: under uniform `ρ₁ ∈ withFree (Fin (2 * a)) N` and `ρ₂ ~ R_p`,
`Pr[¬ goodGeom m D₀ (mergePA ρ₁ ρ₂)] ≤ 1 / 100`. -/
private theorem joint_prob_not_goodGeom_le {a N D₀ : ℕ} (ha : 1 ≤ a) (hN1 : 1 ≤ N)
    (hN_le : N ≤ 2 * a) (hD₀ : 1 ≤ D₀) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_ge : 20000 ≤ p * (N : ℝ))
    (hmD : 3 * (p * (N : ℝ)) ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ))
    (hD₀_pow : 400 * a ≤ 2 ^ D₀) :
    let W := PartialAssignment.withFree (Fin (2 * a)) N
    let m : ℝ := p * (N : ℝ)
    (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if ¬ goodGeom m D₀ (mergePA ρ₁ ρ₂) then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤
      1 / 100 := by
  intro W m
  have hWpos : (0 : ℝ) < (#W : ℝ) := by
    have : 0 < #W := by
      rw [PartialAssignment.card_withFree, Fintype.card_fin]
      exact Nat.mul_pos (Nat.choose_pos hN_le) (by positivity)
    exact Nat.cast_pos.2 this
  have hbx : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      if (m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
        rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / 400 :=
    joint_prob_freeHalf_dev_le ha hN1 hN_le hp0 hp1 hm_ge
      ⟨fun i : Fin a => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hby : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      if (m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
        rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / 400 :=
    joint_prob_freeHalf_dev_le ha hN1 hN_le hp0 hp1 hm_ge
      ⟨fun j : Fin a => ⟨a + j.val, by omega⟩,
        fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hbd (Δ : ℕ) (hΔ1 : 1 ≤ Δ) :
      (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then
          rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / (200 * (a : ℝ)) := by
    have h1 := joint_prob_diffMult_ge_le ha hN_le hD₀ hp0 hp1 hmD hΔ1
    have hmono : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
          if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤
        (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
          if 2 * D₀ ≤ diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun ρ₁ _ => sum_le_sum fun ρ₂ _ => by
        have hw := rpWeight_nonneg hp0 hp1 ρ₂
        split_ifs <;> first | exact le_rfl | exact hw | omega) hWpos.le
    refine (hmono.trans h1).trans ?_
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    cast_linarith
  have hpoint (ρ₁ ρ₂ : PartialAssignment (Fin (2 * a))) :
      (if ¬ goodGeom m D₀ (mergePA ρ₁ ρ₂) then rpWeight p ρ₂ else 0) ≤
      (if (m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then rpWeight p ρ₂ else 0) +
      (if (m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then rpWeight p ρ₂ else 0) +
      ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0 := by
    have hw := rpWeight_nonneg hp0 hp1 ρ₂
    have hnn : ∀ (P : Prop) [Decidable P], 0 ≤ if P then rpWeight p ρ₂ else 0 := fun _ _ => by
      split_ifs <;> linarith
    have hnn3 : 0 ≤ ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0 :=
      Finset.sum_nonneg fun _ _ => hnn _
    by_cases hgood : goodGeom m D₀ (mergePA ρ₁ ρ₂)
    · rw [ite_eq_right (not_not.2 hgood)]
      linarith only [hnn ((m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|),
        hnn ((m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|), hnn3]
    · rw [ite_eq_left hgood]
      unfold goodGeom at hgood
      push Not at hgood
      by_cases hx : m / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|
      · have heq1 : (if (m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
            rpWeight p ρ₂ else 0) = rpWeight p ρ₂ := ite_eq_left (by linarith only [hx, hm_ge])
        linarith only [heq1, hnn ((m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|), hnn3]
      · push Not at hx
        by_cases hy : m / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|
        · have heq2 : (if (m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
              rpWeight p ρ₂ else 0) = rpWeight p ρ₂ := ite_eq_left (by linarith only [hy, hm_ge])
          linarith only [hnn ((m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|), heq2, hnn3]
        · push Not at hy
          obtain ⟨Δ, hΔ1, hΔa, hgt⟩ := hgood hx hy
          have hle := single_le_sum (s := Ico 1 a)
            (f := fun Δ => if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then
              rpWeight p ρ₂ else 0) (fun _ _ => hnn _) (mem_Ico.2 ⟨hΔ1, hΔa⟩)
          rw [ite_eq_left hgt] at hle
          linarith only [hle, hnn ((m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|),
            hnn ((m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2|)]
  have hdiv := div_le_div_of_nonneg_right
    (sum_le_sum fun ρ₁ (_ : ρ₁ ∈ W) => sum_le_sum fun ρ₂ (_ : ρ₂ ∈ univ) => hpoint ρ₁ ρ₂) hWpos.le
  simp_rw [sum_add_distrib, add_div] at hdiv
  have hΔsum : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)), ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤
      1 / 200 := by
    simp_rw [Finset.sum_comm (s := univ) (t := Ico 1 a)]
    rw [Finset.sum_comm, Finset.sum_div]
    calc _ ≤ ∑ _Δ ∈ Ico 1 a, (1 / (200 * (a : ℝ))) :=
          sum_le_sum fun Δ hΔ => hbd Δ (mem_Ico.1 hΔ).1
      _ = ((a - 1 : ℕ) : ℝ) * (1 / (200 * (a : ℝ))) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (a : ℝ) * (1 / (200 * (a : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le a 1) (by positivity)
      _ = 1 / 200 := by
          have ha0 : (a : ℝ) ≠ 0 := by positivity
          field_simp [ha0]
  linarith only [hdiv, hbx, hby, hΔsum]

/-! ### Top-gate stripping, monochromatic cover bound, and finite parametric lower bound -/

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
its density is bounded by `(1 + cnfMass b (cnfInd H)) * κ`. -/
private theorem monochromatic_piece_density_le {n b : ℕ} (hb : 1 ≤ b)
    {ρ : PartialAssignment (Fin (2 * (n / 4)))} {z : BitString (2 * (n / 4))} {κ : ℝ}
    (hκ0 : 0 ≤ κ)
    (hcorr_all : ∀ f : BitString (2 * (n / 4)) → ℝ, |trilinearCorr ρ z f| ≤ cnfMass b f * κ)
    (H : CNF (Fin (2 * (n / 4)))) (pol bTarget trig : Bool)
    (hmono : ∀ w : BitString (2 * (n / 4)), (H.eval w != pol) = trig →
      goldreichTal n ((liftPA n z ρ).fill (liftBit n w)) = bTarget) :
    (∑ w : BitString (2 * (n / 4)), if (H.eval w != pol) = trig then (1 : ℝ) else 0) /
        (2 : ℝ) ^ (2 * (n / 4)) ≤
      (1 + cnfMass b (cnfInd H)) * κ := by
  let T (w : BitString (2 * (n / 4))) : Bool := goldreichTal n ((liftPA n z ρ).fill (liftBit n w))
  let g (w : BitString (2 * (n / 4))) : ℝ := if (H.eval w != pol) = trig then 1 else 0
  have hsignT (w : BitString (2 * (n / 4))) :
      signVal (T w) = signVal (bitEquiv (trilinearSum (n / 4)
        (fun i => ρ.fill w ⟨i.val, by omega⟩)
        (fun j => ρ.fill w ⟨n / 4 + j.val, by omega⟩) z)) := by
    dsimp only [T]
    rw [goldreichTal_fill_liftPA]
    rfl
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
    have hnn : 0 ≤ ∑ w : BitString (2 * (n / 4)), g w :=
      Finset.sum_nonneg fun w _ => by dsimp only [g]; split_ifs <;> norm_num
    rw [hsb, one_mul, abs_of_nonneg hnn]
  have hmass_g : cnfMass b g ≤ 1 + cnfMass b (cnfInd H) := by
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
      have hsub := cnfMass_sub_le hb (cnfInd ([] : CNF (Fin (2 * (n / 4))))) (cnfInd H)
      have h1 : cnfMass b (cnfInd ([] : CNF (Fin (2 * (n / 4))))) ≤ 1 :=
        cnfMass_widthCNF_le_one (fun c hc => by simp at hc)
      linarith
  calc (∑ w : BitString (2 * (n / 4)), g w) / (2 : ℝ) ^ (2 * (n / 4))
      = |trilinearCorr ρ z g| := heq_corr
    _ ≤ cnfMass b g * κ := hcorr_all g
    _ ≤ (1 + cnfMass b (cnfInd H)) * κ := mul_le_mul_of_nonneg_right hmass_g hκ0

/-- Monochromatic cover lower bound: if a target value `bTarget` of `T_a(·, z)|_ρ` is covered by
monochromatic pieces `(evalU u w = trig u)` computed by `H_u` up to polarity `pol_u`, then
`1 / 4 ≤ (#U + ∑ u ∈ U, cnfMass b (cnfInd (H_u u))) * 2 ^ (-r / 30)`. -/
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
      ((#U : ℝ) + ∑ u ∈ U, cnfMass b (cnfInd (H u))) * (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
  classical
  set κ : ℝ := (2 : ℝ) ^ (-((r : ℝ) / 30))
  have hκ0 : 0 ≤ κ := by positivity
  have hcorr_all : ∀ f : BitString (2 * (n / 4)) → ℝ, |trilinearCorr ρ z f| ≤ cnfMass b f * κ :=
    abs_trilinearCorr_le_cnfMass_mul hb hcorr
  have hconst : |trilinearCorr ρ z (fun _ => 1)| ≤ 1 / 2 := by
    have h1 := hcorr_all (cnfInd ([] : CNF (Fin (2 * (n / 4)))))
    have hcm : cnfMass b (cnfInd ([] : CNF (Fin (2 * (n / 4))))) ≤ 1 :=
      cnfMass_widthCNF_le_one (fun c hc => by simp at hc)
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
    _ ≤ ∑ u ∈ U, (1 + cnfMass b (cnfInd (H u))) * κ := hcov_sum.trans (sum_le_sum fun u hu =>
        monochromatic_piece_density_le hb hκ0 hcorr_all (H u) (pol u) bTarget (trig u)
          (hmono u hu))
    _ = ((#U : ℝ) + ∑ u ∈ U, cnfMass b (cnfInd (H u))) * κ := by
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
  have hcard_wires (S : Finset (Wire n C.size)) : #S ≤ n + C.size := by
    refine (card_le_univ S).trans ?_
    let heq : Wire n C.size ≃ Fin n ⊕ Fin C.size :=
      { toFun := fun w => match w with | .input i => .inl i | .gate k => .inr k
        invFun := fun s => match s with | .inl i => .input i | .inr k => .gate k
        left_inv := fun w => by cases w <;> rfl
        right_inv := fun s => by cases s <;> rfl }
    rw [Fintype.card_congr heq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hT_eq (x : BitString n) :
      goldreichTal n x = (C.program.trace Unbounded.interpretation x wTop != polTop) := by
    have hc := congrFun (hC_comp x) 0
    dsimp only [single] at hc
    exact hc.symm.trans (hwTop_ev x)
  rcases hwTop_case with hle | ⟨kTop, rfl, hop⟩
  · refine ⟨{wTop}, true, !polTop, hcard_wires _,
      fun u hu => by rw [mem_singleton.1 hu]; exact hle, fun x => ?_⟩
    rw [hT_eq x]
    simp only [mem_singleton, exists_eq_left]
    cases C.program.trace Unbounded.interpretation x wTop <;> cases polTop <;> simp
  · have hdepth : ∀ u ∈ univ.image (C.program.lines kTop).wires,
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
        hcard_wires _, hdepth, fun x => ?_⟩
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
    | or ar => exact hgate true (by rw [hop_eq]; intro f; simp [Unbounded.interpretation_or])
    | and ar => exact hgate false (by rw [hop_eq]; intro f; simp [Unbounded.interpretation_and])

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

/-- Event-3 helper: any restriction `ρ` with `goodGeom m D₀ ρ` admits a `Bad` set of `z`-strings
of fraction `≤ 1 / 100` outside which every width-`b` CNF has correlation `≤ 2^(-r/30)`. -/
private theorem exists_badZ_of_goodGeom {a b D₀ t r : ℕ} {m : ℝ}
    (ht : 1 ≤ t) (hm_ge : 20000 ≤ m) (hr_ge : 1250 ≤ r) (hr_le : (r : ℝ) ≤ m / 4)
    (hr_gt : m / 4 - 1 < (r : ℝ)) (ht4 : 4 * t ≤ r) (htD : t * (2 * D₀) ≤ r)
    (hbad_z :
      let mMax := 6 * r
      let Lmax := 2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)
      (2 : ℝ) ^ (mMax * Lmax) * ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) ≤ 1 / 100)
    {ρ : PartialAssignment (Fin (2 * a))} (hG : goodGeom m D₀ ρ) :
    ∃ Bad : Finset (BitString (2 * a)),
      (#Bad : ℝ) / (2 : ℝ) ^ (2 * a) ≤ 1 / 100 ∧
      ∀ z : BitString (2 * a), z ∉ Bad →
        ∀ H : CNF (Fin (2 * a)), (∀ c ∈ H, c.length ≤ b) →
          |trilinearCorr ρ z (cnfInd (H.restrictBy ρ))| ≤ (2 : ℝ) ^ (-((r : ℝ) / 30)) := by
  obtain ⟨hx, hy, hD⟩ := hG
  have hx_lo : m / 2 - m / 5 < (#(freeX ρ) : ℝ) := by linarith only [(abs_lt.1 hx).1]
  have hx_hi : (#(freeX ρ) : ℝ) < m / 2 + m / 5 := by linarith only [(abs_lt.1 hx).2]
  have hy_lo : m / 2 - m / 5 < (#(freeY ρ) : ℝ) := by linarith only [(abs_lt.1 hy).1]
  have hy_hi : (#(freeY ρ) : ℝ) < m / 2 + m / 5 := by linarith only [(abs_lt.1 hy).2]
  have hrx : r ≤ #(freeX ρ) := by
    exact_mod_cast (show (r : ℝ) ≤ (#(freeX ρ) : ℝ) by linarith only [hr_le, hx_lo, hm_ge])
  have hry : r ≤ #(freeY ρ) := by
    exact_mod_cast (show (r : ℝ) ≤ (#(freeY ρ) : ℝ) by linarith only [hr_le, hy_lo, hm_ge])
  have hmfree : #ρ.free ≤ 6 * r := by
    rw [card_free_eq_add_freeX_freeY]
    exact_mod_cast (show ((#(freeX ρ) + #(freeY ρ) : ℕ) : ℝ) ≤ ((6 * r : ℕ) : ℝ) by
      cast_linarith)
  obtain ⟨Bad, hBad_card, hBad_corr⟩ :=
    exists_bad_z_widthCNF_le ht hrx hry (by omega) hmfree ht4 (htD.trans hry) hD
  refine ⟨Bad, hBad_card.trans (le_trans ?_ hbad_z), hBad_corr⟩
  have hL_le : 2 ^ (1000 * b) * (b * (Nat.log 2 (2 * #ρ.free + 1) + 1) + 1) ≤
      2 ^ (1000 * b) * (b * (Nat.log 2 (2 * (6 * r) + 1) + 1) + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 1)
  have hprod_le : #ρ.free * (2 ^ (1000 * b) * (b * (Nat.log 2 (2 * #ρ.free + 1) + 1) + 1)) ≤
      (6 * r) * (2 ^ (1000 * b) * (b * (Nat.log 2 (2 * (6 * r) + 1) + 1) + 1)) :=
    Nat.mul_le_mul hmfree hL_le
  gcongr
  exact one_le_two

/-- Event-3 total measure bound: averaging a `≤ 1 / 100` bad `z`-fraction over `(ρ₁, ρ₂)` under
the product measure `rpWeight p ρ₂ / (2^(2a) * #W)` gives total mass `≤ 1 / 100`. -/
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
`∑ u ∈ U, cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂)) > 100 * B` is at most `1 / 100`. -/
private theorem sum_rpWeight_markov_cnfMass_le {m b s : ℕ} {ι : Type*} {p B : ℝ}
    (hb : 1 ≤ b) (hbs : b ≤ s) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_le : p ≤ (b : ℝ) / (64 * (s : ℝ)))
    (hB_pos : 0 < B) (U : Finset ι) (hU : (#U : ℝ) ≤ B)
    (wireCNF : ι → CNF (Fin m)) (hw : ∀ u ∈ U, ∀ c ∈ wireCNF u, c.length ≤ s) :
    ∑ ρ₂ : PartialAssignment (Fin m),
        (if 100 * B < ∑ u ∈ U, cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂)) then
          rpWeight p ρ₂ else 0) ≤ 1 / 100 := by
  have hsum_exp : ∑ ρ₂ : PartialAssignment (Fin m),
      rpWeight p ρ₂ * ∑ u ∈ U, cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂)) ≤ B := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ u ∈ U, ∑ ρ₂ : PartialAssignment (Fin m),
          rpWeight p ρ₂ * cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂))
        ≤ ∑ _u ∈ U, (1 : ℝ) := sum_le_sum fun u hu =>
          expect_cnfMass_restrict_le_one_of_le hb hbs hp0 hp_le _ (hw u hu)
      _ = (#U : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ B := hU
  have hmarkov : (100 * B) * ∑ ρ₂ : PartialAssignment (Fin m),
        (if 100 * B < ∑ u ∈ U, cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂)) then
          rpWeight p ρ₂ else 0) ≤
      ∑ ρ₂ : PartialAssignment (Fin m),
        rpWeight p ρ₂ * ∑ u ∈ U, cnfMass b (cnfInd ((wireCNF u).restrictBy ρ₂)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun ρ₂ _ => ?_
    have hnn := rpWeight_nonneg hp0 hp1 ρ₂
    split_ifs with hgt
    · nlinarith only [hnn, hgt]
    · rw [mul_zero]
      exact mul_nonneg hnn (Finset.sum_nonneg fun _ _ => cnfMass_nonneg _)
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
          simp_rw [Finset.sum_div]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> simp
        rw [heq, div_le_div_iff₀ (by positivity) hZpos]
        nlinarith only [hc z, hZpos]
    _ = c := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ hZpos.ne']

/-- Event-1 Stage-1 switching failure bound: when `4 * C.size ≤ 2 ^ s`, for every `z`, at most
a `1 / 4` fraction of `ρ₁ ∈ withFree (Fin (2 * (n / 4))) N` fails to make all depth-`(d - 2)` gates
`s`-shallow. -/
private theorem sum_stage1_bad_le {n d s : ℕ} {p : ℝ} (hd : 3 ≤ d) (hs : 2 ≤ s)
    (hN_cond : s * (16 * s + 1) ^ (d - 3) ≤ (2 * (n / 4)) / 17)
    {C : Circuit Unbounded.signature n 1} (hsmall : 4 * C.size ≤ 2 ^ s)
    (z : BitString (2 * (n / 4))) :
    let W := PartialAssignment.withFree (Fin (2 * (n / 4)))
      ((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3))
    ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * (n / 4))),
      (if ∃ k : Fin C.size, C.program.depthsWith Unbounded.andOrCost k ≤ d - 2 ∧
            ¬ Shallow s (liftPA n z ρ₁) fun x => C.program.eval Unbounded.interpretation x k
        then rpWeight p ρ₂ else 0) ≤ (1 / 4 : ℝ) * (#W : ℝ) := by
  intro W
  let Bad1 (ρ₁ : PartialAssignment (Fin (2 * (n / 4)))) : Prop :=
    ∃ k : Fin C.size, C.program.depthsWith Unbounded.andOrCost k ≤ d - 2 ∧
      ¬ Shallow s (liftPA n z ρ₁) fun x => C.program.eval Unbounded.interpretation x k
  have hsw := two_pow_mul_card_filter_exists_not_shallow_liftPA (p := C.program) z hs
    hN_cond (d - 3) le_rfl
  rw [show d - 3 + 1 = d - 2 by omega] at hsw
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
      if Bad1 ρ₁ then 1 else 0 := by by_cases h : Bad1 ρ₁ <;> simp [h, sum_rpWeight]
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
    rw [fill_liftPA_mergePA, hev (liftBit n (ρ₂.fill w)), eval_restrictBy_fill, eval_projCNF]⟩

/-- **Finite parametric lower bound** for depth-`d` circuits computing `goldreichTal n`
([Li and Zhong][LiZhong2026]): under explicit parameter inequalities coupling
switching parameter `s`, CNF width `b`, probability `p`, difference-multiplicity threshold `D₀`,
and moment order `t`, any circuit of AND/OR-depth at most `d ≥ 3` computing `goldreichTal n`
satisfies `2 ^ s < 4 * C.size`. -/
private theorem size_ge_of_computes_goldreichTal_params {n d s b D₀ t : ℕ} {p : ℝ}
    (hd : 3 ≤ d) (ha : 1 ≤ n / 4) (hs : 2 ≤ s) (hb : 1 ≤ b) (hbs : b ≤ s)
    (hD₀ : 1 ≤ D₀) (ht : 1 ≤ t)
    (hN_cond : s * (16 * s + 1) ^ (d - 3) ≤ (2 * (n / 4)) / 17)
    (hp0 : 0 < p) (hp_le : p ≤ (b : ℝ) / (64 * (s : ℝ)))
    (hm_ge : 20000 ≤ p * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ))
    (hmD : 3 * (p * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ)) ^ 2 ≤
      2 * ((n / 4 : ℕ) : ℝ) * (D₀ : ℝ))
    (hD₀_pow : 400 * (n / 4) ≤ 2 ^ D₀)
    (ht4 : 4 * t ≤ ⌊p * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ) / 4⌋₊)
    (htD : t * (2 * D₀) ≤ ⌊p * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ) / 4⌋₊)
    (hbad_z :
      let r := ⌊p * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ) / 4⌋₊
      let mMax := 6 * r
      let Lmax := 2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)
      (2 : ℝ) ^ (mMax * Lmax) * ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) ≤ 1 / 100)
    (hcontra :
      let r := ⌊p * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ) / 4⌋₊
      101 * ((n : ℝ) + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((r : ℝ) / 30)) < 1 / 4)
    {C : Circuit Unbounded.signature n 1}
    (hC_depth : C.depthWith Unbounded.andOrCost ≤ d)
    (hC_comp : C.Computes Unbounded.interpretation (single (goldreichTal n))) :
    2 ^ s < 4 * C.size := by
  classical
  by_contra hsmall
  push Not at hsmall
  set a : ℕ := n / 4
  set N : ℕ := (2 * a) / 17 / (16 * s + 1) ^ (d - 3)
  set m : ℝ := p * (N : ℝ)
  set r : ℕ := ⌊m / 4⌋₊
  set W : Finset (PartialAssignment (Fin (2 * a))) := PartialAssignment.withFree (Fin (2 * a)) N
  have hN_ge_s : s ≤ N := Nat.le_div_pow_of_mul_pow_le (by omega) le_rfl hN_cond
  have hN_le : N ≤ 2 * a := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have hp1 : p ≤ 1 := hp_le.trans ((div_le_one (by positivity)).2 (by cast_linarith))
  have hWpos : (0 : ℝ) < (#W : ℝ) := Nat.cast_pos.2 (by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hN_le) (by positivity))
  have hr_ge : 1250 ≤ r := Nat.le_floor (by linarith)
  obtain ⟨U, bTarget, trig, hU_card, hU_depth, hU_iff⟩ := exists_top_wire_cover hC_depth hC_comp
  let μ_tot (_ : BitString (2 * a)) (_ : PartialAssignment (Fin (2 * a)))
      (ρ₂ : PartialAssignment (Fin (2 * a))) : ℝ :=
    rpWeight p ρ₂ / ((2 : ℝ) ^ (2 * a) * (#W : ℝ))
  have hμ_sum : ∑ z : BitString (2 * a), ∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      μ_tot z ρ₁ ρ₂ = 1 := sum_prodMeasure_eq_one W hWpos
  let Bad1 (z : BitString (2 * a)) (ρ₁ : PartialAssignment (Fin (2 * a))) : Prop :=
    ∃ k : Fin C.size, C.program.depthsWith Unbounded.andOrCost k ≤ d - 2 ∧
      ¬ Shallow s (liftPA n z ρ₁) fun x => C.program.eval Unbounded.interpretation x k
  have hE1 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if Bad1 z ρ₁ then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 4 :=
    sum_prodMeasure_le_of_forall_z W hWpos (fun z ρ₁ _ => Bad1 z ρ₁) fun z =>
      sum_stage1_bad_le hd hs hN_cond hsmall z
  have hE2 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂,
      (if ¬ goodGeom m D₀ (mergePA ρ₁ ρ₂) then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 100 :=
    sum_prodMeasure_le_of_forall_z W hWpos (fun _ ρ₁ ρ₂ => ¬ goodGeom m D₀ (mergePA ρ₁ ρ₂))
      fun _ => (div_le_iff₀ hWpos).1
        (joint_prob_not_goodGeom_le ha (by omega) hN_le hD₀ hp0.le hp1 hm_ge hmD hD₀_pow)
  have hGood_bad (ρ : PartialAssignment (Fin (2 * a))) (hG : goodGeom m D₀ ρ) :=
    exists_badZ_of_goodGeom ht hm_ge hr_ge (Nat.floor_le (by positivity))
      (by linarith [Nat.lt_floor_add_one (m / 4)]) ht4 htD hbad_z hG
  let BadZ (ρ : PartialAssignment (Fin (2 * a))) : Finset (BitString (2 * a)) :=
    if hG : goodGeom m D₀ ρ then (hGood_bad ρ hG).choose else ∅
  have hBadZ_spec (ρ : PartialAssignment (Fin (2 * a))) (hG : goodGeom m D₀ ρ) := by
    have hB : BadZ ρ = (hGood_bad ρ hG).choose := by dsimp only [BadZ]; rw [dite_eq_left hG]
    simpa only [← hB] using (hGood_bad ρ hG).choose_spec
  have hE3 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂,
      (if goodGeom m D₀ (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂) then μ_tot z ρ₁ ρ₂ else 0) ≤
      1 / 100 :=
    sum_badZ_event_le hp0.le hp1 W hWpos (goodGeom m D₀) BadZ fun ρ hG => (hBadZ_spec ρ hG).1
  have hcnf_of_good (z : BitString (2 * a)) (ρ₁ : PartialAssignment (Fin (2 * a)))
      (h1 : ¬ Bad1 z ρ₁) (u : Wire n C.size) (hu : u ∈ U) :=
    exists_projCNF_of_wire_depth_le hd hs
      (fun k hk => not_not.1 fun hdeep => h1 ⟨k, hk, hdeep⟩) u (hU_depth u hu)
  let wireCNF z ρ₁ u := if h : ¬ Bad1 z ρ₁ ∧ u ∈ U then (hcnf_of_good z ρ₁ h.1 u h.2).choose else []
  let wirePol z ρ₁ u :=
    if h : ¬ Bad1 z ρ₁ ∧ u ∈ U then (hcnf_of_good z ρ₁ h.1 u h.2).choose_spec.choose else false
  have hwire_spec z ρ₁ (h1 : ¬ Bad1 z ρ₁) u (hu : u ∈ U) := by
    have h := (hcnf_of_good z ρ₁ h1 u hu).choose_spec.choose_spec
    have hP : (hcnf_of_good z ρ₁ h1 u hu).choose_spec.choose = wirePol z ρ₁ u := by
      dsimp only [wirePol]
      rw [dite_eq_left (And.intro h1 hu)]
    have hC : (hcnf_of_good z ρ₁ h1 u hu).choose = wireCNF z ρ₁ u := by
      dsimp only [wireCNF]
      rw [dite_eq_left (And.intro h1 hu)]
    rw [hP, hC] at h
    exact h
  let Bad4 z ρ₁ ρ₂ : Prop := ¬ Bad1 z ρ₁ ∧
    100 * ((n : ℝ) + (C.size : ℝ)) < ∑ u ∈ U, cnfMass b (cnfInd ((wireCNF z ρ₁ u).restrictBy ρ₂))
  have hE4 : ∑ z, ∑ ρ₁ ∈ W, ∑ ρ₂, (if Bad4 z ρ₁ ρ₂ then μ_tot z ρ₁ ρ₂ else 0) ≤ 1 / 100 :=
    sum_prodMeasure_le_of_forall_z W hWpos Bad4 fun z => by
      refine (sum_le_sum fun ρ₁ _ => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])
      by_cases h1 : Bad1 z ρ₁
      · exact (Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => h.1 h1).le.trans (by norm_num)
      · simpa only [Bad4, h1, not_false_eq_true, true_and] using
          sum_rpWeight_markov_cnfMass_le hb hbs hp0.le hp1 hp_le
            (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 (by omega)) (Nat.cast_nonneg _)) U
            (by exact_mod_cast hU_card) (wireCNF z ρ₁) fun u hu => (hwire_spec z ρ₁ h1 u hu).1
  obtain ⟨z, ρ₁, -, ρ₂, hnot1, hnot2, hnot3, hnot4⟩ := exists_good_triple_of_four_bounds W μ_tot
    (fun _ _ ρ₂ => div_nonneg (rpWeight_nonneg hp0.le hp1 ρ₂) (by positivity)) hμ_sum
    (fun z ρ₁ _ => Bad1 z ρ₁) (fun _ ρ₁ ρ₂ => ¬ goodGeom m D₀ (mergePA ρ₁ ρ₂))
    (fun z ρ₁ ρ₂ => goodGeom m D₀ (mergePA ρ₁ ρ₂) ∧ z ∈ BadZ (mergePA ρ₁ ρ₂)) Bad4
    (by norm_num) hE1 hE2 hE3 hE4
  have hG : goodGeom m D₀ (mergePA ρ₁ ρ₂) := not_not.1 hnot2
  have hsum_mass : ∑ u ∈ U, cnfMass b (cnfInd ((wireCNF z ρ₁ u).restrictBy ρ₂)) ≤
      100 * ((n : ℝ) + (C.size : ℝ)) := not_lt.1 fun hlt => hnot4 ⟨hnot1, hlt⟩
  have hmc := one_quarter_le_monochromatic_cover hb hr_ge
    ((hBadZ_spec _ hG).2 z fun hz => hnot3 ⟨hG, hz⟩)
    U (fun u => (wireCNF z ρ₁ u).restrictBy ρ₂) (fun u => wirePol z ρ₁ u) bTarget (fun _ => trig)
    (fun w hw => by
      obtain ⟨u, hu, htr⟩ := (hU_iff ((liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w))).1 hw
      exact ⟨u, hu, ((hwire_spec z ρ₁ hnot1 u hu).2 ρ₂ w).symm.trans htr⟩)
    (fun u hu w hev => (hU_iff ((liftPA n z (mergePA ρ₁ ρ₂)).fill (liftBit n w))).2
      ⟨u, hu, ((hwire_spec z ρ₁ hnot1 u hu).2 ρ₂ w).trans hev⟩)
  have hC_le : C.size ≤ 2 ^ s := by omega
  exact not_lt_of_ge
    (hmc.trans (mul_le_mul_of_nonneg_right (by cast_linarith) (by positivity))) hcontra

/-! ### Asymptotic parameter instantiation: `2 ^ (c_d * (n log n) ^ (1 / (d - 1)))` -/

/-- Elementary polylogarithmic growth bound: `Real.log x ≤ x ^ α / α` for `x > 0` and `α > 0`. -/
private theorem log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- For any `C > 0` and `β > 0`, eventually `C * (Real.log n) ^ 3 ≤ n ^ β`. -/
private theorem eventually_mul_log_cube_le_rpow {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, C * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ β := by
  let α : ℝ := β / 4
  have hα : 0 < α := by positivity
  let N₀ : ℕ := ⌈(C / α ^ 3) ^ (α⁻¹)⌉₊ + 4
  refine Filter.eventually_atTop.2 ⟨N₀, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 4 ≤ n := by omega
    positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
    have : 1 ≤ n := by omega
    exact_mod_cast this)
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ α / α := log_le_rpow_div hn_pos hα
  have hcube : (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 * α) / α ^ 3 := by
    calc (Real.log (n : ℝ)) ^ 3
        ≤ ((n : ℝ) ^ α / α) ^ 3 := pow_le_pow_left₀ hlog_nn hlog 3
      _ = ((n : ℝ) ^ α) ^ 3 / α ^ 3 := div_pow _ _ 3
      _ = (n : ℝ) ^ (3 * α) / α ^ 3 := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ α) 3, ← Real.rpow_mul hn_pos.le]
          ring_nf
  have hdom : C / α ^ 3 ≤ (n : ℝ) ^ α := by
    have hge : (C / α ^ 3) ^ (α⁻¹) ≤ (n : ℝ) := by
      have h1 : (⌈(C / α ^ 3) ^ (α⁻¹)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      exact (Nat.le_ceil _).trans h1
    have hpow := Real.rpow_le_rpow (by positivity) hge hα.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at hpow
  calc C * (Real.log (n : ℝ)) ^ 3
      ≤ C * ((n : ℝ) ^ (3 * α) / α ^ 3) := mul_le_mul_of_nonneg_left hcube hC.le
    _ = (C / α ^ 3) * (n : ℝ) ^ (3 * α) := by ring
    _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ (3 * α) :=
        mul_le_mul_of_nonneg_right hdom (by positivity)
    _ = (n : ℝ) ^ (α + 3 * α) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ β := by congr 1; dsimp only [α]; ring

/-- For any `C > 0` and `β > 0`, eventually `C * Real.log n ≤ n ^ β`. -/
private theorem eventually_mul_log_le_rpow {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, C * Real.log (n : ℝ) ≤ (n : ℝ) ^ β := by
  filter_upwards [eventually_mul_log_cube_le_rpow hC hβ, Filter.eventually_ge_atTop 4] with n h3 hn
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      cast_linarith
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
  have hsq : 1 ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith only [hlog1]
  have hle : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by nlinarith only [hlog1, hsq]
  exact (mul_le_mul_of_nonneg_left hle hC.le).trans h3

private abbrev tailCD (Cup : ℝ) : ℝ := 10 * Cup ^ 2 + 5
private noncomputable abbrev tailCtr (c₁ Cup : ℝ) : ℝ := (45 * c₁) ^ 2 / (4 * tailCD Cup)

private theorem div_four_bounds {n : ℕ} (hn10k : 10000 ≤ n) :
    (n : ℝ) / 5 ≤ ((n / 4 : ℕ) : ℝ) ∧ (n : ℝ) / 3 ≤ ((2 * (n / 4) : ℕ) : ℝ) := by
  have h1 : n ≤ 4 * (n / 4) + 3 := by omega
  exact ⟨by cast_linarith, by cast_linarith⟩

private theorem nat_log2_le_four_log {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n ^ 2) :
    (Nat.log 2 k : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) := Nat.cast_nonneg _
  have hkn_log : Real.log (k : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log (k : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hkn)
      _ = 2 * Real.log (n : ℝ) := by
          rw [Real.log_pow]
          norm_num
  nlinarith only [hlog, hln2, hnn, hkn_log]

/-- Choice of `D₀` and `t = r / (2 * D₀)` with difference-multiplicity, moment-order, and
`t * r ≥ C_tr * R² / log n` lower bounds. -/
private theorem goldreichTal_D0_t_bounds {d n r : ℕ} {c₁ Cup m : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hc₁ : 0 < c₁) (hCup : 0 < Cup)
    (hlog_b : 16000 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ))
    (hr_D0 : (8 * tailCD Cup / (45 * c₁)) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹))
    (hm_nonneg : 0 ≤ m)
    (hm_le_Cup : m ≤ Cup * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)))
    (hr_ge_45c1 : 45 * c₁ * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ≤ (r : ℝ)) :
    let R := ((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
    ∃ D₀ t : ℕ, 1 ≤ D₀ ∧ 1 ≤ t ∧
      3 * m ^ 2 ≤ 2 * ((n / 4 : ℕ) : ℝ) * (D₀ : ℝ) ∧
      400 * (n / 4) ≤ 2 ^ D₀ ∧
      4 * t ≤ r ∧ t * (2 * D₀) ≤ r ∧
      tailCtr c₁ Cup * R ^ 2 / Real.log (n : ℝ) ≤ (t : ℝ) * (r : ℝ) := by
  intro R
  let q : ℕ := d - 1
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge3 : 3 ≤ Real.log (n : ℝ) := by cast_linarith
  let M : ℝ := (n : ℝ) * Real.log (n : ℝ)
  have hM_ge_n : (n : ℝ) ≤ M := le_mul_of_one_le_right hn_pos.le (by linarith)
  have hM_pos : 0 < M := by positivity
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ R :=
    Real.rpow_le_rpow hn_pos.le hM_ge_n (by positivity)
  let a : ℕ := n / 4
  have ha_ge : (n : ℝ) / 5 ≤ (a : ℝ) := (div_four_bounds hn10k).1
  let D₀ : ℕ := ⌈2 * m ^ 2 / (a : ℝ)⌉₊ + Nat.log 2 (400 * a) + 2
  have hmD : 3 * m ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ) := by
    have h1 : 2 * m ^ 2 / (a : ℝ) ≤ (D₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ D₀))
    have h2 := (div_le_iff₀ (Nat.cast_pos.2 (by omega : 0 < a))).1 h1
    nlinarith only [h2, sq_nonneg m]
  have hD₀_pow : 400 * a ≤ 2 ^ D₀ :=
    (Nat.lt_pow_succ_log_self (by norm_num) (400 * a)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR2_le_M : R ^ 2 ≤ M := by
    have h1 : R ^ 2 = M ^ ((2 : ℝ) / (q : ℝ)) := by
      dsimp only [R, M, q]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hM_pos.le, Nat.cast_ofNat, div_eq_inv_mul,
        mul_comm]
    rw [h1]
    exact (Real.rpow_le_rpow_of_exponent_le (by cast_linarith)
      ((div_le_one hq_pos).2 (by exact_mod_cast hq2))).trans_eq (Real.rpow_one M)
  have hD₀_le : (D₀ : ℝ) ≤ tailCD Cup * Real.log (n : ℝ) := by
    have hterm1 : (⌈2 * m ^ 2 / (a : ℝ)⌉₊ : ℝ) ≤ 10 * Cup ^ 2 * Real.log (n : ℝ) + 1 := by
      have hceil : (⌈2 * m ^ 2 / (a : ℝ)⌉₊ : ℝ) < 2 * m ^ 2 / (a : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hm2 : 2 * m ^ 2 / (a : ℝ) ≤ 10 * Cup ^ 2 * Real.log (n : ℝ) := by
        calc 2 * m ^ 2 / (a : ℝ)
            ≤ 2 * (Cup * R) ^ 2 / ((n : ℝ) / 5) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_nonneg hm_le_Cup 2) (by norm_num))
                (by positivity) ha_ge
          _ = 10 * Cup ^ 2 * (R ^ 2 / (n : ℝ)) := by ring
          _ ≤ 10 * Cup ^ 2 * (M / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hR2_le_M hn_pos.le)
                (by positivity)
          _ = 10 * Cup ^ 2 * Real.log (n : ℝ) := by
              dsimp only [M]
              field_simp [hn_pos.ne']
      linarith only [hceil, hm2]
    have hterm2 : (Nat.log 2 (400 * a) : ℝ) ≤ 4 * Real.log (n : ℝ) :=
      nat_log2_le_four_log (by omega) (by have : 400 * a ≤ 100 * n := by omega
                                          rw [sq]
                                          nlinarith only [hn10k, this])
    dsimp only [D₀, tailCD]
    cast_linarith
  let t : ℕ := r / (2 * D₀)
  have h4D0_le_r : 4 * (D₀ : ℝ) ≤ (r : ℝ) := by
    have h3 := mul_le_mul_of_nonneg_left (hr_D0.trans hR_ge_n) (by positivity : (0 : ℝ) ≤ 45 * c₁)
    have hrew : 45 * c₁ * (8 * tailCD Cup / (45 * c₁) * Real.log (n : ℝ)) =
        8 * tailCD Cup * Real.log (n : ℝ) := by field_simp [hc₁.ne']
    have h5 : 0 ≤ tailCD Cup * Real.log (n : ℝ) := by positivity
    linarith only [hD₀_le, h3, hrew, hr_ge_45c1, h5]
  have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega)).2 (by
    have h2D0_le : 2 * D₀ ≤ r := by
      exact_mod_cast (show ((2 * D₀ : ℕ) : ℝ) ≤ (r : ℝ) by cast_linarith)
    omega)
  have htD : t * (2 * D₀) ≤ r := Nat.div_mul_le_self r (2 * D₀)
  have ht4 : 4 * t ≤ r :=
    (Nat.mul_le_mul_right t (by omega : 4 ≤ 2 * D₀)).trans ((mul_comm _ _).trans_le htD)
  have ht_ge : (r : ℝ) / (4 * (D₀ : ℝ)) ≤ (t : ℝ) := by
    have h1 : r < (t + 1) * (2 * D₀) := by
      dsimp only [t]
      have := Nat.lt_div_mul_add (by omega : 0 < 2 * D₀) (a := r)
      linarith only [this]
    have h2 : (r : ℝ) / (2 * (D₀ : ℝ)) ≤ (t : ℝ) + 1 :=
      (div_le_iff₀ (by positivity)).2 (by exact_mod_cast h1.le)
    have h3 : 1 ≤ (r : ℝ) / (4 * (D₀ : ℝ)) := (one_le_div (by positivity)).2 h4D0_le_r
    linarith only [h2, h3, show (r : ℝ) / (2 * (D₀ : ℝ)) = 2 * ((r : ℝ) / (4 * (D₀ : ℝ))) by ring]
  have htr_ge : tailCtr c₁ Cup * R ^ 2 / Real.log (n : ℝ) ≤ (t : ℝ) * (r : ℝ) := by
    have hCD : 0 < tailCD Cup := by positivity
    have hlog_ne : Real.log (n : ℝ) ≠ 0 := by positivity
    calc tailCtr c₁ Cup * R ^ 2 / Real.log (n : ℝ)
        = (45 * c₁ * R) ^ 2 / (4 * (tailCD Cup * Real.log (n : ℝ))) := by
          dsimp only [tailCtr]
          field_simp [hCD.ne', hlog_ne]
      _ ≤ (r : ℝ) ^ 2 / (4 * (D₀ : ℝ)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hr_ge_45c1 2)
            (by positivity) (by linarith only [hD₀_le])
      _ = (r : ℝ) / (4 * (D₀ : ℝ)) * (r : ℝ) := by ring
      _ ≤ (t : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_right ht_ge (Nat.cast_nonneg r)
  exact ⟨D₀, t, by omega, ht1, hmD, hD₀_pow, ht4, htD, htr_ge⟩

/-- Upper bound on the point-list description length:
`mMax * Lmax ≤ 9 * Cup * R^(9/8) * (log n)^2`. -/
private theorem goldreichTal_mMax_Lmax_le {d n b r : ℕ} {Cup : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hCup : 0 < Cup) (hr_le_n : 6 * r ≤ n)
    (hlog_b : 16000 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ))
    (hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * ((d - 1 : ℕ) : ℝ)))
    (hr_le_Cup : (r : ℝ) ≤ (Cup / 4) * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹))) :
    let mMax := 6 * r
    let Lmax := 2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)
    let R := ((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)
    ((mMax * Lmax : ℕ) : ℝ) ≤ 9 * Cup * R ^ ((9 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 := by
  intro mMax Lmax R
  let q : ℕ := d - 1
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by cast_linarith
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ R :=
    Real.rpow_le_rpow hn_pos.le (by nlinarith only [hn_pos, hlog_ge1]) (by positivity)
  have h2pow_b : (2 : ℝ) ^ (1000 * b) ≤ R ^ ((1 : ℝ) / 8) := by
    have h1 : (2 : ℝ) ^ (1000 * b) ≤ Real.exp ((1000 * b : ℕ) : ℝ) :=
      (pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by
        linarith [Real.exp_one_gt_d9]) _).trans_eq (by rw [← Real.exp_natCast_mul, mul_one])
    have h2 : ((1000 * b : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (8 * (q : ℝ)) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hb_le (by norm_num : (0 : ℝ) ≤ 1000)
      have hrew : 1000 * (Real.log (n : ℝ) / (8000 * (q : ℝ))) =
          Real.log (n : ℝ) / (8 * (q : ℝ)) := by
        field_simp [hq_pos.ne']
        ring
      linarith only [hmul, hrew]
    have h4 : Real.exp (Real.log (n : ℝ) / (8 * (q : ℝ))) ≤ R ^ ((1 : ℝ) / 8) := by
      calc Real.exp (Real.log (n : ℝ) / (8 * (q : ℝ)))
          = ((n : ℝ) ^ ((q : ℝ)⁻¹)) ^ ((1 : ℝ) / 8) := by
            rw [← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
            congr 1
            ring
        _ ≤ R ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hR_ge_n (by norm_num)
    exact (h1.trans (Real.exp_le_exp.2 h2)).trans h4
  have hb_le_log : (b : ℝ) ≤ Real.log (n : ℝ) :=
    hb_le.trans ((div_le_iff₀ (by positivity)).2 (by cast_nlinarith))
  have hlog_mMax : (Nat.log 2 (2 * mMax + 1) : ℝ) ≤ 4 * Real.log (n : ℝ) :=
    nat_log2_le_four_log (by omega) (by
      dsimp only [mMax]
      rw [sq]
      nlinarith only [hr_le_n, hn10k])
  have hpoly_log : (b : ℝ) * ((Nat.log 2 (2 * mMax + 1) : ℝ) + 1) + 1 ≤
      6 * (Real.log (n : ℝ)) ^ 2 := by
    have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    nlinarith only [hb_le_log, hlog_mMax, hlog_ge1, hb_nn]
  have hL_le : (Lmax : ℝ) ≤ R ^ ((1 : ℝ) / 8) * (6 * (Real.log (n : ℝ)) ^ 2) := by
    dsimp only [Lmax]
    push_cast
    exact mul_le_mul h2pow_b hpoly_log (by positivity) (by positivity)
  have hR98 : R * R ^ ((1 : ℝ) / 8) = R ^ ((9 : ℝ) / 8) := by
    calc R * R ^ ((1 : ℝ) / 8) = R ^ (1 : ℝ) * R ^ ((1 : ℝ) / 8) := by rw [Real.rpow_one]
      _ = R ^ ((1 : ℝ) + (1 : ℝ) / 8) := (Real.rpow_add hR_pos _ _).symm
      _ = R ^ ((9 : ℝ) / 8) := by norm_num
  have hmMax_le : (mMax : ℝ) ≤ (3 / 2 : ℝ) * Cup * R := by
    dsimp only [mMax]
    cast_linarith
  push_cast
  calc (mMax : ℝ) * (Lmax : ℝ)
      ≤ ((3 / 2 : ℝ) * Cup * R) * (R ^ ((1 : ℝ) / 8) * (6 * (Real.log (n : ℝ)) ^ 2)) :=
        mul_le_mul hmMax_le hL_le (Nat.cast_nonneg _) (by positivity)
    _ = 9 * Cup * (R * R ^ ((1 : ℝ) / 8)) * (Real.log (n : ℝ)) ^ 2 := by ring
    _ = 9 * Cup * R ^ ((9 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 := by rw [hR98]

/-- `BadZ` union-bound tail: `(2 : ℝ) ^ (mMax * Lmax) * (t + 1) * 2 ^ (-t * r / 8) ≤ 1 / 100`. -/
private theorem goldreichTal_badZ_tail {d n b r t : ℕ} {c₁ Cup : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hc₁ : 0 < c₁) (hCup : 0 < Cup)
    (ht1 : 1 ≤ t) (hr64 : 64 ≤ r) (hr_le_n : 6 * r ≤ n)
    (hlog_b : 16000 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ))
    (hbadz : (32 * (9 * Cup) / tailCtr c₁ Cup) * (Real.log (n : ℝ)) ^ 3 ≤
      (n : ℝ) ^ ((7 : ℝ) / (8 * ((d - 1 : ℕ) : ℝ))))
    (ht_r : (16000 / tailCtr c₁ Cup) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((d - 1 : ℕ) : ℝ)))
    (hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * ((d - 1 : ℕ) : ℝ)))
    (hr_le_Cup : (r : ℝ) ≤ (Cup / 4) * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)))
    (htr_ge : tailCtr c₁ Cup * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ^ 2 /
      Real.log (n : ℝ) ≤ (t : ℝ) * (r : ℝ)) :
    let mMax := 6 * r
    let Lmax := 2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)
    (2 : ℝ) ^ (mMax * Lmax) * ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) ≤ 1 / 100 := by
  intro mMax Lmax
  let q : ℕ := d - 1
  have hq2 : 2 ≤ q := by omega
  have hC_tr : 0 < tailCtr c₁ Cup := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by cast_linarith
  let R : ℝ := ((n : ℝ) * Real.log (n : ℝ)) ^ ((q : ℝ)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ R :=
    Real.rpow_le_rpow hn_pos.le (by nlinarith only [hn_pos, hlog_ge1]) (by positivity)
  have hmMaxL_le := goldreichTal_mMax_Lmax_le hd hn10k hCup hr_le_n hlog_b hb_le hr_le_Cup
  have hmMaxL_le_tr : ((mMax * Lmax : ℕ) : ℝ) ≤ (t : ℝ) * (r : ℝ) / 32 := by
    have hR78 : (32 * (9 * Cup) / tailCtr c₁ Cup) * (Real.log (n : ℝ)) ^ 3 ≤ R ^ ((7 : ℝ) / 8) :=
      hbadz.trans (by
        calc (n : ℝ) ^ ((7 : ℝ) / (8 * (q : ℝ)))
            = ((n : ℝ) ^ ((q : ℝ)⁻¹)) ^ ((7 : ℝ) / 8) := by
              rw [← Real.rpow_mul hn_pos.le]
              congr 1
              ring
          _ ≤ R ^ ((7 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) hR_ge_n (by norm_num))
    have hstep : 9 * Cup * R ^ ((9 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 ≤
        (tailCtr c₁ Cup * R ^ 2 / Real.log (n : ℝ)) / 32 := by
      rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hR78
        (by positivity : 0 ≤ tailCtr c₁ Cup * R ^ ((9 : ℝ) / 8))
      have hlhs : tailCtr c₁ Cup * R ^ ((9 : ℝ) / 8) *
            ((32 * (9 * Cup) / tailCtr c₁ Cup) * (Real.log (n : ℝ)) ^ 3) =
          9 * Cup * R ^ ((9 : ℝ) / 8) * (Real.log (n : ℝ)) ^ 2 * 32 * Real.log (n : ℝ) := by
        field_simp [hC_tr.ne']
      have hrhs : tailCtr c₁ Cup * R ^ ((9 : ℝ) / 8) * R ^ ((7 : ℝ) / 8) =
          tailCtr c₁ Cup * R ^ 2 := by
        rw [mul_assoc, ← Real.rpow_add hR_pos, ← Real.rpow_natCast R 2]
        congr 2
        norm_num
      linarith only [hmul, hlhs, hrhs]
    exact hmMaxL_le.trans (hstep.trans (div_le_div_of_nonneg_right htr_ge (by norm_num)))
  have htr_ge_16k : (16000 : ℝ) ≤ (t : ℝ) * (r : ℝ) := by
    have hR2_n : (n : ℝ) ^ ((2 : ℝ) / (q : ℝ)) ≤ R ^ 2 := by
      calc (n : ℝ) ^ ((2 : ℝ) / (q : ℝ))
          = ((n : ℝ) ^ ((q : ℝ)⁻¹)) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
            congr 1
            ring
        _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR_ge_n 2
    have h1 : (16000 : ℝ) ≤ tailCtr c₁ Cup * R ^ 2 / Real.log (n : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left (ht_r.trans hR2_n) hC_tr.le
      have hrew : tailCtr c₁ Cup * (16000 / tailCtr c₁ Cup * Real.log (n : ℝ)) =
          16000 * Real.log (n : ℝ) := by field_simp [hC_tr.ne']
      linarith only [h2, hrew]
    exact h1.trans htr_ge
  have ht1_le : (t : ℝ) + 1 ≤ (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 32) := by
    have ht_le_pow : (t : ℝ) + 1 ≤ (2 : ℝ) ^ (t + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := t + 1)).le
    calc (t : ℝ) + 1 ≤ (2 : ℝ) ^ ((t + 1 : ℕ) : ℝ) := by rwa [Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 32) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by cast_nlinarith)
  calc (2 : ℝ) ^ (mMax * Lmax) * ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8)
      = (2 : ℝ) ^ ((mMax * Lmax : ℕ) : ℝ) * ((t : ℝ) + 1) *
          (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) := by rw [Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 32) * (2 : ℝ) ^ ((t : ℝ) * (r : ℝ) / 32) *
          (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two hmMaxL_le_tr) ht1_le
            (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 16) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
    _ ≤ (2 : ℝ) ^ (-10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [htr_ge_16k])
    _ ≤ 1 / 100 := by norm_num

/-- Final contradiction tail: `101 * (n + 2 ^ s) * 2 ^ (-r / 30) < 1 / 4`. -/
private theorem goldreichTal_contra_tail {n s r : ℕ} (hn : 1 ≤ n) (hs100 : 100 ≤ s)
    (hlog_s : Real.log (n : ℝ) ≤ (s : ℝ) / 2) (hr_ge_90s : 90 * (s : ℝ) ≤ (r : ℝ)) :
    101 * ((n : ℝ) + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((r : ℝ) / 30)) < 1 / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hn_le_2s : (n : ℝ) ≤ (2 : ℝ) ^ s := by
    have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    have hexp : Real.log (n : ℝ) ≤ (s : ℝ) * Real.log 2 := by nlinarith only [hlog_s, hln2, hs_nn]
    calc (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      _ ≤ Real.exp ((s : ℝ) * Real.log 2) := Real.exp_le_exp.2 hexp
      _ = (2 : ℝ) ^ s := by rw [mul_comm, ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]
  have hpow_le : (2 : ℝ) ^ (-((r : ℝ) / 30)) ≤ (2 : ℝ) ^ (-(3 * (s : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hr_ge_90s])
  have h2s_ge : (1024 : ℝ) ≤ (2 : ℝ) ^ (2 * s) := by
    have h1 : (2 : ℕ) ^ 10 ≤ 2 ^ (2 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1
  calc 101 * ((n : ℝ) + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((r : ℝ) / 30))
      ≤ 101 * ((2 : ℝ) ^ s + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-(3 * (s : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hn_le_2s]) (by norm_num))
          hpow_le (by positivity) (by positivity)
    _ = 202 / (2 : ℝ) ^ (2 * s) := by
        rw [Real.rpow_neg two_pos.le,
          show (3 * (s : ℝ)) = ((3 * s : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, show 3 * s = s + 2 * s by omega, pow_add]
        have h2s0 : (2 : ℝ) ^ s ≠ 0 := by positivity
        have h22s0 : (2 : ℝ) ^ (2 * s) ≠ 0 := by positivity
        field_simp [h2s0, h22s0]
        ring
    _ ≤ 202 / 1024 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2s_ge
    _ < 1 / 4 := by norm_num

/-- Construct `D₀` and `t` and verify the `diffMult`, `BadZ`, and contradiction tail inequalities
for a fixed sufficiently large `n` given the `b, s, N, m, r` bounds. -/
private theorem goldreichTal_tail_bounds {d n s b : ℕ} {c₁ Cup : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hc₁ : 0 < c₁) (hCup : 0 < Cup)
    (hlog_b : 16000 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ))
    (hbadz : (32 * (9 * Cup) / tailCtr c₁ Cup) * (Real.log (n : ℝ)) ^ 3 ≤
      (n : ℝ) ^ ((7 : ℝ) / (8 * ((d - 1 : ℕ) : ℝ))))
    (ht_r : (16000 / tailCtr c₁ Cup) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / ((d - 1 : ℕ) : ℝ)))
    (hr_D0 : (8 * tailCD Cup / (45 * c₁)) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹))
    (hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * ((d - 1 : ℕ) : ℝ)))
    (hbs : b ≤ s) (hs_ge_100 : 100 ≤ s)
    (hs_ge : (c₁ / 2) * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ))
    (hlog_le_c1R :
      Real.log (n : ℝ) ≤ (c₁ / 4000) * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)))
    (hm_ge_400s :
      400 * (s : ℝ) ≤
        ((b : ℝ) / (64 * (s : ℝ))) * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ))
    (hm_le_Cup :
      ((b : ℝ) / (64 * (s : ℝ))) * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ) ≤
        Cup * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹))) :
    let m := ((b : ℝ) / (64 * (s : ℝ))) * (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ)
    let r := ⌊m / 4⌋₊
    let mMax := 6 * r
    let Lmax := 2 ^ (1000 * b) * (b * (Nat.log 2 (2 * mMax + 1) + 1) + 1)
    ∃ D₀ t : ℕ, 1 ≤ D₀ ∧ 1 ≤ t ∧
      3 * m ^ 2 ≤ 2 * ((n / 4 : ℕ) : ℝ) * (D₀ : ℝ) ∧
      400 * (n / 4) ≤ 2 ^ D₀ ∧
      4 * t ≤ r ∧ t * (2 * D₀) ≤ r ∧
      (2 : ℝ) ^ (mMax * Lmax) * ((t : ℝ) + 1) * (2 : ℝ) ^ (-((t : ℝ) * (r : ℝ)) / 8) ≤ 1 / 100 ∧
      101 * ((n : ℝ) + (2 : ℝ) ^ s) * (2 : ℝ) ^ (-((r : ℝ) / 30)) < 1 / 4 := by
  intro m r mMax Lmax
  have hr_ge_90s : 90 * (s : ℝ) ≤ (r : ℝ) := by
    have h1 : m / 4 < (r : ℝ) + 1 := Nat.lt_floor_add_one (m / 4)
    cast_linarith
  have hr_ge_45c1 : 45 * c₁ * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ≤ (r : ℝ) := by
    linarith only [hr_ge_90s, hs_ge]
  have hr_le_m4 : (r : ℝ) ≤ m / 4 := Nat.floor_le (by positivity)
  obtain ⟨D₀, t, hD₀_ge1, ht1, hmD, hD₀_pow, ht4, htD, htr_ge⟩ :=
    goldreichTal_D0_t_bounds hd hn10k hc₁ hCup hlog_b hr_D0 (by positivity) hm_le_Cup hr_ge_45c1
  have hr_le_n : 6 * r ≤ n := by
    have hN_le : (2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) ≤ 2 * (n / 4) :=
      (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hp1 : (b : ℝ) / (64 * (s : ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).2 (by cast_linarith)
    have hm_le_2a : m ≤ 2 * ((n / 4 : ℕ) : ℝ) := by
      have hN_R : (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ) ≤
          2 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast hN_le
      have hN_nn : (0 : ℝ) ≤ (((2 * (n / 4)) / 17 / (16 * s + 1) ^ (d - 3) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      dsimp only [m]
      nlinarith only [hN_R, hp1, hN_nn]
    have h6r : 6 * r ≤ 3 * (n / 4) := by
      exact_mod_cast (show ((6 * r : ℕ) : ℝ) ≤ ((3 * (n / 4) : ℕ) : ℝ) by cast_linarith)
    omega
  have hr64 : 64 ≤ r := by exact_mod_cast (show (64 : ℝ) ≤ (r : ℝ) by cast_linarith)
  have hbad_z := goldreichTal_badZ_tail hd hn10k hc₁ hCup ht1 hr64 hr_le_n hlog_b hbadz ht_r hb_le
    (by linarith only [hr_le_m4, hm_le_Cup]) htr_ge
  have hlog_s : Real.log (n : ℝ) ≤ (s : ℝ) / 2 := by
    have hposR : 0 ≤ c₁ * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) := by positivity
    linarith only [hlog_le_c1R, hs_ge, hposR]
  exact ⟨D₀, t, hD₀_ge1, ht1, hmD, hD₀_pow, ht4, htD, hbad_z,
    goldreichTal_contra_tail (by omega) hs_ge_100 hlog_s hr_ge_90s⟩

/-- Switching-stage free-coordinate count bounds: `s * (16 * s + 1)^e ≤ (2 * (n / 4)) / 17` and
two-sided bounds on `N = (2 * (n / 4)) / 17 / (16 * s + 1)^e`. -/
private theorem goldreichTal_switching_N_bounds {d n s : ℕ} {c₁ : ℝ}
    (hd : 3 ≤ d) (hn10k : 10000 ≤ n) (hc₁ : 0 < c₁) (hs1 : 1 ≤ s)
    (hlog_ge1 : 1 ≤ Real.log (n : ℝ))
    (hs_le : (s : ℝ) ≤ c₁ * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)))
    (hsw : (10000 * (17 : ℝ) ^ (d - 3) * c₁ ^ (d - 3 + 1)) * (Real.log (n : ℝ)) ^ 3 ≤
      (n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) :
    let e := d - 3
    let N := (2 * (n / 4)) / 17 / (16 * s + 1) ^ e
    s * (16 * s + 1) ^ e ≤ (2 * (n / 4)) / 17 ∧
    (n : ℝ) / (60 * (17 : ℝ) ^ e * (s : ℝ) ^ e) ≤ (N : ℝ) ∧
    (N : ℝ) ≤ (n : ℝ) / (34 * (16 : ℝ) ^ e * (s : ℝ) ^ e) := by
  intro e N
  let q : ℕ := d - 1
  let M : ℝ := (n : ℝ) * Real.log (n : ℝ)
  let R : ℝ := M ^ ((q : ℝ)⁻¹)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hM_ge_n : (n : ℝ) ≤ M := le_mul_of_one_le_right hn_pos.le hlog_ge1
  have hM_pos : 0 < M := by positivity
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hM_pos _
  have hR_pow : R ^ q = M := Real.rpow_inv_natCast_pow hM_pos.le (by omega)
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ R :=
    Real.rpow_le_rpow hn_pos.le hM_ge_n (by positivity)
  have h2a_ge : (n : ℝ) / 3 ≤ ((2 * (n / 4) : ℕ) : ℝ) := (div_four_bounds hn10k).2
  have h16s_le : (16 * s + 1 : ℝ) ≤ 17 * (s : ℝ) := by cast_linarith
  have hpow_le : (((16 * s + 1) ^ e : ℕ) : ℝ) ≤ (17 : ℝ) ^ e * (s : ℝ) ^ e := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h16s_le e
  have hs_pow_M : (s : ℝ) ^ (e + 1) ≤ c₁ ^ (e + 1) * M / R := by
    rw [le_div_iff₀ hR_pos]
    calc (s : ℝ) ^ (e + 1) * R ≤ (c₁ * R) ^ (e + 1) * R :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le _) hR_pos.le
      _ = c₁ ^ (e + 1) * R ^ q := by
          rw [mul_pow, mul_assoc, ← pow_succ, show e + 1 + 1 = q by omega]
      _ = c₁ ^ (e + 1) * M := by rw [hR_pow]
  have hsw_real : (17 : ℝ) ^ e * (s : ℝ) ^ (e + 1) ≤ (n : ℝ) / 10000 := by
    refine (mul_le_mul_of_nonneg_left hs_pow_M (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hR_pos (by norm_num)]
    have hlog_cube : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := by
      nlinarith [hlog_ge1, sq_nonneg (Real.log (n : ℝ) - 1)]
    have hstep : 10000 * (17 : ℝ) ^ e * c₁ ^ (e + 1) * Real.log (n : ℝ) ≤ R :=
      (mul_le_mul_of_nonneg_left hlog_cube (by positivity)).trans (hsw.trans hR_ge_n)
    have hmul := mul_le_mul_of_nonneg_left hstep hn_pos.le
    dsimp only [M]
    linarith only [hmul]
  have hN_cond : s * (16 * s + 1) ^ e ≤ (2 * (n / 4)) / 17 := by
    have h1 : ((s * (16 * s + 1) ^ e : ℕ) : ℝ) ≤ (17 : ℝ) ^ e * (s : ℝ) ^ (e + 1) := by
      rw [Nat.cast_mul]
      calc (s : ℝ) * (((16 * s + 1) ^ e : ℕ) : ℝ)
          ≤ (s : ℝ) * ((17 : ℝ) ^ e * (s : ℝ) ^ e) :=
            mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
        _ = (17 : ℝ) ^ e * (s : ℝ) ^ (e + 1) := by rw [pow_succ']; ring
    have h3 : (s * (16 * s + 1) ^ e) * 17 ≤ 2 * (n / 4) := by
      exact_mod_cast (show ((s * (16 * s + 1) ^ e : ℕ) : ℝ) * 17 ≤ ((2 * (n / 4) : ℕ) : ℝ) by
        cast_linarith)
    exact (Nat.le_div_iff_mul_le (by norm_num)).2 h3
  have hN_ge : (n : ℝ) / (60 * (17 : ℝ) ^ e * (s : ℝ) ^ e) ≤ (N : ℝ) := by
    have hden_pos : (0 : ℝ) < (17 : ℝ) ^ e * (s : ℝ) ^ e := by positivity
    have h2a_div : (n : ℝ) / 55 ≤ (((2 * (n / 4)) / 17 : ℕ) : ℝ) := by
      have h1 : 2 * (n / 4) ≤ 17 * ((2 * (n / 4)) / 17) + 16 := by omega
      cast_linarith
    have hN_div : (((2 * (n / 4)) / 17 : ℕ) : ℝ) / (((16 * s + 1) ^ e : ℕ) : ℝ) - 1 ≤ (N : ℝ) := by
      have h1 : (2 * (n / 4)) / 17 < (N + 1) * (16 * s + 1) ^ e := by
        dsimp only [N]
        have := Nat.lt_div_mul_add (by positivity : 0 < (16 * s + 1) ^ e) (a := (2 * (n / 4)) / 17)
        linarith only [this]
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (((16 * s + 1) ^ e : ℕ) : ℝ))).2
        (by exact_mod_cast h1.le : (((2 * (n / 4)) / 17 : ℕ) : ℝ) ≤
          ((N : ℝ) + 1) * (((16 * s + 1) ^ e : ℕ) : ℝ))
      linarith only [h2]
    have hdiv_ge : (n : ℝ) / (55 * (17 : ℝ) ^ e * (s : ℝ) ^ e) ≤
        (((2 * (n / 4)) / 17 : ℕ) : ℝ) / (((16 * s + 1) ^ e : ℕ) : ℝ) := by
      rw [show (n : ℝ) / (55 * (17 : ℝ) ^ e * (s : ℝ) ^ e) =
          ((n : ℝ) / 55) / ((17 : ℝ) ^ e * (s : ℝ) ^ e) by ring]
      exact div_le_div₀ (by positivity) h2a_div (by positivity) hpow_le
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (660 * (17 : ℝ) ^ e * (s : ℝ) ^ e) := by
      rw [one_le_div (by positivity)]
      have hse : (17 : ℝ) ^ e * (s : ℝ) ^ e ≤ (17 : ℝ) ^ e * (s : ℝ) ^ (e + 1) := by
        rw [pow_succ]
        cast_nlinarith
      linarith only [hse, hsw_real]
    have hgap : (n : ℝ) / (55 * (17 : ℝ) ^ e * (s : ℝ) ^ e) -
        (n : ℝ) / (60 * (17 : ℝ) ^ e * (s : ℝ) ^ e) =
        (n : ℝ) / (660 * (17 : ℝ) ^ e * (s : ℝ) ^ e) := by
      field_simp [hden_pos.ne']
      ring
    linarith only [hN_div, hdiv_ge, h1_le, hgap]
  have hN_le : (N : ℝ) ≤ (n : ℝ) / (34 * (16 : ℝ) ^ e * (s : ℝ) ^ e) := by
    have hnat : N * (17 * (16 * s) ^ e) ≤ 2 * (n / 4) := by
      calc N * (17 * (16 * s) ^ e)
          ≤ N * (17 * (16 * s + 1) ^ e) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e))
        _ = (N * (16 * s + 1) ^ e) * 17 := by ring
        _ ≤ ((2 * (n / 4)) / 17) * 17 := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
        _ ≤ 2 * (n / 4) := Nat.div_mul_le_self _ _
    have hR2 : (N : ℝ) * (34 * (16 * (s : ℝ)) ^ e) ≤ (n : ℝ) := by
      have h2a_le : 2 * (2 * (n / 4)) ≤ n := by omega
      exact_mod_cast (by linarith only [hnat, h2a_le] : N * (34 * (16 * s) ^ e) ≤ n)
    rw [mul_pow] at hR2
    exact (le_div_iff₀ (by positivity)).2 (by linarith only [hR2])
  exact ⟨hN_cond, hN_ge, hN_le⟩

/-- Expected surviving free-coordinate count `m = (b / (64 * s)) * N` satisfies `400 * s ≤ m` and
`m ≤ Cup * R`. -/
private theorem goldreichTal_m_bounds {d n b s N : ℕ} {c₁ : ℝ}
    (hd : 3 ≤ d) (hn : 1 ≤ n) (hs : 1 ≤ s) (hc₁ : 0 < c₁)
    (hlog_pos : 0 < Real.log (n : ℝ))
    (hc₁_pow : c₁ ^ (d - 1) =
      1 / (400 * (61440000 * ((d - 1 : ℕ) : ℝ) * (17 : ℝ) ^ (d - 3))))
    (hb_ge : Real.log (n : ℝ) / (16000 * ((d - 1 : ℕ) : ℝ)) ≤ (b : ℝ))
    (hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * ((d - 1 : ℕ) : ℝ)))
    (hs_ge : (c₁ / 2) * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ))
    (hs_le : (s : ℝ) ≤ c₁ * (((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)))
    (hN_ge : (n : ℝ) / (60 * (17 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3)) ≤ (N : ℝ))
    (hN_le : (N : ℝ) ≤ (n : ℝ) / (34 * (16 : ℝ) ^ (d - 3) * (s : ℝ) ^ (d - 3))) :
    let e := d - 3
    let q := d - 1
    let Cup := 1 / (64 * 34 * 8000 * (q : ℝ) * (16 : ℝ) ^ e * (c₁ / 2) ^ (e + 1))
    400 * (s : ℝ) ≤ ((b : ℝ) / (64 * (s : ℝ))) * (N : ℝ) ∧
    ((b : ℝ) / (64 * (s : ℝ))) * (N : ℝ) ≤
      Cup * (((n : ℝ) * Real.log (n : ℝ)) ^ ((q : ℝ)⁻¹)) := by
  intro e q Cup
  let M : ℝ := (n : ℝ) * Real.log (n : ℝ)
  let R : ℝ := M ^ ((q : ℝ)⁻¹)
  let Kd : ℝ := 61440000 * (q : ℝ) * (17 : ℝ) ^ e
  have hM_pos : 0 < M := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; positivity
  have hR_pow : R ^ q = M := Real.rpow_inv_natCast_pow hM_pos.le (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hKd : 0 < Kd := by positivity
  constructor
  · have hm1 : M / (Kd * (s : ℝ) ^ (e + 1)) ≤ ((b : ℝ) / (64 * (s : ℝ))) * (N : ℝ) := by
      calc M / (Kd * (s : ℝ) ^ (e + 1))
          = (Real.log (n : ℝ) / (16000 * (q : ℝ))) / (64 * (s : ℝ)) *
              ((n : ℝ) / (60 * (17 : ℝ) ^ e * (s : ℝ) ^ e)) := by
            dsimp only [M, Kd]
            rw [pow_succ]
            have h1 : (q : ℝ) ≠ 0 := hq_pos.ne'
            have h2 : (17 : ℝ) ^ e ≠ 0 := by positivity
            have h3 : (s : ℝ) ^ e ≠ 0 := by positivity
            have h4 : (s : ℝ) ≠ 0 := hs_pos.ne'
            field_simp [h1, h2, h3, h4]
            ring
        _ ≤ (b : ℝ) / (64 * (s : ℝ)) * (N : ℝ) :=
            mul_le_mul (div_le_div_of_nonneg_right hb_ge (by positivity)) hN_ge
              (by positivity) (by positivity)
    have hsq : (s : ℝ) ^ q ≤ c₁ ^ q * M := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le q
      rwa [mul_pow, hR_pow] at h
    have h400 : 400 * (s : ℝ) ≤ M / (Kd * (s : ℝ) ^ (e + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hpow_q : (s : ℝ) * (s : ℝ) ^ (e + 1) = (s : ℝ) ^ q := by
        rw [← pow_succ', show e + 1 + 1 = q by omega]
      calc 400 * (s : ℝ) * (Kd * (s : ℝ) ^ (e + 1))
          = 400 * Kd * ((s : ℝ) * (s : ℝ) ^ (e + 1)) := by ring
        _ = 400 * Kd * (s : ℝ) ^ q := by rw [hpow_q]
        _ ≤ 400 * Kd * (c₁ ^ q * M) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = M := by
            rw [hc₁_pow]
            dsimp only [Kd, q, e]
            have hd1 : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
            field_simp [hd1]
    exact h400.trans hm1
  · have hs_pow_ge : (c₁ / 2) ^ (e + 1) * R ^ (e + 1) ≤ (s : ℝ) ^ (e + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hs_ge (e + 1)
    have hM_div : M / R ^ (e + 1) = R := by
      have hR_eq : R ^ (e + 1) * R = M := by
        rw [← pow_succ, show e + 1 + 1 = q by omega, hR_pow]
      rw [div_eq_iff (by positivity)]
      exact ((mul_comm _ _).trans hR_eq).symm
    calc ((b : ℝ) / (64 * (s : ℝ))) * (N : ℝ)
        ≤ (Real.log (n : ℝ) / (8000 * (q : ℝ))) / (64 * (s : ℝ)) *
            ((n : ℝ) / (34 * (16 : ℝ) ^ e * (s : ℝ) ^ e)) :=
          mul_le_mul (div_le_div_of_nonneg_right hb_le (by positivity)) hN_le
            (Nat.cast_nonneg N) (by positivity)
      _ = M / (64 * 34 * 8000 * (q : ℝ) * (16 : ℝ) ^ e * (s : ℝ) ^ (e + 1)) := by
          dsimp only [M]
          rw [pow_succ]
          have h1 : (q : ℝ) ≠ 0 := hq_pos.ne'
          have h2 : (16 : ℝ) ^ e ≠ 0 := by positivity
          have h3 : (s : ℝ) ^ e ≠ 0 := by positivity
          have h4 : (s : ℝ) ≠ 0 := hs_pos.ne'
          field_simp [h1, h2, h3, h4]
      _ ≤ M / (64 * 34 * 8000 * (q : ℝ) * (16 : ℝ) ^ e * ((c₁ / 2) ^ (e + 1) * R ^ (e + 1))) :=
          div_le_div_of_nonneg_left hM_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hs_pow_ge (by positivity))
      _ = Cup * (M / R ^ (e + 1)) := by dsimp only [Cup]; ring
      _ = Cup * R := by rw [hM_div]

/-- **Stronger depth-`d` `AC⁰` lower bound (AND/OR-depth)** [LiZhong2026]: for every constant
depth `d ≥ 3`, there exists `c > 0` such that for all sufficiently large `n`, every unbounded fan-in
circuit of AND/OR-depth at most `d` (negations free) computing `goldreichTal n` has size at least
`2 ^ (c * (n * log n) ^ (1 / (d - 1)))`, beating Håstad's `2 ^ Ω(n ^ (1 / (d - 1)))` parity
barrier at every constant depth `d ≥ 3`. -/
theorem exists_two_rpow_le_size_goldreichTal_depthWith {d : ℕ} (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ C : Circuit Unbounded.signature n 1,
          C.depthWith Unbounded.andOrCost ≤ d →
          C.Computes Unbounded.interpretation (single (goldreichTal n)) →
          (2 : ℝ) ^ (c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ≤ (C.size : ℝ) := by
  let e : ℕ := d - 3
  let q : ℕ := d - 1
  have hq2 : 2 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  let Kd : ℝ := 61440000 * (q : ℝ) * (17 : ℝ) ^ e
  let c₁ : ℝ := (1 / (400 * Kd)) ^ ((q : ℝ)⁻¹)
  have hc₁ : 0 < c₁ := by positivity
  have hc₁_pow : c₁ ^ q = 1 / (400 * Kd) := Real.rpow_inv_natCast_pow (by positivity) (by omega)
  let Cup : ℝ := 1 / (64 * 34 * 8000 * (q : ℝ) * (16 : ℝ) ^ e * (c₁ / 2) ^ (e + 1))
  have hCup : 0 < Cup := by positivity
  have hCD : 0 < tailCD Cup := by positivity
  have hC_tr : 0 < tailCtr c₁ Cup := by positivity
  refine ⟨c₁ / 2, by positivity, ?_⟩
  have hev_log_b : ∀ᶠ n : ℕ in Filter.atTop, 16000 * (q : ℝ) ≤ Real.log (n : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨⌈Real.exp (16000 * (q : ℝ))⌉₊ + 1, fun n hn => ?_⟩
    have h1 : Real.exp (16000 * (q : ℝ)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
  filter_upwards [Filter.eventually_ge_atTop 10000, hev_log_b,
    eventually_mul_log_cube_le_rpow (C := 10000 * (17 : ℝ) ^ e * c₁ ^ (e + 1)) (β := (q : ℝ)⁻¹)
      (by positivity) (by positivity),
    eventually_mul_log_le_rpow (C := 20000 / c₁) (β := (q : ℝ)⁻¹) (by positivity) (by positivity),
    eventually_mul_log_cube_le_rpow (C := 32 * (9 * Cup) / tailCtr c₁ Cup)
      (β := (7 : ℝ) / (8 * (q : ℝ))) (by positivity) (by positivity),
    eventually_mul_log_le_rpow (C := 16000 / tailCtr c₁ Cup) (β := (2 : ℝ) / (q : ℝ))
      (by positivity) (by positivity),
    eventually_mul_log_le_rpow (C := 8 * tailCD Cup / (45 * c₁)) (β := (q : ℝ)⁻¹)
      (by positivity) (by positivity)]
    with n hn10k hlog_b hsw hlog_n hbadz ht_r hr_D0
  intro C hC_depth hC_comp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by cast_linarith
  let R : ℝ := ((n : ℝ) * Real.log (n : ℝ)) ^ ((q : ℝ)⁻¹)
  have hR_ge_n : (n : ℝ) ^ ((q : ℝ)⁻¹) ≤ R :=
    Real.rpow_le_rpow hn_pos.le (by nlinarith only [hn_pos, hlog_ge1]) (by positivity)
  have hc1R_log : 20000 * Real.log (n : ℝ) ≤ c₁ * R := by
    have h1 := mul_le_mul_of_nonneg_left (hlog_n.trans hR_ge_n) hc₁.le
    have h2 : c₁ * (20000 / c₁ * Real.log (n : ℝ)) = 20000 * Real.log (n : ℝ) := by
      field_simp [hc₁.ne']
    linarith only [h1, h2]
  have hc1R_20k : 20000 ≤ c₁ * R := by linarith only [hc1R_log, hlog_ge1]
  let b : ℕ := ⌊Real.log (n : ℝ) / (8000 * (q : ℝ))⌋₊
  have hb_le : (b : ℝ) ≤ Real.log (n : ℝ) / (8000 * (q : ℝ)) := Nat.floor_le (by positivity)
  have hb_ge : Real.log (n : ℝ) / (16000 * (q : ℝ)) ≤ (b : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.log (n : ℝ) / (8000 * (q : ℝ)))
    have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) / (16000 * (q : ℝ)) :=
      (one_le_div (by positivity)).2 hlog_b
    have h3 : Real.log (n : ℝ) / (8000 * (q : ℝ)) =
        2 * (Real.log (n : ℝ) / (16000 * (q : ℝ))) := by ring
    linarith only [h1, h2, h3]
  have hb1 : 1 ≤ b := Nat.le_floor (by rw [Nat.cast_one, one_le_div (by positivity)]; cast_linarith)
  let s : ℕ := ⌊c₁ * R⌋₊
  have hs_le : (s : ℝ) ≤ c₁ * R := Nat.floor_le (by positivity)
  have hs_ge : (c₁ / 2) * R ≤ (s : ℝ) := by
    have h1 := Nat.lt_floor_add_one (c₁ * R)
    linarith only [h1, hc1R_20k]
  have hs_ge_100 : 100 ≤ s := Nat.le_floor (by cast_linarith)
  have hlog_le_c1R : Real.log (n : ℝ) ≤ (c₁ / 4000) * R := by linarith only [hc1R_log, hlog_ge1]
  have hbs : b ≤ s := by
    have hb_le_log : (b : ℝ) ≤ Real.log (n : ℝ) :=
      hb_le.trans ((div_le_iff₀ (by positivity)).2 (by cast_nlinarith))
    have hposR : 0 ≤ c₁ * R := by positivity
    exact_mod_cast (show (b : ℝ) ≤ (s : ℝ) by linarith only [hb_le_log, hlog_le_c1R, hs_ge, hposR])
  obtain ⟨hN_cond, hN_ge, hN_le⟩ :=
    goldreichTal_switching_N_bounds hd hn10k hc₁ (by omega) hlog_ge1 hs_le hsw
  obtain ⟨hm_ge_400s, hm_le_Cup⟩ := goldreichTal_m_bounds hd (by omega) (by omega) hc₁
    (by linarith only [hlog_ge1]) hc₁_pow hb_ge hb_le hs_ge hs_le hN_ge hN_le
  obtain ⟨D₀, t, hD₀_ge1, ht1, hmD, hD₀_pow, ht4, htD, hbad_z, hcontra⟩ :=
    goldreichTal_tail_bounds hd hn10k hc₁ hCup
      hlog_b hbadz ht_r hr_D0 hb_le hbs hs_ge_100 hs_ge hlog_le_c1R hm_ge_400s hm_le_Cup
  have hsize := size_ge_of_computes_goldreichTal_params hd (by omega) (by omega) hb1 hbs hD₀_ge1 ht1
    hN_cond (by positivity) le_rfl (by cast_linarith) hmD hD₀_pow ht4 htD hbad_z hcontra
    hC_depth hC_comp
  have hcR_le : (c₁ / 2) * R ≤ ((s - 2 : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (c₁ * R)
    rw [Nat.cast_sub (by omega : 2 ≤ s)]
    cast_linarith
  have hpow_size : 2 ^ (s - 2) ≤ C.size := by
    have h1 : 4 * 2 ^ (s - 2) = 2 ^ s := by
      have : s = (s - 2) + 2 := by omega
      conv_rhs => rw [this, pow_add]
      ring
    omega
  calc (2 : ℝ) ^ ((c₁ / 2) * R)
      ≤ (2 : ℝ) ^ ((s - 2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hcR_le
    _ = ((2 ^ (s - 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (C.size : ℝ) := by exact_mod_cast hpow_size

/-- **Stronger depth-`d` `AC⁰` lower bound (depth counting negations)** [LiZhong2026]: for every
`d ≥ 3`, there exists `c > 0` such that eventually every unbounded fan-in circuit of depth at most
`d` computing `goldreichTal n` has size at least `2 ^ (c * (n * log n) ^ (1 / (d - 1)))`. -/
theorem exists_two_rpow_le_size_goldreichTal_depth {d : ℕ} (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ C : Circuit Unbounded.signature n 1,
          C.depth ≤ d →
          C.Computes Unbounded.interpretation (single (goldreichTal n)) →
          (2 : ℝ) ^ (c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)) ≤ (C.size : ℝ) := by
  obtain ⟨c, hc, hev⟩ := exists_two_rpow_le_size_goldreichTal_depthWith hd
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with n hn C hCd hCc
  exact hn C ((C.depthWith_le_depth Unbounded.andOrCost_le_one).trans hCd) hCc

/-- **Goldreich–Tal trilinear language is not in AC⁰.** -/
theorem goldreichTal_notMem_AC0 : Language.ofSlices goldreichTal ∉ AC0 := by
  intro hmem
  obtain ⟨d, size, hsize, hC⟩ := ConstDepth.mem_iff.1 hmem
  let d' : ℕ := max d 3
  obtain ⟨c, hc, hev⟩ :=
    exists_two_rpow_le_size_goldreichTal_depth (d := d') (le_max_right d 3)
  let K : ℕ := ⌈1 / c⌉₊ + 1
  have hKc : 1 ≤ c * (K : ℝ) := by
    have h1 : 1 / c ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈1 / c⌉₊)
    exact (div_le_iff₀ hc).1 h1 |>.trans_eq (mul_comm _ _)
  have hpoly : PolynomiallyBounded fun s : ℕ => size ((K * s) ^ (d' - 1)) :=
    hsize.comp (by fun_prop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨s, hlt, hs⟩ := (hpoly.eventually_lt_two_pow.and
    (Filter.eventually_ge_atTop (max N₀ 4))).exists
  let n : ℕ := (K * s) ^ (d' - 1)
  have hK1 : 1 ≤ K := by omega
  have hge_s : s ≤ n := by
    calc s = 1 * s := (one_mul s).symm
      _ ≤ K * s := Nat.mul_le_mul_right s hK1
      _ ≤ (K * s) ^ (d' - 1) := Nat.le_self_pow (by omega) _
  have hn_ge_N₀ : N₀ ≤ n := (le_max_left N₀ 4).trans (hs.trans hge_s)
  have hn_ge_4 : 4 ≤ n := (le_max_right N₀ 4).trans (hs.trans hge_s)
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  rw [Language.slice_ofSlices] at hCc
  have hlb := hN₀ n hn_ge_N₀ C (hCd.trans (le_max_left d 3)) hCc
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have := Real.exp_one_lt_d9
      cast_linarith
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he)
  have hexp : (s : ℝ) ≤ c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d' - 1 : ℕ) : ℝ)⁻¹) := by
    have hd'_ne : ((d' - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hbase : (n : ℝ) ^ (((d' - 1 : ℕ) : ℝ)⁻¹) = (K : ℝ) * (s : ℝ) := by
      dsimp only [n]
      rw [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hd'_ne, Real.rpow_one]
    have hmono : (n : ℝ) ^ (((d' - 1 : ℕ) : ℝ)⁻¹) ≤
        ((n : ℝ) * Real.log (n : ℝ)) ^ (((d' - 1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by nlinarith) (by positivity)
    calc (s : ℝ) = 1 * (s : ℝ) := (one_mul _).symm
      _ ≤ (c * (K : ℝ)) * (s : ℝ) := mul_le_mul_of_nonneg_right hKc (Nat.cast_nonneg s)
      _ = c * ((n : ℝ) ^ (((d' - 1 : ℕ) : ℝ)⁻¹)) := by rw [hbase]; ring
      _ ≤ c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d' - 1 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hmono hc.le
  have h2s_le : (2 : ℝ) ^ s ≤ (C.size : ℝ) := by
    calc (2 : ℝ) ^ s = (2 : ℝ) ^ (s : ℝ) := (Real.rpow_natCast 2 s).symm
      _ ≤ (2 : ℝ) ^ (c * ((n : ℝ) * Real.log (n : ℝ)) ^ (((d' - 1 : ℕ) : ℝ)⁻¹)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      _ ≤ (C.size : ℝ) := hlb
  have h2s_nat : 2 ^ s ≤ C.size := by exact_mod_cast h2s_le
  dsimp only [n] at hCs
  omega

end Cslib.Circuits.Boolean.AC0ShortPointList
