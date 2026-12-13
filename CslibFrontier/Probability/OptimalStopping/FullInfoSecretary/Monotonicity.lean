/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary.Core
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Take

/-!
# Monotonicity of the optimal full-information win probability

Proves `gmValue_zero_succ_le` (`gmValue (n + 1) 0 ≤ gmValue n 0` for `n ≥ 1`) and
`gmValue_zero_antitoneOn` via a minimum-deletion coupling that conditions on the coordinate
achieving the minimum draw and rescales the remaining `n` draws linearly onto `[0, 1)`.

## Main results

* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_succ_le`: step monotonicity
  `gmValue (n + 1) 0 ≤ gmValue n 0` for `1 ≤ n`.
* `Cslib.Probability.OptimalStopping.FullInfoSecretary.gmValue_zero_antitoneOn`: antitonicity of
  `n ↦ gmValue n 0` on `{n : ℕ | 1 ≤ n}`.
-/

public section

namespace Cslib.Probability.OptimalStopping.FullInfoSecretary

open MeasureTheory

/-- Restriction of Lebesgue measure to `[m, 1)` as a rescaled pushforward of `unitUniform`. -/
theorem volume_restrict_Ico_eq_map {m : ℝ} (hm : m < 1) :
    volume.restrict (Set.Ico m 1) =
      ENNReal.ofReal (1 - m) • Measure.map (fun t : ℝ => m + (1 - m) * t) unitUniform := by
  have hpos : 0 < 1 - m := sub_pos.mpr hm
  have haff : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  ext s hs
  rw [Measure.restrict_apply hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.map_apply haff hs, unitUniform, Measure.restrict_apply (haff hs)]
  have hpre : ((fun t : ℝ => m + (1 - m) * t) ⁻¹' s) ∩ Set.Ico 0 1 =
      ((1 - m) * ·) ⁻¹' ((m + ·) ⁻¹' (s ∩ Set.Ico m 1)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨ht, h0, h1⟩ => ⟨ht, by nlinarith, by nlinarith⟩,
      fun ⟨ht, h0, h1⟩ => ⟨ht, by nlinarith, by nlinarith⟩⟩
  rw [hpre, Real.volume_preimage_mul_left hpos.ne', measure_preimage_add,
    abs_of_pos (inv_pos.mpr hpos), ENNReal.ofReal_inv_of_pos hpos, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Product restriction of Lebesgue measure to `[m, 1)^n` as a rescaled pushforward of
`iidUniform n`. -/
theorem pi_restrict_Ico_eq_map (n : ℕ) {m : ℝ} (hm : m < 1) (S : Set (Fin n → ℝ))
    (hS : MeasurableSet S) :
    Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) S =
      ENNReal.ofReal (1 - m) ^ n *
        iidUniform n ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' S) := by
  have haff1 : Measurable (fun t : ℝ => m + (1 - m) * t) := by fun_prop
  have hmeas_aff : Measurable (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) :=
    measurable_pi_iff.mpr fun j => haff1.comp (measurable_pi_apply j)
  have hpi : Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) =
      ENNReal.ofReal (1 - m) ^ n •
        Measure.map (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) (iidUniform n) := by
    refine Measure.pi_eq fun s hs => ?_
    have hpre : (fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun j : Fin n => (fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j) := by
      ext y
      simp
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hmeas_aff (MeasurableSet.univ_pi hs), hpre, iidUniform, Measure.pi_pi]
    have h1 (j : Fin n) : volume.restrict (Set.Ico m 1) (s j) =
        ENNReal.ofReal (1 - m) * unitUniform ((fun t : ℝ => m + (1 - m) * t) ⁻¹' (s j)) := by
      rw [volume_restrict_Ico_eq_map hm, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply haff1 (hs j)]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpi, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply hmeas_aff hS]

private theorem list_ofFn_insertNth {α : Type*} :
    ∀ {n : ℕ} (k : Fin (n + 1)) (m : α) (z : Fin n → α),
      List.ofFn (Fin.insertNth k m z) =
        (List.ofFn z).take k.val ++ m :: (List.ofFn z).drop k.val
  | 0, k, m, z => by
      fin_cases k
      simp [List.ofFn_succ]
  | n + 1, k, m, z => by
      refine Fin.cases ?_ (fun k => ?_) k
      · simp [List.ofFn_succ]
      · conv_lhs => rw [← Fin.cons_self_tail z, Fin.insertNth_succ_cons]
        rw [List.ofFn_succ (f := Fin.cons _ _), List.ofFn_succ (f := z), Fin.cons_zero,
          Fin.val_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
        simp only [Fin.cons_succ]
        exact congrArg (z 0 :: ·) (list_ofFn_insertNth k m (Fin.tail z))

/-- Deterministic `n`-item rule obtained by injecting a fixed value `m` at position `k : Fin (n+1)`
and rescaling all observed values via `u ↦ m + (1 - m) * u`. -/
private def injectRule {n : ℕ} (stop : List ℝ → Bool) (k : Fin (n + 1)) (m : ℝ) : List ℝ → Bool :=
  fun h =>
    let h' := h.map fun u => m + (1 - m) * u
    if h.length ≤ k.val then
      stop h'
    else
      let d := h.length - k.val
      !(stop (m :: h'.drop d)) && stop (h'.take d ++ m :: h'.drop d)

private theorem injectRule_reverse_eq_of_lt {n r : ℕ} (stop : List ℝ → Bool)
    (k : Fin (n + 1)) (m : ℝ) (hk : k.val < r) (v : Fin r → ℝ) :
    injectRule stop k m (List.ofFn v).reverse =
      (!(stop (List.ofFn (Fin.snoc
          (fun i : Fin k.val => m + (1 - m) * v ⟨i.val, lt_trans i.isLt hk⟩) m)).reverse) &&
        stop (List.ofFn (Fin.insertNth ⟨k.val, Nat.lt_succ_of_lt hk⟩ m
          (fun i => m + (1 - m) * v i))).reverse) := by
  let f : ℝ → ℝ := fun u => m + (1 - m) * u
  have hdrop : ((List.ofFn v).reverse.map f).drop (r - k.val) =
      ((List.ofFn (f ∘ v)).take k.val).reverse := by
    simpa only [List.length_ofFn, List.map_reverse, List.map_ofFn] using
      (List.reverse_take (l := List.ofFn (f ∘ v)) (i := k.val)).symm
  have htake : ((List.ofFn v).reverse.map f).take (r - k.val) =
      ((List.ofFn (f ∘ v)).drop k.val).reverse := by
    simpa only [List.length_ofFn, List.map_reverse, List.map_ofFn] using
      (List.reverse_drop (l := List.ofFn (f ∘ v)) (i := k.val)).symm
  have h1 : m :: ((List.ofFn v).reverse.map f).drop (r - k.val) =
      (List.ofFn (Fin.snoc
        (fun i : Fin k.val => f (v ⟨i.val, lt_trans i.isLt hk⟩)) m)).reverse := by
    rw [hdrop, ← List.reverse_concat, ← Fin.ofFn_take_eq_take_ofFn hk.le, List.ofFn_succ']
    simp only [Fin.snoc_last, Fin.snoc_castSucc, List.concat_eq_append]
    rfl
  have h2 : ((List.ofFn v).reverse.map f).take (r - k.val) ++
        m :: ((List.ofFn v).reverse.map f).drop (r - k.val) =
      (List.ofFn (Fin.insertNth ⟨k.val, Nat.lt_succ_of_lt hk⟩ m (f ∘ v))).reverse := by
    rw [htake, hdrop, list_ofFn_insertNth, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append]
  simp only [injectRule, List.length_reverse, List.length_ofFn, not_le.mpr hk, ↓reduceIte]
  change (!(stop (m :: ((List.ofFn v).reverse.map f).drop (r - k.val))) &&
      stop (((List.ofFn v).reverse.map f).take (r - k.val) ++
        m :: ((List.ofFn v).reverse.map f).drop (r - k.val))) = _
  rw [h2, h1]
  rfl

/-- Measurability preservation for `injectRule`. -/
private theorem measurableRule_injectRule {n : ℕ} {stop : List ℝ → Bool}
    (hmeas : MeasurableRule stop (n + 1)) (k : Fin (n + 1)) (m : ℝ) :
    MeasurableRule (injectRule stop k m) n := by
  intro j
  let f : ℝ → ℝ := fun t => m + (1 - m) * t
  have hf : Measurable f := by fun_prop
  have hfv : Measurable fun (v : Fin (j.val + 1) → ℝ) (i : Fin (j.val + 1)) => f (v i) :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  by_cases hjk : j.val + 1 ≤ k.val
  · have hrew : (fun v : Fin (j.val + 1) → ℝ => injectRule stop k m (List.ofFn v).reverse) =
        (fun u : Fin (j.val + 1) → ℝ => stop (List.ofFn u).reverse) ∘ (fun v i => f (v i)) := by
      funext v
      simp only [injectRule, Function.comp_apply, List.length_reverse, List.length_ofFn, hjk,
        ↓reduceIte, List.map_reverse, List.map_ofFn]
      rfl
    rw [hrew]
    exact (hmeas ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).comp hfv
  · push Not at hjk
    let g1 : (Fin (j.val + 1) → ℝ) → (Fin (k.val + 1) → ℝ) := fun v =>
      Fin.snoc (fun i : Fin k.val => f (v ⟨i.val, lt_trans i.isLt hjk⟩)) m
    let k' : Fin (j.val + 2) := ⟨k.val, Nat.lt_succ_of_lt hjk⟩
    let g2 : (Fin (j.val + 1) → ℝ) → (Fin (j.val + 2) → ℝ) := fun v =>
      Fin.insertNth k' m (fun i => f (v i))
    have hg1 : Measurable g1 :=
      measurable_pi_iff.mpr fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [g1, Fin.snoc_last] using measurable_const
        · have heq : (fun v : Fin (j.val + 1) → ℝ => g1 v i.castSucc) =
              f ∘ fun v => v ⟨i.val, lt_trans i.isLt hjk⟩ := by
            funext v
            simp [g1, Fin.snoc_castSucc]
          rw [heq]
          exact hf.comp (measurable_pi_apply _)
    have hg2 : Measurable g2 :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j.val + 2) => ℝ) k').symm.measurable.comp
        (measurable_const.prodMk hfv)
    have hrew : (fun v : Fin (j.val + 1) → ℝ => injectRule stop k m (List.ofFn v).reverse) =
        (fun p : Bool × Bool => !p.1 && p.2) ∘ fun v =>
          (stop (List.ofFn (g1 v)).reverse, stop (List.ofFn (g2 v)).reverse) := by
      funext v
      exact injectRule_reverse_eq_of_lt stop k m hjk v
    rw [hrew]
    exact (Measurable.of_discrete (f := fun p : Bool × Bool => !p.1 && p.2)).comp
      (((hmeas k).comp hg1).prodMk ((hmeas ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).comp hg2))

/-- History-evaluation correspondence between `injectRule stop k m` and `stop` after inserting `m`
at position `k`. -/
private theorem injectRule_history_eval {n : ℕ} (stop : List ℝ → Bool)
    (k : Fin (n + 1)) (m : ℝ) {i : Fin n} (y : Fin n → ℝ)
    (hsi1 : ∀ j' < (k.succAbove i).val,
      stop ((List.ofFn (Fin.insertNth k m fun l => m + (1 - m) * y l)).take (j' + 1)).reverse =
        false)
    {j : ℕ} (hjn : j < n) (hj_le : j ≤ i.val) :
    injectRule stop k m ((List.ofFn y).take (j + 1)).reverse =
      stop ((List.ofFn (Fin.insertNth k m fun l => m + (1 - m) * y l)).take
        ((k.succAbove ⟨j, hjn⟩).val + 1)).reverse := by
  let f : ℝ → ℝ := fun u => m + (1 - m) * u
  let z : Fin n → ℝ := fun l => f (y l)
  let x : Fin (n + 1) → ℝ := Fin.insertNth k m z
  let v : Fin (j + 1) → ℝ := fun a => y ⟨a.val, by omega⟩
  have htake_y : (List.ofFn y).take (j + 1) = List.ofFn v :=
    (Fin.ofFn_take_eq_take_ofFn (by omega : j + 1 ≤ n) y).symm
  have hx_list : List.ofFn x = (List.ofFn z).take k.val ++ m :: (List.ofFn z).drop k.val :=
    list_ofFn_insertNth k m z
  by_cases hjk : j < k.val
  · have hsucc_val : (k.succAbove ⟨j, hjn⟩).val = j := by
      simp [Fin.succAbove, Fin.lt_def, hjk]
    simp only [injectRule, List.length_reverse, List.length_take, List.length_ofFn,
      min_eq_left (by omega : j + 1 ≤ n), show j + 1 ≤ k.val by omega, ↓reduceIte, hsucc_val]
    have hmap_take : ((List.ofFn y).take (j + 1)).map f = (List.ofFn z).take (j + 1) := by
      rw [List.map_take, List.map_ofFn]
      rfl
    rw [show (((List.ofFn y).take (j + 1)).reverse.map f) = ((List.ofFn x).take (j + 1)).reverse by
      rw [List.map_reverse, hmap_take, hx_list,
        List.take_append_of_le_length (by simp only [List.length_take, List.length_ofFn]; omega),
        List.take_take, min_eq_left (by omega)]]
  · push Not at hjk
    have hk_lt : k.val < j + 1 := by omega
    have hsucc_val : (k.succAbove ⟨j, hjn⟩).val = j + 1 := by
      simp [Fin.succAbove, Fin.lt_def, not_lt.mpr hjk]
    have hk_lt_p : k.val < (k.succAbove i).val := by
      have hv : (k.succAbove i).val = i.val + 1 := by
        simp [Fin.succAbove, Fin.lt_def, show ¬ (i.val < k.val) by omega]
      omega
    have hlen_tk : ((List.ofFn z).take k.val).length = k.val := by
      simp [Nat.le_of_lt_succ k.isLt]
    have hfz_k : List.ofFn (fun a : Fin k.val => f (v ⟨a.val, lt_trans a.isLt hk_lt⟩)) =
        (List.ofFn z).take k.val :=
      Fin.ofFn_take_eq_take_ofFn (Nat.le_of_lt_succ k.isLt) z
    have h1 : List.ofFn (Fin.snoc
          (fun a : Fin k.val => f (v ⟨a.val, lt_trans a.isLt hk_lt⟩)) m) =
        (List.ofFn x).take (k.val + 1) := by
      rw [List.ofFn_succ']
      simp only [Fin.snoc_last, Fin.snoc_castSucc, List.concat_eq_append]
      rw [hfz_k, hx_list, List.take_append, hlen_tk, Nat.add_sub_cancel_left, List.take_take,
        min_eq_right (Nat.le_succ k.val), List.take_succ_cons, List.take_zero]
    have h2 : List.ofFn (Fin.insertNth ⟨k.val, Nat.lt_succ_of_lt hk_lt⟩ m (fun a => f (v a))) =
        (List.ofFn x).take (j + 2) := by
      have hfz : List.ofFn (fun a => f (v a)) = (List.ofFn z).take (j + 1) :=
        Fin.ofFn_take_eq_take_ofFn (show j + 1 ≤ n by omega) z
      rw [list_ofFn_insertNth, hfz, List.take_take, min_eq_left hk_lt.le, List.drop_take,
        hx_list, List.take_append, hlen_tk, List.take_take, min_eq_right (by omega),
        show j + 2 - k.val = (j + 1 - k.val) + 1 by omega, List.take_succ_cons]
    rw [htake_y, injectRule_reverse_eq_of_lt stop k m hk_lt v, h1, h2, hsi1 k.val hk_lt_p,
      hsucc_val]
    rfl

/-- Every winning realization for the injected rule induces a win for `injectRule stop k m`. -/
private theorem wins_injectRule_of_wins {n : ℕ} (hn : 1 ≤ n) (stop : List ℝ → Bool)
    (k : Fin (n + 1)) {m : ℝ} (hm : m < 1) {y : Fin n → ℝ} (hy_pos : ∀ j : Fin n, 0 < y j)
    (hw : Wins stop (Fin.insertNth k m fun j => m + (1 - m) * y j)) :
    Wins (injectRule stop k m) y := by
  let f : ℝ → ℝ := fun u => m + (1 - m) * u
  set x : Fin (n + 1) → ℝ := Fin.insertNth k m fun j => f (y j)
  obtain ⟨p, hstop_p, hmax_p⟩ := hw
  have hp_ne : p ≠ k := fun hpk => by
    have hle := hpk ▸ hmax_p (k.succAbove ⟨0, hn⟩)
    simp only [x, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, f] at hle
    nlinarith [hy_pos ⟨0, hn⟩]
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp_ne
  have hsi := (stopIndex_eq_some_iff stop (k.succAbove i).val [] (List.ofFn x)
    (by simp [(k.succAbove i).isLt])).mp hstop_p
  simp only [List.append_nil] at hsi
  refine ⟨i, ?_, fun j => ?_⟩
  · rw [stopIndex_eq_some_iff (injectRule stop k m) i.val [] (List.ofFn y) (by simp)]
    simp only [List.append_nil]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [injectRule_history_eval stop k m y hsi.1 (lt_trans hj i.isLt) hj.le]
      exact hsi.1 _ (Fin.strictMono_succAbove k hj)
    · rw [injectRule_history_eval stop k m y hsi.1 i.isLt le_rfl]
      exact hsi.2
  · have hle := hmax_p (k.succAbove j)
    simp only [x, Fin.insertNth_apply_succAbove, f] at hle
    nlinarith

/-- Almost every sample from `iidUniform m` has all coordinates in `(0, 1)`. -/
theorem ae_mem_Ioo_iidUniform (m : ℕ) :
    ∀ᵐ x ∂iidUniform m, ∀ j : Fin m, x j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hcompl : iidUniform m (Set.univ.pi fun _ : Fin m => Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
      iidUniform, Measure.pi_pi]
    simp [unitUniform, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ico_self, Real.volume_Ioo]
  exact ae_iff.mpr (by simpa only [Set.compl_def, Set.mem_univ_pi] using hcompl)

/-- Two distinct coordinates under `iidUniform (n + 1)` are equal with probability `0`. -/
theorem iidUniform_eq_zero_of_ne {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j) :
    iidUniform (n + 1) {x : Fin (n + 1) → ℝ | x i = x j} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  rw [iidUniform_succ_eq_prod i, Measure.prod_apply_symm (e.symm.measurable
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)))]
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  refine (lintegral_congr (g := fun _ => 0) fun y => ?_).trans (by simp)
  have hpre : (fun t => (t, y)) ⁻¹' (e.symm ⁻¹' {x | x i = x (i.succAbove j')}) = {y j'} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [hpre, unitUniform, Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

/-- Region of `[0, 1)^{n + 1}` where coordinate `k` is the strict minimum. -/
private def minPiece (n : ℕ) (k : Fin (n + 1)) : Set (Fin (n + 1) → ℝ) :=
  {x | (∀ j, x j ∈ Set.Ico (0 : ℝ) 1) ∧ ∀ j, j ≠ k → x k < x j}

private theorem measurableSet_minPiece (n : ℕ) (k : Fin (n + 1)) :
    MeasurableSet (minPiece n k) := by
  rw [show minPiece n k =
      (⋂ j : Fin (n + 1), (fun x : Fin (n + 1) → ℝ => x j) ⁻¹' Set.Ico 0 1) ∩
        ⋂ j : {j : Fin (n + 1) // j ≠ k}, {x : Fin (n + 1) → ℝ | x k < x j.val} by
    ext x
    simp [minPiece, Subtype.forall]]
  exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ico).inter
    (MeasurableSet.iInter fun j =>
      measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j.val))

/-- On the `k`-th minimum piece `minPiece n k`, a measurable rule wins with probability at most
`(1 / (n + 1)) * gmValue n 0`. -/
private theorem iidUniform_win_inter_minPiece_le {n : ℕ} (hn : 1 ≤ n) {stop : List ℝ → Bool}
    (hmeas : MeasurableRule stop (n + 1)) (k : Fin (n + 1)) :
    iidUniform (n + 1) ({x | Wins stop x} ∩ minPiece n k) ≤
      ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * ENNReal.ofReal (gmValue n 0) := by
  let W : Set (Fin (n + 1) → ℝ) := {x | Wins stop x}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have hWm : MeasurableSet W := by
    simpa [W, winsFrom_nil_iff] using measurableSet_winsFrom (measurableRuleFrom_nil hmeas)
  rw [iidUniform_succ_eq_prod k,
    Measure.prod_apply (e.symm.measurable (hWm.inter (measurableSet_minPiece n k)))]
  have hslice : (fun m : ℝ => iidUniform n (Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ minPiece n k))))
      ≤ᵐ[unitUniform] fun m => ENNReal.ofReal (1 - m) ^ n * ENNReal.ofReal (gmValue n 0) := by
    rw [unitUniform]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with m hm
    have hpre_sub : Prod.mk m ⁻¹' (e.symm ⁻¹' (W ∩ minPiece n k)) ⊆
        {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} ∩
          Set.univ.pi fun _ : Fin n => Set.Ico m 1 := fun z ⟨hzW, hzE⟩ =>
      ⟨by simpa [e, W] using hzW, fun j _ =>
        ⟨by simpa [e] using (hzE.2 (k.succAbove j) (Fin.succAbove_ne k j)).le,
          by simpa [e] using (hzE.1 (k.succAbove j)).2⟩⟩
    have hS_meas : MeasurableSet {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)} :=
      (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hWm
    have hpi_eq : Measure.pi (fun _ : Fin n => volume.restrict (Set.Ico m 1)) =
        (iidUniform n).restrict (Set.univ.pi fun _ : Fin n => Set.Ico m 1) := by
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib,
        iidUniform, Measure.pi_pi]
      refine Finset.prod_congr rfl fun j _ => by
        rw [unitUniform, Measure.restrict_apply ((hs j).inter measurableSet_Ico),
          Measure.restrict_apply (hs j), Set.inter_assoc,
          Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left hm.1)]
    refine (measure_mono hpre_sub).trans ?_
    rw [← Measure.restrict_apply hS_meas, ← hpi_eq, pi_restrict_Ico_eq_map n hm.2 _ hS_meas]
    gcongr
    have hae_inj : ((fun (y : Fin n → ℝ) (j : Fin n) => m + (1 - m) * y j) ⁻¹'
          {z : Fin n → ℝ | Wins stop (Fin.insertNth k m z)}) ≤ᵐ[iidUniform n]
        ({y : Fin n → ℝ | Wins (injectRule stop k m) y} : Set _) := by
      filter_upwards [ae_mem_Ioo_iidUniform n] with y hy hyw
      exact wins_injectRule_of_wins hn stop k hm.2 (fun j => (hy j).1) hyw
    refine (measure_mono_ae hae_inj).trans ?_
    simpa [winsFrom_nil_iff] using iidUniform_winsFrom_le (injectRule stop k m) n [] (by simp)
      (measurableRuleFrom_nil (measurableRule_injectRule hmeas k m))
  refine (lintegral_mono_ae hslice).trans_eq ?_
  rw [lintegral_mul_const _ (by measurability)]
  congr 1
  rw [unitUniform, setLIntegral_congr Ioo_ae_eq_Ico.symm,
    setLIntegral_congr_fun (g := fun m => ENNReal.ofReal ((1 - m) ^ n)) measurableSet_Ioo
      fun m hm => (ENNReal.ofReal_pow (by linarith [hm.2]) n).symm,
    ← ofReal_intervalIntegral_eq_lintegral zero_le_one
      ((by fun_prop : Continuous fun m : ℝ => (1 - m) ^ n).intervalIntegrable 0 1)
      (fun y hy => pow_nonneg (by linarith [hy.2]) n),
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ n) 1]
  norm_num only
  rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  push_cast
  rfl

/-- **Monotonicity of optimal full-information win probability** via minimum-deletion coupling:
for every `n ≥ 1`, `gmValue (n + 1) 0 ≤ gmValue n 0`. -/
theorem gmValue_zero_succ_le {n : ℕ} (hn : 1 ≤ n) : gmValue (n + 1) 0 ≤ gmValue n 0 := by
  rw [← winProb_gmThresholdRule (n + 1)]
  set stop := gmThresholdRule (n + 1)
  have hmeas : MeasurableRule stop (n + 1) := measurableRule_gmThresholdRule (n + 1)
  set W : Set (Fin (n + 1) → ℝ) := {x | Wins stop x}
  have hties : ∀ᵐ x ∂iidUniform (n + 1), ∀ i j : Fin (n + 1), i ≠ j → x i ≠ x j := by
    simp_rw [ae_all_iff]
    exact fun i j hij => ae_iff.mpr (by simpa only [not_not] using iidUniform_eq_zero_of_ne i j hij)
  have hae_sub : (W : Set _) ≤ᵐ[iidUniform (n + 1)]
      (⋃ k : Fin (n + 1), W ∩ minPiece n k : Set _) := by
    filter_upwards [ae_mem_Ioo_iidUniform (n + 1), hties] with x hx_oo hx_ne hxW
    obtain ⟨k, -, hmin⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    exact Set.mem_iUnion.mpr ⟨k, hxW, fun j => Set.Ioo_subset_Ico_self (hx_oo j),
      fun j hjk => lt_of_le_of_ne (hmin j (Finset.mem_univ j)) (hx_ne k j hjk.symm)⟩
  have hcover : iidUniform (n + 1) W ≤ ∑ k : Fin (n + 1), iidUniform (n + 1) (W ∩ minPiece n k) :=
    (measure_mono_ae hae_sub).trans (measure_iUnion_fintype_le _ _)
  have htotal : iidUniform (n + 1) W ≤ ENNReal.ofReal (gmValue n 0) :=
    (hcover.trans (Finset.sum_le_sum fun k _ =>
        iidUniform_win_inter_minPiece_le hn hmeas k)).trans_eq <| by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg (n + 1)),
        mul_one_div_cancel (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), ENNReal.ofReal_one, one_mul]
  have hnn : 0 ≤ gmValue n 0 := gmValue_nonneg n ⟨le_rfl, zero_le_one⟩
  unfold winProb
  ennreal_to_real at htotal
  exact htotal

/-- The optimal win probability `gmValue n 0` is antitone on `n ≥ 1`. -/
theorem gmValue_zero_antitoneOn : AntitoneOn (fun n : ℕ => gmValue n 0) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  induction hab with
  | refl => exact le_rfl
  | @step m hle ih =>
      exact (gmValue_zero_succ_le (le_trans ha1 hle)).trans (ih (le_trans ha1 hle))

end Cslib.Probability.OptimalStopping.FullInfoSecretary
