/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import Mathlib.Tactic.Positivity

/-!
# Internal Bit-Fixing Reprogramming and Hit-Probability Helpers for Salted `EwH`

Proof-internal helpers supporting `CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.BFROM`
(not re-exported by the public umbrella `SaltedDetPKE.lean`).
-/

namespace Cslib.Crypto.AIROM.SaltedDetPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

/-! ### Multi-Point Bit-Fixing Reprogramming -/

/-- Overwrite a function `H : D -> R` at the coordinates `xs 0, ..., xs (q - 1)` with `rs`. -/
public def updateMany {D R : Type} [DecidableEq D] :
    ∀ {q : ℕ}, (D → R) → (Fin q → D) → (Fin q → R) → D → R
  | 0, H, _, _ => H
  | _ + 1, H, xs, rs =>
    Function.update (updateMany H (fun i => xs i.succ) (fun i => rs i.succ)) (xs 0) (rs 0)

/-- Evaluating `updateMany` at `xs i` returns `rs i` when `xs` is injective. -/
public theorem updateMany_apply_self {D R : Type} [DecidableEq D] :
    ∀ {q : ℕ} (H : D → R) {xs : Fin q → D} (_ : Function.Injective xs) (rs : Fin q → R)
      (i : Fin q), updateMany H xs rs (xs i) = rs i
  | 0, _, _, _, _, i => i.elim0
  | _ + 1, H, xs, hxs, rs, i => by
    cases i using Fin.cases with
    | zero => simp [updateMany]
    | succ j =>
      have hne : xs j.succ ≠ xs 0 := fun h => Fin.succ_ne_zero j (hxs h)
      have hxs' : Function.Injective (fun k : Fin _ => xs k.succ) :=
        fun _ _ h => Fin.succ_injective _ (hxs h)
      simpa [updateMany, hne] using updateMany_apply_self H hxs' (fun k => rs k.succ) j

/-- Evaluating `updateMany` outside the range of `xs` leaves `H` unchanged. -/
public theorem updateMany_apply_of_ne {D R : Type} [DecidableEq D] :
    ∀ {q : ℕ} (H : D → R) (xs : Fin q → D) (rs : Fin q → R) {x : D} (_ : ∀ i, x ≠ xs i),
      updateMany H xs rs x = H x
  | 0, _, _, _, _, _ => rfl
  | _ + 1, H, xs, rs, x, hx => by
    simp only [updateMany, Function.update_of_ne (hx 0)]
    exact updateMany_apply_of_ne H _ _ fun i => hx i.succ

private theorem uniformOfFintype_fin_succ {R : Type} [Fintype R] [Nonempty R] (q : ℕ) :
    PMF.uniformOfFintype (Fin (q + 1) → R) =
      (PMF.uniformOfFintype R).bind fun r0 =>
        (PMF.uniformOfFintype (Fin q → R)).map fun rs => Fin.cons r0 rs := by
  classical
  ext f
  simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  have hcard : Fintype.card (Fin (q + 1) → R) = Fintype.card R * Fintype.card (Fin q → R) := by
    simp [pow_succ']
  have hsum :
      ∑ r0 : R, (Fintype.card R : ℝ≥0∞)⁻¹ *
          ∑ rs : Fin q → R, (if f = Fin.cons r0 rs then (Fintype.card (Fin q → R) : ℝ≥0∞)⁻¹
            else 0) =
        (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card (Fin q → R) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_eq_single (f 0)]
    · rw [Finset.sum_eq_single (Fin.tail f)]
      · simp [Fin.cons_self_tail]
      · intro rs _ hne
        exact ite_eq_right fun h => hne (by simpa [Fin.tail_cons] using congrArg Fin.tail h.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro r0 _ hne
      have hz : ∑ rs : Fin q → R,
          (if f = Fin.cons r0 rs then (Fintype.card (Fin q → R) : ℝ≥0∞)⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun rs _ =>
          ite_eq_right fun h => hne (by simpa using congrFun h.symm 0)
      rw [hz, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hsum, hcard, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

/-- Overwriting `q` coordinates disjoint from `O.fixed` with fresh uniform draws preserves
`O.toPMF`. -/
public theorem toPMF_bind_updateMany_uniform {D R : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle D R P) :
    ∀ {q : ℕ} (xs : Fin q → D) (_ : ∀ i, xs i ∉ O.fixed),
      (O.toPMF.bind fun H => (PMF.uniformOfFintype (Fin q → R)).map fun rs =>
        updateMany H xs rs) = O.toPMF
  | 0, _, _ => by
    simp only [updateMany, PMF.map, Function.comp_def, PMF.bind_const, PMF.bind_pure]
  | q + 1, xs, hfree => by
    rw [uniformOfFintype_fin_succ]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have hcomm :
        (O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun r0 =>
          (PMF.uniformOfFintype (Fin q → R)).map fun rs =>
            Function.update (updateMany H (fun i => xs i.succ) rs) (xs 0) r0) =
        (PMF.uniformOfFintype R).bind fun r0 =>
          (O.toPMF.bind fun H => (PMF.uniformOfFintype (Fin q → R)).map fun rs =>
            updateMany H (fun i => xs i.succ) rs).map fun H' =>
            Function.update H' (xs 0) r0 := by
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun r0 => ?_)
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    calc (O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun r0 =>
          (PMF.uniformOfFintype (Fin q → R)).map fun rs =>
            Function.update (updateMany H (fun i => xs i.succ) rs) (xs 0) r0)
        = (PMF.uniformOfFintype R).bind fun r0 =>
            (O.toPMF.bind fun H => (PMF.uniformOfFintype (Fin q → R)).map fun rs =>
              updateMany H (fun i => xs i.succ) rs).map fun H' =>
              Function.update H' (xs 0) r0 := hcomm
      _ = (PMF.uniformOfFintype R).bind fun r0 =>
            O.toPMF.map fun H' => Function.update H' (xs 0) r0 := by
          rw [toPMF_bind_updateMany_uniform O (fun i => xs i.succ) (fun i => hfree i.succ)]
      _ = O.toPMF := by
          simpa only [PMF.map, Function.comp_def] using
            (PMF.bind_comm (PMF.uniformOfFintype R) O.toPMF
              (fun r0 H' => PMF.pure (Function.update H' (xs 0) r0))).trans
              (O.toPMF_bind_update_uniform (hfree 0))

/-! ### Fixed-Slice and Query-Hit Probability Helpers -/

section Helpers

variable {Salt PK M R : Type} {q P T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK]
  [Fintype M] [DecidableEq M]
  [Fintype R] [Nonempty R]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]
  [DecidableEq M] [Fintype R] [Nonempty R] in
private theorem sum_coord_fiber (msgSamp : ProbComp (Fin q → M)) (i : Fin q) (f : M → ℝ) :
    ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal * f (ms i) =
      ∑ m : M, (((ProbComp.eval msgSamp).map (fun ms => ms i)) m).toReal * f m := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ms : Fin q → M => ms i)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hmap : (((ProbComp.eval msgSamp).map (fun ms => ms i)) m).toReal =
      ∑ ms ∈ Finset.univ.filter (fun ms : Fin q → M => ms i = m),
        (ProbComp.eval msgSamp ms).toReal := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => by
      split_ifs <;> simp [PMF.apply_ne_top]]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun ms _ => by
      by_cases h : ms i = m
      · simp [h]
      · simp [h, Ne.symm h]
  rw [hmap, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ms hms => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hms
    rw [hms]

omit [Nonempty Salt] [Fintype PK] [Fintype R] [Nonempty R] in
private theorem card_fixed_slice_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P) (pk : PK) :
    ∑ a : Salt, ∑ m : M, (if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0) ≤ (P : ℝ) := by
  let s := (O.fixed.filter fun (_, pk', _) => pk' = pk).image fun (a', _, m') => (a', m')
  have heq :
      ∑ a : Salt, ∑ m : M, (if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0) = (s.card : ℝ) := by
    rw [← Fintype.sum_prod_type',
      show (s.card : ℝ) = ∑ p : Salt × M, if p ∈ s then (1 : ℝ) else 0 by simp]
    refine Finset.sum_congr rfl fun ⟨a, m⟩ _ => ?_
    have hm : (a, pk, m) ∈ O.fixed ↔ (a, m) ∈ s := by simp [s]
    simp [hm]
  rw [heq]
  exact_mod_cast Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans O.card_le)

omit [Fintype PK] [Fintype R] [Nonempty R] in
/-- Union bound on the probability that a random salt and message tuple hit `O.fixed`. -/
public theorem fixed_hit_mass_le
    (O : BitFixingOracle (EwHDomain Salt PK M) R P) (pk : PK)
    (msgSamp : ProbComp (Fin q → M)) {mu : ℝ} (hmax : HasMaxMarginalProb msgSamp mu) :
    (∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
      ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
        (if ∃ i : Fin q, (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0)) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) := by
  have hcoord (i : Fin q) :
      (∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
        ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
          (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0)) ≤
        (P : ℝ) * mu / (Fintype.card Salt : ℝ) := by
    have hinner (a : Salt) :
        (∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0)) ≤
          mu * ∑ m : M, (if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0) := by
      rw [sum_coord_fiber msgSamp i fun m => if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_right (hmax i m) (by split_ifs <;> norm_num)
    have hstep1 :
        ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0) ≤
        (Fintype.card Salt : ℝ)⁻¹ *
          (mu * ∑ a : Salt, ∑ m : M, (if (a, pk, m) ∈ O.fixed then (1 : ℝ) else 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hinner a) (by positivity)
    have hmu_nn : 0 ≤ mu :=
      ENNReal.toReal_nonneg.trans (hmax i (Classical.choice (by
        obtain ⟨ms, _⟩ := (ProbComp.eval msgSamp).support_nonempty
        exact ⟨ms i⟩)))
    refine hstep1.trans ?_
    have hcard := mul_le_mul_of_nonneg_left (card_fixed_slice_le O pk) hmu_nn
    exact (mul_le_mul_of_nonneg_left hcard (by positivity)).trans_eq (by ring)
  calc _ ≤ ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            ∑ i : Fin q, (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
          (by positivity)
        split_ifs with h
        · obtain ⟨i, hi⟩ := h
          calc (1 : ℝ) = if (a, pk, ms i) ∈ O.fixed then 1 else 0 := by simp [hi]
            _ ≤ ∑ j : Fin q, if (a, pk, ms j) ∈ O.fixed then (1 : ℝ) else 0 :=
                Finset.single_le_sum (f := fun j : Fin q =>
                  if (a, pk, ms j) ∈ O.fixed then (1 : ℝ) else 0)
                  (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = ∑ i : Fin q, ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ *
          ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
            (if (a, pk, ms i) ∈ O.fixed then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]
        conv_lhs =>
          arg 2
          ext a
          rw [Finset.sum_comm]
        exact Finset.sum_comm
    _ ≤ ∑ _i : Fin q, (P : ℝ) * mu / (Fintype.card Salt : ℝ) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype PK] [DecidableEq PK]
  [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] in
/-- Express `predHitProb` as the probability that the latch flag equals `true`. -/
public theorem predHitProb_eq_map_snd
    (H : EwHDomain Salt PK M → R) (pred : EwHDomain Salt PK M → Bool)
    (prog : ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool) :
    predHitProb H pred prog =
      (((runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
        prog false).map Prod.snd) true).toReal := by
  rw [predHitProb, PMF.map_apply, PMF.toOuterMeasure_apply]
  congr 1
  refine tsum_congr fun ⟨_, flag⟩ => ?_
  cases flag <;> simp

omit [Fintype Salt] [Nonempty Salt] [Fintype PK] [Fintype M] [Fintype R] [Nonempty R] in
private theorem predHitProb_exists_le_sum
    (H : EwHDomain Salt PK M → R) (a : Salt) (pk : PK) (ms : Fin q → M)
    (prog : ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool) :
    predHitProb H (fun x => decide (∃ i : Fin q, x = (a, pk, ms i))) prog ≤
      ∑ i : Fin q, predHitProb H (fun x => decide (x = (a, pk, ms i))) prog := by
  let O : EwHDomain Salt PK M → ProbComp R := fun x => pure (H x)
  let μ := ProbComp.eval (prog.runLog O)
  have hterm (pred : EwHDomain Salt PK M → Bool) :
      (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
        prog false).toOuterMeasure {x | x.2 = true} =
      ∑' z, μ z * if z.2.any (fun e => pred e.1) then 1 else 0 := by
    have hlog := runWith_latchHandler_eq_eval_runLog O (fun x _ => pred x) prog
    simp only [O, ProbComp.eval_pure] at hlog
    rw [hlog, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun z => ?_
    by_cases h : z.2.any (fun e => pred e.1) = true
    · rw [Set.indicator_of_mem (by simpa using h), ite_eq_left h, mul_one]
    · rw [Set.indicator_of_notMem (by simpa using h), ite_eq_right h, mul_zero]
  have hfin (pred : EwHDomain Salt PK M → Bool) :
      (runWith (OracleComp.latchHandler (fun x => PMF.pure (H x)) (fun x _ => pred x))
        prog false).toOuterMeasure {x | x.2 = true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      rw [PMF.toOuterMeasure_apply]
      exact (tsum_le_tsum fun z => Set.indicator_le_self _ _ z).trans_eq (PMF.tsum_coe _)
  simp_rw [predHitProb]
  rw [← ENNReal.toReal_sum fun _ _ => hfin _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => hfin _) ?_
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_le_tsum fun z => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases h : z.2.any (fun e => decide (∃ i : Fin q, e.1 = (a, pk, ms i))) = true
  · rw [ite_eq_left h]
    obtain ⟨e, he, hpred⟩ := List.any_eq_true.mp h
    obtain ⟨i, hi⟩ := of_decide_eq_true hpred
    have hi' : z.2.any (fun e => decide (e.1 = (a, pk, ms i))) = true :=
      List.any_eq_true.mpr ⟨e, he, decide_eq_true hi⟩
    calc (1 : ℝ≥0∞) = if z.2.any (fun e => decide (e.1 = (a, pk, ms i))) then 1 else 0 := by
          simp [hi']
      _ ≤ _ := Finset.single_le_sum (f := fun j : Fin q =>
          if z.2.any (fun e => decide (e.1 = (a, pk, ms j))) then (1 : ℝ≥0∞) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ i)
  · simp [h]

omit [Fintype Salt] [Nonempty Salt] [Fintype PK] [Fintype R] [Nonempty R] in
/-- For any `T`-query program independent of `ms`, the expected probability of querying some
`(a, pk, ms i)` is at most `q * T * mu`. -/
public theorem avg_dummy_hit_le
    (H : EwHDomain Salt PK M → R) (a : Salt) (pk : PK)
    (msgSamp : ProbComp (Fin q → M)) {mu : ℝ} (hmax : HasMaxMarginalProb msgSamp mu)
    {prog : ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool} (hp : prog.IsQueryBounded T) :
    (∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
      predHitProb H (fun x => decide (∃ i : Fin q, x = (a, pk, ms i))) prog) ≤
      (q : ℝ) * (T : ℝ) * mu := by
  by_cases hq : q = 0
  · subst hq
    refine (Finset.sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left
      (by simpa using predHitProb_exists_le_sum H a pk ms prog :
        predHitProb H (fun x => decide (∃ i : Fin 0, x = (a, pk, ms i))) prog ≤ 0)
      ENNReal.toReal_nonneg).trans (by simp)
  have hmu_nn : 0 ≤ mu := by
    obtain ⟨ms, _⟩ := (ProbComp.eval msgSamp).support_nonempty
    exact ENNReal.toReal_nonneg.trans
      (hmax ⟨0, Nat.pos_of_ne_zero hq⟩ (ms ⟨0, Nat.pos_of_ne_zero hq⟩))
  let proj (x : EwHDomain Salt PK M) : Option M :=
    match x with | (a', pk', m') => if a' = a ∧ pk' = pk then some m' else none
  have hpred_eq (m : M) :
      (fun x : EwHDomain Salt PK M => decide (x = (a, pk, m))) =
        fun x => decide (proj x = some m) := by
    funext ⟨a', pk', m'⟩
    simp [proj, Bool.and_assoc]
  calc _ ≤ ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
          ∑ i : Fin q, predHitProb H (fun x => decide (x = (a, pk, ms i))) prog :=
        Finset.sum_le_sum fun ms _ => mul_le_mul_of_nonneg_left
          (predHitProb_exists_le_sum H a pk ms prog) ENNReal.toReal_nonneg
    _ = ∑ i : Fin q, ∑ ms : Fin q → M, (ProbComp.eval msgSamp ms).toReal *
          predHitProb H (fun x => decide (x = (a, pk, ms i))) prog := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _i : Fin q, mu * (T : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sum_coord_fiber msgSamp i fun m =>
          predHitProb H (fun x => decide (x = (a, pk, m))) prog]
        calc _ ≤ ∑ m : M, mu * predHitProb H (fun x => decide (x = (a, pk, m))) prog :=
              Finset.sum_le_sum fun m _ =>
                mul_le_mul_of_nonneg_right (hmax i m) ENNReal.toReal_nonneg
          _ = mu * ∑ m : M, predHitProb H (fun x => decide (proj x = some m)) prog := by
              rw [← Finset.mul_sum]
              simp_rw [hpred_eq]
          _ ≤ mu * (T : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_predHitProb_le H proj hp) hmu_nn
    _ = (q : ℝ) * (T : ℝ) * mu := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Helpers

end Cslib.Crypto.AIROM.SaltedDetPKE
