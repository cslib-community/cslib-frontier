/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Probability.Extractor.Basic
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Tactic.LinarithCast

/-!
# Read-once branching-program width lower bound for strong extractors

Any source-first `ReadOnceProgram` ([HatamiHoza2024]) reading `N` source bits before `r` seed bits
that computes a strong `(k, ε)`-extractor ([NisanZuckerman1996]) with `ε < 1 / 2` requires strictly
more than `2 ^ (N - k)` states (`rpow_lt_card_state_of_isStrongExtractor_readOnce`).

## Main results

* `Cslib.BranchingPrograms.rpow_lt_card_state_of_isStrongExtractor_readOnce`:
  `2 ^ (N - k) < Fintype.card S` for any source-first read-once branching program computing a strong
  `(k, ε)`-extractor with `ε < 1 / 2`.

## References

* [N. Nisan and D. Zuckerman, *Randomness is linear in space*][NisanZuckerman1996]
* [P. Hatami and W. M. Hoza, *Paradigms for unconditional pseudorandom generators*][HatamiHoza2024]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

private theorem readOnceProgram_eval_append {N r : ℕ} {S : Type*}
    (prog : ReadOnceProgram (N + r) S Bool) (x : BitString N) (s : BitString r) :
    prog.eval (Fin.append x s) =
      prog.accept ((List.ofFn s).foldlIdx prog.stepAt
        ((List.ofFn x).foldlIdx prog.stepAt prog.start) N) := by
  rw [ReadOnceProgram.eval, ReadOnceProgram.finalState_eq]
  have hsplit : List.ofFn (Fin.append x s) =
      (List.ofFn (Fin.append x s)).take N ++ (List.ofFn (Fin.append x s)).drop N :=
    (List.take_append_drop N _).symm
  have htake : (List.ofFn (Fin.append x s)).take N = List.ofFn x := by
    refine List.ext_getElem (by
      rw [List.length_take, List.length_ofFn, List.length_ofFn,
        min_eq_left (Nat.le_add_right N r)]) fun i _ hi₂ => ?_
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hiN : i < N := by simpa only [List.length_ofFn] using hi₂
    exact Fin.append_left x s ⟨i, hiN⟩
  have hdrop : (List.ofFn (Fin.append x s)).drop N = List.ofFn s := by
    refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn,
      Nat.add_sub_cancel_left]) fun i _ hi₂ => ?_
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    have hir : i < r := by simpa only [List.length_ofFn] using hi₂
    exact Fin.append_right x s ⟨i, hir⟩
  rw [hsplit, htake, hdrop, List.foldlIdx_append, Nat.zero_add, List.length_ofFn]

private theorem dist_uniform_graph_bool_eq_half {r : ℕ} (f : BitString r → Bool) :
    dist ((PMF.uniformOfFintype (BitString r)).map fun s => (s, f s))
      (PMF.uniformOfFintype (BitString r × Bool)) = 1 / 2 := by
  rw [dist_eq, Fintype.sum_prod_type]
  have hcard_r : (Fintype.card (BitString r) : ℝ) = (2 : ℝ) ^ r := by
    rw [BitString.card]
    push_cast
    rfl
  have hcard_rb : (Fintype.card (BitString r × Bool) : ℝ) = 2 * (2 : ℝ) ^ r := by
    rw [Fintype.card_prod, BitString.card, Fintype.card_bool]
    push_cast
    ring
  have hseed_sum : ∀ s : BitString r,
      ∑ b : Bool,
        |(((PMF.uniformOfFintype (BitString r)).map fun s' => (s', f s')) (s, b)).toReal -
          ((PMF.uniformOfFintype (BitString r × Bool)) (s, b)).toReal| =
        ((2 : ℝ) ^ r)⁻¹ := fun s => by
    have hmap_val : ∀ b : Bool,
        (((PMF.uniformOfFintype (BitString r)).map fun s' => (s', f s')) (s, b)).toReal =
        if b = f s then ((2 : ℝ) ^ r)⁻¹ else 0 := fun b => by
      rw [PMF.map_apply, tsum_eq_single s (fun s' hs' => by
        rw [ite_eq_right (fun h => hs' (congrArg Prod.fst h).symm)])]
      by_cases hb : b = f s
      · rw [ite_eq_left (show (s, b) = (s, f s) from Prod.ext rfl hb), ite_eq_left hb,
          PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_r]
      · rw [ite_eq_right (fun h => hb (congrArg Prod.snd h)), ite_eq_right hb, ENNReal.toReal_zero]
    have hu_val : ∀ b : Bool,
        ((PMF.uniformOfFintype (BitString r × Bool)) (s, b)).toReal =
          (2 * (2 : ℝ) ^ r)⁻¹ := fun b => by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_rb]
    rw [Fintype.sum_bool, hmap_val true, hmap_val false, hu_val true, hu_val false]
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hdiff_nonneg : 0 ≤ ((2 : ℝ) ^ r)⁻¹ - (2 * (2 : ℝ) ^ r)⁻¹ := by
      rw [mul_inv]
      linarith [inv_pos.mpr h2r_pos]
    cases f s <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, zero_sub, abs_neg]
    · rw [abs_of_nonneg (by positivity), abs_of_nonneg hdiff_nonneg]
      field_simp
      ring
    · rw [abs_of_nonneg hdiff_nonneg, abs_of_nonneg (by positivity)]
      field_simp
      ring
  rw [sum_congr rfl fun s _ => hseed_sum s, sum_const, card_univ, nsmul_eq_mul, hcard_r,
    mul_inv_cancel₀ (by positivity : ((2 : ℝ) ^ r) ≠ 0)]

/-- **Source-First `ReadOnceProgram` Width Lower Bound from `IsStrongExtractor`**: any read-once
branching program ([HatamiHoza2024]) reading `N` source bits before `r` seed bits that computes a
strong `(k, ε)`-extractor ([NisanZuckerman1996]) with `ε < 1 / 2` has strictly more than
`2 ^ (N - k)` states. -/
theorem rpow_lt_card_state_of_isStrongExtractor_readOnce {N r : ℕ} {S : Type*} [Fintype S]
    (ext : BitString N → BitString r → Bool) {k ε : ℝ}
    (hExt : IsStrongExtractor ext k ε) (hε : ε < 1 / 2)
    (prog : ReadOnceProgram (N + r) S Bool)
    (hComp : ∀ (x : BitString N) (s : BitString r),
      prog.eval (Fin.append x s) = ext x s) :
    (2 : ℝ) ^ ((N : ℝ) - k) < Fintype.card S := by
  classical
  let st : BitString N → S := fun x => (List.ofFn x).foldlIdx prog.stepAt prog.start
  let g : S → BitString r → Bool := fun q s =>
    prog.accept ((List.ofFn s).foldlIdx prog.stepAt q N)
  have hfac : ∀ x s, ext x s = g (st x) s := fun x s => by
    rw [← hComp x s, readOnceProgram_eval_append]
  by_contra hle
  push Not at hle
  have hS_ne : (univ : Finset S).Nonempty := ⟨st (fun _ => false), mem_univ _⟩
  have hfib_exists : ∃ q : S, (2 : ℝ) ^ k ≤ (#{x : BitString N | st x = q} : ℝ) := by
    by_contra hno
    push Not at hno
    have hsum_nat : ∑ q : S, #{x : BitString N | st x = q} = 2 ^ N := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := st) (s := (univ : Finset (BitString N)))
        (t := (univ : Finset S)) (fun _ _ => mem_univ _)
      rw [card_univ, BitString.card] at h1
      exact h1.symm
    have hsum_lt : (∑ q : S, (#{x : BitString N | st x = q} : ℝ)) <
        (Fintype.card S : ℝ) * (2 : ℝ) ^ k :=
      calc ∑ q : S, (#{x : BitString N | st x = q} : ℝ)
          < ∑ _q : S, (2 : ℝ) ^ k := Finset.sum_lt_sum_of_nonempty hS_ne fun q _ => hno q
        _ = (Fintype.card S : ℝ) * (2 : ℝ) ^ k := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hrhs_le : (Fintype.card S : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N :=
      calc (Fintype.card S : ℝ) * (2 : ℝ) ^ k
          ≤ (2 : ℝ) ^ ((N : ℝ) - k) * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 : ℝ) ^ (N : ℝ) := by rw [← Real.rpow_add two_pos, sub_add_cancel]
        _ = (2 : ℝ) ^ N := Real.rpow_natCast 2 N
    cast_linarith [hsum_nat]
  obtain ⟨q, hq_card⟩ := hfib_exists
  set Fq : Finset (BitString N) := univ.filter fun x => st x = q
  have hFq_pos : 0 < #Fq := by
    exact_mod_cast (lt_of_lt_of_le (by positivity) hq_card : (0 : ℝ) < #Fq)
  have hFq_ne : Fq.Nonempty := Finset.card_pos.mp hFq_pos
  have hk_ent : k ≤ minEntropy (PMF.uniformOfFinset Fq hFq_ne) := by
    rw [minEntropy_uniformOfFinset,
      Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hFq_pos)]
    exact hq_card
  have hdist := hExt (PMF.uniformOfFinset Fq hFq_ne) hk_ent
  have hdet :
      ((PMF.uniformOfFinset Fq hFq_ne).bind fun x =>
        (PMF.uniformOfFintype (BitString r)).map fun s => (s, ext x s)) =
      (PMF.uniformOfFintype (BitString r)).map fun s => (s, g q s) := by
    ext p
    rw [PMF.bind_apply]
    have hcongr : ∀ x : BitString N,
        (PMF.uniformOfFinset Fq hFq_ne) x *
          ((PMF.uniformOfFintype (BitString r)).map fun s => (s, ext x s)) p =
        (PMF.uniformOfFinset Fq hFq_ne) x *
          ((PMF.uniformOfFintype (BitString r)).map fun s => (s, g q s)) p := fun x => by
      by_cases hx : x ∈ Fq
      · have hfn : (fun s : BitString r => (s, ext x s)) = (fun s : BitString r => (s, g q s)) :=
          funext fun s => by rw [hfac x s, (mem_filter.mp hx).2]
        rw [hfn]
      · rw [(PMF.apply_eq_zero_iff _ x).mpr (by rwa [PMF.mem_support_uniformOfFinset_iff]),
          zero_mul, zero_mul]
    rw [tsum_congr hcongr, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hdet, dist_uniform_graph_bool_eq_half] at hdist
  linarith

end Cslib.BranchingPrograms
