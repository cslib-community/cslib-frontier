/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.LazyCompose
import CslibFrontier.Crypto.Models.AIROM.SaltedKMAC.SpongeTable
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lazy Sponge-State Collision Bound

Internal helper module proving that for any duplicate-free list `bss` of at most `q` messages, each
of length at most `L`, the chaining outputs `bss.map (absorbList fCh)` under a uniform
`fCh : Unit ⊕ (Ch × Block) → Ch` collide with probability at most `(q * L + 1).choose 2 / |Ch|`.
-/

namespace Cslib.Crypto.AIROM.SaltedKMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section SpongeCollision

variable {Ch Block : Type}

private theorem card_filter_any_snd_le {α β : Type} [Fintype β] [DecidableEq β]
    (seen : List (α × β)) :
    ((Finset.univ.filter fun s : β => seen.any fun p => decide (p.2 = s)).card : ℝ) ≤
      seen.length := by
  classical
  exact Nat.cast_le.mpr <|
    (Finset.card_le_card (t := seen.toFinset.image Prod.snd) fun s hs => by
      obtain ⟨p, hp, hps⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hs).2
      exact Finset.mem_image.mpr ⟨p, List.mem_toFinset.mpr hp, of_decide_eq_true hps⟩).trans
      (Finset.card_image_le.trans (List.toFinset_card_le seen))

private theorem prob_lazyCh_coll_le [DecidableEq Ch] [Fintype Ch] [Nonempty Ch]
    [DecidableEq Block] {α : Type} :
    ∀ {K : ℕ} {prog : ProbOracleComp (fun _ : Unit ⊕ (Ch × Block) => Ch) α},
      prog.IsQueryBounded K → ∀ (seen : List ((Unit ⊕ (Ch × Block)) × Ch)),
      (((runWith (OracleComp.withLatch lazyIdH chCollBad) prog (seen, false)).map
        fun z => z.2.2) true).toReal ≤
        (((seen.length + K).choose 2 : ℝ) - (seen.length.choose 2 : ℝ)) / (Fintype.card Ch : ℝ)
  | K, _, .pure _ _, seen => by
    simp only [runWith_pure, PMF.pure_map, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toReal_zero]
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_choose 2 (by omega)))
      (Nat.cast_nonneg _)
  | _, _, .liftBind (Sum.inl d) cont m hcont, seen => by
    rw [← PFunctor.FreeM.bind_eq_bind, runWith_inl, PMF.map_bind,
      Probability.PMF.uniformOfFintype_bind_apply_toReal,
      show m + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inl d) = m by simp]
    refine (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun c _ => prob_lazyCh_coll_le (hcont c) seen)
      (Nat.cast_nonneg _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := Fin (d + 1)))]
  | _, _, .liftBind (Sum.inr x) cont m hcont, seen => by
    have hCh_pos : (0 : ℝ) < Fintype.card Ch := by exact_mod_cast Fintype.card_pos (α := Ch)
    change (((runWith (OracleComp.withLatch lazyIdH chCollBad)
      (ProbOracleComp.query x >>= cont) (seen, false)).map fun z => z.2.2) true).toReal ≤ _
    rw [runWith_bind, runWith_query, PMF.map_bind,
      show m + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr x) = m + 1 by simp]
    cases hv : lookupG id seen x with
    | some s =>
      simp only [OracleComp.withLatch_apply, lazyIdH, hv, PMF.monad_map_eq_map, PMF.pure_map,
        Bool.false_or, chCollBad, Option.isNone_some, Bool.false_and, PMF.pure_bind]
      exact (prob_lazyCh_coll_le (hcont s) seen).trans (div_le_div_of_nonneg_right
        (sub_le_sub_right (by exact_mod_cast Nat.choose_le_choose 2 (by omega)) _) hCh_pos.le)
    | none =>
      simp only [OracleComp.withLatch_apply, lazyIdH, hv, PMF.monad_map_eq_map, PMF.map_comp,
        Function.comp_def, Bool.false_or, chCollBad, Option.isNone_none, Bool.true_and,
        PMF.bind_map, Probability.PMF.uniformOfFintype_bind_apply_toReal]
      let Δ : ℝ := (((seen.length + 1 + m).choose 2 : ℝ) - ((seen.length + 1).choose 2 : ℝ)) /
        (Fintype.card Ch : ℝ)
      have hΔ : 0 ≤ Δ :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.choose_le_choose 2 (by omega))) hCh_pos.le
      let g (s : Ch) : ℝ := (if seen.any fun p => decide (p.2 = s) then (1 : ℝ) else 0) + Δ
      have hsum : ∑ s : Ch, (((runWith (OracleComp.withLatch lazyIdH chCollBad) (cont s)
            ((x, s) :: seen, seen.any fun p => decide (p.2 = s))).map
              fun z => z.2.2) true).toReal ≤ (seen.length : ℝ) + (Fintype.card Ch : ℝ) * Δ := by
        refine (Finset.sum_le_sum (g := g) fun s _ => ?_).trans (by
          simp only [g, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          exact add_le_add (card_filter_any_snd_le seen) le_rfl)
        by_cases hs : seen.any fun p => decide (p.2 = s)
        · exact (Probability.PMF.toReal_apply_le_one _ _).trans (by simpa [g, hs] using hΔ)
        · rw [Bool.eq_false_iff.mpr hs]
          simpa [g, hs, Δ] using prob_lazyCh_coll_le (hcont s) ((x, s) :: seen)
      have hch : ((seen.length + 1).choose 2 : ℝ) = (seen.length.choose 2 : ℝ) + seen.length := by
        exact_mod_cast Nat.choose_two_succ seen.length
      refine (div_le_div_of_nonneg_right hsum hCh_pos.le).trans_eq ?_
      dsimp only [Δ]
      rw [show seen.length + 1 + m = seen.length + (m + 1) by omega]
      field_simp [hCh_pos.ne']
      linarith

/-- For any duplicate-free list `bss` of at most `q` messages of length at most `L`, the chaining
outputs `bss.map (absorbList fCh)` under uniform `fCh` collide with probability at most
`(q * L + 1).choose 2 / |Ch|`. -/
public theorem prob_absorb_not_nodup_le
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch] [Fintype Block] [DecidableEq Block]
    {L q : ℕ} (bss : List (List Block))
    (hnd : bss.Nodup) (hlen : bss.length ≤ q) (hblocks : ∀ bs ∈ bss, bs.length ≤ L) :
    (((uniformOracle (Unit ⊕ (Ch × Block)) Ch).bind fun fCh =>
      PMF.pure (decide (¬ (bss.map (absorbList fCh)).Nodup))) true).toReal ≤
      (((q * L + 1).choose 2 : ℕ) : ℝ) / (Fintype.card Ch : ℝ) := by
  have heq : ((uniformOracle (Unit ⊕ (Ch × Block)) Ch).bind fun fCh =>
      PMF.pure (decide (¬ (bss.map (absorbList fCh)).Nodup))) =
      (runWith lazyIdH (evalMsgsM (Ch := Ch) bss) []).map fun z => decide (¬ z.1.Nodup) := by
    have h0 := bind_uniform_eq_runWith_id (evalMsgsM (Ch := Ch) bss)
    simp_rw [run_evalMsgsM, ProbComp.eval_pure] at h0
    simpa [PMF.map_bind, PMF.pure_map, PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun ss => decide (¬ ss.Nodup)) h0
  have hle_flag :
      ((runWith lazyIdH (evalMsgsM (Ch := Ch) bss) []).map fun z => decide (¬ z.1.Nodup)) true ≤
      ((runWith (OracleComp.withLatch lazyIdH chCollBad) (evalMsgsM (Ch := Ch) bss) ([], false)).map
        fun z => z.2.2) true := by
    rw [← runWith_withLatch_map_fst lazyIdH chCollBad (evalMsgsM (Ch := Ch) bss) [] false,
      PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun x => ?_
    by_cases hm : x ∈
        (runWith (OracleComp.withLatch lazyIdH chCollBad) (evalMsgsM bss) ([], false)).support
    · by_cases hnn : ¬ x.1.Nodup
      · have hfl : x.2.2 = true := by
          by_contra hnt
          obtain ⟨hfst, hsnd⟩ := inv_lazyCh_flag (evalMsgsM bss) hm
          have hz : (x.1, x.2.1) ∈ (runWith lazyIdH (evalMsgsM (Ch := Ch) bss) []).support := by
            rw [← runWith_withLatch_map_fst lazyIdH chCollBad (evalMsgsM (Ch := Ch) bss) [] false]
            exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hm, rfl⟩
          obtain ⟨hlen_eq, htab⟩ := evalMsgsM_mem_table bss hz
          refine hnn (List.nodup_iff_injective_getElem.mpr fun i j hij => Fin.ext ?_)
          have hi : i.val < bss.length := by omega
          have hj : j.val < bss.length := by omega
          have h1 := htab (bss[i.val], x.1[i.val]) (List.mem_iff_getElem.mpr
            ⟨i.val, by simp [hlen_eq, hi], by simp⟩)
          have h2 := htab (bss[j.val], x.1[j.val]) (List.mem_iff_getElem.mpr
            ⟨j.val, by simp [hlen_eq, hj], by simp⟩)
          have h2' : lookupTable x.2.1 bss[j.val] = some x.1[i.val] := by
            simpa [hij.symm] using h2
          have hij' : (⟨i.val, hi⟩ : Fin bss.length) = ⟨j.val, hj⟩ :=
            List.nodup_iff_injective_getElem.mp hnd
              (lookupTable_injective hfst (hsnd (Bool.eq_false_iff.mpr hnt)) h1 h2')
          exact Fin.mk.inj hij'
        rw [Set.indicator_of_mem (by simp [hnn]), Set.indicator_of_mem (by simp [hfl])]
      · simp [hnn]
    · rw [PMF.mem_support_iff, not_not] at hm
      classical
      rw [Set.indicator_apply, Set.indicator_apply, hm]
      simp
  have hcb := prob_lazyCh_coll_le (isQueryBounded_evalMsgsM (Ch := Ch) bss hblocks) []
  rw [heq]
  refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_flag).trans (hcb.trans ?_)
  simp only [List.length_nil, zero_add, show Nat.choose 0 2 = 0 by decide, Nat.cast_zero, sub_zero]
  exact div_le_div_of_nonneg_right
    (by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.add_le_add_right (Nat.mul_le_mul_right L hlen) 1))
    (Nat.cast_nonneg _)

end SpongeCollision

end Cslib.Crypto.AIROM.SaltedKMAC
