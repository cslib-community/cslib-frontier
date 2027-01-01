/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Planting
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Positivity

/-!
# Internal Key-Hit Decomposition Helpers for Salted Lamport

Decomposes a planted salted Lamport execution (`plantAll`) into a key-hit/key-guess bad event
(`badKeyProg`, averaging to at most `(2 * T + 1) / |K|` over `sk`) and a blind target-preimage
game (`blindWin`) that answers revealed coordinates via `interceptComp`.
-/

namespace Cslib.Crypto.AIROM.SaltedLamport.Internal

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt K R State : Type} {L : ℕ}

/-- Pick a differing index `i : Fin L` between `m1` and `m2` (falling back to `0` when equal). -/
@[expose] public noncomputable def firstDiff (hL : 0 < L) (m1 m2 : BitString L) : Fin L :=
  open scoped Classical in
  if h : ∃ i : Fin L, m1 i ≠ m2 i then Classical.choose h else ⟨0, hL⟩

private theorem firstDiff_spec (hL : 0 < L) {m1 m2 : BitString L} (hne : m1 ≠ m2) :
    m1 (firstDiff hL m1 m2) ≠ m2 (firstDiff hL m1 m2) := by
  classical
  have hex : ∃ i : Fin L, m1 i ≠ m2 i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  unfold firstDiff
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Exact probability that a uniform function `ι -> K` matches `v` at coordinate `i`. -/
public theorem avg_eq_coord_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    [Fintype K] [Nonempty K] [DecidableEq K] (i : ι) (v : K) :
    (Fintype.card (ι → K) : ℝ)⁻¹ * ∑ f : ι → K, (if f i = v then (1 : ℝ) else 0) =
      1 / (Fintype.card K : ℝ) := by
  have h := uniformOracle_cylinder_toReal (D := ι) (R := K) {i} (fun _ => v)
  rw [Probability.PMF.toOuterMeasure_apply_toReal] at h
  simp only [Finset.card_singleton, pow_one] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : f i = v <;> simp [uniformOracle, hf]

/-- Key-hit and unrevealed-key-guess bad event across both stages of the `EUF-1-CMA` game. -/
@[expose] public noncomputable def badKeyProg [DecidableEq Salt] [DecidableEq K] (hL : 0 < L)
    (a : Salt) (sk : LamportSK L K) (y : LamportPK L R) (H : LamportOracleDom Salt L K → R)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    ProbComp Bool :=
  evalLatch H (fun (a', ib, k) => decide (a' = a ∧ k = sk ib)) false (B ⟨a, y, none⟩) fun resp =>
    match resp with
    | .forge m sig =>
      let i0 : Fin L := ⟨0, hL⟩
      pure (decide (sig i0 = sk (i0, m i0)))
    | .sign m0 st =>
      let skRev : LamportSig L K := lamportSign sk m0
      evalLatch (plantRevSq a m0 skRev H y)
        (fun (a', (i, b), k) => decide (a' = a ∧ b ≠ m0 i ∧ k = sk (i, b))) false
        (B ⟨a, y, some (st, skRev)⟩) fun resp2 =>
          match resp2 with
          | .sign _ _ => pure false
          | .forge m sig =>
            if m ≠ m0 then
              let i0 : Fin L := firstDiff hL m m0
              pure (decide (sig i0 = sk (i0, m i0)))
            else pure false

/-- Blind target-preimage experiment produced after separating key-recovery hits. -/
@[expose] public noncomputable def blindWin [DecidableEq Salt] [DecidableEq K] [DecidableEq R]
    (hL : 0 < L) (a : Salt) (sk : LamportSK L K) (y : LamportPK L R)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool := do
  match ← B ⟨a, y, none⟩ with
  | .forge m sig =>
    let i0 : Fin L := ⟨0, hL⟩
    let r ← ProbOracleComp.query (a, (i0, m i0), sig i0)
    return decide (r = y (i0, m i0))
  | .sign m0 st =>
    let skRev : LamportSig L K := lamportSign sk m0
    match ← interceptComp a m0 skRev y (B ⟨a, y, some (st, skRev)⟩) with
    | .sign _ _ => pure false
    | .forge m sig =>
      if m ≠ m0 then
        let i0 : Fin L := firstDiff hL m m0
        let r ← ProbOracleComp.query (a, (i0, m i0), sig i0)
        return decide (r = y (i0, m i0))
      else pure false

private theorem verify_split_le [DecidableEq Salt] [DecidableEq K] [DecidableEq R]
    (a : Salt) (sk : LamportSK L K)
    (H : LamportOracleDom Salt L K → R) (y : LamportPK L R)
    (m : BitString L) (sig : LamportSig L K) (i0 : Fin L) :
    Pr[(pure (lamportVerify y a (plantAll a sk H y) m sig) : ProbComp Bool)] ≤
      Pr[(pure (decide (sig i0 = sk (i0, m i0))) : ProbComp Bool)] +
        Pr[(pure (decide (H (a, (i0, m i0), sig i0) = y (i0, m i0))) : ProbComp Bool)] := by
  by_cases hv : lamportVerify y a (plantAll a sk H y) m sig = true
  · have hi : plantAll a sk H y (a, (i0, m i0), sig i0) = y (i0, m i0) := by
      simpa [lamportVerify] using decide_eq_true_eq.mp hv i0
    by_cases hsk : sig i0 = sk (i0, m i0)
    · simp only [hv, hsk, decide_true, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte,
        ENNReal.toReal_one, le_add_iff_nonneg_right, ENNReal.toReal_nonneg]
    · have hh : H (a, (i0, m i0), sig i0) = y (i0, m i0) := by simpa [plantAll, hsk] using hi
      simp only [hv, hsk, hh, decide_true, decide_false, ProbComp.eval_pure, PMF.pure_apply,
        ↓reduceIte, Bool.true_eq_false, ENNReal.toReal_one, ENNReal.toReal_zero, zero_add, le_refl]
  · simp only [Bool.eq_false_iff.mpr hv, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toReal_zero]
    positivity

private theorem real_stage2_le_blind [DecidableEq Salt] [DecidableEq K]
    [DecidableEq R] (hL : 0 < L) (a : Salt) (sk : LamportSK L K)
    (H : LamportOracleDom Salt L K → R) (y : LamportPK L R)
    (m0 : BitString L) (st : State)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    let skRev : LamportSig L K := lamportSign sk m0
    Pr[(B ⟨a, y, some (st, skRev)⟩ >>= fun resp2 =>
        match resp2 with
        | .sign _ _ => pure false
        | .forge m sig =>
          pure (decide (m ≠ m0) && lamportVerify y a (plantAll a sk H y) m sig)).run
        fun x => pure (plantAll a sk H y x)] ≤
      Pr[evalLatch (plantRevSq a m0 skRev H y)
          (fun q => decide (q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = sk q.2.1)) false
          (B ⟨a, y, some (st, skRev)⟩) fun resp2 =>
            match resp2 with
            | .sign _ _ => pure false
            | .forge m sig =>
              if m ≠ m0 then
                let i0 := firstDiff hL m m0
                pure (decide (sig i0 = sk (i0, m i0)))
              else pure false] +
        Pr[(interceptComp a m0 skRev y (B ⟨a, y, some (st, skRev)⟩) >>= fun resp2 =>
            match resp2 with
            | .sign _ _ => pure false
            | .forge m sig =>
              if m ≠ m0 then
                let i0 := firstDiff hL m m0
                ProbOracleComp.query (a, (i0, m i0), sig i0) >>= fun r =>
                  pure (decide (r = y (i0, m i0)))
              else pure false).run fun x => pure (H x)] := by
  intro skRev
  have hc2 : ProbOracleComp.run (interceptComp a m0 skRev y (B ⟨a, y, some (st, skRev)⟩) >>=
      fun resp2 => match resp2 with
        | .sign _ _ => pure false
        | .forge m sig =>
          if m ≠ m0 then
            let i0 := firstDiff hL m m0
            ProbOracleComp.query (a, (i0, m i0), sig i0) >>= fun r =>
              pure (decide (r = y (i0, m i0)))
          else pure false) (fun x => pure (H x)) =
      ProbOracleComp.run (B ⟨a, y, some (st, skRev)⟩ >>= fun resp2 =>
        match resp2 with
        | .sign _ _ => pure false
        | .forge m sig =>
          if m ≠ m0 then
            let i0 := firstDiff hL m m0
            ProbOracleComp.query (a, (i0, m i0), sig i0) >>= fun r =>
              pure (decide (r = y (i0, m i0)))
          else pure false) fun x => pure (plantRevSq a m0 skRev H y x) := by
    rw [run_bind, run_bind, run_interceptComp]
    refine congrArg (_ >>= ·) (funext fun resp2 => ?_)
    cases resp2 with
    | sign _ _ => rfl
    | forge m sig =>
      by_cases hne : m ≠ m0
      · simp only [ite_eq_left hne, run_bind, run_query, run_pure, pure_bind, plantRevSq,
          firstDiff_spec hL hne, false_and, and_false, ↓reduceIte]
      · simp [ite_eq_right hne]
  rw [hc2]
  refine run_plant_le_evalLatch (plantAll a sk H y) (plantRevSq a m0 skRev H y)
    (fun q => decide (q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = sk q.2.1))
    (fun q hq => by
      have hnot := decide_eq_false_iff_not.mp hq
      by_cases h1 : q.1 = a ∧ q.2.2 = sk q.2.1
      · have hm : q.2.1.2 = m0 q.2.1.1 := by_contra fun hn => hnot ⟨h1.1, hn, h1.2⟩
        have hib : q.2.1 = (q.2.1.1, m0 q.2.1.1) := Prod.ext rfl hm
        have hsk' : sk q.2.1 = skRev q.2.1.1 := by
          simpa [skRev, lamportSign] using congrArg sk hib
        simp only [plantAll, plantRevSq, h1.1, h1.2, hm, hsk', and_self, ↓reduceIte]
        exact congrArg y hib
      · have h2 : ¬ (q.1 = a ∧ q.2.1.2 = m0 q.2.1.1 ∧ q.2.2 = skRev q.2.1.1) := fun hx =>
          h1 ⟨hx.1, by
            have hib : (q.2.1.1, m0 q.2.1.1) = q.2.1 := Prod.ext rfl hx.2.1.symm
            simpa [skRev, lamportSign, hib] using hx.2.2⟩
        simp [plantAll, plantRevSq, h1, h2])
    (p := B ⟨a, y, some (st, skRev)⟩) _ _ _ fun resp2 => ?_
  cases resp2 with
  | sign _ _ => simp [run_pure]
  | forge m sig =>
    by_cases hne : m ≠ m0
    · simp only [decide_eq_true hne, Bool.true_and, ite_eq_left hne, run_bind, run_query,
        run_pure, pure_bind, plantRevSq, firstDiff_spec hL hne, false_and, and_false, ↓reduceIte]
      exact verify_split_le a sk H y m sig (firstDiff hL m m0)
    · simp [hne, run_pure]

/-- Pointwise separation of a planted execution into `badKeyProg` and `blindWin`. -/
public theorem real_le_badKey_add_blindWin [DecidableEq Salt] [DecidableEq K]
    [Nonempty R] [DecidableEq R] (hL : 0 < L) (a : Salt) (sk : LamportSK L K)
    (H : LamportOracleDom Salt L K → R) (y : LamportPK L R)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    Pr[(saltedLamportBody a sk B).run fun x => pure (plantAll a sk H y x)] ≤
      Pr[badKeyProg hL a sk y H B] + Pr[(blindWin hL a sk y B).run fun x => pure (H x)] := by
  have hpk : lamportPk a (plantAll a sk H y) sk = y :=
    funext fun ib => by simp [lamportPk, plantAll]
  rw [run_saltedLamportBody, hpk, badKeyProg, blindWin]
  dsimp only
  let c₁ : SaltedLamportQuery L K State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool
    | .forge m sig => pure (lamportVerify y a (plantAll a sk H y) m sig)
    | .sign m0 st => B ⟨a, y, some (st, lamportSign sk m0)⟩ >>= fun
        | .sign _ _ => pure false
        | .forge m sig => pure (decide (m ≠ m0) && lamportVerify y a (plantAll a sk H y) m sig)
  let c₂ : SaltedLamportQuery L K State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool
    | .forge m sig =>
      ProbOracleComp.query (a, (⟨0, hL⟩, m ⟨0, hL⟩), sig ⟨0, hL⟩) >>= fun r =>
        pure (decide (r = y (⟨0, hL⟩, m ⟨0, hL⟩)))
    | .sign m0 st =>
      let skRev : LamportSig L K := lamportSign sk m0
      interceptComp a m0 skRev y (B ⟨a, y, some (st, skRev)⟩) >>= fun
        | .sign _ _ => pure false
        | .forge m sig =>
          if m ≠ m0 then
            ProbOracleComp.query (a, (firstDiff hL m m0, m (firstDiff hL m m0)),
              sig (firstDiff hL m m0)) >>= fun r =>
                pure (decide (r = y (firstDiff hL m m0, m (firstDiff hL m m0))))
          else pure false
  have hlhs : ((B ⟨a, y, none⟩).run (fun x => pure (plantAll a sk H y x)) >>= fun resp =>
      match resp with
      | .forge m sig => pure (lamportVerify y a (plantAll a sk H y) m sig)
      | .sign m0 st =>
        (B ⟨a, y, some (st, lamportSign sk m0)⟩).run (fun x => pure (plantAll a sk H y x)) >>=
          fun
            | .sign _ _ => pure false
            | .forge m sig =>
              pure (decide (m ≠ m0) && lamportVerify y a (plantAll a sk H y) m sig)) =
      (B ⟨a, y, none⟩ >>= c₁).run fun x => pure (plantAll a sk H y x) := by
    rw [run_bind]
    refine congrArg (_ >>= ·) (funext fun
      | .forge _ _ => rfl
      | .sign _ _ => by
        dsimp only [c₁]
        rw [run_bind]
        exact congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl))
  refine (congrArg (fun p : ProbComp Bool => Pr[p]) hlhs).trans_le ?_
  refine (run_plant_le_evalLatch (plantAll a sk H y) H
    (fun q => decide (q.1 = a ∧ q.2.2 = sk q.2.1))
    (fun q hq => by simp [plantAll, decide_eq_false_iff_not.mp hq])
    (p := B ⟨a, y, none⟩) c₁ c₂ _ fun resp => ?_).trans_eq (by rw [run_bind])
  cases resp with
  | forge m sig =>
    simp only [c₁, c₂, run_bind, run_query, run_pure, pure_bind]
    exact verify_split_le a sk H y m sig ⟨0, hL⟩
  | sign m0 st => exact real_stage2_le_blind hL a sk H y m0 st B

private theorem prob_eval_pure_decide_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    [Fintype K] [Nonempty K] [DecidableEq K] (i : ι) (v : K) :
    (Fintype.card (ι → K) : ℝ)⁻¹ * ∑ f : ι → K, Pr[(pure (decide (v = f i)) : ProbComp Bool)] =
      1 / (Fintype.card K : ℝ) := by
  rw [← avg_eq_coord_eq i v]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : f i = v
  · subst hf; simp [ProbComp.eval_pure, PMF.pure_apply]
  · simp [ProbComp.eval_pure, PMF.pure_apply, hf, Ne.symm hf]

private theorem avg_badKeyStage2_le [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq Salt] {T : ℕ} (hL : 0 < L) (a : Salt) (y : LamportPK L R)
    (H : LamportOracleDom Salt L K → R) (m0 : BitString L) (st : State)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card (LamportSK L K) : ℝ)⁻¹ * ∑ sk : LamportSK L K,
      Pr[let skRev := lamportSign sk m0
         evalLatch (plantRevSq a m0 skRev H y)
           (fun q => decide (q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = sk q.2.1)) false
           (B ⟨a, y, some (st, skRev)⟩) fun resp2 =>
             match resp2 with
             | .sign _ _ => pure false
             | .forge m sig =>
               if m ≠ m0 then
                 let i0 := firstDiff hL m m0
                 pure (decide (sig i0 = sk (i0, m i0)))
               else pure false] ≤
      ((T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have hSig_pos : (0 : ℝ) < Fintype.card (LamportSig L K) := by
    exact_mod_cast Fintype.card_pos (α := LamportSig L K)
  let next2 (skU : LamportSig L K) : SaltedLamportQuery L K State → ProbComp Bool
    | .sign _ _ => pure false
    | .forge m sig =>
      if m ≠ m0 then pure (decide (sig (firstDiff hL m m0) = skU (firstDiff hL m m0)))
      else pure false
  rw [← Fintype.sum_equiv (splitSKEquiv m0) _ _ (fun _ => rfl), Fintype.sum_prod_type,
    show Fintype.card (LamportSK L K) =
      Fintype.card (LamportSig L K) * Fintype.card (LamportSig L K) by
        rw [← Fintype.card_congr (splitSKEquiv m0), Fintype.card_prod],
    Nat.cast_mul, mul_inv, mul_assoc, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ =>
    ((T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ)) fun skRev _ => ?_) (by positivity)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hSig_pos.ne'])
  have hrew (skU : LamportSig L K) : lamportSign (splitSKEquiv m0 (skRev, skU)) m0 = skRev :=
    funext fun _ => by simp [splitSKEquiv, mergeSK, lamportSign]
  have hbad (skU : LamportSig L K) (q : LamportOracleDom Salt L K) :
      decide (q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = splitSKEquiv m0 (skRev, skU) q.2.1) =
      decide (q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = skU q.2.1.1) := by
    by_cases hm : q.2.1.2 = m0 q.2.1.1 <;> simp [splitSKEquiv, mergeSK, hm]
  have hnext (skU : LamportSig L K) (resp2 : SaltedLamportQuery L K State) :
      (match resp2 with
        | .sign _ _ => pure false
        | .forge m sig =>
          if m ≠ m0 then pure (decide (sig (firstDiff hL m m0) =
            splitSKEquiv m0 (skRev, skU) (firstDiff hL m m0, m (firstDiff hL m m0))))
          else pure false) = next2 skU resp2 := by
    cases resp2 with
    | sign _ _ => rfl
    | forge m sig =>
      dsimp only [next2]
      by_cases hne : m ≠ m0
      · simp only [ite_eq_left hne, splitSKEquiv, Equiv.coe_fn_mk, mergeSK,
          firstDiff_spec hL hne, ↓reduceIte]
      · simp only [ite_eq_right hne]
  simp_rw [hrew, hbad, hnext]
  refine (avg_evalLatch_le (ι := LamportSig L K) (plantRevSq a m0 skRev H y)
    (fun skU q => decide (q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = skU q.2.1.1))
    (hB ⟨a, y, some (st, skRev)⟩) next2 (C := 1 / (Fintype.card K : ℝ))
    (fun q => by
      by_cases hc : q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1
      · simpa [hc, eq_comm] using (avg_eq_coord_eq (ι := Fin L) (K := K) q.2.1.1 q.2.2).le
      · simp only [show ∀ skU : LamportSig L K,
            decide (q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = skU q.2.1.1) = false
            from fun _ => decide_eq_false fun hx => hc ⟨hx.1, hx.2.1⟩,
          Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, mul_zero]
        positivity)
    (fun resp2 => by
      cases resp2 with
      | sign _ _ => simp [next2, ProbComp.eval_pure, PMF.pure_apply]
      | forge m sig =>
        dsimp only [next2]
        by_cases hne : m ≠ m0
        · simp only [ite_eq_left hne]
          exact (prob_eval_pure_decide_eq (firstDiff hL m m0) (sig (firstDiff hL m m0))).le
        · simp [ite_eq_right hne, ProbComp.eval_pure, PMF.pure_apply])).trans_eq
    (by push_cast; ring)

/-- Average of `badKeyProg` over a uniform Lamport secret key `sk` is at most
`(2 * T + 1) / |K|`. -/
public theorem avg_badKeyProg_le [Fintype K] [Nonempty K] [DecidableEq K]
    [DecidableEq Salt] {T : ℕ} (hL : 0 < L) (a : Salt) (y : LamportPK L R)
    (H : LamportOracleDom Salt L K → R)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Fintype.card (LamportSK L K) : ℝ)⁻¹ * ∑ sk : LamportSK L K, Pr[badKeyProg hL a sk y H B] ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have : Nonempty (Fin L × Bool) := ⟨(⟨0, hL⟩, false)⟩
  let next1 (sk : LamportSK L K) (resp : SaltedLamportQuery L K State) : ProbComp Bool :=
    match resp with
    | .forge m sig =>
      let i0 : Fin L := ⟨0, hL⟩
      pure (decide (sig i0 = sk (i0, m i0)))
    | .sign m0 st =>
      let skRev : LamportSig L K := lamportSign sk m0
      evalLatch (plantRevSq a m0 skRev H y)
        (fun q => decide (q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = sk q.2.1)) false
        (B ⟨a, y, some (st, skRev)⟩) fun resp2 => match resp2 with
          | .sign _ _ => pure false
          | .forge m sig =>
            if m ≠ m0 then
              let i0 := firstDiff hL m m0
              pure (decide (sig i0 = sk (i0, m i0)))
            else pure false
  have h1 := avg_evalLatch_le (ι := LamportSK L K) H
    (fun sk q => decide (q.1 = a ∧ q.2.2 = sk q.2.1))
    (hB ⟨a, y, none⟩) next1 (C := ((T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ))
    (fun q => by
      by_cases ha : q.1 = a
      · rw [show (∑ sk : LamportSK L K,
            if decide (q.1 = a ∧ q.2.2 = sk q.2.1) then (1 : ℝ) else 0) =
            ∑ sk : LamportSK L K, if sk q.2.1 = q.2.2 then (1 : ℝ) else 0 from
          Finset.sum_congr rfl fun _ _ => by simp [ha, eq_comm], avg_eq_coord_eq]
      · have hzero : (∑ sk : LamportSK L K,
            if decide (q.1 = a ∧ q.2.2 = sk q.2.1) then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [ha]
        rw [hzero, mul_zero]
        positivity)
    (fun resp => by
      cases resp with
      | forge m sig =>
        exact (prob_eval_pure_decide_eq (ι := Fin L × Bool)
          (⟨0, hL⟩, m ⟨0, hL⟩) (sig ⟨0, hL⟩)).le.trans
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos T) (by positivity))
      | sign m0 st =>
        exact avg_badKeyStage2_le hL a y H m0 st B hB)
  exact h1.trans_eq (by push_cast; ring)

/-- Averages `avg_badKeyProg_le` over uniform salt `a`, public key `y`, and `O.toPMF`. -/
public theorem avg_badKeyProg_total_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] {P T : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) (hL : 0 < L)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    let : Fintype (LamportOracleDom Salt L K → R) := Pi.instFintype
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
      ∑ sk : LamportSK L K, (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
        ∑ H, (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B] ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let : Fintype (LamportOracleDom Salt L K → R) := Pi.instFintype
  dsimp only
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hPK_pos : (0 : ℝ) < Fintype.card (LamportPK L R) := by
    exact_mod_cast Fintype.card_pos (α := LamportPK L R)
  have hinner (a : Salt) :
      (Fintype.card (LamportSK L K) : ℝ)⁻¹ * ∑ sk : LamportSK L K,
        (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
          ∑ H, (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B] ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    have hswap : (Fintype.card (LamportSK L K) : ℝ)⁻¹ * ∑ sk : LamportSK L K,
          (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
            ∑ H, (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B] =
        (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
          ∑ H, (O.toPMF H).toReal *
            ((Fintype.card (LamportSK L K) : ℝ)⁻¹ *
              ∑ sk : LamportSK L K, Pr[badKeyProg hL a sk y H B]) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
      (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        (avg_badKeyProg_le hL a y H B hB) ENNReal.toReal_nonneg).trans_eq
          (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal O.toPMF, one_mul]))
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hPK_pos.ne']
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hinner a)
    (by positivity)).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hSalt_pos.ne']

private theorem cylinderAcc_query_hitTargets_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P m : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) {a : Salt}
    {y : LamportPK L R} (hyI : ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ y u.2.1)
    {J : Finset (LamportOracleDom Salt L K)} (hJI : Disjoint J O.fixed)
    {z : LamportOracleDom Salt L K → R} (hyJ : ∀ u ∈ J, u.1 = a → z u ≠ y u.2.1)
    {q : LamportOracleDom Salt L K}
    (f : R → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool)
    (hstep : ∀ J' z' r, Disjoint J' O.fixed → (∀ u ∈ J', u.1 = a → z' u ≠ y u.2.1) →
      (q.1 = a → r ≠ y q.2.1) →
      cylinderAcc O.toPMF J' z' (f r) ≤ (m : ℝ) / (Fintype.card R : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      ((m + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  have hm := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ (m + 1 : ℕ))
    (show (0 : ℝ) ≤ (Fintype.card R : ℝ) ^ (J.card + 1) by positivity)
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z (fun _ h => (O.mem_support_toPMF_iff _).mp h) hqI]
    exact (hstep J z (O.vals q) hJI hyJ (hyI q hqI)).trans hm
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    exact (hstep J z (z q) hJI hyJ (hyJ q hqJ)).trans hm
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  rw [cylinderAcc_split_coord O.toPMF z hqJ f]
  refine (Finset.sum_le_sum (g := fun r =>
    (if r = y q.2.1 then 1 / (Fintype.card R : ℝ) ^ (J.card + 1) else 0) +
      (m : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 2)) fun r _ => ?_).trans_eq ?_
  · by_cases hry : r = y q.2.1
    · rw [ite_eq_left hry, ← Finset.card_insert_of_notMem hqJ,
        ← O.toPMF_cylinder_toReal hJI' (Function.update z q r)]
      exact (cylinderAcc_le_cylinder _ _ _ _).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hry, zero_add]
      refine (hstep _ _ r hJI' (fun u hu hua => (Finset.mem_insert.mp hu).elim
        (fun h => by subst h; simp [hry]) (fun h => by
          simp [show u ≠ q from fun e => hqJ (e ▸ h), hyJ u h hua])) (fun _ => hry)).trans_eq
        (by rw [Finset.card_insert_of_notMem hqJ])
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ite_eq_left (Finset.mem_univ _), pow_succ _ (J.card + 1), ← mul_div_assoc,
      mul_comm (Fintype.card R : ℝ), mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr
        Fintype.card_ne_zero), ← add_div, Nat.cast_add, Nat.cast_one, add_comm]

private theorem cylinderAcc_bind_hitTargets_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P k m : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) {a : Salt}
    {y : LamportPK L R} (hyI : ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ y u.2.1)
    {α : Type} {p : ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) α}
    (hp : p.IsQueryBounded k)
    (cont : α → ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool)
    (hcont : ∀ v J z, Disjoint J O.fixed → (∀ u ∈ J, u.1 = a → z u ≠ y u.2.1) →
      cylinderAcc O.toPMF J z (cont v) ≤ (m : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1)) :
    ∀ J z, Disjoint J O.fixed → (∀ u ∈ J, u.1 = a → z u ≠ y u.2.1) →
      cylinderAcc O.toPMF J z (p >>= cont) ≤
        ((k + m : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure v n =>
    intro J z hJI hyJ
    exact (hcont v J z hJI hyJ).trans (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_add_left m n) (by positivity))
  | liftBind q contP n _ ih =>
    intro J z hJI hyJ
    rw [bind_assoc]
    cases q with
    | inl d =>
      rw [cylinderAcc_query_inl, Sum.elim_inl, add_zero]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c J z hJI hyJ)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity)]
    | inr q =>
      simp only [Sum.elim_inr]
      refine (cylinderAcc_query_hitTargets_le (m := n + m) O hyI hJI hyJ _
        fun J' z' r hJ' hyJ' _ => ih r J' z' hJ' hyJ').trans_eq ?_
      congr 2
      omega

/-- Bounds the blind target-preimage experiment `blindWin` against an oracle `O` whose fixed
points on salt `a` avoid the target public key `y`. -/
public theorem prob_blindWin_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P T : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P)
    (hL : 0 < L) (a : Salt) (sk : LamportSK L K) (y : LamportPK L R)
    (hyI : ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ y u.2.1)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[evalAgainstOracle O.toPMF (blindWin hL a sk y B)] ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  have hfinal (ib : Fin L × Bool) (k : K) (J : Finset (LamportOracleDom Salt L K))
      (z : LamportOracleDom Salt L K → R) (hJI : Disjoint J O.fixed)
      (hyJ : ∀ u ∈ J, u.1 = a → z u ≠ y u.2.1) :
      cylinderAcc O.toPMF J z
        (ProbOracleComp.query (a, ib, k) >>= fun r => pure (decide (r = y ib))) ≤
          (1 : ℝ) / (Fintype.card R : ℝ) ^ (J.card + 1) := by
    simpa only [ProbOracleComp.query, zero_add, Nat.cast_one] using
      cylinderAcc_query_hitTargets_le (m := 0) O hyI hJI hyJ
        (q := (a, ib, k)) (fun r => pure (decide (r = y ib))) fun _ _ r _ _ hr => by
          rw [decide_eq_false (hr rfl), cylinderAcc_pure_false]
          simp
  let c2 (m0 : BitString L) : SaltedLamportQuery L K State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool
    | .sign _ _ => pure false
    | .forge m sig =>
      if m ≠ m0 then
        let i0 := firstDiff hL m m0
        ProbOracleComp.query (a, (i0, m i0), sig i0) >>= fun r =>
          pure (decide (r = y (i0, m i0)))
      else pure false
  have hcont2 (m0 : BitString L) (resp2 : SaltedLamportQuery L K State)
      (J' : Finset (LamportOracleDom Salt L K)) (z' : LamportOracleDom Salt L K → R)
      (hJ' : Disjoint J' O.fixed) (hyJ' : ∀ u ∈ J', u.1 = a → z' u ≠ y u.2.1) :
      cylinderAcc O.toPMF J' z' (c2 m0 resp2) ≤
        ((1 : ℕ) : ℝ) / (Fintype.card R : ℝ) ^ (J'.card + 1) := by
    cases resp2 with
    | sign _ _ =>
      dsimp only [c2]
      rw [cylinderAcc_pure_false]
      positivity
    | forge m sig =>
      dsimp only [c2]
      by_cases hne : m ≠ m0
      · rw [ite_eq_left hne, Nat.cast_one]
        exact hfinal (firstDiff hL m m0, m (firstDiff hL m m0))
          (sig (firstDiff hL m m0)) J' z' hJ' hyJ'
      · rw [ite_eq_right hne, cylinderAcc_pure_false]
        positivity
  have h0 := cylinderAcc_bind_hitTargets_le (k := T) (m := T + 1) O hyI (hB ⟨a, y, none⟩)
    (fun resp => match resp with
      | .forge m sig =>
        let i0 : Fin L := ⟨0, hL⟩
        ProbOracleComp.query (a, (i0, m i0), sig i0) >>= fun r =>
          pure (decide (r = y (i0, m i0)))
      | .sign m0 st =>
        let skRev : LamportSig L K := lamportSign sk m0
        interceptComp a m0 skRev y (B ⟨a, y, some (st, skRev)⟩) >>= c2 m0)
    (fun resp J z hJI hyJ => by
      cases resp with
      | forge m sig =>
        exact (hfinal (⟨0, hL⟩, m ⟨0, hL⟩) (sig ⟨0, hL⟩) J z hJI hyJ).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos T) (by positivity))
      | sign m0 st =>
        exact cylinderAcc_bind_hitTargets_le (k := T) (m := 1) O hyI
          (isQueryBounded_interceptComp a m0 (lamportSign sk m0) y (hB ⟨a, y, some (st, _)⟩))
          (c2 m0) (hcont2 m0) J z hJI hyJ)
    ∅ O.vals (Finset.disjoint_empty_left _) (by simp)
  rw [cylinderAcc_empty, Finset.card_empty, zero_add, pow_one] at h0
  exact h0.trans_eq (by congr 2; omega)

end Cslib.Crypto.AIROM.SaltedLamport.Internal
