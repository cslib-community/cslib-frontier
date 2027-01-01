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
    | .sign m0 st => B ⟨a, y, some (st, lamportSign sk m0)⟩ >>= fun resp2 =>
        match resp2 with
        | .sign _ _ => pure false
        | .forge m sig => pure (decide (m ≠ m0) && lamportVerify y a (plantAll a sk H y) m sig)
  let c₂ : SaltedLamportQuery L K State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) Bool
    | .forge m sig =>
      ProbOracleComp.query (a, (⟨0, hL⟩, m ⟨0, hL⟩), sig ⟨0, hL⟩) >>= fun r =>
        pure (decide (r = y (⟨0, hL⟩, m ⟨0, hL⟩)))
    | .sign m0 st =>
      let skRev : LamportSig L K := lamportSign sk m0
      interceptComp a m0 skRev y (B ⟨a, y, some (st, skRev)⟩) >>= fun resp2 =>
        match resp2 with
        | .sign _ _ => pure false
        | .forge m sig =>
          if m ≠ m0 then
            let i0 := firstDiff hL m m0
            ProbOracleComp.query (a, (i0, m i0), sig i0) >>= fun r =>
              pure (decide (r = y (i0, m i0)))
          else pure false
  have hlhs : ((B ⟨a, y, none⟩).run (fun x => pure (plantAll a sk H y x)) >>= fun resp =>
      match resp with
      | .forge m sig => pure (lamportVerify y a (plantAll a sk H y) m sig)
      | .sign m0 st =>
        (B ⟨a, y, some (st, lamportSign sk m0)⟩).run (fun x => pure (plantAll a sk H y x)) >>=
          fun resp2 => match resp2 with
            | .sign _ _ => pure false
            | .forge m sig =>
              pure (decide (m ≠ m0) && lamportVerify y a (plantAll a sk H y) m sig)) =
      (B ⟨a, y, none⟩ >>= c₁).run fun x => pure (plantAll a sk H y x) := by
    rw [run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge _ _ => rfl
    | sign _ _ =>
      dsimp only [c₁]
      rw [run_bind]
      exact congrArg (_ >>= ·) (funext fun resp2 => by cases resp2 <;> rfl)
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
      · simp [show ∀ skU : LamportSig L K, ¬(q.1 = a ∧ q.2.1.2 ≠ m0 q.2.1.1 ∧ q.2.2 = skU q.2.1.1)
          from fun _ hx => hc ⟨hx.1, hx.2.1⟩])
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

end Cslib.Crypto.AIROM.SaltedLamport.Internal
