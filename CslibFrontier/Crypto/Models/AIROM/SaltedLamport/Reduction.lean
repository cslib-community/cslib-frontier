/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedLamport.KeyHit
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `BF-ROM` Security Reduction for Salted Lamport One-Time Signatures

Proves the unconditional information-theoretic `(P, T)`-`BF-ROM` adaptive `EUF-1-CMA` forgery bound
for salted random-oracle Lamport one-time signatures: for `L >= 1`,
`Pr[bfromGame O saltedLamportExp B] <= P / (|Salt| * |K|) + P / (|Salt| * |R|) +
(2 * T + 1) / |K| + (2 * T + 1) / |R|`, and `<= 1` when `L = 0`.

## Main results

* `Cslib.Crypto.AIROM.SaltedLamport.bfrom_saltedLamport_le`: unconditional `(P, T)`-`BF-ROM`
  `EUF-1-CMA` bound valid for all `L, P, T : Nat`.
-/

namespace Cslib.Crypto.AIROM.SaltedLamport

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedLamport.Internal
open scoped NNReal Probability

section Helpers

variable {Salt K R State : Type} {L : ℕ}

/-! ### Blind Target-Preimage Cylinder Bound -/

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

private theorem prob_blindWin_le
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
    | sign _ _ => dsimp only [c2]; rw [cylinderAcc_pure_false]; positivity
    | forge m sig =>
      dsimp only [c2]
      by_cases hne : m ≠ m0
      · rw [ite_eq_left hne, Nat.cast_one]
        exact hfinal (firstDiff hL m m0, m (firstDiff hL m m0))
          (sig (firstDiff hL m m0)) J' z' hJ' hyJ'
      · rw [ite_eq_right hne, cylinderAcc_pure_false]; positivity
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

/-! ### Fixed-Point Bad-Event Averages -/

private theorem sum_not_skFree_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] {P : ℕ} (hL : 0 < L)
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
      ∑ sk : LamportSK L K, (if ∃ ib : Fin L × Bool, (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
  have : Nonempty (Fin L × Bool) := ⟨(⟨0, hL⟩, false)⟩
  have hpt (a : Salt) (sk : LamportSK L K) :
      (if ∃ ib : Fin L × Bool, (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0) ≤
        ∑ ib : Fin L × Bool, if (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0 := by
    split_ifs with h
    · obtain ⟨ib, hib⟩ := h
      exact (show (1 : ℝ) = if (a, ib, sk ib) ∈ O.fixed then 1 else 0 by simp [hib]).trans_le
        (Finset.single_le_sum (f := fun ib => if (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0)
          (fun _ _ => by positivity) (Finset.mem_univ ib))
    · exact Finset.sum_nonneg fun _ _ => by positivity
  have hinner (a : Salt) (ib : Fin L × Bool) :
      (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
        ∑ sk : LamportSK L K, (if (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0) =
        ∑ k : K, (if (a, ib, k) ∈ O.fixed then (1 : ℝ) / (Fintype.card K : ℝ) else 0) := by
    have hsplit (sk : LamportSK L K) :
        (if (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0) =
          ∑ k : K, if (a, ib, k) ∈ O.fixed then (if sk ib = k then (1 : ℝ) else 0) else 0 := by
      rw [Finset.sum_eq_single (sk ib)]
      · simp
      · intro k _ hne
        simp [Ne.symm hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (a, ib, k) ∈ O.fixed
    · simpa [hk] using avg_eq_coord_eq ib k
    · simp [hk]
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
            ∑ sk : LamportSK L K, ∑ ib : Fin L × Bool,
              if (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0 := by
        gcongr with a _ sk _
        exact hpt a sk
    _ = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ ib : Fin L × Bool, ∑ k : K,
          if (a, ib, k) ∈ O.fixed then (1 : ℝ) / (Fintype.card K : ℝ) else 0 := by
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ib _ => hinner a ib
    _ = (O.fixed.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
          Fintype.sum_equiv (Equiv.prodAssoc Salt (Fin L × Bool) K)
            (fun x => if (x.1.1, x.1.2, x.2) ∈ O.fixed then (1 : ℝ) / (Fintype.card K : ℝ) else 0)
            (fun u => if u ∈ O.fixed then (1 : ℝ) / (Fintype.card K : ℝ) else 0) (fun _ => rfl),
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) := by
        gcongr
        exact_mod_cast O.card_le

private theorem sum_not_yFree_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ} (hL : 0 < L)
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) :
    (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportPK L R) : ℝ)⁻¹ *
      ∑ y : LamportPK L R,
        (if ∃ u ∈ O.fixed, u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
  have : Nonempty (Fin L × Bool) := ⟨(⟨0, hL⟩, false)⟩
  have hpt (a : Salt) (y : LamportPK L R) :
      (if ∃ u ∈ O.fixed, u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0) ≤
        ∑ u ∈ O.fixed, if u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0 := by
    split_ifs with h
    · obtain ⟨u, hu, h1, h2⟩ := h
      exact (show (1 : ℝ) = if u.1 = a ∧ O.vals u = y u.2.1 then 1 else 0 by simp [h1, h2]).trans_le
        (Finset.single_le_sum (f := fun u => if u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0)
          (fun _ _ => by positivity) hu)
    · exact Finset.sum_nonneg fun _ _ => by positivity
  have hu (u : LamportOracleDom Salt L K) :
      ∑ a : Salt, (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
        (if u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0) = 1 / (Fintype.card R : ℝ) := by
    rw [Finset.sum_eq_single u.1]
    · simpa [eq_comm] using avg_eq_coord_eq (ι := Fin L × Bool) u.2.1 (O.vals u)
    · intro a _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportPK L R) : ℝ)⁻¹ *
            ∑ y : LamportPK L R, ∑ u ∈ O.fixed,
              if u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0 := by
        gcongr with a _ y _
        exact hpt a y
    _ = (Fintype.card Salt : ℝ)⁻¹ * ∑ u ∈ O.fixed, ∑ a : Salt,
          (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
            if u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0 := by
        congr 1
        refine (Finset.sum_congr rfl fun _ _ => ?_).trans Finset.sum_comm
        rw [Finset.sum_comm, Finset.mul_sum]
    _ = (O.fixed.card : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
        simp_rw [hu, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) := by
        gcongr
        exact_mod_cast O.card_le

/-! ### Per-Key Split and Averaging Helpers -/

private theorem planted_body_term_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P) (hL : 0 < L)
    (a : Salt) (sk : LamportSK L K)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State)) :
    let : Fintype (LamportOracleDom Salt L K → R) := Pi.instFintype
    ∑ H, (O.toPMF H).toReal * Pr[(saltedLamportBody a sk B).run fun x => pure (H x)] ≤
      (if ∃ ib, (a, ib, sk ib) ∈ O.fixed then (1 : ℝ) else 0) +
        (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
          ((if ∃ u ∈ O.fixed, u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0) +
            (∑ H, (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B]) +
            (if ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ y u.2.1 then
              Pr[evalAgainstOracle O.toPMF (blindWin hL a sk y B)] else 0)) := by
  let : Fintype (LamportOracleDom Salt L K → R) := Pi.instFintype
  dsimp only
  have h1 (f : (LamportOracleDom Salt L K → R) → ProbComp Bool) :
      ∑ H, (O.toPMF H).toReal * Pr[f H] ≤ 1 :=
    (Finset.sum_le_sum fun H _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal O.toPMF)
  by_cases hbad : ∃ ib, (a, ib, sk ib) ∈ O.fixed
  · rw [ite_eq_left hbad]
    have hnn : 0 ≤ (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
        ((if ∃ u ∈ O.fixed, u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0) +
          (∑ H, (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B]) +
          (if ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ y u.2.1 then
            Pr[evalAgainstOracle O.toPMF (blindWin hL a sk y B)] else 0)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => add_nonneg
        (add_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))
    linarith [h1 fun H => (saltedLamportBody a sk B).run fun x => pure (H x)]
  · rw [ite_eq_right hbad, zero_add]
    push Not at hbad
    rw [sum_toReal_plantAll_eq O a sk hbad]
    simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    have hrew : (∑ H, (O.toPMF H).toReal * ((Fintype.card (LamportPK L R) : ℝ)⁻¹ *
        ∑ y : LamportPK L R,
          Pr[(saltedLamportBody a sk B).run fun x => pure (plantAll a sk H y x)])) =
        (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R, ∑ H,
          (O.toPMF H).toReal *
            Pr[(saltedLamportBody a sk B).run fun x => pure (plantAll a sk H y x)] := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
    by_cases hy : ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ y u.2.1
    · rw [ite_eq_left hy, ite_eq_right (by push Not; exact hy), zero_add]
      simp_rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal, ← Finset.sum_add_distrib,
        ← mul_add]
      exact Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
        (real_le_badKey_add_blindWin hL a sk H y B) ENNReal.toReal_nonneg
    · have hy' : ∃ u ∈ O.fixed, u.1 = a ∧ O.vals u = y u.2.1 := by push Not at hy; exact hy
      rw [ite_eq_right hy, ite_eq_left hy', add_zero]
      have hnn : 0 ≤ ∑ H, (O.toPMF H).toReal * Pr[badKeyProg hL a sk y H B] :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      linarith [h1 fun H => (saltedLamportBody a sk B).run fun x => pure (plantAll a sk H y x)]

private theorem avg_badKeyProg_total_le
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

end Helpers

/-! ### Main `BF-ROM` Theorem -/

private theorem bfrom_saltedLamport_le_of_pos {Salt K R State : Type} {L P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (hL : 0 < L) (O : BitFixingOracle (LamportOracleDom Salt L K) R P)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  let : Fintype (LamportOracleDom Salt L K → R) := Pi.instFintype
  have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hSK_pos : (0 : ℝ) < Fintype.card (LamportSK L K) := by
    exact_mod_cast Fintype.card_pos (α := LamportSK L K)
  have hPK_pos : (0 : ℝ) < Fintype.card (LamportPK L R) := by
    exact_mod_cast Fintype.card_pos (α := LamportPK L R)
  have havg_eq : (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
        ∑ sk : LamportSK L K, ∑ H, (O.toPMF H).toReal *
          Pr[(saltedLamportBody a sk B).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [saltedLamportExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      div_eq_inv_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hbadR : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
      ∑ sk : LamportSK L K, (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
        (if ∀ u ∈ O.fixed, u.1 = a → O.vals u ≠ y u.2.1 then
          Pr[evalAgainstOracle O.toPMF (blindWin hL a sk y B)] else 0) ≤
      ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => by
          split_ifs with hy
          · exact prob_blindWin_le O hL a sk y hy B hB
          · positivity) (by positivity))
        (by positivity)) (by positivity)).trans_eq ?_
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hPK_pos.ne', inv_mul_cancel_left₀ hSK_pos.ne',
      inv_mul_cancel_left₀ hSalt_pos.ne']
  have hsum_all := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun sk _ =>
      planted_body_term_le O hL a sk B)
      (show (0 : ℝ) ≤ (Fintype.card (LamportSK L K) : ℝ)⁻¹ by positivity))
    (show (0 : ℝ) ≤ (Fintype.card Salt : ℝ)⁻¹ by positivity)
  rw [← havg_eq] at hsum_all
  simp only [Finset.sum_add_distrib, mul_add] at hsum_all
  have hsk_const : (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportSK L K) : ℝ)⁻¹ *
      ∑ _sk : LamportSK L K, (Fintype.card (LamportPK L R) : ℝ)⁻¹ * ∑ y : LamportPK L R,
        (if ∃ u ∈ O.fixed, u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (LamportPK L R) : ℝ)⁻¹ *
        ∑ y : LamportPK L R,
          (if ∃ u ∈ O.fixed, u.1 = a ∧ O.vals u = y u.2.1 then (1 : ℝ) else 0) := by
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hSK_pos.ne']
  linarith [sum_not_skFree_le hL O, sum_not_yFree_le hL O, avg_badKeyProg_total_le O hL B hB,
    hbadR, hsk_const]

/-- **Unconditional `BF-ROM` Salted Lamport `EUF-1-CMA` Bound.** Against any `P`-bit-fixing
oracle `O` on `Salt x (Fin L x Bool) x K -> R`, every adaptive 1-signing-query adversary making at
most `T` random-oracle queries per stage forges with probability at most
`P / (|Salt| * |K|) + P / (|Salt| * |R|) + (2 * T + 1) / |K| + (2 * T + 1) / |R|` for `L >= 1`
(and at most `1` when `L = 0`). Valid for all `L, P, T : Nat`. -/
public theorem bfrom_saltedLamport_le {Salt K R State : Type} {L P T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (O : BitFixingOracle (LamportOracleDom Salt L K) R P)
    (B : SaltedLamportChallenge Salt L K R State →
      ProbOracleComp (fun _ : LamportOracleDom Salt L K => R) (SaltedLamportQuery L K State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedLamportExp B) : ℝ) ≤
      if L = 0 then 1
      else
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
          ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          ((2 * T + 1 : ℕ) : ℝ) / (Fintype.card R : ℝ) := by
  by_cases hL : L = 0
  · subst hL
    simpa using NNReal.coe_le_one.mpr (Game.succProbability_le_one _)
  · rw [ite_eq_right hL]
    exact bfrom_saltedLamport_le_of_pos (Nat.pos_of_ne_zero hL) O B hB

end Cslib.Crypto.AIROM.SaltedLamport
