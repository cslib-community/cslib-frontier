/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpMid
import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpSlice
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hop 2: Cross-Session Resumption Key `IND$` Hybrid Reduction

This module proves `bfrom_resump_mid_to_ideal_le`, bounding the `BF-ROM` distinguishing advantage
between `resumpMidExp` (which uses the real salted resumption KDF `H (a, .tagRes rms n_c n_s)` on
a server-side ticket table) and `resumpIdealExp` (which samples fresh uniform session keys).
A `q`-step hybrid over the `j`-th issued ticket isolates the `(a, rms_j)`-slice of `H_res` using
`SaltedSlice.bfrom_slice_avg_diff_le`, `Latch.abs_run_agree_sub_le`, `Latch.sum_predHitProb_le`,
and `cylinderAcc` induction over fresh server nonces `n_s`.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### `cylinderAcc` Bound for Blind Resumption Nonces -/

section BlindCylinder

variable {Salt K N RNonce State : Type} {n : ℕ}

private theorem abs_cylinderAcc_blindUsed_le [Fintype RNonce] [DecidableEq RNonce]
    (J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n)
    (p : ProbOracleComp (fun _ : RNonce × RNonce => BitString n) Bool) (q0 : ProbComp Bool) :
    |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z p -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0]| ≤ 1 / (2 ^ n : ℝ) ^ J.card := by
  have h1 : cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z p ≤
      1 / (2 ^ n : ℝ) ^ J.card :=
    (cylinderAcc_le_cylinder (uniformOracle (RNonce × RNonce) (BitString n)) J z p).trans_eq (by
      rw [uniformOracle_cylinder_toReal]
      simp [BitString])
  have h2 : (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0] ≤ 1 / (2 ^ n : ℝ) ^ J.card :=
    mul_le_of_le_one_right (by positivity) (Probability.PMF.toReal_apply_le_one _ _)
  exact abs_sub_le_iff.mpr
    ⟨by linarith [show 0 ≤ (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0] by positivity],
     by linarith [cylinderAcc_nonneg (uniformOracle (RNonce × RNonce) (BitString n)) J z p]⟩

private theorem abs_cylinderAcc_blindQuery_unif_le [Fintype RNonce] [DecidableEq RNonce]
    (J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n)
    {x : RNonce × RNonce} (hx : x ∉ J)
    (p : BitString n → ProbOracleComp (fun _ : RNonce × RNonce => BitString n) Bool)
    (q : BitString n → ProbComp Bool) {B : ℝ}
    (h : ∀ u, |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) (insert x J)
        (Function.update z x u) (p u) - (1 / (2 ^ n : ℝ) ^ (J.card + 1)) * Pr[q u]| ≤
        B / (2 ^ n : ℝ) ^ (J.card + 1)) :
    |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
        (ProbOracleComp.query x >>= p) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[($ᵗ BitString n) >>= q]| ≤ B / (2 ^ n : ℝ) ^ J.card := by
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr x) >>= p) - _| ≤ _
  rw [cylinderAcc_split_coord _ z hx, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard, Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (2 ^ n : ℝ) ^ J.card) * (Pr[q u] / (2 ^ n : ℝ)) =
      ∑ u, (1 / (2 ^ n : ℝ) ^ (J.card + 1)) * Pr[q u] from
      Finset.sum_congr rfl fun u _ => by
        rw [pow_succ, one_div, one_div, div_eq_mul_inv, mul_inv]
        ring, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ _ fun u _ => h u).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul, hcard, pow_succ]
  field_simp [(by positivity : (0 : ℝ) < (2 ^ n : ℝ)).ne']

private theorem abs_cylinderAcc_blindPure_bool [Fintype RNonce] [DecidableEq RNonce]
    (J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n) (b : Bool) :
    |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z (pure b) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[pure b]| = 0 := by
  cases b with
  | false => simp [cylinderAcc_pure_false]
  | true =>
    simp only [cylinderAcc_pure_true, uniformOracle_cylinder_toReal, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, one_div,
      ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, mul_one,
      sub_self, abs_zero]

private theorem abs_cylinderAcc_blindLoop_target_ite_le
    [Fintype RNonce] [DecidableEq RNonce]
    (n r' : ℕ) (n_c : RNonce) (used : Finset (RNonce × RNonce))
    (J : Finset (RNonce × RNonce)) :
    let B0 : ℝ := (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ)
    ∑ n_s : RNonce, ((if (n_c, n_s) ∈ used then (1 : ℝ) else B0) / (2 ^ n : ℝ) ^ J.card) ≤
      ((used.card : ℝ) + (Fintype.card RNonce : ℝ) * B0) / (2 ^ n : ℝ) ^ J.card := by
  intro B0
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (Finset.sum_le_sum (g := fun n_s : RNonce =>
      (if (n_c, n_s) ∈ used then (1 : ℝ) else 0) + B0) fun n_s _ => ?_).trans ?_
  · by_cases hm : (n_c, n_s) ∈ used
    · simp [hm, show 0 ≤ B0 by positivity]
    · simp [hm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_le_add_iff_right]
  have hcard_le : (Finset.univ.filter fun n_s : RNonce => (n_c, n_s) ∈ used).card ≤ used.card :=
    Finset.card_le_card_of_injOn (fun n_s => (n_c, n_s))
      (fun _ hn => (Finset.mem_filter.mp hn).2) fun _ _ _ _ hxy => (Prod.mk.inj hxy).2
  simpa [Finset.sum_boole] using (Nat.cast_le (α := ℝ)).mpr hcard_le

private theorem abs_cylinderAcc_blindLoop_target_le
    [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce] [DecidableEq RNonce]
    (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n)
    (r' k : ℕ) (table : List (SessionTicket N n × HybSlot n)) (st' : State) (n_c : RNonce)
    (used J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n)
    (hinv : ∀ p ∈ J, p ∈ used)
    (hih : ∀ (st1 : Option (State × ResumpReply N RNonce n))
        (used1 J1 : Finset (RNonce × RNonce)) (z1 : RNonce × RNonce → BitString n),
      (∀ p ∈ J1, p ∈ used1) →
      |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J1 z1
          (resumpBlindLoop true j q rmsVec0 H_ae H_res a B r' k table st1) -
        (1 / (2 ^ n : ℝ) ^ J1.card) *
          Pr[(resumpBlindLoop false j q rmsVec0 H_ae H_res a B r' k table st1).run
            fun _ => pure 0]| ≤
        ((used1.card * r' + r'.choose 2 : ℕ) : ℝ) /
          ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ J1.card)) :
    |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
        (ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
          ProbOracleComp.query (n_c, n_s) >>= fun sk =>
            resumpBlindLoop true j q rmsVec0 H_ae H_res a B r' k table
              (some (st', .resume (some ⟨n_s, sk⟩)))) -
      (1 / (2 ^ n : ℝ) ^ J.card) *
        Pr[(ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
          ProbOracleComp.sample ($ᵗ BitString n) >>= fun sk =>
            resumpBlindLoop false j q rmsVec0 H_ae H_res a B r' k table
              (some (st', .resume (some ⟨n_s, sk⟩)))).run fun _ => pure 0]| ≤
      ((used.card * (r' + 1) + (r' + 1).choose 2 : ℕ) : ℝ) /
        ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ J.card) := by
  let B0 : ℝ := (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ)
  rw [cylinderAcc_sample_unif_eq, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
    div_eq_inv_mul (∑ _, _), mul_left_comm (1 / (2 ^ n : ℝ) ^ J.card),
    Finset.mul_sum (s := Finset.univ) (a := 1 / (2 ^ n : ℝ) ^ J.card), ← mul_sub,
    abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun n_s _ => ?_).trans
      (abs_cylinderAcc_blindLoop_target_ite_le n r' n_c used J)) (by positivity)).trans_eq ?_
  · by_cases hm : (n_c, n_s) ∈ used
    · rw [ite_eq_left_iff.mpr fun hn => absurd hm hn]
      apply abs_cylinderAcc_blindUsed_le
    · rw [ite_eq_right_iff.mpr fun h => absurd h hm, run_bind, run_sample]
      have hnJ : (n_c, n_s) ∉ J := fun h => hm (hinv _ h)
      refine abs_cylinderAcc_blindQuery_unif_le J z hnJ _ _ (B := B0) fun sk => ?_
      simpa [Finset.card_insert_of_notMem hnJ, Finset.card_insert_of_notMem hm,
        B0, div_div, mul_comm (Fintype.card RNonce : ℝ)] using
        hih _ (insert (n_c, n_s) used) (insert (n_c, n_s) J) (Function.update z (n_c, n_s) sk)
          fun p hp => (Finset.mem_insert.mp hp).elim (fun h => h ▸ Finset.mem_insert_self _ _)
            (fun h => Finset.mem_insert_of_mem (hinv p h))
  · have hchoose : used.card + ((used.card + 1) * r' + r'.choose 2) =
        used.card * (r' + 1) + (r' + 1).choose 2 := by
      nlinarith [Nat.choose_succ_succ r' 1, Nat.choose_one_right r']
    simp only [← hchoose, Nat.cast_add, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := RNonce)),
      pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]

private noncomputable def blindCont [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce]
    (useReal : Bool) (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n)
    (r' k : ℕ) (table : List (SessionTicket N n × HybSlot n)) :
    ResumpAction N RNonce n State →
      ProbOracleComp (fun _ : RNonce × RNonce => BitString n) Bool
  | .done b => pure b
  | .query .issue st' =>
    ProbOracleComp.sample ($ᵗ SessionTicket N n) >>= fun tk =>
      resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' (k + 1)
        ((tk, slotOfIdx j q rmsVec0 k) :: table) (some (st', .issue tk))
  | .query (.resume tk n_c) st' => match lookupOpt table tk with
    | none => resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' k table
        (some (st', .resume none))
    | some .ideal =>
      ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
        ProbOracleComp.sample ($ᵗ BitString n) >>= fun sk =>
          resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' k table
            (some (st', .resume (some ⟨n_s, sk⟩)))
    | some .target =>
      ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
        (if useReal then ProbOracleComp.query (n_c, n_s)
          else ProbOracleComp.sample ($ᵗ BitString n)) >>= fun sk =>
            resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' k table
              (some (st', .resume (some ⟨n_s, sk⟩)))
    | some (.fixed rms) =>
      ProbOracleComp.sample ($ᵗ RNonce) >>= fun n_s =>
        resumpBlindLoop useReal j q rmsVec0 H_ae H_res a B r' k table
          (some (st', .resume (some ⟨n_s, H_res (a, rms, n_c, n_s)⟩)))

private theorem abs_cylinderAcc_blindLoop_succ_le
    [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce] [DecidableEq RNonce]
    (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n)
    (r' k : ℕ) (table : List (SessionTicket N n × HybSlot n))
    (st : Option (State × ResumpReply N RNonce n))
    (used J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n)
    (hinv : ∀ p ∈ J, p ∈ used)
    (hih : ∀ (k1 : ℕ) (table1 : List (SessionTicket N n × HybSlot n))
        (st1 : Option (State × ResumpReply N RNonce n))
        (used1 J1 : Finset (RNonce × RNonce)) (z1 : RNonce × RNonce → BitString n),
      (∀ p ∈ J1, p ∈ used1) →
      |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J1 z1
          (resumpBlindLoop true j q rmsVec0 H_ae H_res a B r' k1 table1 st1) -
        (1 / (2 ^ n : ℝ) ^ J1.card) *
          Pr[(resumpBlindLoop false j q rmsVec0 H_ae H_res a B r' k1 table1 st1).run
            fun _ => pure 0]| ≤
        ((used1.card * r' + r'.choose 2 : ℕ) : ℝ) /
          ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ J1.card)) :
    |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
        (resumpBlindLoop true j q rmsVec0 H_ae H_res a B (r' + 1) k table st) -
      (1 / (2 ^ n : ℝ) ^ J.card) *
        Pr[(resumpBlindLoop false j q rmsVec0 H_ae H_res a B (r' + 1) k table st).run
          fun _ => pure 0]| ≤
      ((used.card * (r' + 1) + (r' + 1).choose 2 : ℕ) : ℝ) /
        ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ J.card) := by
  let p1 : ProbComp (ResumpAction N RNonce n State) :=
    (ProbOracleComp.simulate (resSimHandler H_ae) (B (a, st))).run fun y => pure (H_res y)
  let g1 : ResumpAction N RNonce n State → ProbComp Bool := fun resp =>
    (blindCont false j q rmsVec0 H_ae H_res a B r' k table resp).run fun _ => pure 0
  let C1 : ℝ := ((used.card * (r' + 1) + (r' + 1).choose 2 : ℕ) : ℝ) /
    ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ J.card)
  have hmono : ((used.card * r' + r'.choose 2 : ℕ) : ℝ) /
      ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ J.card) ≤ C1 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ r'))
      (Nat.choose_le_succ r' 2)
  have hs := fun {α : Type} (μ : ProbComp α) =>
    abs_cylinderAcc_sample_sub_le (uniformOracle (RNonce × RNonce) (BitString n)) J z μ
      (c := 1 / (2 ^ n : ℝ) ^ J.card) (C := C1)
  rw [resumpBlindLoop, resumpBlindLoop, run_bind, run_sample]
  refine hs p1 _ g1 fun resp => ?_
  cases resp with
  | done b =>
    simpa [blindCont, g1, run_pure] using (abs_cylinderAcc_blindPure_bool J z b).trans_le (by
      positivity)
  | query qry st' => cases qry with
    | issue =>
      dsimp only [blindCont, g1]
      rw [run_bind, run_sample]
      exact hs ($ᵗ SessionTicket N n) _ _ fun _ => (hih (k + 1) _ _ used J z hinv).trans hmono
    | resume tk n_c =>
      dsimp only [blindCont, g1]
      cases lookupOpt table tk with
      | none => exact (hih k table _ used J z hinv).trans hmono
      | some slot => cases slot with
        | ideal =>
          dsimp only
          rw [run_bind, run_sample]
          refine hs ($ᵗ RNonce) _ _ fun _ => ?_
          rw [run_bind, run_sample]
          exact hs ($ᵗ BitString n) _ _ fun _ => (hih k table _ used J z hinv).trans hmono
        | fixed rms =>
          dsimp only
          rw [run_bind, run_sample]
          exact hs ($ᵗ RNonce) _ _ fun _ => (hih k table _ used J z hinv).trans hmono
        | target =>
          dsimp only
          exact abs_cylinderAcc_blindLoop_target_le j q rmsVec0 H_ae H_res a B r' k table st'
            n_c used J z hinv fun st1 used1 J1 z1 hinv1 => hih k table st1 used1 J1 z1 hinv1

private theorem abs_cylinderAcc_blindLoop_sub_ideal_le
    [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce] [DecidableEq RNonce]
    (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n) :
    ∀ (r k : ℕ) (table : List (SessionTicket N n × HybSlot n))
      (st : Option (State × ResumpReply N RNonce n))
      (used J : Finset (RNonce × RNonce)) (z : RNonce × RNonce → BitString n),
      (∀ p ∈ J, p ∈ used) →
      |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
          (resumpBlindLoop true j q rmsVec0 H_ae H_res a B r k table st) -
        (1 / (2 ^ n : ℝ) ^ J.card) *
          Pr[(resumpBlindLoop false j q rmsVec0 H_ae H_res a B r k table st).run
            fun _ => pure 0]| ≤
        ((used.card * r + r.choose 2 : ℕ) : ℝ) /
          ((Fintype.card RNonce : ℝ) * (2 ^ n : ℝ) ^ J.card)
  | 0, _, _, st, used, J, z, _ => by
    rw [resumpBlindLoop, resumpBlindLoop, run_bind, run_sample]
    let p0 : ProbComp (ResumpAction N RNonce n State) :=
      (ProbOracleComp.simulate (resSimHandler H_ae) (B (a, st))).run fun y => pure (H_res y)
    let f0 : ResumpAction N RNonce n State →
        ProbOracleComp (fun _ : RNonce × RNonce => BitString n) Bool
      | .done b => pure b
      | .query _ _ => pure false
    let g0 : ResumpAction N RNonce n State → ProbComp Bool := fun resp =>
      (f0 resp).run fun _ => pure 0
    change |cylinderAcc (uniformOracle (RNonce × RNonce) (BitString n)) J z
        (ProbOracleComp.sample p0 >>= f0) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[p0 >>= g0]| ≤ _
    refine (abs_cylinderAcc_sample_sub_le (uniformOracle (RNonce × RNonce) (BitString n)) J z p0
      f0 g0 (c := 1 / (2 ^ n : ℝ) ^ J.card) (C := 0) fun resp => ?_).trans (by positivity)
    cases resp with
    | query _ _ => simp [f0, g0, run_pure, cylinderAcc_pure_false]
    | done b => simpa [f0, g0, run_pure] using (abs_cylinderAcc_blindPure_bool J z b).le
  | r' + 1, k, table, st, used, J, z, hinv =>
    abs_cylinderAcc_blindLoop_succ_le j q rmsVec0 H_ae H_res a B r' k table st used J z hinv
      fun k1 table1 st1 used1 J1 z1 hinv1 =>
        abs_cylinderAcc_blindLoop_sub_ideal_le j q rmsVec0 H_ae H_res a B r' k1 table1 st1
          used1 J1 z1 hinv1

private theorem blindResump_avg_le
    [Fintype N] [Nonempty N] [DecidableEq N]
    [Fintype RNonce] [Nonempty RNonce] [DecidableEq RNonce]
    (j q : ℕ) (rmsVec0 : Fin q → BitString n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (a : Salt) (B : ResumpOnline Salt K N RNonce State n) :
    |(∑ f : RNonce × RNonce → BitString n,
        (uniformOracle (RNonce × RNonce) (BitString n) f).toReal *
          Pr[(resumpBlindLoop true j q rmsVec0 H_ae H_res a B q 0 [] none).run
            fun p => pure (f p)]) -
      ∑ f : RNonce × RNonce → BitString n,
        (uniformOracle (RNonce × RNonce) (BitString n) f).toReal *
          Pr[(resumpBlindLoop false j q rmsVec0 H_ae H_res a B q 0 [] none).run
            fun p => pure (f p)]| ≤
      ((q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) := by
  have hconst : ∑ f : RNonce × RNonce → BitString n,
      (uniformOracle (RNonce × RNonce) (BitString n) f).toReal *
        Pr[(resumpBlindLoop false j q rmsVec0 H_ae H_res a B q 0 [] none).run
          fun p => pure (f p)] =
      Pr[(resumpBlindLoop false j q rmsVec0 H_ae H_res a B q 0 [] none).run fun _ => pure 0] := by
    simp_rw [resumpBlindLoop_false_indep j q rmsVec0 H_ae H_res a B _ (fun _ => 0)]
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [hconst]
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, zero_mul, zero_add, pow_zero, div_one, one_mul, mul_one] using
    abs_cylinderAcc_blindLoop_sub_ideal_le j q rmsVec0 H_ae H_res a B q 0 [] none ∅ ∅
      (fun _ => fun _ => false) (fun _ hx => absurd hx (Finset.notMem_empty _))

end BlindCylinder

/-! ### Full Hop 2 Theorem (`bfrom_resump_mid_to_ideal_le`) -/

section MidToIdeal

variable {Salt K N RNonce State : Type} {n P q T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype N] [Nonempty N] [DecidableEq N]
  [Fintype RNonce] [Nonempty RNonce] [DecidableEq RNonce]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq RNonce] in
private theorem hybrid_step_agree_le
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (B : ResumpOnline Salt K N RNonce State n)
    (j : ℕ) (hj : j < q) (rmsVec0 : Fin q → BitString n)
    (side : Bool) (a : Salt) (rms_j : BitString n)
    (H_res : ResKdfDomain Salt RNonce n → BitString n) (f : RNonce × RNonce → BitString n) :
    |Pr[(resumpPreLoop (if side then j + 1 else j) q
          (Function.update rmsVec0 ⟨j, hj⟩ rms_j) a B q 0 [] none).run
          fun d => pure (combineOracle H_ae (plantOracle a rms_j H_res f) d)] -
        Pr[(resumpBlindLoop (!side) j q rmsVec0 H_ae H_res a B q 0 [] none).run
          fun p => pure (f p)]| ≤
      predHitProb H_res (fun y => decide (y.1 = a ∧ y.2.1 = rms_j))
        (resumpResLoop (!side) j q rmsVec0 H_ae a B f q 0 [] none) := by
  have h1 := run_resumpPreLoop_eq_resumpResLoop (!side) j q rmsVec0 ⟨j, hj⟩ rfl rms_j
    H_ae H_res a B f q 0 [] none
  have h2 := run_resumpResLoop_eq_resumpBlindLoop (!side) j q rmsVec0 H_ae H_res a B f q 0 [] none
  cases side with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_nil] at h1 h2 ⊢
    rw [h1, ← h2]
    exact abs_run_agree_sub_le (plantOracle a rms_j H_res f) H_res
      (fun y => decide (y.1 = a ∧ y.2.1 = rms_j))
      (fun ⟨ya, yk, _⟩ hp => by
        have hn : ¬ (ya = a ∧ yk = rms_j) := of_decide_eq_false hp
        simp [plantOracle, hn])
      _
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_nil] at h1 h2 ⊢
    rw [resumpPreLoop_succ_j_congr j q rmsVec0 ⟨j, hj⟩ rfl rms_j a B q 0 [] none, h1, ← h2]
    exact abs_run_agree_sub_le (plantOracle a rms_j H_res f) H_res
      (fun y => decide (y.1 = a ∧ y.2.1 = rms_j))
      (fun ⟨ya, yk, _⟩ hp => by
        have hn : ¬ (ya = a ∧ yk = rms_j) := of_decide_eq_false hp
        simp [plantOracle, hn])
      _

omit [Fintype Salt] [Nonempty Salt] [DecidableEq RNonce] in
private theorem hybrid_step_hit_sum_le
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    {B : ResumpOnline Salt K N RNonce State n} (hB : ∀ c, (B c).IsQueryBounded T)
    (j : ℕ) (rmsVec0 : Fin q → BitString n)
    (a : Salt) (H_res : ResKdfDomain Salt RNonce n → BitString n)
    (f : RNonce × RNonce → BitString n) :
    ∑ rms_j : BitString n,
      (predHitProb H_res (fun y => decide (y.1 = a ∧ y.2.1 = rms_j))
          (resumpResLoop false j q rmsVec0 H_ae a B f q 0 [] none) +
        predHitProb H_res (fun y => decide (y.1 = a ∧ y.2.1 = rms_j))
          (resumpResLoop true j q rmsVec0 H_ae a B f q 0 [] none)) ≤
      ((2 * ((q + 1) * (T + 1)) : ℕ) : ℝ) := by
  rw [Finset.sum_add_distrib]
  have hproj (rms_j : BitString n) :
      (fun y : ResKdfDomain Salt RNonce n => decide (y.1 = a ∧ y.2.1 = rms_j)) =
      fun y => decide ((if y.1 = a then some y.2.1 else none) = some rms_j) := funext fun y => by
    by_cases ha : y.1 = a
    · simp [ha]
    · simp [ha]
  simp_rw [hproj]
  have hb1 := sum_predHitProb_le H_res (fun y => if y.1 = a then some y.2.1 else none)
    (isQueryBounded_resumpResLoop false j q rmsVec0 H_ae a hB f q 0 [] none)
  have hb2 := sum_predHitProb_le H_res (fun y => if y.1 = a then some y.2.1 else none)
    (isQueryBounded_resumpResLoop true j q rmsVec0 H_ae a hB f q 0 [] none)
  push_cast at hb1 hb2 ⊢
  linarith

private theorem hybrid_step_rew
    (O : BitFixingOracle (ResKdfDomain Salt RNonce n) (BitString n) P)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (B : ResumpOnline Salt K N RNonce State n)
    (j : ℕ) (hj : j < q) (rmsVec0 : Fin q → BitString n) :
    (Game.advantage
      (O.toPMF.bind fun H_res => (PMF.uniformOfFintype (BitString n)).bind fun rms_j =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((resumpPreLoop j q (Function.update rmsVec0 ⟨j, hj⟩ rms_j)
            a B q 0 [] none).run fun d => pure (combineOracle H_ae H_res d)))
      (O.toPMF.bind fun H_res => (PMF.uniformOfFintype (BitString n)).bind fun rms_j =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((resumpPreLoop (j + 1) q (Function.update rmsVec0 ⟨j, hj⟩ rms_j)
            a B q 0 [] none).run fun d => pure (combineOracle H_ae H_res d))) : ℝ) =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (BitString n) : ℝ)⁻¹ *
        ∑ rms_j : BitString n, ∑ H_res, (O.toPMF H_res).toReal *
          (Pr[(resumpPreLoop j q (Function.update rmsVec0 ⟨j, hj⟩ rms_j) a B q 0 [] none).run
              fun d => pure (combineOracle H_ae H_res d)] -
            Pr[(resumpPreLoop (j + 1) q (Function.update rmsVec0 ⟨j, hj⟩ rms_j)
              a B q 0 [] none).run fun d => pure (combineOracle H_ae H_res d)])| := by
  have havg (k : ℕ) : (O.toPMF.bind fun H_res => (PMF.uniformOfFintype (BitString n)).bind
        fun rms_j => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((resumpPreLoop k q (Function.update rmsVec0 ⟨j, hj⟩ rms_j) a B q 0 []
            none).run fun d => pure (combineOracle H_ae H_res d))) true =
      ENNReal.ofReal ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (2 ^ n : ℝ)⁻¹ *
        ∑ rms_j : BitString n, ∑ H_res, (O.toPMF H_res).toReal *
          Pr[(resumpPreLoop k q (Function.update rmsVec0 ⟨j, hj⟩ rms_j) a B q 0 [] none).run
            fun d => pure (combineOracle H_ae H_res d)]) := by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ true)]
    congr 1
    simp only [Probability.PMF.bind_apply_toReal,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext rms_j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Probability.PMF.uniformOfFintype_apply_toReal, BitString, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, havg j, havg (j + 1),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ← mul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub, BitString, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private theorem bfrom_resump_hybrid_step_le
    (O : BitFixingOracle (ResKdfDomain Salt RNonce n) (BitString n) P)
    (H_ae : SaltedAEDomain Salt K N n → BitString n)
    (B : ResumpOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T)
    (j : ℕ) (hj : j < q) (rmsVec0 : Fin q → BitString n) :
    (Game.advantage
      (O.toPMF.bind fun H_res => (PMF.uniformOfFintype (BitString n)).bind fun rms_j =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((resumpPreLoop j q (Function.update rmsVec0 ⟨j, hj⟩ rms_j)
            a B q 0 [] none).run fun d => pure (combineOracle H_ae H_res d)))
      (O.toPMF.bind fun H_res => (PMF.uniformOfFintype (BitString n)).bind fun rms_j =>
        (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((resumpPreLoop (j + 1) q (Function.update rmsVec0 ⟨j, hj⟩ rms_j)
            a B q 0 [] none).run fun d => pure (combineOracle H_ae H_res d))) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ)) +
        ((2 * ((q + 1) * (T + 1)) : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) := by
  rw [hybrid_step_rew O H_ae B j hj rmsVec0]
  refine (bfrom_slice_avg_diff_le O
    (fun side a rms_j H_res => Pr[(resumpPreLoop (if side then j + 1 else j) q
      (Function.update rmsVec0 ⟨j, hj⟩ rms_j) a B q 0 [] none).run
      fun d => pure (combineOracle H_ae H_res d)])
    (fun side a _ H_res f =>
      Pr[(resumpBlindLoop (!side) j q rmsVec0 H_ae H_res a B q 0 [] none).run
        fun p => pure (f p)])
    (fun side a rms_j H_res f =>
      predHitProb H_res (fun y => decide (y.1 = a ∧ y.2.1 = rms_j))
        (resumpResLoop (!side) j q rmsVec0 H_ae a B f q 0 [] none))
    (fun _ _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (budget := ((2 * ((q + 1) * (T + 1)) : ℕ) : ℝ))
    (err := ((q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ))
    (hybrid_step_agree_le H_ae B j hj rmsVec0)
    (fun a H_res f => by simpa [add_comm] using hybrid_step_hit_sum_le H_ae hB j rmsVec0 a H_res f)
    (fun a _ H_res => blindResump_avg_le j q rmsVec0 H_ae H_res a B)).trans_eq ?_
  simp [BitString, Fintype.card_bool, Fintype.card_fin]

private theorem advantage_telescope (f : ℕ → Game) :
    ∀ k : ℕ, (Game.advantage (f 0) (f k) : ℝ) ≤
      ∑ j ∈ Finset.range k, (Game.advantage (f j) (f (j + 1)) : ℝ)
  | 0 => by simp
  | k + 1 => by
    have htri : (Game.advantage (f 0) (f (k + 1)) : ℝ) ≤
        (Game.advantage (f 0) (f k) : ℝ) + (Game.advantage (f k) (f (k + 1)) : ℝ) := by
      exact_mod_cast Game.advantage_triangle (f 0) (f k) (f (k + 1))
    rw [Finset.sum_range_succ]
    linarith [advantage_telescope f k]

private noncomputable def hybGame [DecidableEq K] (q : ℕ)
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : ResumpOnline Salt K N RNonce State n)
    (H_ae : SaltedAEDomain Salt K N n → BitString n) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin q → BitString n)).bind fun rmsVec =>
    (splitRes O).toPMF.bind fun H_res => (PMF.uniformOfFintype Salt).bind fun a =>
      ProbComp.eval ((resumpPreLoop j q rmsVec a B q 0 [] none).run
        fun d => pure (combineOracle H_ae H_res d))

private theorem bfrom_resumpMid_eq_hyb [Fintype K] [DecidableEq K]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : ResumpOnline Salt K N RNonce State n) :
    bfromGame O (resumpMidExp q) B =
      (splitAE O).toPMF.bind fun H_ae => hybGame q O B H_ae 0 := by
  unfold bfromGame evalAgainstOracle hybGame
  rw [toPMF_split_eq O, PMF.bind_bind]
  refine congrArg ((splitAE O).toPMF.bind ·) (funext fun H_ae => ?_)
  rw [PMF.bind_map, PMF.bind_comm]
  dsimp only [Function.comp_def, resumpMidExp]
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hloop (a : Salt) (H_res : ResKdfDomain Salt RNonce n → BitString n) :
      ProbComp.eval ((resumpMidLoop a B q [] none).run fun d => pure (combineOracle H_ae H_res d)) =
        (PMF.uniformOfFintype (Fin q → BitString n)).bind fun rmsVec =>
          ProbComp.eval ((resumpPreLoop 0 q rmsVec a B q 0 [] none).run
            fun d => pure (combineOracle H_ae H_res d)) := by
    simpa using (eval_resumpPreLoop_zero_eq_mid (combineOracle H_ae H_res) q a B q 0
      (Nat.zero_add q).le [] none).symm
  simp_rw [hloop, PMF.bind_comm (splitRes O).toPMF, PMF.bind_comm (PMF.uniformOfFintype Salt)]

private theorem bfrom_resumpIdeal_eq_hyb [Fintype K] [DecidableEq K]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : ResumpOnline Salt K N RNonce State n) :
    bfromGame O (resumpIdealExp q) B =
      (splitAE O).toPMF.bind fun H_ae => hybGame q O B H_ae q := by
  unfold bfromGame evalAgainstOracle hybGame
  rw [toPMF_split_eq O, PMF.bind_bind]
  refine congrArg ((splitAE O).toPMF.bind ·) (funext fun H_ae => ?_)
  rw [PMF.bind_map]
  dsimp only [Function.comp_def]
  have hq_eq : ∀ rmsVec a, resumpPreLoop q q rmsVec a B q 0 [] none =
      resumpIdealLoop a B q [] none := fun rmsVec a => by
    simpa using resumpPreLoop_q_eq_ideal q rmsVec a B q 0 [] none (fun _ h => nomatch h)
  simp_rw [hq_eq, PMF.bind_const]
  refine congrArg ((splitRes O).toPMF.bind ·) (funext fun H_res => ?_)
  unfold resumpIdealExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- **Hop 2 (`BF-ROM` Intermediate Session Table to Ideal Resumption Key).** -/
public theorem bfrom_resump_mid_to_ideal_le [Fintype K] [DecidableEq K]
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : ResumpOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (resumpMidExp q) B)
      (bfromGame O (resumpIdealExp q) B) : ℝ) ≤
      ((q : ℝ) * (P : ℝ)) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ)) +
        ((2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((q * (q.choose 2) : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) := by
  rw [bfrom_resumpMid_eq_hyb, bfrom_resumpIdeal_eq_hyb]
  refine (Game.advantage_bind_le (splitAE O).toPMF _ _ (ε := ∑ _j ∈ Finset.range q,
    ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ)) +
      ((2 * ((q + 1) * (T + 1)) : ℕ) : ℝ) / (2 ^ n : ℝ) +
      ((q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ))) fun H_ae =>
    (advantage_telescope (hybGame q O B H_ae) q).trans
      (Finset.sum_le_sum fun j hj => ?_)).trans_eq ?_
  · have hrew (k : ℕ) : hybGame q O B H_ae k = (PMF.uniformOfFintype (Fin q → BitString n)).bind
        fun rmsVec0 => (splitRes O).toPMF.bind fun H_res =>
          (PMF.uniformOfFintype (BitString n)).bind fun rms_j =>
            (PMF.uniformOfFintype Salt).bind fun a =>
              ProbComp.eval ((resumpPreLoop k q
                (Function.update rmsVec0 ⟨j, Finset.mem_range.mp hj⟩ rms_j)
                a B q 0 [] none).run fun d => pure (combineOracle H_ae H_res d)) := by
      dsimp only [hybGame]
      conv_lhs => rw [← Probability.PMF.uniformOfFintype_update (ι := Fin q) (γ := BitString n)
        ⟨j, Finset.mem_range.mp hj⟩]
      simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      rw [PMF.bind_comm (PMF.uniformOfFintype (BitString n))]
      exact congrArg ((PMF.uniformOfFintype (Fin q → BitString n)).bind ·) (funext fun rmsVec0 =>
        PMF.bind_comm (PMF.uniformOfFintype (BitString n)) (splitRes O).toPMF _)
    rw [hrew j, hrew (j + 1)]
    exact Game.advantage_bind_le (PMF.uniformOfFintype (Fin q → BitString n)) _ _ fun rmsVec0 =>
      bfrom_resump_hybrid_step_le (splitRes O) H_ae B hB j (Finset.mem_range.mp hj) rmsVec0
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

end MidToIdeal

end Cslib.Crypto.AIROM.SaltedSessionResump
