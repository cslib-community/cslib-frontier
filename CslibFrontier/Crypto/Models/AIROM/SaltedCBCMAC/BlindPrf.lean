/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.BlindPlant
import CslibFrontier.Crypto.Models.AIROM.SaltedCBCMAC.Collision
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blind-Slice PRF Bound for Salted Domain-Separated CBC-MAC

Internal helper module bounding the blind real-versus-ideal gap by the inner-CBC collision
probability and combining it with `BlindPlant` via `SaltedSlice.bfrom_slice_avg_le`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindPrf

variable {Salt K State : Type} {L m : ℕ}

private def splitBoolOracle (f0 f1 : BitString m → BitString m) :
    SaltedCBCMACInput m → BitString m :=
  fun (b, x) => if b then f1 x else f0 x

private def splitBoolOracle_equiv :
    (BitString m → BitString m) × (BitString m → BitString m) ≃
      (SaltedCBCMACInput m → BitString m) where
  toFun p := splitBoolOracle p.1 p.2
  invFun f := (fun x => f (false, x), fun x => f (true, x))
  left_inv _ := by ext _ <;> simp [splitBoolOracle]
  right_inv _ := by
    funext ⟨b, _⟩
    cases b <;> simp [splitBoolOracle]

private noncomputable def blindCBCMACF1Loop
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f0 : BitString m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ℕ → List (BoundedMsg L m × BitString m) → Option (State × BitString m) →
      ProbOracleComp (fun _ : BitString m => BitString m) Bool
  | 0, _, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, log, st => do
    match ← ProbOracleComp.sample ((B (a, st)).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl (msg, st') =>
      match log.lookup msg with
      | some t => blindCBCMACF1Loop H f0 a B r' log (some (st', t))
      | none =>
        let t ← ProbOracleComp.query (saltedCBCChain (fun x => f0 x.2) 0 msg.val)
        blindCBCMACF1Loop H f0 a B r' ((msg, t) :: log) (some (st', t))

private theorem blindCBCMACF1Loop_run_eq
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f0 f1 : BitString m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)),
      Pr[(blindCBCMACF1Loop H f0 a B r log st).run fun x => pure (f1 x)] =
        Pr[blindCBCMACRealLoop H (splitBoolOracle f0 f1) a B r log st]
  | 0, _, _ => by
    simp only [blindCBCMACF1Loop, blindCBCMACRealLoop_zero, run_bind, run_sample]
    rw [prob_bind_tsum, prob_bind_tsum]
    exact tsum_congr fun resp => by cases resp <;> simp
  | r' + 1, log, st => by
    simp only [blindCBCMACF1Loop, blindCBCMACRealLoop_succ, run_bind, run_sample]
    rw [prob_bind_tsum, prob_bind_tsum]
    refine tsum_congr fun resp => congrArg _ ?_
    cases resp with
    | inr _ => simp
    | inl p =>
      cases hlk : log.lookup p.1 with
      | some t =>
        simp only [hlk]
        exact blindCBCMACF1Loop_run_eq H f0 f1 a B r' log (some (p.2, t))
      | none =>
        have hch : ∀ (c : BitString m) (ms : List (BitString m)),
            saltedCBCChain (splitBoolOracle f0 f1) c ms =
              saltedCBCChain (fun x => f0 x.2) c ms := by
          intro c ms
          induction ms generalizing c with
          | nil => rfl
          | cons y ys ih => simp [saltedCBCChain, splitBoolOracle, ih]
        simp only [hlk, run_bind, run_query, pure_bind, saltedCBCMAC, splitBoolOracle,
          ↓reduceIte, hch]
        exact blindCBCMACF1Loop_run_eq H f0 f1 a B r'
          ((p.1, f1 (saltedCBCChain (fun x => f0 x.2) 0 p.1.val)) :: log)
          (some (p.2, f1 (saltedCBCChain (fun x => f0 x.2) 0 p.1.val)))

private noncomputable def traceIdealLoop
    (H : SaltedCBCMACDomain Salt K m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ℕ → List (BoundedMsg L m × BitString m) → Option (State × BitString m) →
      ProbComp (List (BoundedMsg L m))
  | 0, log, _ => pure (log.map Prod.fst)
  | r' + 1, log, st => do
    match ← (B (a, st)).run fun x => pure (H x) with
    | .inr _ => pure (log.map Prod.fst)
    | .inl (msg, st') =>
      match log.lookup msg with
      | some t => traceIdealLoop H a B r' log (some (st', t))
      | none =>
        let t ← $ᵗ BitString m
        traceIdealLoop H a B r' ((msg, t) :: log) (some (st', t))

private noncomputable def badCBCMACLoop
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f0 : BitString m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (r : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)) :
    ProbComp Bool := do
  let msgs ← traceIdealLoop H a B r log st
  pure (decide (¬ (msgs.map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup))

private theorem traceIdealLoop_preserves_suffix
    (H : SaltedCBCMACDomain Salt K m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m))
      (msgs : List (BoundedMsg L m)),
      msgs ∈ (ProbComp.eval (traceIdealLoop H a B r log st)).support →
      ∃ tail, msgs = tail ++ log.map Prod.fst
  | 0, _, _, _, hm => by
    simp only [traceIdealLoop, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
    exact ⟨[], by simp [hm]⟩
  | r' + 1, log, st, msgs, hm => by
    simp only [traceIdealLoop, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨resp, _, hm⟩ := hm
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
      exact ⟨[], by simp [hm]⟩
    | inl p =>
      cases hlk : log.lookup p.1 with
      | some t =>
        simp only [hlk] at hm
        exact traceIdealLoop_preserves_suffix H a B r' log (some (p.2, t)) msgs hm
      | none =>
        simp only [hlk, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
        obtain ⟨t, _, hm⟩ := hm
        obtain ⟨tail, ht⟩ := traceIdealLoop_preserves_suffix H a B r'
          ((p.1, t) :: log) (some (p.2, t)) msgs hm
        exact ⟨tail ++ [p.1], by simpa [List.append_assoc] using ht⟩

private theorem badCBCMACLoop_of_not_nodup
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f0 : BitString m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)),
      ¬ ((log.map Prod.fst).map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup →
      Pr[badCBCMACLoop H f0 a B r log st] = 1
  | 0, _, _, hnot => by
    rw [badCBCMACLoop, traceIdealLoop, pure_bind, ProbComp.eval_pure, PMF.pure_apply,
      ite_eq_left (by simpa [List.map_map, Function.comp_def] using hnot), ENNReal.toReal_one]
  | r' + 1, log, st, hnot => by
    rw [badCBCMACLoop, prob_bind_tsum]
    have hsum : (∑' msgs : List (BoundedMsg L m),
        ((ProbComp.eval (traceIdealLoop H a B (r' + 1) log st)) msgs).toReal *
          Pr[pure (decide (¬ (msgs.map fun ms =>
            saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup))]) =
        ∑' msgs : List (BoundedMsg L m),
          ((ProbComp.eval (traceIdealLoop H a B (r' + 1) log st)) msgs).toReal :=
      tsum_congr fun msgs => by
        by_cases hm : msgs ∈ (ProbComp.eval (traceIdealLoop H a B (r' + 1) log st)).support
        · obtain ⟨tail, rfl⟩ := traceIdealLoop_preserves_suffix H a B (r' + 1) log st msgs hm
          have hn : ¬ ((tail ++ log.map Prod.fst).map fun ms =>
              saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup := fun hnd => by
            rw [List.map_append, List.nodup_append] at hnd
            exact hnot hnd.2.1
          rw [ProbComp.eval_pure, PMF.pure_apply, decide_eq_true hn, ite_eq_left rfl,
            ENNReal.toReal_one, mul_one]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, ENNReal.toReal_zero, zero_mul]
    rw [hsum, Probability.PMF.tsum_toReal]

private theorem tsum_bind_unifFin_mul {α : Type} {d : ℕ}
    (cont : Fin (d + 1) → ProbComp α) (e : α → ℝ) (he : ∀ v, 0 ≤ e v ∧ e v ≤ 1) :
    ∑' v, (ProbComp.eval (PFunctor.FreeM.bind (OracleComp.query d) cont) v).toReal * e v =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), ∑' v, (ProbComp.eval (cont c) v).toReal * e v := by
  have hbind : ProbComp.eval (PFunctor.FreeM.bind (OracleComp.query d) cont) =
      (ProbComp.eval (ProbComp.unifFin d)).bind fun c => ProbComp.eval (cont c) := by
    change ProbComp.eval (ProbComp.unifFin d >>= cont) = _
    exact ProbComp.eval_bind _ _
  have hsum_c (c : Fin (d + 1)) :
      Summable fun v =>
        ((ProbComp.unifFin d).eval c).toReal * ((ProbComp.eval (cont c)) v).toReal * e v :=
    Summable.of_nonneg_of_le
      (fun v => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (he v).1)
      (fun v => mul_le_of_le_one_right
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (he v).2)
      ((Probability.PMF.summable_toReal (ProbComp.eval (cont c))).mul_left _)
  rw [hbind]
  simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (f := fun c v =>
    ((ProbComp.unifFin d).eval c).toReal * ((ProbComp.eval (cont c)) v).toReal * e v)
    (fun c _ => hsum_c c), ProbComp.eval_unifFin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [mul_assoc, tsum_mul_left, Probability.PMF.uniformOfFintype_apply_toReal,
    Fintype.card_fin]

private theorem abs_cylinderAcc_sample_sub_tsum_le {α : Type}
    (J : Finset (BitString m)) (z : BitString m → BitString m)
    (p : ProbComp α) (f : α → ProbOracleComp (fun _ : BitString m => BitString m) Bool)
    (g : α → ProbComp Bool) (e : α → ℝ) (he : ∀ v, 0 ≤ e v ∧ e v ≤ 1)
    (hpt : ∀ v, |cylinderAcc (uniformOracle (BitString m) (BitString m)) J z (f v) -
      (1 / (2 ^ m : ℝ) ^ J.card) * Pr[g v]| ≤ (1 / (2 ^ m : ℝ) ^ J.card) * e v) :
    (|cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
        (ProbOracleComp.sample p >>= f) - (1 / (2 ^ m : ℝ) ^ J.card) * Pr[p >>= g]|) ≤
      (1 / (2 ^ m : ℝ) ^ J.card) * ∑' v, (ProbComp.eval p v).toReal * e v := by
  induction p using OracleComp.induction with
  | pure v =>
    have hts : ∑' v', (ProbComp.eval (pure v) v').toReal * e v' = e v := by
      rw [tsum_eq_single v]
      · simp [ProbComp.eval_pure]
      · intro v' hne
        simp [ProbComp.eval_pure, PMF.pure_apply, hne]
    exact (hpt v).trans_eq (by rw [hts])
  | query_bind d cont ih =>
    have hrew_sample :
        ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query d) cont) >>= f =
          OracleComp.query (Sum.inl d) >>= fun c => ProbOracleComp.sample (cont c) >>= f := by
      rw [show ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query d) cont) =
          OracleComp.query (Sum.inl d) >>= fun c => ProbOracleComp.sample (cont c) from
            OracleComp.substitute_bind _ _ _]
      exact bind_assoc (m := ProbOracleComp (fun _ : BitString m => BitString m)) _ _ _
    have hunif (next : Fin (d + 1) → ProbComp Bool) :
        Pr[OracleComp.query d >>= next] =
          ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (d + 1), Pr[next c] := by
      change Pr[ProbComp.unifFin d >>= next] = _
      rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]
    rw [hrew_sample,
      show PFunctor.FreeM.bind (OracleComp.query d) cont >>= g =
        OracleComp.query d >>= fun c => cont c >>= g from bind_assoc (m := ProbComp) _ _ _,
      cylinderAcc_query_inl, hunif, tsum_bind_unifFin_mul cont e he,
      mul_left_comm (1 / (2 ^ m : ℝ) ^ J.card), mul_left_comm (1 / (2 ^ m : ℝ) ^ J.card),
      ← mul_sub, abs_mul, abs_of_nonneg (by positivity), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => ih c

private theorem blindF1_fresh_coll_le
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f0 : BitString m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (p : BoundedMsg L m × State)
    (z : BitString m → BitString m)
    (hc : saltedCBCChain (fun x => f0 x.2) 0 p.1.val ∈
      ((log.map Prod.fst).map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).toFinset) :
    let J := ((log.map Prod.fst).map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).toFinset
    let c := saltedCBCChain (fun x => f0 x.2) 0 p.1.val
    (|cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
        (ProbOracleComp.query c >>= fun t =>
          blindCBCMACF1Loop H f0 a B r' ((p.1, t) :: log) (some (p.2, t))) -
      (1 / (2 ^ m : ℝ) ^ J.card) *
        Pr[(ProbOracleComp.sample ($ᵗ BitString m) >>= fun t =>
          saltedCBCMACPrfIdealLoop a B r' ((p.1, t) :: log) (some (p.2, t))).run
          fun x => pure (H x)]|) ≤
      (1 / (2 ^ m : ℝ) ^ J.card) *
        ((2 ^ m : ℝ)⁻¹ * ∑ t : BitString m,
          Pr[badCBCMACLoop H f0 a B r' ((p.1, t) :: log) (some (p.2, t))]) := by
  intro J c
  have hcard : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by simp [BitString]
  have hnot_nd (t : BitString m) : ¬ ((((p.1, t) :: log).map Prod.fst).map
      fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup := by
    simp only [List.map_cons, List.nodup_cons, not_and]
    intro hmem
    obtain ⟨ms, hms, hcs⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact absurd (List.mem_map.mpr ⟨ms, hms, hcs⟩) hmem
  have hbad1 (t : BitString m) :
      Pr[badCBCMACLoop H f0 a B r' ((p.1, t) :: log) (some (p.2, t))] = 1 :=
    badCBCMACLoop_of_not_nodup H f0 a B r' _ _ (hnot_nd t)
  simp_rw [hbad1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one,
    inv_mul_cancel₀ (by positivity), mul_one]
  let lhs := cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
    (ProbOracleComp.query c >>= fun t =>
      blindCBCMACF1Loop H f0 a B r' ((p.1, t) :: log) (some (p.2, t)))
  let pr := Pr[(ProbOracleComp.sample ($ᵗ BitString m) >>= fun t =>
    saltedCBCMACPrfIdealLoop a B r' ((p.1, t) :: log) (some (p.2, t))).run fun x => pure (H x)]
  have h1 : lhs ≤ 1 / (2 ^ m : ℝ) ^ J.card :=
    (cylinderAcc_le_cylinder _ _ _ _).trans_eq (by rw [uniformOracle_cylinder_toReal, hcard])
  have h2 : (1 / (2 ^ m : ℝ) ^ J.card) * pr ≤ 1 / (2 ^ m : ℝ) ^ J.card :=
    mul_le_of_le_one_right (by positivity) (Probability.PMF.toReal_apply_le_one _ _)
  have h1nn : 0 ≤ lhs := cylinderAcc_nonneg _ _ _ _
  have h2nn : 0 ≤ (1 / (2 ^ m : ℝ) ^ J.card) * pr := by positivity
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem blindF1_fresh_nocoll_le
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f0 : BitString m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (p : BoundedMsg L m × State)
    (z : BitString m → BitString m)
    (hc : saltedCBCChain (fun x => f0 x.2) 0 p.1.val ∉
      ((log.map Prod.fst).map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).toFinset)
    (ih : ∀ (t : BitString m),
      let J' := ((((p.1, t) :: log).map Prod.fst).map
        fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).toFinset
      (|cylinderAcc (uniformOracle (BitString m) (BitString m)) J' (Function.update z
          (saltedCBCChain (fun x => f0 x.2) 0 p.1.val) t)
          (blindCBCMACF1Loop H f0 a B r' ((p.1, t) :: log) (some (p.2, t))) -
        (1 / (2 ^ m : ℝ) ^ J'.card) *
          Pr[(saltedCBCMACPrfIdealLoop a B r' ((p.1, t) :: log) (some (p.2, t))).run
            fun x => pure (H x)]|) ≤
        (1 / (2 ^ m : ℝ) ^ J'.card) *
          Pr[badCBCMACLoop H f0 a B r' ((p.1, t) :: log) (some (p.2, t))]) :
    let J := ((log.map Prod.fst).map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).toFinset
    let c := saltedCBCChain (fun x => f0 x.2) 0 p.1.val
    (|cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
        (ProbOracleComp.query c >>= fun t =>
          blindCBCMACF1Loop H f0 a B r' ((p.1, t) :: log) (some (p.2, t))) -
      (1 / (2 ^ m : ℝ) ^ J.card) *
        Pr[(ProbOracleComp.sample ($ᵗ BitString m) >>= fun t =>
          saltedCBCMACPrfIdealLoop a B r' ((p.1, t) :: log) (some (p.2, t))).run
          fun x => pure (H x)]|) ≤
      (1 / (2 ^ m : ℝ) ^ J.card) *
        ((2 ^ m : ℝ)⁻¹ * ∑ t : BitString m,
          Pr[badCBCMACLoop H f0 a B r' ((p.1, t) :: log) (some (p.2, t))]) := by
  intro J c
  have hcard : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by simp [BitString]
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr c) >>= _) - _| ≤ _
  rw [cylinderAcc_split_coord _ z hc, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard]
  rw [div_eq_inv_mul (a := ∑ _, _), one_div,
    mul_left_comm ((2 ^ m : ℝ) ^ J.card)⁻¹, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_left_comm ((2 ^ m : ℝ) ^ J.card)⁻¹, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have hJins : ((((p.1, t) :: log).map Prod.fst).map
      fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).toFinset = insert c J := by
    simp [J, c]
  have hfac : (2 ^ m : ℝ)⁻¹ * ((2 ^ m : ℝ) ^ J.card)⁻¹ =
      1 / (2 ^ m : ℝ) ^ (insert c J).card := by
    rw [Finset.card_insert_of_notMem (s := J) (a := c) hc, pow_succ]
    field_simp [(by positivity : (0 : ℝ) < 2 ^ m).ne']
  rw [← mul_assoc, ← mul_assoc, hfac]
  simpa only [hJins, J, c] using ih t

private noncomputable def badEFun
    (H : SaltedCBCMACDomain Salt K m → BitString m) (f0 : BitString m → BitString m)
    (a : Salt) (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) : (BoundedMsg L m × State) ⊕ Bool → ℝ
  | .inr _ => if ((log.map Prod.fst).map
      fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup then (0 : ℝ) else 1
  | .inl (msg, st') =>
    match log.lookup msg with
    | some t => Pr[badCBCMACLoop H f0 a B r' log (some (st', t))]
    | none => (2 ^ m : ℝ)⁻¹ * ∑ t : BitString m,
        Pr[badCBCMACLoop H f0 a B r' ((msg, t) :: log) (some (st', t))]

private theorem badCBCMACLoop_succ_eq
    (H : SaltedCBCMACDomain Salt K m → BitString m) (f0 : BitString m → BitString m)
    (a : Salt) (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m)) :
    Pr[badCBCMACLoop H f0 a B (r' + 1) log st] =
      ∑' resp, (ProbComp.eval ((B (a, st)).run fun x => pure (H x)) resp).toReal *
        badEFun H f0 a B r' log resp := by
  have hcard : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by simp [BitString]
  rw [badCBCMACLoop, traceIdealLoop, bind_assoc, prob_bind_tsum]
  refine tsum_congr fun resp => congrArg _ ?_
  cases resp with
  | inr _ =>
    dsimp only [badEFun]
    by_cases hnd : ((log.map Prod.fst).map
        fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup
    · rw [pure_bind, ProbComp.eval_pure, PMF.pure_apply, ite_eq_left hnd,
        decide_eq_false (not_not.mpr hnd), ite_eq_right (by decide), ENNReal.toReal_zero]
    · rw [pure_bind, ProbComp.eval_pure, PMF.pure_apply, ite_eq_right hnd,
        decide_eq_true hnd, ite_eq_left rfl, ENNReal.toReal_one]
  | inl p =>
    dsimp only [badEFun]
    cases log.lookup p.1 with
    | some _ => rfl
    | none =>
      simp only [bind_assoc, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard, div_eq_inv_mul,
        badCBCMACLoop]

private theorem badEFun_bounds
    (H : SaltedCBCMACDomain Salt K m → BitString m) (f0 : BitString m → BitString m)
    (a : Salt) (B : SaltedCBCMACPrfOnline Salt K State L m) (r' : ℕ)
    (log : List (BoundedMsg L m × BitString m)) (resp : (BoundedMsg L m × State) ⊕ Bool) :
    0 ≤ badEFun H f0 a B r' log resp ∧ badEFun H f0 a B r' log resp ≤ 1 := by
  have hcard : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by simp [BitString]
  cases resp with
  | inr _ =>
    dsimp only [badEFun]
    split_ifs <;> norm_num
  | inl p =>
    dsimp only [badEFun]
    cases log.lookup p.1 with
    | some _ => exact ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
    | none =>
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg),
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
          Probability.PMF.toReal_apply_le_one _ _) (by positivity)).trans_eq ?_⟩
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one,
        inv_mul_cancel₀ (by positivity)]

private theorem abs_cylinderAcc_blindF1_sub_ideal_le
    (H : SaltedCBCMACDomain Salt K m → BitString m)
    (f0 : BitString m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m))
      (z : BitString m → BitString m),
      let J := ((log.map Prod.fst).map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).toFinset
      (|cylinderAcc (uniformOracle (BitString m) (BitString m)) J z
          (blindCBCMACF1Loop H f0 a B r log st) -
        (1 / (2 ^ m : ℝ) ^ J.card) *
          Pr[(saltedCBCMACPrfIdealLoop a B r log st).run fun x => pure (H x)]|) ≤
        (1 / (2 ^ m : ℝ) ^ J.card) * Pr[badCBCMACLoop H f0 a B r log st]
  | 0, _, _, z => by
    intro J
    rw [blindCBCMACF1Loop, saltedCBCMACPrfIdealLoop, run_bind]
    refine (abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun
      | .inl _ => by simp [cylinderAcc_pure_false]
      | .inr false => by simp [cylinderAcc_pure_false]
      | .inr true => by
        rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal]
        simp [BitString]).trans (by positivity)
  | r' + 1, log, st, z => by
    intro J
    have hcard : (Fintype.card (BitString m) : ℝ) = (2 ^ m : ℝ) := by simp [BitString]
    rw [badCBCMACLoop_succ_eq, blindCBCMACF1Loop, saltedCBCMACPrfIdealLoop, run_bind]
    refine abs_cylinderAcc_sample_sub_tsum_le J z _ _ _ (badEFun H f0 a B r' log)
      (badEFun_bounds H f0 a B r' log) fun
      | .inr false => by
        dsimp only [badEFun]
        simp only [cylinderAcc_pure_false, run_pure, ProbComp.eval_pure, PMF.pure_apply,
          Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero, sub_self, abs_zero]
        split_ifs <;> positivity
      | .inr true => by
        dsimp only [badEFun]
        rw [cylinderAcc_pure_true, uniformOracle_cylinder_toReal, hcard]
        simp only [run_pure, ProbComp.eval_pure, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
          mul_one, sub_self, abs_zero]
        split_ifs <;> positivity
      | .inl p => by
        dsimp only [badEFun]
        cases hlk : log.lookup p.1 with
        | some t =>
          simpa only [J, hlk] using
            abs_cylinderAcc_blindF1_sub_ideal_le H f0 a B r' log (some (p.2, t)) z
        | none =>
          set c := saltedCBCChain (fun x => f0 x.2) 0 p.1.val
          by_cases hc : c ∈ J
          · exact blindF1_fresh_coll_le H f0 a B r' log p z hc
          · exact blindF1_fresh_nocoll_le H f0 a B r' log p z hc fun t =>
              abs_cylinderAcc_blindF1_sub_ideal_le H f0 a B r' ((p.1, t) :: log) (some (p.2, t))
                (Function.update z c t)

private theorem traceIdealLoop_support_spec
    (H : SaltedCBCMACDomain Salt K m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) :
    ∀ (r : ℕ) (log : List (BoundedMsg L m × BitString m)) (st : Option (State × BitString m))
      (msgs : List (BoundedMsg L m)),
      (log.map Prod.fst).Nodup →
      msgs ∈ (ProbComp.eval (traceIdealLoop H a B r log st)).support →
      msgs.Nodup ∧ msgs.length ≤ log.length + r
  | 0, _, _, _, hnd, hm => by
    simp only [traceIdealLoop, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
    subst hm
    exact ⟨hnd, by simp⟩
  | r' + 1, log, st, msgs, hnd, hm => by
    simp only [traceIdealLoop, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
    obtain ⟨resp, _, hm⟩ := hm
    cases resp with
    | inr _ =>
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
      subst hm
      exact ⟨hnd, by simp⟩
    | inl p =>
      cases hlk : log.lookup p.1 with
      | some t =>
        simp only [hlk] at hm
        obtain ⟨h1, h2⟩ := traceIdealLoop_support_spec H a B r' log (some (p.2, t)) msgs hnd hm
        exact ⟨h1, by omega⟩
      | none =>
        simp only [hlk, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hm
        obtain ⟨t, _, hm⟩ := hm
        have hnotMem : p.1 ∉ log.map Prod.fst := fun h => by
          obtain ⟨q, hq, hqp⟩ := List.mem_map.mp h
          have hne := (List.lookup_eq_none_iff.mp hlk) q hq
          simp [hqp] at hne
        obtain ⟨h1, h2⟩ := traceIdealLoop_support_spec H a B r' ((p.1, t) :: log) (some (p.2, t))
          msgs (by simp [hnd, hnotMem]) hm
        exact ⟨h1, by
          simp at h2
          omega⟩

private theorem avg_badCBCMACLoop_eq_tsum
    (H : SaltedCBCMACDomain Salt K m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (q : ℕ) :
    ∑ f0 : BitString m → BitString m,
        (uniformOracle (BitString m) (BitString m) f0).toReal *
          Pr[badCBCMACLoop H f0 a B q [] none] =
      ∑' msgs, ∑ f0 : BitString m → BitString m,
        ((ProbComp.eval (traceIdealLoop H a B q [] none)) msgs).toReal *
          ((uniformOracle (BitString m) (BitString m) f0).toReal *
            if (msgs.map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup
            then (0 : ℝ) else 1) := by
  simp_rw [badCBCMACLoop, prob_bind_tsum]
  have hswap (f0 : BitString m → BitString m) :
      (uniformOracle (BitString m) (BitString m) f0).toReal *
        ∑' msgs, ((ProbComp.eval (traceIdealLoop H a B q [] none)) msgs).toReal *
          Pr[pure (decide (¬ (msgs.map fun ms =>
            saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup))] =
        ∑' msgs, ((ProbComp.eval (traceIdealLoop H a B q [] none)) msgs).toReal *
          ((uniformOracle (BitString m) (BitString m) f0).toReal *
            if (msgs.map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup
            then (0 : ℝ) else 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun msgs => ?_
    by_cases hnd : (msgs.map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup
    · simp only [ProbComp.eval_pure, PMF.pure_apply, hnd, not_true_eq_false, decide_false,
        Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, mul_zero]
    · simp only [ProbComp.eval_pure, PMF.pure_apply, hnd, not_false_eq_true, decide_true,
        ↓reduceIte, ENNReal.toReal_one, mul_one]
      ring
  simp_rw [hswap]
  exact (Summable.tsum_finsetSum fun _ _ =>
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun _ => by
      split_ifs
      · simp
      · rw [mul_one]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Probability.PMF.toReal_apply_le_one _ _))
      (Probability.PMF.summable_toReal _)).symm

private theorem avg_badCBCMACLoop_le
    (H : SaltedCBCMACDomain Salt K m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (q : ℕ) :
    ∑ f0 : BitString m → BitString m,
        (uniformOracle (BitString m) (BitString m) f0).toReal *
          Pr[badCBCMACLoop H f0 a B q [] none] ≤
      ((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  rw [avg_badCBCMACLoop_eq_tsum]
  have hsum_lhs : Summable fun msgs =>
      ∑ f0 : BitString m → BitString m,
        ((ProbComp.eval (traceIdealLoop H a B q [] none)) msgs).toReal *
          ((uniformOracle (BitString m) (BitString m) f0).toReal *
            if (msgs.map fun ms => saltedCBCChain (fun x => f0 x.2) 0 ms.val).Nodup
            then (0 : ℝ) else 1) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun msgs => (Finset.sum_le_sum fun f0 _ =>
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
          ENNReal.toReal_nonneg).trans_eq (by
        rw [← Finset.mul_sum, Probability.PMF.sum_toReal, mul_one]))
      (Probability.PMF.summable_toReal (ProbComp.eval (traceIdealLoop H a B q [] none)))
  refine (Summable.tsum_le_tsum (g := fun msgs =>
      ((ProbComp.eval (traceIdealLoop H a B q [] none)) msgs).toReal *
        (((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ)))
    (fun msgs => ?_) hsum_lhs ((Probability.PMF.summable_toReal _).mul_right _)).trans_eq
    (by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul])
  by_cases hm : msgs ∈ (ProbComp.eval (traceIdealLoop H a B q [] none)).support
  · obtain ⟨hnd, hlen⟩ := traceIdealLoop_support_spec H a B q [] none msgs (by simp) hm
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hcol := prob_saltedCBCChain_not_nodup_le (L := L) (hnd.map Subtype.val_injective)
      fun ms hms => by
        obtain ⟨bmsg, _, rfl⟩ := List.mem_map.mp hms
        exact bmsg.property
    refine (le_of_eq (Finset.sum_congr rfl fun _ _ => by simp)).trans (hcol.trans ?_)
    gcongr
    simpa using hlen
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hm, ENNReal.toReal_zero]
    simp

private theorem blindCBCMAC_avg_le
    (H : SaltedCBCMACDomain Salt K m → BitString m) (a : Salt)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (q : ℕ) :
    (|(∑ f : SaltedCBCMACInput m → BitString m,
        (uniformOracle (SaltedCBCMACInput m) (BitString m) f).toReal *
          Pr[blindCBCMACRealLoop H f a B q [] none]) -
      Pr[(saltedCBCMACPrfIdealLoop a B q [] none).run fun x => pure (H x)]|) ≤
      ((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) := by
  have hcard_eq : (Fintype.card (SaltedCBCMACInput m → BitString m) : ℝ) =
      (Fintype.card (BitString m → BitString m) : ℝ) *
        (Fintype.card (BitString m → BitString m) : ℝ) := by
    rw [← Nat.cast_mul, ← Fintype.card_prod]
    exact_mod_cast (Fintype.card_congr splitBoolOracle_equiv).symm
  have hsplit : ∑ f : SaltedCBCMACInput m → BitString m,
      (uniformOracle (SaltedCBCMACInput m) (BitString m) f).toReal *
        Pr[blindCBCMACRealLoop H f a B q [] none] =
      ∑ f0 : BitString m → BitString m, (uniformOracle (BitString m) (BitString m) f0).toReal *
        ∑ f1 : BitString m → BitString m, (uniformOracle (BitString m) (BitString m) f1).toReal *
          Pr[(blindCBCMACF1Loop H f0 a B q [] none).run fun x => pure (f1 x)] := by
    rw [← Fintype.sum_equiv splitBoolOracle_equiv
      (fun p => (uniformOracle (SaltedCBCMACInput m) (BitString m)
        (splitBoolOracle p.1 p.2)).toReal *
        Pr[blindCBCMACRealLoop H (splitBoolOracle p.1 p.2) a B q [] none])
      (fun f => (uniformOracle (SaltedCBCMACInput m) (BitString m) f).toReal *
        Pr[blindCBCMACRealLoop H f a B q [] none])
      fun _ => rfl]
    simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, hcard_eq, mul_inv,
      Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun f0 => Fintype.sum_congr _ _ fun f1 => by
      rw [blindCBCMACF1Loop_run_eq]
      ring
  have hideal_sum : Pr[(saltedCBCMACPrfIdealLoop a B q [] none).run fun x => pure (H x)] =
      ∑ f0 : BitString m → BitString m, (uniformOracle (BitString m) (BitString m) f0).toReal *
        Pr[(saltedCBCMACPrfIdealLoop a B q [] none).run fun x => pure (H x)] := by
    rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [hsplit, hideal_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun f0 _ => by
      rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have h0 := abs_cylinderAcc_blindF1_sub_ideal_le H f0 a B q [] none (fun _ => 0)
      simp only [cylinderAcc_empty, List.map_nil, List.toFinset_nil, Finset.card_empty,
        pow_zero, div_one, one_mul, evalAgainstOracle, Probability.PMF.bind_apply_toReal] at h0
      exact h0).trans (avg_badCBCMACLoop_le H a B q))

/-- Internal slice-averaging step yielding the concrete `(P, T)`-`BF-ROM` PRF bound for salted
domain-separated CBC-MAC. -/
public theorem bfrom_saltedCBCMAC_prf_slice_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {P q T : ℕ} (O : BitFixingOracle (SaltedCBCMACDomain Salt K m) (BitString m) P)
    (B : SaltedCBCMACPrfOnline Salt K State L m) (hB : ∀ c, (B c).IsQueryBounded T) :
    (|(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H : SaltedCBCMACDomain Salt K m → BitString m, (O.toPMF H).toReal *
          (Pr[(saltedCBCMACPrfRealLoop a k B q [] none).run fun x => pure (H x)] -
            Pr[(saltedCBCMACPrfIdealLoop a B q [] none).run fun x => pure (H x)])|) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) * (3 * (L : ℝ) ^ 2) / (2 ^ m : ℝ) :=
  bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedCBCMACPrfRealLoop a k B q [] none).run fun x => pure (H x)])
    (fun a H f => Pr[blindCBCMACRealLoop H f a B q [] none])
    (fun a k H f => Pr[hitCBCMACLoop H f a k B q [] none])
    (fun a H => Pr[(saltedCBCMACPrfIdealLoop a B q [] none).run fun x => pure (H x)])
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun a k H f => abs_saltedCBCMACPrfRealLoop_plant_sub_blind_le H f a k B q [] none)
    (fun a H f => sum_hitCBCMACLoop_le H f a hB q [] none)
    (fun a H => blindCBCMAC_avg_le H a B q)

end BlindPrf

end Cslib.Crypto.AIROM
