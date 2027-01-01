/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Information-Theoretic Tag-Oracle Bound for Nonce-Based UMAC

This module proves the ideal-pad Wegman-Carter-Shoup / UMAC unforgeability bound for an adaptive
`q`-signing-query nonce-respecting adversary interacting with a fresh uniform `(kh, fPad)` slice
`(kh <- uniformOfFintype KH, fPad <- uniformOracle N Tag)`.

Because `SaltedUMAC` masks the universal-hash digest additively (`h kh m + fPad nonce`) in an
additive commutative group `Tag`, a forgery at a reused signing nonce reduces to predicting a hash
difference (`IsDeltaUniversalHash`) whereas a forgery at a fresh nonce requires guessing an
independent uniform pad (`1 / |Tag|`). The proof works for an arbitrary message type `M` with
`[DecidableEq M]` (no `[Finite M]` hypothesis).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedUMAC.UmacLogEntry`: recorded signing query `(msg, nonce, tag)`.
* `Cslib.Crypto.AIROM.SaltedUMAC.blindUmacTagLoop`: adaptive `r`-signing-query nonce-respecting
  ideal-pad UMAC EUF-CMA loop against a direct `N -> Tag` pad oracle.

## Main results

* `Cslib.Crypto.AIROM.SaltedUMAC.blindUmacTagLoop_prob_le`: any adaptive `q`-signing-query
  nonce-respecting adversary succeeds against uniform `(kh, fPad)` with probability at most
  `max eps (1 / |Tag|)`.
-/

namespace Cslib.Crypto.AIROM.SaltedUMAC

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- A logged nonce-respecting signing query `(msg, nonce, tag)`. -/
public structure UmacLogEntry (M N Tag : Type) where
  /-- Queried message. -/
  msg : M
  /-- Fresh nonce used for this signing query. -/
  nonce : N
  /-- Returned authentication tag `h kh msg + pad nonce`. -/
  tag : Tag

/-- Adaptive `r`-signing-query nonce-respecting ideal-pad UMAC EUF-CMA loop against a direct
`N -> Tag` pad oracle, driven by an arbitrary randomized round stepper `step`. -/
@[expose] public noncomputable def blindUmacTagLoop
    {KH M N Tag State : Type} [DecidableEq M] [DecidableEq N] [AddCommGroup Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (kh : KH)
    (step : Option (State × Option Tag) → ProbComp ((M × N × State) ⊕ (M × N × Tag))) :
    ℕ → List (UmacLogEntry M N Tag) → Option (State × Option Tag) →
      ProbOracleComp (fun _ : N => Tag) Bool
  | r, log, st => do
    match ← ProbOracleComp.sample (step st) with
    | Sum.inr (m, nonce, tag) =>
      let pad ← ProbOracleComp.query nonce
      return decide ((m, nonce) ∉ log.map (fun e => (e.msg, e.nonce)) ∧ h kh m + pad = tag)
    | Sum.inl (m, nonce, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        if nonce ∈ log.map UmacLogEntry.nonce then
          blindUmacTagLoop h kh step r' log (some (st', none))
        else
          let pad ← ProbOracleComp.query nonce
          blindUmacTagLoop h kh step r' (⟨m, nonce, h kh m + pad⟩ :: log)
            (some (st', some (h kh m + pad)))

section CylinderBound

variable {KH M N Tag State : Type}

private noncomputable def umacZKey [DecidableEq N] [AddCommGroup Tag]
    (h : KH → M → Tag) (log : List (UmacLogEntry M N Tag)) (kh : KH) (iv : N) : Tag :=
  match log.find? (fun e => decide (e.nonce = iv)) with
  | some e => e.tag - h kh e.msg
  | none => 0

private noncomputable def umacAvgCyl [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddCommGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (log : List (UmacLogEntry M N Tag))
    (p : KH → ProbOracleComp (fun _ : N => Tag) Bool) : ℝ :=
  ∑ kh : KH, (PMF.uniformOfFintype KH kh).toReal *
    cylinderAcc (uniformOracle N Tag) (log.map UmacLogEntry.nonce).toFinset
      (umacZKey h log kh) (p kh)

private theorem zero_le_max_inv_card (ε : ℝ) (Tag : Type) [Fintype Tag] :
    0 ≤ max ε (1 / (Fintype.card Tag : ℝ)) :=
  le_trans (by positivity) (le_max_right _ _)

private theorem umacAvgCyl_sample_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddCommGroup Tag] [Fintype Tag] [DecidableEq Tag] {α : Type}
    (h : KH → M → Tag) (log : List (UmacLogEntry M N Tag)) (p : ProbComp α)
    (cont : α → KH → ProbOracleComp (fun _ : N => Tag) Bool) {C : ℝ}
    (hc : ∀ v, umacAvgCyl h log (cont v) ≤ C) :
    umacAvgCyl h log (fun kh => ProbOracleComp.sample p >>= fun v => cont v kh) ≤ C := by
  induction p using OracleComp.induction with
  | pure v => simpa using hc v
  | query_bind d next ih =>
    let g kh u := ProbOracleComp.sample (next u) >>= fun v => cont v kh
    have hq (kh : KH) : (ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query d) next) >>=
        fun v => cont v kh) = OracleComp.query (Sum.inl d) >>= g kh :=
      (congrArg (· >>= _) (OracleComp.substitute_bind _ _ _)).trans
        (bind_assoc (m := ProbOracleComp _) _ _ _)
    simp only [umacAvgCyl, hq] at ih ⊢
    simp only [fun kh => cylinderAcc_query_inl (uniformOracle N Tag)
      (log.map UmacLogEntry.nonce).toFinset (umacZKey h log kh) d (g kh),
      mul_left_comm ((PMF.uniformOfFintype KH _).toReal), Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum (a := ((d + 1 : ℕ) : ℝ)⁻¹)]
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ih u) (by positivity))
      (by simp [inv_mul_cancel_left₀ (by positivity : (d : ℝ) + 1 ≠ 0)])

private theorem umacAvgCyl_sign_fresh_eq [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [AddCommGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (log : List (UmacLogEntry M N Tag)) (m : M) (iv : N)
    (hnotJ : iv ∉ (log.map UmacLogEntry.nonce).toFinset)
    (cont : KH → Tag → ProbOracleComp (fun _ : N => Tag) Bool) :
    umacAvgCyl h log (fun kh => ProbOracleComp.query iv >>= fun pad =>
        cont kh (h kh m + pad)) =
      ∑ t : Tag, umacAvgCyl h (⟨m, iv, t⟩ :: log) (fun kh => cont kh t) := by
  classical
  unfold umacAvgCyl
  refine (Finset.sum_congr rfl fun kh _ => ?_).trans Finset.sum_comm
  rw [← Finset.mul_sum, show ProbOracleComp.query iv = OracleComp.query (Sum.inr iv) from rfl,
    cylinderAcc_split_coord _ _ hnotJ, ← (Equiv.addLeft (h kh m)).symm.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hsub : (Equiv.addLeft (h kh m)).symm t = t - h kh m := by simp [sub_eq_neg_add]
  rw [hsub, add_sub_cancel, show ((⟨m, iv, t⟩ :: log).map UmacLogEntry.nonce).toFinset =
    insert iv (log.map UmacLogEntry.nonce).toFinset by simp]
  refine Finset.sum_congr rfl fun f _ => if_congr (forall₂_congr fun x _ => ?_) rfl rfl
  by_cases hx : x = iv
  · simp [umacZKey, hx]
  · simp [umacZKey, hx, Ne.symm]

private theorem umacAvgCyl_forge_mem_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [DecidableEq M] [AddCommGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (log : List (UmacLogEntry M N Tag)) (m : M) (nonce : N) (tag : Tag)
    (hmem : nonce ∈ (log.map UmacLogEntry.nonce).toFinset) :
    umacAvgCyl h log (fun kh =>
      ProbOracleComp.query nonce >>= fun pad =>
        pure (decide ((m, nonce) ∉ log.map (fun e => (e.msg, e.nonce)) ∧
          h kh m + pad = tag))) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map UmacLogEntry.nonce).toFinset.card) := by
  obtain ⟨e, he, hiv⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  cases hf : log.find? (fun x => decide (x.nonce = nonce)) with
  | none => exact absurd ((List.find?_eq_none.mp hf) e he) (by simp [hiv])
  | some e' =>
    have he'_iv : e'.nonce = nonce := by simpa using List.find?_some hf
    simp only [umacAvgCyl, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun kh =>
        (if e'.msg ≠ m ∧ h kh e'.msg - h kh m = e'.tag - tag then (1 : ℝ) else 0) *
          (1 / (Fintype.card Tag : ℝ) ^ (log.map UmacLogEntry.nonce).toFinset.card))
        fun kh _ => ?_) (by positivity)).trans ?_
    · rw [show ProbOracleComp.query nonce = OracleComp.query (Sum.inr nonce) from rfl,
        cylinderAcc_query_inr_mem _ _ hmem,
        show umacZKey h log kh nonce = e'.tag - h kh e'.msg by simp [umacZKey, hf]]
      by_cases h1 : (m, nonce) ∉ log.map (fun x => (x.msg, x.nonce)) ∧
          h kh m + (e'.tag - h kh e'.msg) = tag
      · have hne : e'.msg ≠ m := fun hEq => h1.1 <|
          List.mem_map.mpr ⟨e', List.mem_of_find?_eq_some hf, by rw [hEq, he'_iv]⟩
        have hdiff : h kh e'.msg - h kh m = e'.tag - tag := by
          rw [← h1.2]
          abel
        rw [decide_eq_true h1, ite_eq_left ⟨hne, hdiff⟩, cylinderAcc_pure_true,
          uniformOracle_cylinder_toReal, one_mul]
      · rw [decide_eq_false h1, cylinderAcc_pure_false]
        positivity
    · rw [← Finset.sum_mul, ← mul_assoc, Finset.sum_boole, inv_mul_eq_div]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      by_cases hne : e'.msg = m
      · simp [hne]
      · have hb := ENNReal.toReal_mono ENNReal.coe_ne_top (hAXU e'.msg m hne (e'.tag - tag))
        rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ENNReal.coe_toReal] at hb
        simpa [hne] using hb.trans (le_max_left _ _)

private theorem umacAvgCyl_forge_notMem_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [DecidableEq M] [AddCommGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) (ε : ℝ≥0)
    (log : List (UmacLogEntry M N Tag)) (m : M) (nonce : N) (tag : Tag)
    (hnot : nonce ∉ (log.map UmacLogEntry.nonce).toFinset) :
    umacAvgCyl h log (fun kh =>
      ProbOracleComp.query nonce >>= fun pad =>
        pure (decide ((m, nonce) ∉ log.map (fun e => (e.msg, e.nonce)) ∧
          h kh m + pad = tag))) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map UmacLogEntry.nonce).toFinset.card) := by
  simp only [umacAvgCyl, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ =>
      (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map UmacLogEntry.nonce).toFinset.card))
      fun kh _ => le_of_eq ?_) (by positivity)).trans ?_
  · rw [show ProbOracleComp.query nonce = OracleComp.query (Sum.inr nonce) from rfl,
      cylinderAcc_split_coord _ _ hnot,
      Finset.sum_eq_single_of_mem (tag - h kh m) (Finset.mem_univ _)]
    · have hnotLog : (m, nonce) ∉ log.map (fun x => (x.msg, x.nonce)) := fun hl =>
        hnot (List.mem_toFinset.mpr <| by
          obtain ⟨e, he, hEq⟩ := List.mem_map.mp hl
          exact List.mem_map.mpr ⟨e, he, congrArg Prod.snd hEq⟩)
      rw [decide_eq_true ⟨hnotLog, by simp⟩, cylinderAcc_pure_true,
        uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hnot, pow_succ,
        one_div_mul_one_div, mul_comm]
    · intro u _ hne
      have hu : ¬ h kh m + u = tag := fun hc => hne (eq_sub_of_add_eq' hc)
      rw [decide_eq_false (fun hc => hu hc.2), cylinderAcc_pure_false]
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem umacAvgCyl_blindTagLoop_le [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [DecidableEq M] [AddCommGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (step : Option (State × Option Tag) → ProbComp ((M × N × State) ⊕ (M × N × Tag))) :
    ∀ (r : ℕ) (log : List (UmacLogEntry M N Tag)) (st : Option (State × Option Tag)),
      umacAvgCyl h log (fun kh => blindUmacTagLoop h kh step r log st) ≤
        max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
          (1 / (Fintype.card Tag : ℝ) ^ (log.map UmacLogEntry.nonce).toFinset.card)
  | r, log, st => by
    unfold blindUmacTagLoop
    refine umacAvgCyl_sample_le h log _ _ fun resp => ?_
    cases resp with
    | inr p =>
      rcases p with ⟨m, nonce, tag⟩
      by_cases hmem : nonce ∈ (log.map UmacLogEntry.nonce).toFinset
      · exact umacAvgCyl_forge_mem_le h hAXU log m nonce tag hmem
      · exact umacAvgCyl_forge_notMem_le h ε log m nonce tag hmem
    | inl p =>
      rcases p with ⟨m, nonce, st'⟩
      cases r with
      | zero =>
        simp only [umacAvgCyl, cylinderAcc_pure_false, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (zero_le_max_inv_card (ε : ℝ) Tag) (by positivity)
      | succ r' =>
        by_cases hmem : nonce ∈ log.map UmacLogEntry.nonce
        · simp only [hmem, ↓reduceIte]
          exact umacAvgCyl_blindTagLoop_le h hAXU step r' log (some (st', none))
        · have hnotJ : nonce ∉ (log.map UmacLogEntry.nonce).toFinset := by simpa using hmem
          simp only [hmem, ↓reduceIte]
          rw [umacAvgCyl_sign_fresh_eq h log m nonce hnotJ (fun kh tag =>
            blindUmacTagLoop h kh step r' (⟨m, nonce, tag⟩ :: log) (some (st', some tag)))]
          refine (Finset.sum_le_sum fun t _ =>
            (umacAvgCyl_blindTagLoop_le h hAXU step r' _ _).trans_eq (by
              rw [List.map_cons, List.toFinset_cons, Finset.card_insert_of_notMem hnotJ])).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          exact le_of_eq (by field_simp [Fintype.card_ne_zero])

/-- **Ideal-Pad Nonce-Respecting UMAC Forgery Bound.** Under a uniform hash key
`kh <- uniformOfFintype KH` and uniform nonce pad oracle `fPad <- uniformOracle N Tag`, any
`q`-signing-query nonce-respecting adaptive adversary `step` forges with probability at most
`max eps (1 / |Tag|)` whenever `h` is `eps`-Delta-universal. -/
public theorem blindUmacTagLoop_prob_le
    [Fintype KH] [Nonempty KH] [Fintype N] [DecidableEq N]
    [DecidableEq M] [AddCommGroup Tag] [Fintype Tag] [DecidableEq Tag]
    (h : KH → M → Tag) {ε : ℝ≥0}
    (hAXU : IsDeltaUniversalHash (PMF.uniformOfFintype KH) h ε)
    (step : Option (State × Option Tag) → ProbComp ((M × N × State) ⊕ (M × N × Tag)))
    (q : ℕ) :
    ∑ kh : KH, (PMF.uniformOfFintype KH kh).toReal *
      ∑ fPad : N → Tag, (uniformOracle N Tag fPad).toReal *
        Pr[(blindUmacTagLoop h kh step q [] none).run fun iv => pure (fPad iv)] ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
  simpa only [umacAvgCyl, List.map_nil, List.toFinset_nil, Finset.card_empty, pow_zero, div_one,
    mul_one, cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal] using
    umacAvgCyl_blindTagLoop_le h hAXU step q [] none

end CylinderBound

end Cslib.Crypto.AIROM.SaltedUMAC
