/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Defs
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IntCtxtPlant
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.SliceHelpers
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `INT-CTXT` `BF-ROM` Security of Salted Stream-Mask + Universal-Hash AEAD

This module proves the unconditional `(P, T)`-`BF-ROM` ciphertext-integrity (`INT-CTXT`) bound for
`SaltedPolyAEAD`. Because every fresh nonce derives an independent one-time universal-hash key `rk`
and additive tag mask `mask` over `[AddCommGroup Tag]`, any `eps`-almost-Delta-universal hash
family `IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash eps` yields per-query forgery
probability at most `max eps (1 / |Tag|)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPolyAEAD.bfrom_saltedPolyAEAD_intCtxt_le`: unconditional `(P, T)`-
  `BF-ROM` bound `P / (|Salt| * |K|) + (q * T) / |K| + q * max eps (1 / |Tag|)`.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyAEAD

open Cslib.Probability Cslib.ProbOracleComp IntCtxtInternal
open scoped NNReal Probability

section BlindIntCtxt

variable {Salt K N AD Msg HK Tag State : Type} [AddCommGroup Tag]

private def nonceFinset [DecidableEq N]
    (log : List (PolyAEADCiphertext N AD Msg Tag)) : Finset N :=
  (log.map PolyAEADCiphertext.nonce).toFinset

private noncomputable def zMask [DecidableEq N]
    (hash : HK → AD × Msg → Tag)
    (log : List (PolyAEADCiphertext N AD Msg Tag)) (fKey : N → HK) (iv : N) : Tag :=
  match log.find? (fun e => decide (e.nonce = iv)) with
  | some e => e.tag - hash (fKey iv) (e.ad, e.body)
  | none => 0

private noncomputable def avgPairCyl [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (φ : (N → HK) → (N → Tag) → ℝ) : ℝ :=
  open scoped Classical in
  ∑ fKey : N → HK, (uniformOracle N HK fKey).toReal *
    ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
      if ∀ x ∈ nonceFinset log, fMask x = zMask hash log fKey x then φ fKey fMask else 0

private theorem zero_le_max_inv_card (ε : ℝ) (Tag : Type) [Fintype Tag] :
    0 ≤ max ε (1 / (Fintype.card Tag : ℝ)) :=
  le_trans (by positivity) (le_max_right _ _)

private theorem tag_diff_iff (a b c d : Tag) :
    (a = b + (c - d)) ↔ (b - d = a - c) := by
  constructor
  · intro h
    calc b - d = (b + (c - d)) - c := by abel
      _ = a - c := by rw [← h]
  · intro h
    calc a = (a - c) + c := by abel
      _ = (b - d) + c := by rw [h]
      _ = b + (c - d) := by abel

private theorem sum_du_indicator_le [Fintype HK] [Nonempty HK]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    {x y : AD × Msg} (hxy : x ≠ y) (d : Tag) :
    (∑ rk : HK, open scoped Classical in if hash rk x - hash rk y = d then (1 : ℝ) else 0) ≤
      (Fintype.card HK : ℝ) * (ε : ℝ) := by
  classical
  have hK_pos : (0 : ℝ) < Fintype.card HK := by exact_mod_cast Fintype.card_pos (α := HK)
  have hb := ENNReal.toReal_mono ENNReal.coe_ne_top (hDU x y hxy d)
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ENNReal.coe_toReal] at hb
  have hmul := mul_le_mul_of_nonneg_left hb hK_pos.le
  rw [mul_div_cancel₀ _ hK_pos.ne'] at hmul
  refine le_trans (le_of_eq ?_) hmul
  rw [Finset.sum_boole]
  congr 2

private theorem sum_reused_rk_le [Fintype HK] [Nonempty HK] [Fintype Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct e' : PolyAEADCiphertext N AD Msg Tag)
    (he'_mem : e' ∈ log) (he'_iv : e'.nonce = ct.nonce) :
    (∑ rk : HK, open scoped Classical in if ct ∉ log ∧
        hash rk (ct.ad, ct.body) - hash rk (e'.ad, e'.body) = ct.tag - e'.tag
        then (1 : ℝ) else 0) ≤
      (Fintype.card HK : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
  classical
  by_cases hpair : (ct.ad, ct.body) = (e'.ad, e'.body)
  · refine (Finset.sum_eq_zero fun rk _ => ite_eq_right fun ⟨hnot, hsub⟩ => hnot ?_).trans_le
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_max_inv_card (ε : ℝ) Tag))
    rw [hpair, sub_self, eq_comm, sub_eq_zero] at hsub
    cases ct
    cases e'
    simp_all
  · refine (Finset.sum_le_sum fun rk _ => by split_ifs <;> simp_all).trans
      ((sum_du_indicator_le hash hDU hpair (ct.tag - e'.tag)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)))

private theorem avgPairCyl_dec_reused_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct e' : PolyAEADCiphertext N AD Msg Tag)
    (hmem : ct.nonce ∈ nonceFinset log)
    (hf : log.find? (fun x => decide (x.nonce = ct.nonce)) = some e') :
    avgPairCyl hash log (fun fKey fMask => if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (nonceFinset log).card) := by
  classical
  set J := nonceFinset log
  have hK_pos : (0 : ℝ) < Fintype.card HK := by exact_mod_cast Fintype.card_pos (α := HK)
  have he'_mem : e' ∈ log := List.mem_of_find?_eq_some hf
  have he'_iv : e'.nonce = ct.nonce := by simpa using List.find?_some hf
  let ψ : HK → ℝ := fun rk =>
    if ct ∉ log ∧ hash rk (ct.ad, ct.body) - hash rk (e'.ad, e'.body) = ct.tag - e'.tag
    then (1 : ℝ) else 0
  have hmask_eq (fKey : N → HK) :
      ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
        (if ∀ x ∈ J, fMask x = zMask hash log fKey x then
          if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0
        else 0) = (1 / (Fintype.card Tag : ℝ) ^ J.card) * ψ (fKey ct.nonce) := by
    have hcyl := uniformOracle_cylinder_toReal (D := N) (R := Tag) J (zMask hash log fKey)
    rw [Probability.PMF.toOuterMeasure_apply_toReal] at hcyl
    rw [← hcyl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun fMask _ => ?_
    by_cases hJ : ∀ x ∈ J, fMask x = zMask hash log fKey x
    · have hm : fMask ct.nonce = e'.tag - hash (fKey ct.nonce) (e'.ad, e'.body) := by
        simpa [zMask, hf] using hJ ct.nonce hmem
      have hok_iff : intDecOk hash fKey fMask log ct = true ↔
          ct ∉ log ∧ hash (fKey ct.nonce) (ct.ad, ct.body) -
            hash (fKey ct.nonce) (e'.ad, e'.body) = ct.tag - e'.tag := by
        rw [intDecOk_eq_true_iff, hm, tag_diff_iff]
      rw [ite_eq_left hJ,
        ite_eq_left (show fMask ∈ {f | ∀ x ∈ J, f x = zMask hash log fKey x} from hJ)]
      simp only [hok_iff, ψ]
    · simp [hJ]
  unfold avgPairCyl
  simp_rw [show nonceFinset log = J from rfl, hmask_eq,
    mul_left_comm (uniformOracle N HK _).toReal, ← Finset.mul_sum]
  have hmarg : ∑ fKey : N → HK, (uniformOracle N HK fKey).toReal * ψ (fKey ct.nonce) =
      (Fintype.card HK : ℝ)⁻¹ * ∑ rk : HK, ψ rk := by
    rw [uniformOracle, ← Probability.PMF.pi_uniformOfFintype,
      Probability.PMF.sum_pi_mul_eval (fun _ : N => PMF.uniformOfFintype HK) ct.nonce ψ]
    simp [Finset.mul_sum]
  rw [hmarg]
  have hsum_le : ∑ rk : HK, ψ rk ≤
      (Fintype.card HK : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
    convert sum_reused_rk_le hash hDU log ct e' he'_mem he'_iv
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    (by positivity)).trans_eq (by field_simp [hK_pos.ne'])

private theorem avgPairCyl_dec_fresh_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) (ε : ℝ≥0)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag)
    (hmem : ct.nonce ∉ nonceFinset log) :
    avgPairCyl hash log (fun fKey fMask => if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (nonceFinset log).card) := by
  classical
  set J := nonceFinset log
  have hT_pos : (0 : ℝ) < Fintype.card Tag := by exact_mod_cast Fintype.card_pos (α := Tag)
  have hinner (fKey : N → HK) :
      ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
        (if ∀ x ∈ J, fMask x = zMask hash log fKey x then
          if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0
        else 0) ≤
        (1 / (Fintype.card Tag : ℝ)) * (1 / (Fintype.card Tag : ℝ) ^ J.card) := by
    let u0 := ct.tag - hash (fKey ct.nonce) (ct.ad, ct.body)
    let z' := Function.update (zMask hash log fKey) ct.nonce u0
    rw [sum_uniform_cylinder_split J (zMask hash log fKey) hmem, Finset.sum_eq_single u0]
    · have hcyl := uniformOracle_cylinder_toReal (D := N) (R := Tag) (insert ct.nonce J) z'
      rw [Probability.PMF.toOuterMeasure_apply_toReal] at hcyl
      refine (Finset.sum_le_sum fun fMask _ => mul_le_mul_of_nonneg_left
        (show (if ∀ x ∈ insert ct.nonce J, fMask x = z' x then
              if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0 else 0) ≤
            if ∀ x ∈ insert ct.nonce J, fMask x = z' x then (1 : ℝ) else 0 by
          split_ifs <;> norm_num) ENNReal.toReal_nonneg).trans_eq ?_
      rw [show (∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
            if ∀ x ∈ insert ct.nonce J, fMask x = z' x then (1 : ℝ) else 0) =
          1 / (Fintype.card Tag : ℝ) ^ (insert ct.nonce J).card by
        rw [← hcyl]
        exact Finset.sum_congr rfl fun fMask _ => by
          by_cases h : ∀ x ∈ insert ct.nonce J, fMask x = z' x <;> simp [h],
        Finset.card_insert_of_notMem hmem, pow_succ]
      field_simp [hT_pos.ne']
    · intro u _ hne
      refine Finset.sum_eq_zero fun fMask _ => ?_
      split_ifs with h1 h2
      · exfalso
        have hu : fMask ct.nonce = u := by simpa using h1 ct.nonce (Finset.mem_insert_self _ _)
        rw [intDecOk_eq_true_iff, hu] at h2
        exact hne (by
          dsimp only [u0]
          rw [h2.2]
          abel)
      · ring
      · ring
    · exact fun h => absurd (Finset.mem_univ _) h
  refine (Finset.sum_le_sum fun fKey _ =>
    mul_le_mul_of_nonneg_left (hinner fKey) ENNReal.toReal_nonneg).trans ?_
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem avgPairCyl_dec_head_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag) :
    avgPairCyl hash log (fun fKey fMask => if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (nonceFinset log).card) := by
  by_cases hmem : ct.nonce ∈ nonceFinset log
  · obtain ⟨e, he, hiv⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    cases hf : log.find? (fun x => decide (x.nonce = ct.nonce)) with
    | none => exact absurd ((List.find?_eq_none.mp hf) e he) (by simp [hiv])
    | some e' => exact avgPairCyl_dec_reused_le hash hDU log ct e' hmem hf
  · exact avgPairCyl_dec_fresh_le hash ε log ct hmem

private theorem avgPairCyl_enc_fresh_eq [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (iv : N) (ad : AD) (c : Msg)
    (hnotJ : iv ∉ nonceFinset log)
    (cont : (N → HK) → (N → Tag) → PolyAEADCiphertext N AD Msg Tag → ℝ) :
    avgPairCyl hash log (fun fKey fMask =>
      cont fKey fMask ⟨iv, ad, c, hash (fKey iv) (ad, c) + fMask iv⟩) =
      ∑ t : Tag, avgPairCyl hash (⟨iv, ad, c, t⟩ :: log) (fun fKey fMask =>
        cont fKey fMask ⟨iv, ad, c, t⟩) := by
  classical
  set J := nonceFinset log
  unfold avgPairCyl
  refine (Finset.sum_congr rfl fun fKey _ => ?_).trans Finset.sum_comm
  rw [← Finset.mul_sum, sum_uniform_cylinder_split J (zMask hash log fKey) hnotJ,
    ← Equiv.sum_comp (Equiv.subRight (hash (fKey iv) (ad, c)))]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Equiv.subRight_apply]
  refine Finset.sum_congr rfl fun fMask _ => ?_
  have hcond : (∀ x ∈ insert iv J, fMask x =
      Function.update (zMask hash log fKey) iv (t - hash (fKey iv) (ad, c)) x) ↔
      (∀ x ∈ nonceFinset (⟨iv, ad, c, t⟩ :: log),
        fMask x = zMask hash (⟨iv, ad, c, t⟩ :: log) fKey x) := by
    have hset : nonceFinset (⟨iv, ad, c, t⟩ :: log) = insert iv J := by simp [nonceFinset, J]
    rw [hset]
    refine forall₂_congr fun x _ => ?_
    by_cases hx : x = iv
    · subst hx
      simp [zMask]
    · simp [zMask, hx, Ne.symm hx]
  by_cases hc : ∀ x ∈ insert iv J, fMask x =
      Function.update (zMask hash log fKey) iv (t - hash (fKey iv) (ad, c)) x
  · have hm : fMask iv = t - hash (fKey iv) (ad, c) := by
      simpa using hc iv (Finset.mem_insert_self _ _)
    have ht : hash (fKey iv) (ad, c) + fMask iv = t := by
      rw [hm]
      abel
    dsimp only
    rw [ite_eq_left hc, ite_eq_left (hcond.mp hc), ht]
  · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]

private theorem prob_query_bind_unif (d : ℕ) (next : Fin (d + 1) → ProbComp Bool) :
    Pr[OracleComp.query d >>= next] =
      ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ u : Fin (d + 1), Pr[next u] := by
  change Pr[ProbComp.unifFin d >>= next] = _
  rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]

private theorem sum_mul_prob_bind_le {X α : Type} [Fintype X]
    (w : X → ℝ) (p : ProbComp α) (g : α → X → ProbComp Bool)
    {Bnd : ℝ} (hpt : ∀ v, ∑ x : X, w x * Pr[g v x] ≤ Bnd) :
    ∑ x : X, w x * Pr[p >>= fun v => g v x] ≤ Bnd := by
  induction p using OracleComp.induction with
  | pure v => exact hpt v
  | query_bind d cont ih =>
    have hba (x : X) :
        (PFunctor.FreeM.bind (OracleComp.query d) cont >>= fun v => g v x) =
          OracleComp.query d >>= fun u => cont u >>= fun v => g v x :=
      bind_assoc (m := ProbComp) _ _ _
    simp_rw [hba, prob_query_bind_unif, mul_left_comm (w _), ← Finset.mul_sum]
    have hcomm : (∑ i : X, w i * ∑ u : Fin (d + 1), Pr[cont u >>= fun v => g v i]) =
        ∑ u : Fin (d + 1), ∑ i : X, w i * Pr[cont u >>= fun v => g v i] :=
      (Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..).trans Finset.sum_comm
    rw [hcomm]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ih u)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

private theorem avgPairCyl_sample_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag] {α : Type}
    (hash : HK → AD × Msg → Tag) (log : List (PolyAEADCiphertext N AD Msg Tag))
    (p : ProbComp α) (g : α → (N → HK) → (N → Tag) → ProbComp Bool) {Bnd : ℝ}
    (hpt : ∀ v, avgPairCyl hash log (fun fKey fMask => Pr[g v fKey fMask]) ≤ Bnd) :
    avgPairCyl hash log (fun fKey fMask => Pr[p >>= fun v => g v fKey fMask]) ≤ Bnd := by
  classical
  let w : (N → HK) × (N → Tag) → ℝ := fun ⟨fKey, fMask⟩ =>
    (uniformOracle N HK fKey).toReal * (uniformOracle N Tag fMask).toReal *
      (if ∀ x ∈ nonceFinset log, fMask x = zMask hash log fKey x then 1 else 0)
  have hrew (φ : (N → HK) → (N → Tag) → ℝ) :
      avgPairCyl hash log φ = ∑ km : (N → HK) × (N → Tag), w km * φ km.1 km.2 := by
    rw [Fintype.sum_prod_type]
    unfold avgPairCyl
    simp [w, Finset.mul_sum, mul_assoc]
  simp_rw [hrew] at hpt ⊢
  exact sum_mul_prob_bind_le w p (fun v km => g v km.1 km.2) hpt

private theorem prob_or_le_add (ok : Bool) (p : ProbComp Bool) :
    Pr[p >>= fun rest => pure (ok || rest)] ≤ (if ok then (1 : ℝ) else 0) + Pr[p] := by
  cases ok
  · simp [Bool.false_or]
  · have h1 : Pr[p >>= fun rest => pure (true || rest)] = 1 := by
      rw [ProbComp.probability_bind]
      simpa [Bool.true_or] using Probability.PMF.toReal_true_add_toReal_false (ProbComp.eval p)
    rw [h1]
    simp only [↓reduceIte]
    linarith [ENNReal.toReal_nonneg (a := ProbComp.eval p true)]

private theorem avgPairCyl_or_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag) (tail : (N → HK) → (N → Tag) → ProbComp Bool) :
    avgPairCyl hash log (fun fKey fMask =>
      Pr[tail fKey fMask >>= fun rest => pure (intDecOk hash fKey fMask log ct || rest)]) ≤
      avgPairCyl hash log (fun fKey fMask =>
        if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0) +
      avgPairCyl hash log (fun fKey fMask => Pr[tail fKey fMask]) := by
  unfold avgPairCyl
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun fKey _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun fMask _ => ?_) ENNReal.toReal_nonneg
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  split_ifs
  · exact prob_or_le_add (intDecOk hash fKey fMask log ct) _
  · simp

private theorem avgPairCyl_dec_step_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag) (tail : (N → HK) → (N → Tag) → ProbComp Bool)
    (r' : ℕ)
    (htail : avgPairCyl hash log (fun fKey fMask => Pr[tail fKey fMask]) ≤
      ((r' : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
        (1 / (Fintype.card Tag : ℝ) ^ (nonceFinset log).card)) :
    avgPairCyl hash log (fun fKey fMask =>
      Pr[tail fKey fMask >>= fun rest => pure (intDecOk hash fKey fMask log ct || rest)]) ≤
      (((r' + 1 : ℕ) : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
        (1 / (Fintype.card Tag : ℝ) ^ (nonceFinset log).card) := by
  refine (avgPairCyl_or_le hash log ct tail).trans
    ((add_le_add (avgPairCyl_dec_head_le hash hDU log ct) htail).trans_eq ?_)
  rw [Nat.cast_add_one]
  ring

private noncomputable def intHitCountStep [Add Msg]
    (hash : HK → AD × Msg → Tag)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADOnline Salt K N AD Msg HK Tag State) (fPad : N → Msg)
    (r' : ℕ) (log : List (PolyAEADCiphertext N AD Msg Tag))
    (resp : PolyAEADQuery N AD Msg Tag State ⊕ Bool)
    (fKey : N → HK) (fMask : N → Tag) : ProbComp Bool :=
  open scoped Classical in match resp with
  | .inr _ => pure false
  | .inl (.enc iv ad m st') =>
    if iv ∈ log.map PolyAEADCiphertext.nonce then
      intHitCount hash H a B fPad fKey fMask r' log (some (st', .inl none))
    else
      let c := m + fPad iv
      let ct : PolyAEADCiphertext N AD Msg Tag :=
        ⟨iv, ad, c, hash (fKey iv) (ad, c) + fMask iv⟩
      intHitCount hash H a B fPad fKey fMask r' (ct :: log) (some (st', .inl (some ct)))
  | .inl (.dec ct st') =>
    intHitCount hash H a B fPad fKey fMask r' log (some (st', .inr none)) >>=
      fun rest => pure (intDecOk hash fKey fMask log ct || rest)

private theorem avgPairCyl_hitCount_le [Add Msg] [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADOnline Salt K N AD Msg HK Tag State) (fPad : N → Msg) :
    ∀ (r : ℕ) (log : List (PolyAEADCiphertext N AD Msg Tag))
      (st : Option (State × PolyAEADReply N AD Msg Tag)),
      avgPairCyl hash log (fun fKey fMask =>
        Pr[intHitCount hash H a B fPad fKey fMask r log st]) ≤
        ((r : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
          (1 / (Fintype.card Tag : ℝ) ^ (nonceFinset log).card)
  | 0, _, _ => by simp [avgPairCyl, intHitCount]
  | r' + 1, log, st => by
    classical
    let step := intHitCountStep hash H a B fPad r' log
    have hrew (fKey : N → HK) (fMask : N → Tag) :
        intHitCount hash H a B fPad fKey fMask (r' + 1) log st =
          ((B (a, st)).run fun x => pure (H x)) >>= fun resp => step resp fKey fMask :=
      congrArg (_ >>= ·) (funext fun resp => by
        cases resp with
        | inr _ => rfl
        | inl qry => cases qry with
          | enc iv _ _ _ =>
            by_cases hmem : iv ∈ log.map PolyAEADCiphertext.nonce <;>
              simp [step, intHitCountStep, hmem]
          | dec _ _ => rfl)
    simp_rw [hrew]
    refine avgPairCyl_sample_le hash log ((B (a, st)).run fun x => pure (H x)) step fun resp => ?_
    set J := nonceFinset log
    have hT_pos : (0 : ℝ) < Fintype.card Tag := by exact_mod_cast Fintype.card_pos (α := Tag)
    have hstep_le : ((r' : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
        (1 / (Fintype.card Tag : ℝ) ^ J.card) ≤
        (((r' + 1 : ℕ) : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
          (1 / (Fintype.card Tag : ℝ) ^ J.card) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ r')) (zero_le_max_inv_card (ε : ℝ) Tag)) (by positivity)
    cases resp with
    | inr _ =>
      simp only [step, intHitCountStep, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
        ↓reduceIte, ENNReal.toReal_zero, avgPairCyl, ite_self, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_max_inv_card _ _)) (by positivity)
    | inl qry => cases qry with
      | dec ct st' =>
        exact avgPairCyl_dec_step_le hash hDU log ct
          (fun fKey fMask => intHitCount hash H a B fPad fKey fMask r' log (some (st', .inr none)))
          r' (avgPairCyl_hitCount_le hash hDU H a B fPad r' log _)
      | enc iv ad m st' =>
        dsimp only [step, intHitCountStep]
        split_ifs with hmem
        · exact (avgPairCyl_hitCount_le hash hDU H a B fPad r' log _).trans hstep_le
        · have hnotJ : iv ∉ J := fun h => hmem (List.mem_toFinset.mp h)
          rw [avgPairCyl_enc_fresh_eq hash log iv ad (m + fPad iv) hnotJ (fun fKey fMask ct =>
            Pr[intHitCount hash H a B fPad fKey fMask r' (ct :: log) (some (st', .inl (some ct)))])]
          refine (Finset.sum_le_sum fun t _ =>
            (avgPairCyl_hitCount_le hash hDU H a B fPad r' _ _).trans_eq (by
              rw [show nonceFinset (⟨iv, ad, m + fPad iv, t⟩ :: log) = insert iv J from by
                    simp [nonceFinset, J],
                Finset.card_insert_of_notMem hnotJ])).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          exact (le_of_eq (by field_simp [hT_pos.ne'])).trans hstep_le

private theorem saltedPolyAEAD_blindIntCtxt_avg_le [Add Msg] [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag)
    (a : Salt) (B : PolyAEADOnline Salt K N AD Msg HK Tag State) (q : ℕ) :
    ∑ f : PolyAEADInput N → PolyAEADOut Msg HK Tag,
      (uniformOracle (PolyAEADInput N) (PolyAEADOut Msg HK Tag) f).toReal *
        Pr[blindIntRaw hash H a B
            (fun iv => (f (.pad, iv)).pad)
            (fun iv => (f (.authKey, iv)).authKey)
            (fun iv => (f (.tagMask, iv)).tagMask) q [] none false] ≤
      (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
  rw [sum_uniformOracle_polyAEADInput_eq (fun fPad fKey fMask =>
    Pr[blindIntRaw hash H a B fPad fKey fMask q [] none false])]
  refine (Finset.sum_le_sum fun fPad _ =>
    mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  refine (Finset.sum_le_sum fun fKey _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun fMask _ =>
      mul_le_mul_of_nonneg_left
        (by simpa using blindIntRaw_le_hitCount hash H a B fPad fKey fMask q [] none false)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg).trans ?_
  simpa [avgPairCyl, nonceFinset] using avgPairCyl_hitCount_le hash hDU H a B fPad q [] none

end BlindIntCtxt

/-! ### Main `BF-ROM` `INT-CTXT` Theorem -/

/-- **Unconditional `(P, T)`-`BF-ROM` `INT-CTXT` Bound for `SaltedPolyAEAD`.** Valid for all
`P, q, T : Nat` over arbitrary finite types `Msg` (with `Add`) and `Tag` (with `AddCommGroup`). -/
public theorem bfrom_saltedPolyAEAD_intCtxt_le
    {Salt K N AD Msg HK Tag State : Type} {P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [Add Msg]
    [Fintype HK] [Nonempty HK]
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Tag]
    {hash : HK → AD × Msg → Tag} {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (O : BitFixingOracle (PolyAEADDomain Salt K N) (PolyAEADOut Msg HK Tag) P)
    (B : PolyAEADOnline Salt K N AD Msg HK Tag State)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (polyAEADIntCtxtExp hash q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (q : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) := by
  let : Fintype (PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag) := Pi.instFintype
  have hsplit : (Game.succProbability (bfromGame O (polyAEADIntCtxtExp hash q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H : PolyAEADDomain Salt K N → PolyAEADOut Msg HK Tag, (O.toPMF H).toReal *
          (Pr[(polyAEADIntCtxtLoop hash a k B q [] none false).run fun x => pure (H x)] - 0) := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [sub_zero, polyAEADIntCtxtExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [hsplit]
  exact (le_abs_self _).trans <| bfrom_slice_avg_le O
    (fun a k H => Pr[(polyAEADIntCtxtLoop hash a k B q [] none false).run fun x => pure (H x)])
    (fun a H f => Pr[blindIntRaw hash H a B
      (fun iv => (f (.pad, iv)).pad)
      (fun iv => (f (.authKey, iv)).authKey)
      (fun iv => (f (.tagMask, iv)).tagMask) q [] none false])
    (fun a k H f => Pr[hitIntLoop hash H f a k B q [] none])
    (fun _ _ => 0)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    (fun a k H f => abs_intCtxtLoop_plant_sub_blind_le hash H f a k B q [] none false)
    (fun a H f => sum_hitIntLoop_le hash H f a (fun st => hB (a, st)) q [] none)
    (fun a H => by
      simpa only [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] using
        saltedPolyAEAD_blindIntCtxt_avg_le hash hDU H a B q)

end Cslib.Crypto.AIROM.SaltedPolyAEAD
