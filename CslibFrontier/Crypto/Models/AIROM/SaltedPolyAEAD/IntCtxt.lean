/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.IntCtxtPlant
import CslibFrontier.Crypto.Models.AIROM.SaltedPolyAEAD.SliceHelpers
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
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
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

section BlindIntCtxt

variable {Salt K N AD Msg HK Tag State : Type} [AddCommGroup Msg] [AddCommGroup Tag]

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
      if ∀ x ∈ (log.map PolyAEADCiphertext.nonce).toFinset, fMask x = zMask hash log fKey x then
        φ fKey fMask
      else 0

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

omit [AddCommGroup Msg] in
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

omit [AddCommGroup Msg] in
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
  have hK_pos : (0 : ℝ) < Fintype.card HK := by exact_mod_cast Fintype.card_pos (α := HK)
  by_cases hpair : (ct.ad, ct.body) = (e'.ad, e'.body)
  · have hzero (rk : HK) : ¬ (ct ∉ log ∧
        hash rk (ct.ad, ct.body) - hash rk (e'.ad, e'.body) = ct.tag - e'.tag) := by
      rintro ⟨hnot, hsub⟩
      rw [hpair, sub_self, eq_comm, sub_eq_zero] at hsub
      rcases ct with ⟨n1, a1, b1, t1⟩
      rcases e' with ⟨n2, a2, b2, t2⟩
      simp_all
    simp only [hzero, ↓reduceIte, Finset.sum_const_zero]
    exact mul_nonneg hK_pos.le (zero_le_max_inv_card (ε : ℝ) Tag)
  · refine (Finset.sum_le_sum fun rk _ => ?_).trans
      ((sum_du_indicator_le hash hDU hpair (ct.tag - e'.tag)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hK_pos.le))
    by_cases h1 : ct ∉ log ∧
        hash rk (ct.ad, ct.body) - hash rk (e'.ad, e'.body) = ct.tag - e'.tag
    · rw [ite_eq_left h1, ite_eq_left h1.2]
    · rw [ite_eq_right h1]
      split_ifs
      · norm_num
      · norm_num

omit [AddCommGroup Msg] in
private theorem avgPairCyl_dec_reused_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct e' : PolyAEADCiphertext N AD Msg Tag)
    (hmem : ct.nonce ∈ (log.map PolyAEADCiphertext.nonce).toFinset)
    (hf : log.find? (fun x => decide (x.nonce = ct.nonce)) = some e') :
    avgPairCyl hash log (fun fKey fMask => if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map PolyAEADCiphertext.nonce).toFinset.card) := by
  classical
  set J := (log.map PolyAEADCiphertext.nonce).toFinset
  have hK_pos : (0 : ℝ) < Fintype.card HK := by exact_mod_cast Fintype.card_pos (α := HK)
  have he'_mem : e' ∈ log := List.mem_of_find?_eq_some hf
  have he'_iv : e'.nonce = ct.nonce := by simpa using List.find?_some hf
  have hmask_eq (fKey : N → HK) :
      ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
        (if ∀ x ∈ J, fMask x = zMask hash log fKey x then
          if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0
        else 0) =
        (1 / (Fintype.card Tag : ℝ) ^ J.card) *
          (if ct ∉ log ∧ hash (fKey ct.nonce) (ct.ad, ct.body) -
              hash (fKey ct.nonce) (e'.ad, e'.body) = ct.tag - e'.tag
           then (1 : ℝ) else 0) := by
    refine (Finset.sum_congr rfl fun fMask _ => ?_).trans
      (sum_uniform_cylinder_const J (zMask hash log fKey) _)
    by_cases hJ : ∀ x ∈ J, fMask x = zMask hash log fKey x
    · have hm : fMask ct.nonce = e'.tag - hash (fKey ct.nonce) (e'.ad, e'.body) := by
        simpa [zMask, hf] using hJ ct.nonce hmem
      congr 1
      rw [ite_eq_left hJ, ite_eq_left hJ]
      by_cases hok : intDecOk hash fKey fMask log ct = true
      · have h2 : ct ∉ log ∧ hash (fKey ct.nonce) (ct.ad, ct.body) -
            hash (fKey ct.nonce) (e'.ad, e'.body) = ct.tag - e'.tag := by
          rw [intDecOk_eq_true_iff, hm, tag_diff_iff] at hok
          exact hok
        rw [ite_eq_left hok, ite_eq_left h2]
      · have h2 : ¬ (ct ∉ log ∧ hash (fKey ct.nonce) (ct.ad, ct.body) -
            hash (fKey ct.nonce) (e'.ad, e'.body) = ct.tag - e'.tag) := by
          rwa [intDecOk_eq_true_iff, hm, tag_diff_iff] at hok
        rw [ite_eq_right hok, ite_eq_right h2]
    · rw [ite_eq_right hJ, ite_eq_right hJ]
  unfold avgPairCyl
  have h1 : ∑ fKey : N → HK, (uniformOracle N HK fKey).toReal *
        ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
          (if ∀ x ∈ J, fMask x = zMask hash log fKey x then
            if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0
          else 0) =
      ∑ fKey : N → HK, (uniformOracle N HK fKey).toReal *
        ((1 / (Fintype.card Tag : ℝ) ^ J.card) *
          (if ct ∉ log ∧ hash (fKey ct.nonce) (ct.ad, ct.body) -
              hash (fKey ct.nonce) (e'.ad, e'.body) = ct.tag - e'.tag
           then (1 : ℝ) else 0)) :=
    Finset.sum_congr rfl fun fKey _ => congrArg (_ * ·) (hmask_eq fKey)
  rw [h1]
  simp_rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  rw [sum_uniform_update_eq ct.nonce]
  simp only [Function.update_self]
  calc _ ≤ (Fintype.card (N → HK) : ℝ)⁻¹ * ((1 / (Fintype.card Tag : ℝ) ^ J.card) *
          ((Fintype.card HK : ℝ)⁻¹ * ∑ _fKey : N → HK,
            (Fintype.card HK : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)))) := by
          gcongr
          convert sum_reused_rk_le hash hDU log ct e' he'_mem he'_iv
    _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hNK : (Fintype.card (N → HK) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hNK, hK_pos.ne']

omit [AddCommGroup Msg] in
private theorem avgPairCyl_dec_fresh_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) (ε : ℝ≥0)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag)
    (hmem : ct.nonce ∉ (log.map PolyAEADCiphertext.nonce).toFinset) :
    avgPairCyl hash log (fun fKey fMask => if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map PolyAEADCiphertext.nonce).toFinset.card) := by
  classical
  set J := (log.map PolyAEADCiphertext.nonce).toFinset
  have hT_pos : (0 : ℝ) < Fintype.card Tag := by exact_mod_cast Fintype.card_pos (α := Tag)
  have hinner (fKey : N → HK) :
      ∑ fMask : N → Tag, (uniformOracle N Tag fMask).toReal *
        (if ∀ x ∈ J, fMask x = zMask hash log fKey x then
          if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0
        else 0) ≤
        (1 / (Fintype.card Tag : ℝ)) * (1 / (Fintype.card Tag : ℝ) ^ J.card) := by
    rw [sum_uniform_cylinder_split J (zMask hash log fKey) hmem,
      Finset.sum_eq_single (ct.tag - hash (fKey ct.nonce) (ct.ad, ct.body))]
    · refine (Finset.sum_le_sum (g := fun fMask => (uniformOracle N Tag fMask).toReal *
          if ∀ x ∈ insert ct.nonce J, fMask x =
            Function.update (zMask hash log fKey) ct.nonce
              (ct.tag - hash (fKey ct.nonce) (ct.ad, ct.body)) x then (1 : ℝ) else 0)
        fun fMask _ => mul_le_mul_of_nonneg_left (by
          split_ifs
          · norm_num
          · norm_num
          · norm_num) ENNReal.toReal_nonneg).trans_eq ?_
      rw [sum_uniform_cylinder_const (insert ct.nonce J) _ 1, Finset.card_insert_of_notMem hmem,
        pow_succ, mul_one]
      field_simp [hT_pos.ne']
    · intro u _ hne
      refine Finset.sum_eq_zero fun fMask _ => ?_
      split_ifs with h1 h2
      · exfalso
        have hu : fMask ct.nonce = u := by simpa using h1 ct.nonce (Finset.mem_insert_self _ _)
        rw [intDecOk_eq_true_iff, hu] at h2
        exact hne (by
          rw [h2.2]
          abel)
      · ring
      · ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine (Finset.sum_le_sum fun fKey _ =>
    mul_le_mul_of_nonneg_left (hinner fKey) ENNReal.toReal_nonneg).trans ?_
  rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

omit [AddCommGroup Msg] in
private theorem avgPairCyl_dec_head_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag) :
    avgPairCyl hash log (fun fKey fMask => if intDecOk hash fKey fMask log ct then (1 : ℝ) else 0) ≤
      max (ε : ℝ) (1 / (Fintype.card Tag : ℝ)) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map PolyAEADCiphertext.nonce).toFinset.card) := by
  by_cases hmem : ct.nonce ∈ (log.map PolyAEADCiphertext.nonce).toFinset
  · obtain ⟨e, he, hiv⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    cases hf : log.find? (fun x => decide (x.nonce = ct.nonce)) with
    | none => exact absurd ((List.find?_eq_none.mp hf) e he) (by simp [hiv])
    | some e' => exact avgPairCyl_dec_reused_le hash hDU log ct e' hmem hf
  · exact avgPairCyl_dec_fresh_le hash ε log ct hmem

omit [AddCommGroup Msg] in
private theorem avgPairCyl_enc_fresh_eq [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (iv : N) (ad : AD) (c : Msg)
    (hnotJ : iv ∉ (log.map PolyAEADCiphertext.nonce).toFinset)
    (cont : (N → HK) → (N → Tag) → PolyAEADCiphertext N AD Msg Tag → ℝ) :
    avgPairCyl hash log (fun fKey fMask =>
      cont fKey fMask ⟨iv, ad, c, hash (fKey iv) (ad, c) + fMask iv⟩) =
      ∑ t : Tag, avgPairCyl hash (⟨iv, ad, c, t⟩ :: log) (fun fKey fMask =>
        cont fKey fMask ⟨iv, ad, c, t⟩) := by
  classical
  set J := (log.map PolyAEADCiphertext.nonce).toFinset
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
      (∀ x ∈ ((⟨iv, ad, c, t⟩ :: log).map PolyAEADCiphertext.nonce).toFinset,
        fMask x = zMask hash (⟨iv, ad, c, t⟩ :: log) fKey x) := by
    have hset : ((⟨iv, ad, c, t⟩ :: log).map PolyAEADCiphertext.nonce).toFinset = insert iv J := by
      simp [J]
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

omit [AddCommGroup Msg] in
private theorem avgPairCyl_sample_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag] {α : Type}
    (hash : HK → AD × Msg → Tag) (log : List (PolyAEADCiphertext N AD Msg Tag))
    (p : ProbComp α) (g : α → (N → HK) → (N → Tag) → ProbComp Bool) {Bnd : ℝ}
    (hpt : ∀ v, avgPairCyl hash log (fun fKey fMask => Pr[g v fKey fMask]) ≤ Bnd) :
    avgPairCyl hash log (fun fKey fMask => Pr[p >>= fun v => g v fKey fMask]) ≤ Bnd := by
  classical
  induction p using OracleComp.induction with
  | pure v => simpa using hpt v
  | query_bind d cont ih =>
    have hunif (next : Fin (d + 1) → ProbComp Bool) :
        Pr[OracleComp.query d >>= next] =
          ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ u : Fin (d + 1), Pr[next u] := by
      change Pr[ProbComp.unifFin d >>= next] = _
      rw [ProbComp.probability_bind, ProbComp.eval_unifFin,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, Fintype.card_fin, div_eq_inv_mul]
    have hswap (φ : Fin (d + 1) → (N → HK) → (N → Tag) → ℝ) :
        avgPairCyl hash log (fun fKey fMask => ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ u, φ u fKey fMask) =
          ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ u, avgPairCyl hash log (φ u) := by
      unfold avgPairCyl
      calc _ = ∑ fKey, ∑ fMask, ∑ u,
              ((d + 1 : ℕ) : ℝ)⁻¹ * ((uniformOracle N HK fKey).toReal *
                ((uniformOracle N Tag fMask).toReal *
                  (if ∀ x ∈ (log.map PolyAEADCiphertext.nonce).toFinset,
                      fMask x = zMask hash log fKey x then φ u fKey fMask else 0))) := by
              refine Finset.sum_congr rfl fun fKey _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun fMask _ => ?_
              split_ifs
              · simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ => by ring
              · simp
        _ = ∑ u, ∑ fKey, ∑ fMask,
              ((d + 1 : ℕ) : ℝ)⁻¹ * ((uniformOracle N HK fKey).toReal *
                ((uniformOracle N Tag fMask).toReal *
                  (if ∀ x ∈ (log.map PolyAEADCiphertext.nonce).toFinset,
                      fMask x = zMask hash log fKey x then φ u fKey fMask else 0))) :=
              (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
        _ = _ := by
              simp_rw [← Finset.mul_sum]
    have hba (fKey : N → HK) (fMask : N → Tag) :
        (PFunctor.FreeM.bind (OracleComp.query d) cont >>= fun v => g v fKey fMask) =
          OracleComp.query d >>= fun u => cont u >>= fun v => g v fKey fMask :=
      bind_assoc (m := ProbComp) _ _ _
    simp_rw [hba, hunif]
    rw [hswap]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ih u)
      (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]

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

omit [AddCommGroup Msg] in
private theorem avgPairCyl_dec_step_le [Fintype N] [DecidableEq N]
    [Fintype HK] [Nonempty HK] [Fintype Tag] [Nonempty Tag]
    (hash : HK → AD × Msg → Tag) {ε : ℝ≥0}
    (hDU : IsDeltaUniversalHash (PMF.uniformOfFintype HK) hash ε)
    (log : List (PolyAEADCiphertext N AD Msg Tag))
    (ct : PolyAEADCiphertext N AD Msg Tag) (tail : (N → HK) → (N → Tag) → ProbComp Bool)
    (r' : ℕ)
    (htail : avgPairCyl hash log (fun fKey fMask => Pr[tail fKey fMask]) ≤
      ((r' : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map PolyAEADCiphertext.nonce).toFinset.card)) :
    avgPairCyl hash log (fun fKey fMask =>
      Pr[tail fKey fMask >>= fun rest => pure (intDecOk hash fKey fMask log ct || rest)]) ≤
      (((r' + 1 : ℕ) : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
        (1 / (Fintype.card Tag : ℝ) ^ (log.map PolyAEADCiphertext.nonce).toFinset.card) := by
  have hlin : avgPairCyl hash log (fun fKey fMask =>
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
  exact hlin.trans ((add_le_add (avgPairCyl_dec_head_le hash hDU log ct) htail).trans_eq (by
    rw [Nat.cast_add_one]
    ring))

private theorem avgPairCyl_hitCount_le [Fintype N] [DecidableEq N]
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
          (1 / (Fintype.card Tag : ℝ) ^ (log.map PolyAEADCiphertext.nonce).toFinset.card)
  | 0, _, _ => by simp [avgPairCyl, intHitCount]
  | r' + 1, log, st => by
    classical
    let step (resp : PolyAEADQuery N AD Msg Tag State ⊕ Bool) (fKey : N → HK) (fMask : N → Tag) :
        ProbComp Bool := match resp with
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
    have hrew (fKey : N → HK) (fMask : N → Tag) :
        intHitCount hash H a B fPad fKey fMask (r' + 1) log st =
          ((B (a, st)).run fun x => pure (H x)) >>= fun resp => step resp fKey fMask :=
      congrArg (_ >>= ·) (funext fun resp => by
        cases resp with
        | inr _ => rfl
        | inl qry => cases qry with
          | enc _ _ _ _ =>
            dsimp only [step]
            split_ifs
            · rfl
            · rfl
          | dec _ _ => rfl)
    simp_rw [hrew]
    refine avgPairCyl_sample_le hash log ((B (a, st)).run fun x => pure (H x)) step fun resp => ?_
    set J := (log.map PolyAEADCiphertext.nonce).toFinset
    have hT_pos : (0 : ℝ) < Fintype.card Tag := by exact_mod_cast Fintype.card_pos (α := Tag)
    have hstep_le : ((r' : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
        (1 / (Fintype.card Tag : ℝ) ^ J.card) ≤
        (((r' + 1 : ℕ) : ℝ) * max (ε : ℝ) (1 / (Fintype.card Tag : ℝ))) *
          (1 / (Fintype.card Tag : ℝ) ^ J.card) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ r')) (zero_le_max_inv_card (ε : ℝ) Tag)) (by positivity)
    cases resp with
    | inr _ =>
      simp only [step, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, avgPairCyl, ite_self, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_max_inv_card _ _)) (by positivity)
    | inl qry => cases qry with
      | dec ct st' =>
        exact avgPairCyl_dec_step_le hash hDU log ct
          (fun fKey fMask => intHitCount hash H a B fPad fKey fMask r' log (some (st', .inr none)))
          r' (avgPairCyl_hitCount_le hash hDU H a B fPad r' log _)
      | enc iv ad m st' =>
        dsimp only [step]
        split_ifs with hmem
        · exact (avgPairCyl_hitCount_le hash hDU H a B fPad r' log _).trans hstep_le
        · have hnotJ : iv ∉ J := by simpa [J] using hmem
          rw [avgPairCyl_enc_fresh_eq hash log iv ad (m + fPad iv) hnotJ (fun fKey fMask ct =>
            Pr[intHitCount hash H a B fPad fKey fMask r' (ct :: log) (some (st', .inl (some ct)))])]
          refine (Finset.sum_le_sum fun t _ =>
            (avgPairCyl_hitCount_le hash hDU H a B fPad r' _ _).trans_eq (by
              rw [List.map_cons, List.toFinset_cons, Finset.card_insert_of_notMem hnotJ])).trans ?_
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          exact (le_of_eq (by field_simp [hT_pos.ne'])).trans hstep_le

private theorem saltedPolyAEAD_blindIntCtxt_avg_le [Fintype N] [DecidableEq N]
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
  simpa [avgPairCyl] using avgPairCyl_hitCount_le hash hDU H a B fPad q [] none

end BlindIntCtxt

/-! ### Main `BF-ROM` `INT-CTXT` Theorem -/

/-- **Unconditional `(P, T)`-`BF-ROM` `INT-CTXT` Bound for `SaltedPolyAEAD`.** Valid for all
`P, q, T : Nat` over arbitrary finite additive commutative groups `Msg` and `Tag`. -/
public theorem bfrom_saltedPolyAEAD_intCtxt_le
    {Salt K N AD Msg HK Tag State : Type} {P q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [DecidableEq N]
    [Fintype Msg] [Nonempty Msg] [AddCommGroup Msg]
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
    (fun a H f => sum_hitIntLoop_le hash H f a hB q [] none)
    (fun a H => by
      simpa only [sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] using
        saltedPolyAEAD_blindIntCtxt_avg_le hash hDU H a B q)

end Cslib.Crypto.AIROM.SaltedPolyAEAD
