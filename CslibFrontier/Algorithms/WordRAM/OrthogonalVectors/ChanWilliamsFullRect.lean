/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Full
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable
import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.SplitDigits
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandMeaning
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding
import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Wanted.Meaning
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsArith
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFullRectEncode
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.Signed
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # `WordRAM` Schönhage `FullRect` rectangular matrix multiplication core
Verified `Memory.Prog` Schönhage (1981) `α = 1/9` `fullRectProg` (adapting the algebraic
band/mask layout of the unrefereed preprint [AlmanWilliams2026, Section 2]) for
[ChanWilliams2016; Williams2005]. -/
namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Realization.Signed
open Cslib.DataStructure Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage Finset
public section
private def pointwiseMulStep (q : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let encL := Prod.fst (Prod.fst q)
  let buf0 := Prod.snd (Prod.fst q)
  let p := Prod.snd q
  let u ← Memory.read (encL + p)
  let v ← Memory.read (buf0 + p)
  let pr ← signedMulProg (u, v)
  Memory.write (buf0 + p) pr
  pure (p + 1)
private abbrev PointwiseMulStepSafe (w : ℕ) (q : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop := let encL
  := (Prod.fst (Prod.fst q))
  let buf0 := (Prod.snd (Prod.fst q))
  let p := (Prod.snd q)
  Fits w 2 ∧
  Fits w (encL + p) ∧ Fits w (buf0 + p) ∧ Fits w (p + 1) ∧ Fits w (2 * ((s.mem (encL + p) / 2) *
  (s.mem (buf0 + p) / 2)) + 1)
private theorem pointwiseMulStep_realizes : Realizes .exact pointwiseMulStep WordEncoding.encode
  WordEncoding.encode PointwiseMulStepSafe (fun _ _ => 0) := by
  unfold pointwiseMulStep; realize [signedMulProg_realizes]; all_goals first
    | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2
private def pointwiseMulProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate pointwiseMulStep (Prod.fst d) (Prod.snd d) 0
  pure ()
private theorem pointwiseMulProg_realizes : Realizes .exact pointwiseMulProg WordEncoding.encode
  WordEncoding.encode (fun w d s => iterationSafe pointwiseMulStep PointwiseMulStepSafe w (Prod.fst
  d) (Prod.snd d) 0 s) (fun _ _ => 0) := by
  unfold pointwiseMulProg
  realize [pointwiseMulStep_realizes]
  exact iterationSafe_imp h (fun _ =>
   rfl) (fun _ _ hs => hs)
private theorem pointwiseMulProg_spec {w : ℕ} (encL buf0 len B : ℕ) (fL fR : ℕ → ℤ) (s :
  Memory.State) (hdisj : encL + len ≤ buf0 ∨ buf0 + len ≤ encL) (hfrL : encL + len ≤ s.frontier)
  (hfr0 : buf0 + len ≤ s.frontier) (hL : ∀ p < len, s.mem (encL + p) = Signed.encode (fL p)) (hR : ∀
  p < len, s.mem (buf0 + p) = Signed.encode (fR p)) (hBL : ∀ p < len, (fL p).natAbs ≤ B) (hBR : ∀ p
  < len, (fR p).natAbs ≤ B) (hfit : Fits w (2 * (B * B) + s.frontier + 4)) : iterationSafe
  pointwiseMulStep PointwiseMulStepSafe w (encL, buf0) len 0 s ∧ Memory.FramedTriple w s
  (pointwiseMulProg ((encL, buf0), len)) (3 * len) (Set.Ico buf0 (buf0 + len)) fun _ t => t.frontier
  = s.frontier ∧ ∀ p < len, t.mem (buf0 + p) = Signed.encode (fL p * fR p) := by
  let S : Set ℕ := Set.Ico buf0 (buf0 + len)
  have hloop := Memory.FramedTriple.iterate (body := pointwiseMulStep)
    (safe := PointwiseMulStepSafe) (w := w) (d := (encL, buf0)) (c := 3) (n := len) (a₀ := 0)
    (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      ∀ p < len, t.mem (buf0 + p) = Signed.encode (fL p * fR p))
    (fun k p t => t.frontier = s.frontier ∧ p = k ∧
      (∀ i < k, t.mem (buf0 + i) = Signed.encode (fL i * fR i)) ∧
      (∀ i, k ≤ i → i < len → t.mem (buf0 + i) = Signed.encode (fR i)))
    ⟨rfl, rfl, fun _ h => by omega, fun i _ hi => hR i hi⟩
    (fun k hk p t ⟨htfr, hpk, hdone, hrest⟩ ⟨_, hframe⟩ => by
      subst p
      have hmemL : t.mem (encL + k) = Signed.encode (fL k) := (by
       rw [hframe _ (by omega) (by dsimp only [S]; rcases hdisj with h | h <;> simp <;> omega)]
       exact hL k hk)
      have hmemR : t.mem (buf0 + k) = Signed.encode (fR k) := hrest k le_rfl hk
      have hmul_le : (fL k).natAbs * (fR k).natAbs ≤ B * B := Nat.mul_le_mul (hBL k hk) (hBR k hk)
      obtain ⟨hmul_safe, hmul_tr⟩ := signedMulProg_spec t (fL k) (fR k) (hfit.of_le (by omega))
       (hfit.of_le (by omega))
      have hfit_prod : Fits w (Signed.encode (fL k * fR k)) := (by
       have h1 := Signed.encode_le_two_mul_add_one (z := fL k * fR k) (Int.natAbs_mul (fL k) (fR k)
        ▸ hmul_le); exact hfit.of_le (by omega))
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le
       (by dsimp only; omega), hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
       (by dsimp only; rw [hmemL, hmemR]; exact hmul_safe.2)⟩, ?_⟩
      unfold pointwiseMulStep
      dsimp
       only
      refine (Memory.FramedTriple.read_bind (by omega) (c := 2)
        (Memory.FramedTriple.read_bind (by omega) (c := 1)
          (Memory.FramedTriple.call_eq (k := fun pr => do Memory.write (buf0 + k) pr; pure (k + 1))
            (by rw [hmemL, hmemR]; exact hmul_tr) (Set.empty_subset S) (c₂ := 1)
            (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (k + 1)) (by omega)
              hfit_prod (show buf0 + k ∈ S from ⟨by omega, by omega⟩)
              (Memory.FramedTriple.pure (c := 0) ?_))))).mono (by omega) fun _ _ => id
      refine ⟨htfr, rfl, fun i hi => ?_, fun i hki hilen => ?_⟩
      · dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hxeq
        · rw [Function.update_of_ne (by omega)]
          exact hdone i hlt
        · rw [hxeq, Function.update_self]
      · dsimp only
        rw [Function.update_of_ne (by omega)]
        exact hrest i (by omega) hilen)
    (fun _ t ⟨htfr, _, hdone, _⟩ _ => ⟨htfr, hdone⟩)
  exact ⟨hloop.1, by
    unfold pointwiseMulProg
    exact (framedTriple_discard_unit hloop.2).mono (by omega) fun _ _ => id⟩
private def decodeAddStep (q : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let base := Prod.fst (Prod.fst q)
  let stride := Prod.snd (Prod.fst q)
  let d := Prod.fst (Prod.snd q)
  let acc := Prod.snd (Prod.snd q)
  let vd ← Memory.read (base + d * stride)
  let acc' ← signedAddProg (acc, vd)
  pure (d + 1, acc')
private abbrev DecodeAddStepSafe (w : ℕ) (q : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop := let
  base := (Prod.fst (Prod.fst q))
  let stride := (Prod.snd (Prod.fst q))
  let d := (Prod.fst
  (Prod.snd q)); let acc := (Prod.snd (Prod.snd q)); Fits w 2 ∧ Fits w (base + d * stride) ∧ Fits w
  (d + 1) ∧ Fits w (2 * (acc / 2 + s.mem (base + d * stride) / 2) + 1)
private theorem decodeAddStep_realizes : Realizes .exact decodeAddStep WordEncoding.encode
  WordEncoding.encode DecodeAddStepSafe (fun _ _ => 0) := by
  unfold decodeAddStep; realize [signedAddProg_realizes]; all_goals first
    | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2
private def decodeCellStep (q : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let buf0 := Prod.fst (Prod.fst q)
  let stride := Prod.snd (Prod.fst q)
  let p := Prod.snd q
  let blk := p / stride
  let suf := p % stride
  let base := buf0 + (blk * (10 * stride) + suf)
  let v9 ← Memory.read (base + 9 * stride)
  let res ← iterate decodeAddStep (base, stride) 9 (0, v9)
  Memory.write (base + 9 * stride) (Prod.snd res)
  pure (p + 1)
private abbrev DecodeCellStepSafe (w : ℕ) (q : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop := let buf0 :=
  (Prod.fst (Prod.fst q)); let stride := (Prod.snd (Prod.fst q)); let p := (Prod.snd q); let blk :=
  (p / stride); let suf := (p % stride); let base := (buf0 + (blk * (10 * stride) + suf)); 0 <
  stride ∧ Fits w 10 ∧ Fits w (10 * stride) ∧ Fits w (base + 9 * stride) ∧ Fits w (p + 1) ∧
  iterationSafe decodeAddStep DecodeAddStepSafe w (base, stride) 9 (0, s.mem (base + 9 * stride)) s
private theorem decodeCellStep_realizes : Realizes .exact decodeCellStep WordEncoding.encode
  WordEncoding.encode DecodeCellStepSafe (fun _ _ => 0) := by
  unfold decodeCellStep
  realize [decodeAddStep_realizes]
  all_goals
    rcases d with ⟨⟨buf0, stride⟩, p⟩
    rcases h with ⟨hstr, h10, h10s, h9, hp1, hit⟩
    dsimp only
     at *
    first
    | omega
    | fits
    | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => by
        repeat' (first | exact hs | fits | omega | apply And.intro))
private def decodeStageStep (q : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let buf0 := (Prod.fst (Prod.fst q))
  let pow10Prev := (Prod.snd (Prod.fst q))
  let stride :=
   (Prod.snd q)
  let _ ← (iterate decodeCellStep (buf0, stride) pow10Prev 0)
  pure (stride * 10)
private abbrev DecodeStageStepSafe (w : ℕ) (q : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop := let buf0
  := (Prod.fst (Prod.fst q))
  let pow10Prev := (Prod.snd (Prod.fst q))
  let stride := (Prod.snd q)
  Fits w 10 ∧ Fits w (stride * 10) ∧ iterationSafe decodeCellStep DecodeCellStepSafe w (buf0,
  stride) pow10Prev 0 s
private theorem decodeStageStep_realizes : Realizes .exact decodeStageStep WordEncoding.encode
  WordEncoding.encode DecodeStageStepSafe (fun _ _ => 0) := by
  unfold decodeStageStep; realize [decodeCellStep_realizes]; all_goals first
    | exact h.1 | exact h.2.1 | exact iterationSafe_imp h.2.2 (fun _ => rfl) (fun _ _ hs => hs)
private def decodeKronProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog Unit := do
  let _ ← iterate decodeStageStep (Prod.fst d) (Prod.snd d) 1
  pure ()
private theorem decodeKronProg_realizes : Realizes .exact decodeKronProg WordEncoding.encode
  WordEncoding.encode (fun w d s => Fits w 1 ∧ iterationSafe decodeStageStep DecodeStageStepSafe w
  (Prod.fst d) (Prod.snd d) 1 s) (fun d _ => Prod.snd d + 1) := by
  unfold decodeKronProg
  realize [decodeStageStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    omega
/-- Mathematical invariant of the in-place base-10 decoding butterfly after `j` stages. -/
private def decodeVal (L j : ℕ) (f : (Fin L → Fin 10) → ℤ) (w : Fin L → Fin 10) : ℤ := ∑ τ : Fin L →
  Fin 10 with (∀ ℓ : Fin L, ℓ.val < j → (Encoding.termAt (τ ℓ)).Contributes
  (PrunedQuery.outputDigits (w ℓ))) ∧ (∀ ℓ : Fin L, j ≤ ℓ.val → τ ℓ = w ℓ), f τ
private theorem termAt_contributes_outputDigits (t d : Fin 10) : (Encoding.termAt t).Contributes
  (PrunedQuery.outputDigits d) ↔ d.val = 9 ∨ t = d := (by fin_cases t <;> fin_cases d <;> decide)
private theorem decodeVal_zero (L : ℕ) (f : (Fin L → Fin 10) → ℤ) (w : Fin L → Fin 10) : decodeVal L
  0 f w = f w := by
  unfold decodeVal
  rw [Finset.sum_eq_single w]
  · intro τ hτ hne
    exfalso
    have hpred := (Finset.mem_filter.mp hτ).2.2
    exact hne (funext fun ℓ =>
     hpred ℓ (Nat.zero_le _))
  · intro hnot
    exfalso
    exact hnot (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _, fun _ h => by omega, fun _ _ => rfl⟩)
private theorem decodeVal_step {L j : ℕ} (hj : j < L) (f : (Fin L → Fin 10) → ℤ) (w : Fin L → Fin
  10) : decodeVal L (j + 1) f w = if (w ⟨j, hj⟩).val = 9 then ∑ d : Fin 10, decodeVal L j f
  (Function.update w ⟨j, hj⟩ d) else decodeVal L j f w := by
  by_cases h9 : (w ⟨j, hj⟩).val = 9
  · rw [ite_eq_left h9]
    unfold decodeVal
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext τ
      simp only [Finset.mem_filter,
       Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro ⟨hlo, hhi⟩
        refine ⟨τ ⟨j, hj⟩, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
        · have hne : ℓ ≠ ⟨j, hj⟩ := fun h => by
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          rw [Function.update_of_ne hne]
          exact hlo ℓ (by omega)
        · by_cases hjeq : ℓ = ⟨j, hj⟩
          · subst hjeq
            simp
          · rw [Function.update_of_ne hjeq]
            exact hhi ℓ
             (by have : ℓ.val ≠ j := fun h => hjeq (Fin.ext h); omega)
      · rintro ⟨d, hlo, hhi⟩
        refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
        · by_cases hjeq : ℓ = ⟨j, hj⟩
          · subst hjeq
            exact (termAt_contributes_outputDigits (τ ⟨j, hj⟩) (w ⟨j, hj⟩)).mpr (Or.inl
             h9)
          · have hlt : ℓ.val < j := (by have : ℓ.val ≠ j := fun h => hjeq (Fin.ext h); omega)
            simpa
             only [Function.update_of_ne hjeq] using hlo ℓ hlt
        · have hne : ℓ ≠ ⟨j, hj⟩ := fun h => by
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega
          simpa only [Function.update_of_ne hne] using hhi ℓ (by omega)
    · intro d1 _ d2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro τ h1 h2
      have e1 :
       τ ⟨j, hj⟩ = d1 :=
       (by simpa only [Function.update_self] using (Finset.mem_filter.mp h1).2.2 ⟨j, hj⟩ le_rfl)
      have e2 : τ ⟨j, hj⟩ = d2 :=
       (by simpa only [Function.update_self] using (Finset.mem_filter.mp h2).2.2 ⟨j, hj⟩ le_rfl)
      exact hne (e1.symm.trans e2)
  · rw [ite_eq_right h9]
    unfold decodeVal
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext τ
    simp
     only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hlo, hhi⟩
      refine ⟨fun ℓ hℓ => hlo ℓ (by omega), fun ℓ hℓ => ?_⟩
      by_cases hjeq : ℓ = ⟨j, hj⟩
      · subst hjeq
        have hc := (termAt_contributes_outputDigits (τ ⟨j, hj⟩) (w ⟨j, hj⟩)).mp (hlo ⟨j,
         hj⟩ (Nat.lt_succ_self j))
        exact hc.resolve_left h9
      · exact hhi ℓ (by have : ℓ.val ≠ j := fun h => hjeq (Fin.ext h); omega)
    · intro ⟨hlo, hhi⟩
      refine ⟨fun ℓ hℓ => ?_, fun ℓ hℓ => hhi ℓ (by omega)⟩
      by_cases hjeq : ℓ = ⟨j, hj⟩
      · subst hjeq
        rw [hhi ⟨j, hj⟩ le_rfl]
        exact (termAt_contributes_outputDigits _ _).mpr (Or.inr
         rfl)
      · exact hlo ℓ (by have : ℓ.val ≠ j := fun h => hjeq (Fin.ext h); omega)
private theorem natAbs_decodeVal_le {L j : ℕ} (f : (Fin L → Fin 10) → ℤ) (B : ℕ) (hB : ∀ τ, (f
  τ).natAbs ≤ B) (w : Fin L → Fin 10) : (decodeVal L j f w).natAbs ≤ 10 ^ j * B := by
  induction j generalizing w with
  | zero => rw [decodeVal_zero, pow_zero, one_mul]; exact hB w
  | succ j ih =>
    by_cases hj : j < L
    · rw [decodeVal_step hj]
      split_ifs
      · calc (∑ d : Fin 10, decodeVal L j f (Function.update w ⟨j, hj⟩ d)).natAbs
            ≤ ∑ d : Fin 10, (decodeVal L j f (Function.update w ⟨j, hj⟩ d)).natAbs :=
              Int.natAbs_sum_le _ _
          _ ≤ ∑ _d : Fin 10, 10 ^ j * B := Finset.sum_le_sum fun d _ => ih _
          _ = 10 ^ (j + 1) * B := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
               pow_succ']
              ring
      · exact (ih w).trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) (by omega)))
    · have heq : decodeVal L (j + 1) f w = decodeVal L j f w := (by
       unfold decodeVal; refine Finset.sum_congr ?_ fun _ _ => rfl; ext τ; simp only
        [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun ⟨h1, _⟩ =>
        ⟨fun ℓ _ => h1 ℓ (by omega), fun ℓ h => by have := ℓ.isLt; omega⟩, fun ⟨h1, _⟩ =>
        ⟨fun ℓ _ => h1 ℓ (by have := ℓ.isLt; omega), fun ℓ h => by have := ℓ.isLt; omega⟩⟩)
      rw
       [heq]
      exact (ih w).trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide)
       (by omega)))
private theorem decodeVal_final (L : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (w : Fin L → Fin
  10) : decodeVal L L (fun τ => encodeLeft (fun ℓ => Encoding.termAt (τ ℓ)) a * encodeRight (fun ℓ
  => Encoding.termAt (τ ℓ)) b) w = bilinearProduct a b (fun ℓ => PrunedQuery.outputDigits (w ℓ)) :=
  by
  unfold decodeVal bilinearProduct
  let e : (Fin L → Fin 10) ≃ Leaf L := Equiv.piCongrRight fun _ => Encoding.termDigits
  rw
   [Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hiff : ((∀ ℓ : Fin L, ℓ.val < L → (Encoding.termAt (τ ℓ)).Contributes
   (PrunedQuery.outputDigits (w ℓ))) ∧ (∀ ℓ : Fin L, L ≤ ℓ.val → τ ℓ = w ℓ)) ↔ Leaf.Contributes (e
   τ) (fun ℓ => PrunedQuery.outputDigits (w ℓ)) := (by
   simp only [Leaf.Contributes, e, Equiv.piCongrRight_apply, Encoding.termDigits, Equiv.coe_fn_mk]
   exact ⟨fun ⟨h, _⟩ ℓ => h ℓ ℓ.isLt, fun h =>
    ⟨fun ℓ _ => h ℓ, fun ℓ hL => by have := ℓ.isLt; omega⟩⟩)
  simp only [hiff]
  rfl
private theorem decodeStage_split_idx {L j p : ℕ} (hj : j < L) (hp : p < 10 ^ (L - 1))
    (d : Fin 10) :
    let stride := 10 ^ j
    let blk := p / stride
    let suf := p % stride
    let pos := blk * (10 * stride) + suf + d.val * stride
    pos < 10 ^ L ∧ ∀ hpos : pos < 10 ^ L,
      (finFunctionFinEquiv.symm ⟨pos, hpos⟩ : Fin L → Fin 10) ⟨j, hj⟩ = d := by
  intro stride blk suf pos
  have hstr_pos : 0 < stride := Nat.pow_pos (by decide)
  have hq : blk < 10 ^ (L - 1 - j) := by
    dsimp only [blk, stride]
    rw [Nat.div_lt_iff_lt_mul hstr_pos, ← pow_add, show L - 1 - j + j = L - 1 by omega]
    exact hp
  have hr : suf < stride := Nat.mod_lt _ hstr_pos
  have hpos_lt : pos < 10 ^ L := by
    have hp2 : 10 ^ (L - 1 - j) * (10 * stride) = 10 ^ L := by
      dsimp only [stride]
      rw [mul_left_comm, ← pow_add, ← pow_succ', show L - 1 - j + j + 1 = L by omega]
    have h1 : pos < (blk + 1) * (10 * stride) := by dsimp only [pos]; nlinarith [d.isLt]
    have h2 : (blk + 1) * (10 * stride) ≤ 10 ^ (L - 1 - j) * (10 * stride) :=
      Nat.mul_le_mul_right _ hq
    omega
  refine ⟨hpos_lt, fun hpos => ?_⟩
  apply Fin.ext
  change pos / 10 ^ j % 10 = d.val
  have hpos_eq : pos = suf + (d.val + 10 * blk) * 10 ^ j := by
    dsimp only [pos, stride]
    ring
  rw [hpos_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hr, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
private theorem decodeStage_upd_eq {L j p : ℕ} (hj : j < L) (hp : p < 10 ^ (L - 1)) (d : Fin 10) :
    let stride := 10 ^ j
    let blk := p / stride
    let suf := p % stride
    let pos9 : Fin (10 ^ L) := ⟨blk * (10 * stride) + suf + 9 * stride,
      (decodeStage_split_idx hj hp ⟨9, by decide⟩).1⟩
    let posd : Fin (10 ^ L) := ⟨blk * (10 * stride) + suf + d.val * stride,
      (decodeStage_split_idx hj hp d).1⟩
    finFunctionFinEquiv.symm posd = Function.update (finFunctionFinEquiv.symm pos9) ⟨j, hj⟩ d := by
  intro stride blk suf pos9 posd
  have hstr_pos : 0 < stride := Nat.pow_pos (by decide)
  funext ℓ
  by_cases hℓj : ℓ = ⟨j, hj⟩
  · subst hℓj
    rw [Function.update_self]
    exact (decodeStage_split_idx hj hp d).2 _
  · rw [Function.update_of_ne hℓj]
    apply Fin.ext
    change posd.val / 10 ^ ℓ.val % 10 = pos9.val / 10 ^ ℓ.val % 10
    have hne : ℓ.val ≠ j := fun h => hℓj (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 10 (Nat.succ_le_of_lt hlt)
      have heq1 : posd.val = suf + 10 ^ ℓ.val * (10 * (q * (blk * 10 + d.val))) := by
        dsimp only [posd, stride]
        rw [hq, pow_succ]
        ring
      have heq2 : pos9.val = suf + 10 ^ ℓ.val * (10 * (q * (blk * 10 + 9))) := by
        dsimp only [pos9, stride]
        rw [hq, pow_succ]
        ring
      rw [heq1, heq2, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    · have hdiv : 10 ^ ℓ.val = (10 * stride) * 10 ^ (ℓ.val - (j + 1)) := by
        dsimp only [stride]
        rw [← pow_succ', ← pow_add, show j + 1 + (ℓ.val - (j + 1)) = ℓ.val by omega]
      have hr : suf < stride := Nat.mod_lt _ hstr_pos
      have hd_lt : d.val * stride + suf < 10 * stride := by nlinarith [d.isLt]
      have h9_lt : 9 * stride + suf < 10 * stride := by nlinarith
      have hposd_div : posd.val / (10 * stride) = blk := by
        have : posd.val = (d.val * stride + suf) + blk * (10 * stride) := by
          dsimp only [posd]
          ring
        rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hd_lt, zero_add]
      have hpos9_div : pos9.val / (10 * stride) = blk := by
        have : pos9.val = (9 * stride + suf) + blk * (10 * stride) := by
          dsimp only [pos9]
          ring
        rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h9_lt, zero_add]
      rw [hdiv, ← Nat.div_div_eq_div_mul posd.val (10 * stride),
        ← Nat.div_div_eq_div_mul pos9.val (10 * stride), hposd_div, hpos9_div]
private theorem decodeStage_pos_of_idx {L j : ℕ} (hj : j < L) (idx : Fin (10 ^ L)) :
    let stride := 10 ^ j
    let p := (idx.val / (10 * stride)) * stride + idx.val % stride
    p < 10 ^ (L - 1) ∧ idx.val = (p / stride) * (10 * stride) + (p % stride) +
      (finFunctionFinEquiv.symm idx ⟨j, hj⟩).val * stride := by
  intro stride p
  have hstr_pos : 0 < stride := Nat.pow_pos (by decide)
  have hr : idx.val % stride < stride := Nat.mod_lt _ hstr_pos
  have hq : idx.val / (10 * stride) < 10 ^ (L - 1 - j) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 10 ^ (L - 1 - j) * (10 * stride) = 10 ^ L := by
      dsimp only [stride]
      rw [mul_left_comm, ← pow_add, ← pow_succ', show L - 1 - j + j + 1 = L by omega]
    rw [this]
    exact idx.isLt
  have hp_lt : p < 10 ^ (L - 1) := by
    dsimp only [p]
    have hpow : 10 ^ (L - 1 - j) * stride = 10 ^ (L - 1) := by
      dsimp only [stride]
      rw [← pow_add, show L - 1 - j + j = L - 1 by omega]
    have h1 : (idx.val / (10 * stride) + 1) * stride ≤ 10 ^ (L - 1 - j) * stride :=
      Nat.mul_le_mul_right _ hq
    nlinarith
  have hp_div : p / stride = idx.val / (10 * stride) := by
    dsimp only [p]
    rw [Nat.mul_comm, Nat.mul_add_div hstr_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hp_mod : p % stride = idx.val % stride := by
    dsimp only [p]
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  refine ⟨hp_lt, ?_⟩
  rw [hp_div, hp_mod]
  change idx.val = idx.val / (10 * stride) * (10 * stride) + idx.val % stride +
    (idx.val / stride % 10) * stride
  have h1 := Nat.div_add_mod idx.val stride
  have h2 := Nat.div_add_mod (idx.val / stride) 10
  have h3 : idx.val / stride / 10 = idx.val / (10 * stride) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [h3] at h2
  nlinarith
private theorem decodeStage_pos_proj {j k : ℕ} (d : Fin 10) :
    let stride := 10 ^ j
    let pos := (k / stride) * (10 * stride) + (k % stride) + d.val * stride
    (pos / (10 * stride)) * stride + pos % stride = k := by
  intro stride pos
  have hstr_pos : 0 < stride := Nat.pow_pos (by decide)
  have hr : k % stride < stride := Nat.mod_lt _ hstr_pos
  have hd_lt : d.val * stride + k % stride < 10 * stride := by nlinarith [d.isLt]
  have hdiv : pos / (10 * stride) = k / stride := by
    have : pos = (d.val * stride + k % stride) + (k / stride) * (10 * stride) := by
      dsimp only [pos]
      ring
    rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hd_lt, zero_add]
  have hmod : pos % stride = k % stride := by
    have : pos = k % stride + ((k / stride) * 10 + d.val) * stride := by
      dsimp only [pos]
      ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [hdiv, hmod]
  exact Nat.div_add_mod' k stride
private theorem decodeStage_inner_loop {w L j buf0 B k : ℕ} (hj : j < L) (hk : k < 10 ^ (L - 1))
    (u : Memory.State) (g : ℕ → ℤ)
    (hfr : buf0 + 10 ^ L ≤ u.frontier)
    (hg_abs : ∀ d < 10, (g d).natAbs ≤ 10 ^ j * B)
    (hmem_d : ∀ d < 10, u.mem (buf0 + ((k / 10 ^ j) * (10 * 10 ^ j) + k % 10 ^ j) + d * 10 ^ j) =
      Signed.encode (g d))
    (hfit : Fits w (4 * (10 ^ L * B) + u.frontier + 10 * 10 ^ L + 16)) :
    let stride := 10 ^ j
    let base := buf0 + ((k / stride) * (10 * stride) + k % stride)
    iterationSafe decodeAddStep DecodeAddStepSafe w (base, stride) 9
      (0, u.mem (base + 9 * stride)) u ∧
    Memory.FramedTriple w u (iterate decodeAddStep (base, stride) 9 (0, u.mem (base + 9 * stride)))
      9 ∅ fun res u' => res = (9, Signed.encode (g 9 + ∑ d ∈ Finset.range 9, g d)) ∧ u' = u := by
  intro stride base
  exact Memory.FramedTriple.iterate (body := decodeAddStep) (safe := DecodeAddStepSafe)
    (w := w) (d := (base, stride)) (c := 1) (n := 9) (a₀ := (0, u.mem (base + 9 * stride)))
    (s := u) (S := ∅)
    (Q := fun res u' => res = (9, Signed.encode (g 9 + ∑ d ∈ Finset.range 9, g d)) ∧ u' = u)
    (fun i st u' => u' = u ∧ Prod.fst st = i ∧
      Prod.snd st = Signed.encode (g 9 + ∑ d ∈ Finset.range i, g d))
    ⟨rfl, rfl, by dsimp only [base]; rw [hmem_d 9 (by decide)]; simp⟩
    (fun i hi st u' ⟨hu', hfi, hsi⟩ _ => by
      subst u'
      have hsum_abs : (g 9 + ∑ d ∈ Finset.range i, g d).natAbs ≤ (i + 1) * (10 ^ j * B) := by
        calc (g 9 + ∑ d ∈ Finset.range i, g d).natAbs
            ≤ (g 9).natAbs + (∑ d ∈ Finset.range i, g d).natAbs := Int.natAbs_add_le _ _
          _ ≤ 10 ^ j * B + ∑ d ∈ Finset.range i, (g d).natAbs :=
              Nat.add_le_add (hg_abs 9 (by decide)) (Int.natAbs_sum_le _ _)
          _ ≤ 10 ^ j * B + ∑ _d ∈ Finset.range i, 10 ^ j * B :=
              Nat.add_le_add_left (Finset.sum_le_sum fun d hd =>
                hg_abs d (lt_trans (Finset.mem_range.mp hd) (by omega))) _
          _ = (i + 1) * (10 ^ j * B) := by simp [Nat.add_mul]; omega
      have h10j1 : 10 * 10 ^ j ≤ 10 ^ L := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hlt_i : (k / stride) * (10 * stride) + k % stride + i * stride < 10 ^ L :=
        (decodeStage_split_idx hj hk ⟨i, by omega⟩).1
      have haddr_i : base + i * stride < u.frontier := by dsimp only [base] at *; omega
      have hadd_safe : Fits w (2 * (Prod.snd st / 2 + u.mem (base + Prod.fst st * stride) / 2) +
        1) := by
        rw [hfi, hsi, hmem_d i (by omega), Signed.encode_div_two, Signed.encode_div_two]
        have hgi := hg_abs i (by omega)
        have hbound : (i + 1) * (10 ^ j * B) + 10 ^ j * B ≤ 10 ^ L * B := by
          have : (i + 2) * (10 ^ j * B) ≤ 10 * (10 ^ j * B) := Nat.mul_le_mul_right _ (by omega)
          have h2 : 10 * (10 ^ j * B) ≤ 10 ^ L * B := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right B h10j1
          nlinarith
        exact hfit.of_le (by omega)
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [base] at *; rw [hfi]; omega),
        hfit.of_le (by dsimp only; rw [hfi]; omega), hadd_safe⟩, ?_⟩
      unfold decodeAddStep
      dsimp only
      rw [hfi]
      refine (Memory.FramedTriple.read_bind haddr_i (c := 0)
        (Memory.FramedTriple.call_eq (k := fun acc' => pure (i + 1, acc'))
          (by rw [hsi, hmem_d i (by omega)]; exact signedAdd_ft u _ (g i)) (Set.empty_subset _)
          (c₂ := 0) (Memory.FramedTriple.pure (c := 0) ⟨rfl, rfl, by
            dsimp only
            rw [Finset.sum_range_succ, add_assoc]⟩))).mono
        (by omega) fun _ _ => id)
    (fun res u' ⟨hu', hres1, hres2⟩ _ => ⟨Prod.ext hres1 hres2, hu'⟩)
private theorem decodeStage_post_update {L j buf0 k : ℕ} (f : (Fin L → Fin 10) → ℤ)
    (u : Memory.State) (hj : j < L) (hk : k < 10 ^ (L - 1))
    (humem : ∀ idx : Fin (10 ^ L),
      let p := (idx.val / (10 * 10 ^ j)) * 10 ^ j + idx.val % 10 ^ j
      u.mem (buf0 + idx.val) = Signed.encode (
        if p < k then decodeVal L (j + 1) f (finFunctionFinEquiv.symm idx)
        else decodeVal L j f (finFunctionFinEquiv.symm idx))) :
    let stride := 10 ^ j
    let blk := k / stride
    let suf := k % stride
    let base := buf0 + (blk * (10 * stride) + suf)
    let pos9 : Fin (10 ^ L) := ⟨blk * (10 * stride) + suf + 9 * stride,
      (decodeStage_split_idx hj hk ⟨9, by decide⟩).1⟩
    let w9 := finFunctionFinEquiv.symm pos9
    ∀ idx : Fin (10 ^ L),
      let p := (idx.val / (10 * stride)) * stride + idx.val % stride
      Function.update u.mem (base + 9 * stride) (Signed.encode (decodeVal L (j + 1) f w9))
        (buf0 + idx.val) = Signed.encode (
          if p < k + 1 then decodeVal L (j + 1) f (finFunctionFinEquiv.symm idx)
          else decodeVal L j f (finFunctionFinEquiv.symm idx)) := by
  intro stride blk suf base pos9 w9 idx
  dsimp only
  have hidx_decomp := decodeStage_pos_of_idx hj idx
  set pidx := (idx.val / (10 * stride)) * stride + idx.val % stride
  by_cases heq_pos : buf0 + idx.val = base + 9 * stride
  · have hidx_eq : idx = pos9 := Fin.ext (by dsimp only [base, pos9] at heq_pos ⊢; omega)
    subst hidx_eq
    have hp9 : pidx = k := decodeStage_pos_proj ⟨9, by decide⟩
    rw [heq_pos, Function.update_self, hp9, ite_eq_left (Nat.lt_succ_self k)]
  · rw [Function.update_of_ne heq_pos, humem idx]
    change Signed.encode (if pidx < k then _ else _) = Signed.encode (if pidx < k + 1 then _
      else _)
    by_cases hpk : pidx = k
    · rw [hpk, ite_eq_left (Nat.lt_succ_self k), ite_eq_right (Nat.lt_irrefl k)]
      have hnot9 : (finFunctionFinEquiv.symm idx ⟨j, hj⟩).val ≠ 9 := fun h9 => heq_pos (by
        have h1 := hidx_decomp.2
        rw [h9] at h1
        dsimp only [base, blk, suf]
        rw [← hpk, h1]
        ring)
      rw [decodeVal_step hj, ite_eq_right hnot9]
    · have hiff : (pidx < k + 1) ↔ (pidx < k) := by omega
      simp only [hiff]

private theorem decodeStage_spec {w : ℕ} (L j buf0 B : ℕ) (f : (Fin L → Fin 10) → ℤ) (t :
  Memory.State) (hj : j < L) (hfr : buf0 + 10 ^ L ≤ t.frontier) (hmem : ∀ idx : Fin (10 ^ L), t.mem
  (buf0 + idx.val) = Signed.encode (decodeVal L j f (finFunctionFinEquiv.symm idx))) (hB : ∀ τ, (f
  τ).natAbs ≤ B) (hfit : Fits w (4 * (10 ^ L * B) + t.frontier + 10 * 10 ^ L + 16))
    : let stride := 10 ^ j
    let pow10Prev := 10 ^ (L - 1)
    iterationSafe decodeCellStep DecodeCellStepSafe w (buf0, stride) pow10Prev 0 t ∧
    Memory.FramedTriple w t (iterate decodeCellStep (buf0, stride) pow10Prev 0)
      (11 * pow10Prev) (Set.Ico buf0 (buf0 + 10 ^ L)) fun _ u => u.frontier = t.frontier ∧
        ∀ idx : Fin (10 ^ L), u.mem (buf0 + idx.val) =
            Signed.encode (decodeVal L (j + 1) f (finFunctionFinEquiv.symm idx)) := by
  intro stride pow10Prev
  let S : Set ℕ := Set.Ico buf0 (buf0 + 10 ^ L)
  have hstr_pos : 0 < stride := Nat.pow_pos (by decide)
  have h10str_le : 10 * stride ≤ 10 ^ L := by
    dsimp only [stride]
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Memory.FramedTriple.iterate (body := decodeCellStep) (safe := DecodeCellStepSafe)
    (w := w) (d := (buf0, stride)) (c := 11) (n := pow10Prev) (a₀ := 0) (s := t) (S := S)
    (Q := fun _ u => u.frontier = t.frontier ∧ ∀ idx : Fin (10 ^ L), u.mem (buf0 + idx.val) =
          Signed.encode (decodeVal L (j + 1) f (finFunctionFinEquiv.symm idx)))
    (fun k cur u => u.frontier = t.frontier ∧ cur = k ∧ ∀ idx : Fin (10 ^ L),
        let p := (idx.val / (10 * stride)) * stride + idx.val % stride
        u.mem (buf0 + idx.val) = Signed.encode (
          if p < k then decodeVal L (j + 1) f (finFunctionFinEquiv.symm idx)
          else decodeVal L j f (finFunctionFinEquiv.symm idx)))
    ⟨rfl, rfl, fun idx => by simp [hmem idx]⟩
    (fun k hk cur u ⟨hufr, hcur, humem⟩ _ => by
      subst cur
      set blk := k / stride
      set suf := k % stride
      set base := buf0 + (blk * (10 * stride) + suf)
      let pos9 : Fin (10 ^ L) := ⟨blk * (10 * stride) + suf + 9 * stride,
        (decodeStage_split_idx hj hk ⟨9, by decide⟩).1⟩
      let w9 := finFunctionFinEquiv.symm pos9
      let g : ℕ → ℤ := fun d =>
        if h : d < 10 then decodeVal L j f (Function.update w9 ⟨j, hj⟩ ⟨d, h⟩) else 0
      have hg_abs : ∀ d < 10, (g d).natAbs ≤ 10 ^ j * B := fun d hd => by
        simp only [g, hd, ↓reduceDIte]
        exact natAbs_decodeVal_le f B hB _
      have hmem_d : ∀ d < 10, u.mem (base + d * stride) = Signed.encode (g d) := fun d hd => by
        let pos : Fin (10 ^ L) := ⟨blk * (10 * stride) + suf + d * stride,
          (decodeStage_split_idx hj hk ⟨d, hd⟩).1⟩
        have haddr : base + d * stride = buf0 + pos.val := by dsimp only [base, pos]; ring
        rw [haddr, humem pos, decodeStage_pos_proj ⟨d, hd⟩, ite_eq_right (Nat.lt_irrefl k),
          decodeStage_upd_eq hj hk ⟨d, hd⟩]
        simp only [g, hd, ↓reduceDIte]
        rfl
      obtain ⟨hadd_safe, hadd_tr⟩ := decodeStage_inner_loop hj hk u g (by omega) hg_abs hmem_d
        (by rw [hufr]; exact hfit)
      have hsum_eq : g 9 + ∑ d ∈ Finset.range 9, g d = decodeVal L (j + 1) f w9 := by
        rw [decodeVal_step hj, ite_eq_left (by
          dsimp only [w9]
          exact congrArg Fin.val ((decodeStage_split_idx hj hk ⟨9, by decide⟩).2 _))]
        have hrhs : (∑ d : Fin 10, decodeVal L j f (Function.update w9 ⟨j, hj⟩ d)) =
            ∑ d ∈ Finset.range 10, g d := by
          rw [← Fin.sum_univ_eq_sum_range (fun d => g d)]
          refine Finset.sum_congr rfl fun d _ => by simp only [g, d.isLt, ↓reduceDIte, Fin.eta]
        rw [hrhs, Finset.sum_range_succ (f := g) 9, add_comm]
      have hfit_final : Fits w (Signed.encode (decodeVal L (j + 1) f w9)) := hfit.of_le (by
        have habs := natAbs_decodeVal_le f B hB (j := j + 1) w9
        have h10j1 : 10 ^ (j + 1) ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
        have hle := Signed.encode_le_two_mul_add_one (habs.trans (Nat.mul_le_mul_right B h10j1))
        omega)
      have haddr9 : base + 9 * stride < u.frontier := by
        have := pos9.isLt; dsimp only [base, pos9] at *; omega
      have hmem9_S : base + 9 * stride ∈ S := by
        have := pos9.isLt; dsimp only [S, base, pos9] at *; exact ⟨by omega, by omega⟩
      have h9lt : blk * (10 * stride) + suf + 9 * stride < 10 ^ L := pos9.isLt
      have hpow10Prev_le : pow10Prev ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) (Nat.sub_le L 1)
      refine ⟨⟨hstr_pos, hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only [base, blk, suf] at h9lt ⊢; omega),
        hfit.of_le (by omega), hadd_safe⟩, ?_⟩
      unfold decodeCellStep
      dsimp only
      refine (Memory.FramedTriple.read_bind haddr9 (c := 10)
        (Memory.FramedTriple.call_eq (k := fun res => do
          Memory.write (base + 9 * stride) (Prod.snd res)
          pure (k + 1))
          hadd_tr (Set.empty_subset S) (c₂ := 1) ?_)).mono (by omega) fun _ _ => id
      dsimp only
      rw [hsum_eq]
      refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (k + 1)) haddr9 hfit_final
        hmem9_S (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
      exact ⟨hufr, rfl, decodeStage_post_update f u hj hk humem⟩)
    (fun _ u ⟨hufr, _, humem⟩ _ => ⟨hufr, fun idx => by
      have hp : (idx.val / (10 * stride)) * stride + idx.val % stride < pow10Prev :=
        (decodeStage_pos_of_idx hj idx).1
      simpa only [ite_eq_left hp] using humem idx⟩)
private theorem decodeKronProg_spec {w : ℕ} (L buf0 B : ℕ) (f : (Fin L → Fin 10) → ℤ) (s :
  Memory.State) (hfr : buf0 + 10 ^ L ≤ s.frontier) (hinit : ∀ idx : Fin (10 ^ L), s.mem (buf0 +
  idx.val) = Signed.encode (f (finFunctionFinEquiv.symm idx))) (hB : ∀ τ, (f τ).natAbs ≤ B) (hfit :
  Fits w (4 * (10 ^ L * B) + s.frontier + 10 * 10 ^ L + 16)) : (Fits w 1 ∧ iterationSafe
  decodeStageStep DecodeStageStepSafe w (buf0, 10 ^ (L - 1)) L 1 s) ∧ Memory.FramedTriple w s
  (decodeKronProg ((buf0, 10 ^ (L - 1)), L)) (11 * L * 10 ^ (L - 1)) (Set.Ico buf0 (buf0 + 10 ^ L))
  fun _ t => t.frontier = s.frontier ∧ ∀ idx : Fin (10 ^ L), t.mem (buf0 + idx.val) = Signed.encode
  (decodeVal L L f (finFunctionFinEquiv.symm idx)) := by
  let S : Set ℕ := Set.Ico buf0 (buf0 + 10 ^ L)
  have hloop := Memory.FramedTriple.iterate (body := decodeStageStep) (safe := DecodeStageStepSafe)
    (w := w) (d := (buf0, 10 ^ (L - 1))) (c := 11 * 10 ^ (L - 1)) (n := L) (a₀ := 1) (s := s)
    (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ ∀ idx : Fin (10 ^ L), t.mem (buf0 + idx.val) =
          Signed.encode (decodeVal L L f (finFunctionFinEquiv.symm idx)))
    (fun j stride t => t.frontier = s.frontier ∧ stride = 10 ^ j ∧ ∀ idx : Fin (10 ^ L),
        t.mem (buf0 + idx.val) =
          Signed.encode (decodeVal L j f (finFunctionFinEquiv.symm idx)))
    ⟨rfl, by simp, fun idx => by rw [decodeVal_zero]; exact hinit idx⟩
    (fun j hj stride t ⟨htfr, hstr, hmem⟩ _ => by
      subst stride
      obtain ⟨hsafe_j, htr_j⟩ := decodeStage_spec L j buf0 B f t hj (by omega) hmem hB
        (by rw [htfr]; exact hfit)
      have h10j1 : 10 ^ j * 10 ≤ 10 ^ L := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; omega), hsafe_j⟩, ?_⟩
      unfold decodeStageStep
      dsimp only
      refine (Memory.FramedTriple.call htr_j subset_rfl fun _ u ⟨hufr, humem⟩ _ =>
        Memory.FramedTriple.pure (c := 0) ⟨hufr.trans htfr, (by rw [pow_succ]), humem⟩).mono
        (by omega) fun _ _ => id)
    (fun _ t ⟨htfr, _, hmem⟩ _ => ⟨htfr, hmem⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), hsafe⟩, ?_⟩
  unfold decodeKronProg
  refine (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0)
   h).mono (by nlinarith) fun _ _ => id
private structure ExtractArgs where (L N k0 n0 maskSelBase buf0Base outBase : ℕ)
private word_enc_structure encExtractArgs : ExtractArgs where
  L : wordWords, N : wordWords, k0 : wordWords, n0 : wordWords,
  maskSelBase : wordWords, buf0Base : wordWords, outBase : wordWords
private instance : WordEncoding ExtractArgs := ⟨7, encExtractArgs⟩
private def extractStep (q : ExtractArgs × ℕ) : Memory.Prog ℕ := do
  let e := (Prod.fst q)
  let idx := (Prod.snd q)
  let i := (idx / e.N)
  let j := (idx % e.N)
  let
   mask ← (Memory.read (e.maskSelBase + ((i / e.n0) * e.k0 + j / e.n0)))
  let qIdx ← (packProg
   ((e.L, mask), (i % e.n0, j % e.n0)))
  let zEnc ← (Memory.read (e.buf0Base + qIdx))
  Memory.write
   (e.outBase + idx) (zEnc / 2)
  pure (idx + 1)
private abbrev ExtractStepSafe (w : ℕ) (q : ExtractArgs × ℕ) (s : Memory.State) : Prop := let e :=
  (Prod.fst q); let idx := (Prod.snd q); let i := (idx / e.N); let j := (idx % e.N); let mask :=
  (s.mem (e.maskSelBase + ((i / e.n0) * e.k0 + j / e.n0))); let qIdx := (QueryDigits.pack e.L mask
  (i % e.n0) (j % e.n0)); 0 < e.N ∧ 0 < e.n0 ∧ Fits w 2 ∧ Fits w (e.maskSelBase + ((i / e.n0) * e.k0
  + j / e.n0)) ∧ PackSafe w ((e.L, mask), (i % e.n0, j % e.n0)) s ∧
  Fits w (e.buf0Base + qIdx) ∧ Fits w (e.outBase + idx) ∧ Fits w (idx + 1) ∧ (Memory.spec
  0).clientResult s (packProg ((e.L, mask), (i % e.n0, j % e.n0))) = qIdx ∧ (Memory.spec
  0).clientState s (packProg ((e.L, mask), (i % e.n0, j % e.n0))) = s
private theorem extractStep_realizes : Realizes .exact extractStep WordEncoding.encode
  WordEncoding.encode ExtractStepSafe (fun q _ => (Prod.fst q).L + 1) := by
  unfold extractStep; realize [packProg_realizes]; all_goals
    rcases d with ⟨e, idx⟩
    rcases h with ⟨hN, hn0, h2, hmask, hpack, hbuf, hout, hidx1, hres, hst⟩
    dsimp only at *
    simp only [hres, hst] at *
    first
    | exact hpack | omega
private def extractOutputsProg (d : ExtractArgs × ℕ) : Memory.Prog Unit := do
  let _ ← iterate extractStep (Prod.fst d) (Prod.snd d) 0
  pure ()
private theorem extractOutputsProg_realizes : Realizes .exact extractOutputsProg WordEncoding.encode
  WordEncoding.encode (fun w d s => iterationSafe extractStep ExtractStepSafe w (Prod.fst d)
  (Prod.snd d) 0 s) (fun d _ => Prod.snd d * ((Prod.fst d).L + 2)) := by
  unfold extractOutputsProg
  realize [extractStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · rw [iterationWork_fst (f := fun e : ExtractArgs => e.L + 1)]
private theorem extractStep_buf_eval (e : ExtractArgs) (m k : ℕ)
    (X : Matrix (Fin e.N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin e.N) ℤ)
    (s t : Memory.State) (hmL : m ≤ e.L) (hN_pos : 0 < e.N) (hN_le : e.N ≤ bandSize e.L m)
    (hk0 : e.k0 = K0 e.L m) (hn0 : e.n0 = N0 e.L m)
    (hfr_sel : e.maskSelBase + e.k0 * e.k0 ≤ s.frontier)
    (hfr_buf : e.buf0Base + 10 ^ e.L ≤ s.frontier)
    (hdisj_sel : e.maskSelBase + e.k0 * e.k0 ≤ e.outBase ∨ e.outBase + e.N * e.N ≤ e.maskSelBase)
    (hdisj_buf : e.buf0Base + 10 ^ e.L ≤ e.outBase ∨ e.outBase + e.N * e.N ≤ e.buf0Base)
    (hsel : ∀ gh : Fin (K0 e.L m) × Fin (K0 e.L m),
      s.mem (e.maskSelBase + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val)
    (hbuf : ∀ idx : Fin (10 ^ e.L), s.mem (e.buf0Base + idx.val) =
      Signed.encode (bilinearProduct (bandArrayL (MaskTable.layout hmL) X 0)
        (bandArrayR (MaskTable.layout hmL) Y 0)
        (fun ℓ => PrunedQuery.outputDigits (finFunctionFinEquiv.symm idx ℓ))))
    (hnonneg : ∀ I J : Fin e.N, 0 ≤ (X * Y) I J)
    (hk : k < e.N * e.N)
    (hframe : ∀ x < s.frontier, x ∉ Set.Ico e.outBase (e.outBase + e.N * e.N) →
      t.mem x = s.mem x) :
    let I : Fin e.N := ⟨k / e.N, Nat.div_lt_of_lt_mul hk⟩
    let J : Fin e.N := ⟨k % e.N, Nat.mod_lt _ hN_pos⟩
    let mask := t.mem (e.maskSelBase + ((I.val / e.n0) * e.k0 + J.val / e.n0))
    let qIdx := QueryDigits.pack e.L mask (I.val % e.n0) (J.val % e.n0)
    (I.val / e.n0) * e.k0 + J.val / e.n0 < e.k0 * e.k0 ∧
    qIdx < 10 ^ e.L ∧
    t.mem (e.buf0Base + qIdx) = Signed.encode ((X * Y) I J) ∧
    Signed.encode ((X * Y) I J) / 2 = ((X * Y) I J).toNat := by
  intro I J mask qIdx
  have hI_band : bandOf e.L m I.val = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le I.isLt hN_le)
  have hJ_band : bandOf e.L m J.val = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le J.isLt hN_le)
  have hI_blk : I.val / e.n0 < K0 e.L m := by
    rw [hn0, Nat.div_lt_iff_lt_mul (N0_pos e.L m)]
    exact lt_of_lt_of_le I.isLt hN_le
  have hJ_blk : J.val / e.n0 < K0 e.L m := by
    rw [hn0, Nat.div_lt_iff_lt_mul (N0_pos e.L m)]
    exact lt_of_lt_of_le J.isLt hN_le
  let g : Fin (K0 e.L m) := ⟨I.val / e.n0, hI_blk⟩
  let h : Fin (K0 e.L m) := ⟨J.val / e.n0, hJ_blk⟩
  have hpr_val : (MaskTable.pairRank (g, h)).val = (I.val / e.n0) * e.k0 + J.val / e.n0 := by
    simp only [MaskTable.pairRank, Fin.val_castLE]
    change J.val / e.n0 + K0 e.L m * (I.val / e.n0) = _
    rw [← hk0]
    ring
  have hpr_lt : (I.val / e.n0) * e.k0 + J.val / e.n0 < e.k0 * e.k0 := by
    rw [← hpr_val, hk0]
    exact (finProdFinEquiv (g, h)).isLt
  have hmask_mem : mask = (MaskTable.selectedMask (g, h)).val := by
    dsimp only [mask]
    rw [hframe _ (by omega) (by rcases hdisj_sel with h | h <;> simp <;> omega), ← hpr_val]
    exact hsel (g, h)
  have hblk_eq : blockOf (MaskTable.layout hmL) I.val = g ∧
      blockOf (MaskTable.layout hmL) J.val = h := by
    constructor <;> apply Fin.ext
    · change (I.val / N0 e.L m) % K0 e.L m = I.val / e.n0
      rw [← hn0, Nat.mod_eq_of_lt hI_blk]
    · change (J.val / N0 e.L m) % K0 e.L m = J.val / e.n0
      rw [← hn0, Nat.mod_eq_of_lt hJ_blk]
  have hpack_eq : qIdx =
      (PrunedQuery.queryIndex (outStrOfPos (MaskTable.layout hmL) I.val J.val)).val := by
    dsimp only [qIdx]
    rw [hmask_mem, ← hblk_eq.1, ← hblk_eq.2, hn0]
    exact Wanted.pack_outStrOfPos hmL I.val J.val
  have hqIdx_lt : qIdx < 10 ^ e.L := by
    rw [hpack_eq]
    exact (PrunedQuery.queryIndex _).isLt
  have hbuf_mem : t.mem (e.buf0Base + qIdx) = Signed.encode ((X * Y) I J) := by
    rw [hframe _ (by omega) (by rcases hdisj_buf with h | h <;> simp <;> omega)]
    have hq_fin : (⟨qIdx, hqIdx_lt⟩ : Fin (10 ^ e.L)) =
        PrunedQuery.queryIndex (outStrOfPos (MaskTable.layout hmL) I.val J.val) :=
      Fin.ext hpack_eq
    have hb := hbuf ⟨qIdx, hqIdx_lt⟩
    rw [hq_fin] at hb
    have hout_eq : (fun ℓ => PrunedQuery.outputDigits
        (finFunctionFinEquiv.symm (PrunedQuery.queryIndex
          (outStrOfPos (MaskTable.layout hmL) I.val J.val)) ℓ)) =
        outStrOfPos (MaskTable.layout hmL) I.val J.val :=
      PrunedQuery.queryAt_queryIndex (outStrOfPos (MaskTable.layout hmL) I.val J.val)
    rw [hout_eq] at hb
    have hmul := bilinearProduct_bandArray_eq_mul (MaskTable.layout hmL) X Y I J
    rw [hI_band, hJ_band] at hmul
    exact (congrArg (fun x => s.mem (e.buf0Base + x)) hpack_eq).trans
      (hb.trans (congrArg Signed.encode hmul))
  have hdiv2 : Signed.encode ((X * Y) I J) / 2 = ((X * Y) I J).toNat := by
    rw [Signed.encode_div_two]
    have := hnonneg I J
    omega
  exact ⟨hpr_lt, hqIdx_lt, hbuf_mem, hdiv2⟩

private theorem extractOutputsProg_spec {w : ℕ} (e : ExtractArgs) (m : ℕ) (X : Matrix (Fin e.N) (Fin
  (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin e.N) ℤ) (s : Memory.State) (hmL : m ≤ e.L) (hN_pos : 0 <
  e.N) (hN_le : e.N ≤ bandSize e.L m) (hk0 : e.k0 = K0 e.L m) (hn0 : e.n0 = N0 e.L m) (hfr_sel :
  e.maskSelBase + e.k0 * e.k0 ≤ s.frontier) (hfr_buf : e.buf0Base + 10 ^ e.L ≤ s.frontier) (hfr_out
  : e.outBase + e.N * e.N ≤ s.frontier) (hdisj_sel : e.maskSelBase + e.k0 * e.k0 ≤ e.outBase ∨
  e.outBase + e.N * e.N ≤ e.maskSelBase) (hdisj_buf : e.buf0Base + 10 ^ e.L ≤ e.outBase ∨ e.outBase
  + e.N * e.N ≤ e.buf0Base) (hsel : ∀ gh : Fin (K0 e.L m) × Fin (K0 e.L m), s.mem (e.maskSelBase +
  (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val) (hbuf : ∀ idx : Fin (10 ^ e.L),
  s.mem (e.buf0Base + idx.val) = Signed.encode (bilinearProduct (bandArrayL (MaskTable.layout hmL) X
  0) (bandArrayR (MaskTable.layout hmL) Y 0) (fun ℓ => PrunedQuery.outputDigits
  (finFunctionFinEquiv.symm idx ℓ)))) (hnonneg : ∀ I J : Fin e.N, 0 ≤ (X * Y) I J) (hfit_val : ∀ I J
  : Fin e.N, Fits w ((X * Y) I J).toNat) (hfit : Fits w (10 * 10 ^ e.L + s.frontier + 16)) :
  iterationSafe extractStep ExtractStepSafe w e (e.N * e.N) 0 s ∧ Memory.FramedTriple w s
  (extractOutputsProg (e, e.N * e.N)) (3 * (e.N * e.N)) (Set.Ico e.outBase (e.outBase + e.N * e.N))
  fun _ t => t.frontier = s.frontier ∧ ∀ I J : Fin e.N, t.mem (e.outBase + (I.val * e.N + J.val)) =
  ((X * Y) I J).toNat := by
  let S : Set ℕ := Set.Ico e.outBase (e.outBase + e.N * e.N)
  have hn0_pos : 0 < e.n0 := hn0 ▸ N0_pos e.L m
  have hloop := Memory.FramedTriple.iterate (body := extractStep) (safe := ExtractStepSafe)
    (w := w) (d := e) (c := 3) (n := e.N * e.N) (a₀ := 0) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      ∀ I J : Fin e.N, t.mem (e.outBase + (I.val * e.N + J.val)) = ((X * Y) I J).toNat)
    (fun k idx t => t.frontier = s.frontier ∧ idx = k ∧ ∀ I J : Fin e.N, I.val * e.N + J.val < k →
        t.mem (e.outBase + (I.val * e.N + J.val)) = ((X * Y) I J).toNat)
    ⟨rfl, rfl, fun _ _ h => by omega⟩
    (fun k hk idx t ⟨htfr, hidx, hdone⟩ ⟨_, hframe⟩ => by
      subst idx
      let I : Fin e.N := ⟨k / e.N, Nat.div_lt_of_lt_mul hk⟩
      let J : Fin e.N := ⟨k % e.N, Nat.mod_lt _ hN_pos⟩
      set mask := t.mem (e.maskSelBase + ((I.val / e.n0) * e.k0 + J.val / e.n0))
      set qIdx := QueryDigits.pack e.L mask (I.val % e.n0) (J.val % e.n0)
      obtain ⟨hpr_lt, hqIdx_lt, hbuf_mem, hdiv2⟩ := extractStep_buf_eval e m k X Y s t hmL hN_pos
        hN_le hk0 hn0 hfr_sel hfr_buf hdisj_sel hdisj_buf hsel hbuf hnonneg hk hframe
      have hpr_lt' : (k / e.N / e.n0) * e.k0 + (k % e.N) / e.n0 < e.k0 * e.k0 := hpr_lt
      have hqIdx_lt' : QueryDigits.pack e.L mask ((k / e.N) % e.n0) ((k % e.N) % e.n0) < 10 ^ e.L :=
        hqIdx_lt
      obtain ⟨hp_safe, hp_tr⟩ := packProg_spec e.L mask (I.val % e.n0) (J.val % e.n0) t
        (hfit.of_le (by omega)) (hfit.of_le (by omega))
      have hp_res := (framedTriple_with_realization hp_tr).post
      have hres0 : (Memory.spec 0).clientResult t
          (packProg ((e.L, mask), (I.val % e.n0, J.val % e.n0))) = qIdx := by
        rw [← clientResult_width w]
        exact hp_res.2.2.1
      have hst0 : (Memory.spec 0).clientState t
          (packProg ((e.L, mask), (I.val % e.n0, J.val % e.n0))) = t := by
        rw [← clientState_width w]
        exact hp_res.2.2.2
      have hbuf_lt : e.buf0Base + qIdx < s.frontier := by
        dsimp only [qIdx, mask, I, J] at hqIdx_lt' ⊢; omega
      refine ⟨⟨hN_pos, hn0_pos, hfit.of_le (by omega), hfit.of_le (by dsimp only; omega),
        hp_safe, hfit.of_le (by dsimp only [qIdx, mask, I, J] at hqIdx_lt' ⊢; omega),
        hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega), hres0, hst0⟩, ?_⟩
      unfold extractStep
      dsimp only
      refine (Memory.FramedTriple.read_bind (by omega) (c := 2)
        (Memory.FramedTriple.call_eq
          (k := fun qi => do
            let zEnc ← Memory.read (e.buf0Base + qi)
            Memory.write (e.outBase + k) (zEnc / 2)
            pure (k + 1))
          hp_tr (Set.empty_subset S) (c₂ := 2)
          (Memory.FramedTriple.read_bind (by rw [htfr]; exact hbuf_lt) (c := 1)
            (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (k + 1))
              (by omega) (by rw [hbuf_mem, hdiv2]; exact hfit_val I J)
              (show e.outBase + k ∈ S from ⟨by omega, by omega⟩)
              (Memory.FramedTriple.pure (c := 0) ?_))))).mono (by omega) fun _ _ => id
      refine ⟨htfr, rfl, fun I' J' hp => ?_⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | hxeq
      · rw [Function.update_of_ne (by omega)]
        exact hdone I' J' hlt
      · have hIJ_k : I.val * e.N + J.val = k := by
          dsimp only [I, J]; rw [Nat.mul_comm]; exact Nat.div_add_mod k e.N
        have hI'_eq : I' = I := Fin.ext (by
          have h1 : (I'.val * e.N + J'.val) / e.N = I'.val := by
            rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt J'.isLt, Nat.add_zero]
          rw [← h1, hxeq])
        have hJ'_eq : J' = J := Fin.ext (by
          have h1 : (I'.val * e.N + J'.val) % e.N = J'.val := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt J'.isLt]
          rw [← h1, hxeq])
        subst hI'_eq hJ'_eq
        rw [hIJ_k, Function.update_self, hbuf_mem, hdiv2])
    (fun _ t ⟨htfr, _, hdone⟩ _ => ⟨htfr, fun I J => by
      have hidx : I.val * e.N + J.val < e.N * e.N := calc
        I.val * e.N + J.val < I.val * e.N + e.N := Nat.add_lt_add_left J.isLt _
        _ = (I.val + 1) * e.N := by ring
        _ ≤ e.N * e.N := Nat.mul_le_mul_right _ I.isLt
      exact hdone I J hidx⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold extractOutputsProg
  refine
   (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0) h).mono
   (by omega) fun _ _ => id
/-- Arguments to `fullRectProg` multiplying `N × D k` at `matLBase` by `D k × N` at `matRBase`. -/
structure FullRectArgs where
  /-- Outer matrix dimension `N` (number of rows of `X` and columns of `Y`). -/
  N : ℕ
  /-- Inner tensor parameter `k` (`D k = 4 ^ k`, depth `L = 10 * k`). -/
  k : ℕ
  /-- Thin inner dimension `dThin = D k = 4 ^ k`. -/
  dThin : ℕ
  /-- Block-grid side `k0 = K0 (10 * k) k`. -/
  k0 : ℕ
  /-- Block outer offset side `n0 = N0 (10 * k) k = 3 ^ (9 * k)`. -/
  n0 : ℕ
  /-- Precomputed `2 ^ (10 * k)`. -/
  pow2L : ℕ
  /-- Precomputed `7 ^ (10 * k)`. -/
  pow7L : ℕ
  /-- Precomputed `10 ^ (10 * k - 1)`. -/
  pow10Prev : ℕ
  /-- Base address of `N × dThin` row-major left input matrix. -/
  matLBase : ℕ
  /-- Base address of `dThin × N` row-major right input matrix. -/
  matRBase : ℕ
  /-- Contiguous scratch base of size `5 * 10 ^ (10 * k)`. -/
  scratchBase : ℕ
  /-- Output base of size `N * N` receiving row-major unsigned matrix product entries. -/
  outBase : ℕ
/-- Word-level encoding of `FullRectArgs`. -/
word_enc_structure encFullRectArgs : FullRectArgs where
  N : wordWords, k : wordWords, dThin : wordWords, k0 : wordWords, n0 : wordWords,
  pow2L : wordWords, pow7L : wordWords, pow10Prev : wordWords,
  matLBase : wordWords, matRBase : wordWords, scratchBase : wordWords, outBase : wordWords
instance : WordEncoding FullRectArgs := ⟨12, encFullRectArgs⟩
private def fullRectPrepProg (a : FullRectArgs) : Memory.Prog Unit :=
  let L := 10 * a.k
  let pow10L := 10 * a.pow10Prev
  let maskSel := a.scratchBase
  let maskRank := a.scratchBase + pow10L
  let encL := a.scratchBase + 2 * pow10L
  let buf0 := a.scratchBase + 3 * pow10L
  let buf1 := a.scratchBase + 4 * pow10L
  do
    buildMaskTablesProg (⟨L, a.k, a.k0 * a.k0, maskSel, maskRank⟩, a.pow2L)
    fillBandProg false (⟨L, a.N, a.dThin, a.k0, a.n0, a.matLBase, maskRank, encL⟩, a.pow7L)
    encodeKronProg false ((L, a.pow7L), (encL, buf1))
    fillBandProg true (⟨L, a.N, a.dThin, a.k0, a.n0, a.matRBase, maskRank, buf0⟩, a.pow7L)
private def FullRectPrepSafe (w : ℕ) (a : FullRectArgs) (s : Memory.State) : Prop :=
  let L := (10 *
    a.k)
  let pow10L := (10 * a.pow10Prev)
  let maskSel := (a.scratchBase)
  let maskRank :=
  (a.scratchBase + pow10L); let encL := (a.scratchBase + 2 * pow10L); let buf0 := (a.scratchBase + 3
  * pow10L)
  let buf1 := (a.scratchBase + 4 * pow10L)
  let p1 := (buildMaskTablesProg (⟨L, a.k, a.k0
  * a.k0, maskSel, maskRank⟩, a.pow2L))
  let s1 := ((Memory.spec 0).clientState s p1)
  let p2 :=
  (fillBandProg false (⟨L, a.N, a.dThin, a.k0, a.n0, a.matLBase, maskRank, encL⟩, a.pow7L)); let s2
  := ((Memory.spec 0).clientState s1 p2)
  let p3 := (encodeKronProg false ((L, a.pow7L), (encL,
  buf1)))
  let s3 := ((Memory.spec 0).clientState s2 p3)
  Fits w 10 ∧ Fits w L ∧ Fits w (a.k0 *
  a.k0) ∧ Fits w (a.scratchBase + 4 * pow10L) ∧ a.pow7L = 7 ^ L ∧
  BuildMaskTablesSafe w (⟨L, a.k, a.k0 * a.k0, maskSel, maskRank⟩, a.pow2L) s ∧
  FillBandSafe false w (⟨L, a.N, a.dThin, a.k0, a.n0, a.matLBase, maskRank, encL⟩, a.pow7L) s1 ∧
  EncodeKronSafe false w ((L, a.pow7L), (encL, buf1)) s2 ∧
  FillBandSafe true w (⟨L, a.N, a.dThin, a.k0, a.n0, a.matRBase, maskRank, buf0⟩, a.pow7L) s3
private theorem fullRectPrepProg_realizes : Realizes .exact fullRectPrepProg WordEncoding.encode
  WordEncoding.encode FullRectPrepSafe (fun a _ => (10 * a.k + 2) * (a.pow2L + 2 * a.pow7L + 10 ^
  (10 * a.k) + 2)) := by
  unfold fullRectPrepProg
  realize [buildMaskTablesProg_realizes, fillBandProg_realizes false, encodeKronProg_realizes false,
    fillBandProg_realizes true]; all_goals
    rcases h with ⟨h10, hL, hk0, hscr, hp7, hs1, hs2, hs3, hs4⟩
    first
    | exact hL | exact hk0 | exact hscr | exact hs1 | exact hs2 | exact hs3
    | exact hs4 | exact hscr.of_le (by omega)
    | nlinarith [Nat.zero_le (10 ^ (10 * d.k))]
/-- Single-band `FullRect` program multiplying `N × D k` by `D k × N` unsigned matrices. -/
def fullRectProg (a : FullRectArgs) : Memory.Prog Unit :=
  let L := 10 * a.k
  let pow10L := 10 * a.pow10Prev
  let encL := a.scratchBase + 2 * pow10L
  let buf0 := a.scratchBase + 3 * pow10L
  let buf1 := a.scratchBase + 4 * pow10L
  do
    fullRectPrepProg a
    encodeKronProg true ((L, a.pow7L), (buf0, buf1))
    pointwiseMulProg ((encL, buf0), pow10L)
    decodeKronProg ((buf0, a.pow10Prev), L)
    extractOutputsProg (⟨L, a.N, a.k0, a.n0, a.scratchBase, buf0, a.outBase⟩, a.N * a.N)
/-- Realization safety predicate for `fullRectProg`, discharged via `fullRectProg_spec`. -/
def FullRectSafe (w : ℕ) (a : FullRectArgs) (s : Memory.State) : Prop :=
  let L := (10 * a.k)
  let
  pow10L := (10 * a.pow10Prev)
  let encL := (a.scratchBase + 2 * pow10L)
  let buf0 := (a.scratchBase
  + 3 * pow10L)
  let buf1 := (a.scratchBase + 4 * pow10L)
  let s4 := ((Memory.spec 0).clientState s
  (fullRectPrepProg a)); let p5 := (encodeKronProg true ((L, a.pow7L), (buf0, buf1))); let s5 :=
  ((Memory.spec 0).clientState s4 p5); let p6 := (pointwiseMulProg ((encL, buf0), pow10L)); let s6
  := ((Memory.spec 0).clientState s5 p6)
  let p7 := (decodeKronProg ((buf0, a.pow10Prev), L))
  let
  s7 := ((Memory.spec 0).clientState s6 p7)
  Fits w 10 ∧ Fits w L ∧ Fits w (a.N * a.N) ∧ Fits w
  (a.scratchBase + 4 * pow10L) ∧ a.pow7L = 7 ^ L ∧ FullRectPrepSafe w a s ∧
  EncodeKronSafe true w ((L, a.pow7L), (buf0, buf1)) s4 ∧ iterationSafe
  pointwiseMulStep PointwiseMulStepSafe w (encL, buf0) pow10L 0 s5 ∧ iterationSafe decodeStageStep
  DecodeStageStepSafe w (buf0, a.pow10Prev) L 1 s6 ∧ iterationSafe extractStep ExtractStepSafe w ⟨L,
  a.N, a.k0, a.n0, a.scratchBase, buf0, a.outBase⟩ (a.N * a.N) 0 s7
/-- Local register-work bound for `fullRectProg`. -/
@[expose] def fullRectWork (a : FullRectArgs) (_ : Memory.State) : ℕ := (10 * a.k + 2) * (a.pow2L +
  2 * a.pow7L + 2 * 10 ^ (10 * a.k) + a.N * a.N + 6)
/-- Uniform `Realizes .exact` certificate for `fullRectProg`. -/
theorem fullRectProg_realizes : Realizes .exact fullRectProg WordEncoding.encode WordEncoding.encode
  FullRectSafe fullRectWork := by
  unfold fullRectProg
  realize [fullRectPrepProg_realizes, encodeKronProg_realizes true, pointwiseMulProg_realizes,
    decodeKronProg_realizes, extractOutputsProg_realizes]; all_goals
    rcases h with ⟨h10, hL, hnSq, hscr, hp7, hprep, hs5, hs6, hs7, hs8⟩
    first
    | exact hL | exact hnSq | exact hscr | exact hprep | exact hs5
    | exact hs6 | exact hs7 | exact hs8 | exact h10.of_le (by omega) | exact hscr.of_le (by omega)
    | (unfold fullRectWork; nlinarith [Nat.zero_le (10 ^ (10 * d.k))])
private theorem fullRect_bandValue_natAbs_le (rightSide : Bool) {L m N dThin A matBase : ℕ}
    {s s' : Memory.State}
    (hmem : ∀ idx < (if rightSide then dThin * N else N * dThin),
      s'.mem (matBase + idx) = s.mem (matBase + idx))
    (hA : ∀ idx < (if rightSide then dThin * N else N * dThin), s.mem (matBase + idx) ≤ A) (i : ℕ) :
    (BandPreparation.bandValue L m N 0 rightSide (fun r inner =>
      if r < N ∧ inner < dThin then
        (s'.mem (matBase + if rightSide then inner * N + r else r * dThin + inner) : ℤ)
      else 0) i).natAbs ≤ A := by
  dsimp only [BandPreparation.bandValue]
  cases rightSide <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem hA ⊢ <;>
    (split_ifs <;> try exact Nat.zero_le _)
  · rename_i h4
    have hlt : _ * dThin + _ < N * dThin := lt_of_lt_of_le (Nat.add_lt_add_left h4.2 _)
      ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _ h4.1)
    rw [Int.natAbs_natCast]
    exact (hmem _ hlt).le.trans (hA _ hlt)
  · rename_i h4
    have hlt : _ * N + _ < dThin * N := lt_of_lt_of_le (Nat.add_lt_add_left h4.1 _)
      ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _ h4.2)
    rw [Int.natAbs_natCast]
    exact (hmem _ hlt).le.trans (hA _ hlt)
private theorem fullRect_leafIndex_val {L : ℕ} (idx : Fin (10 ^ L)) :
    (Encoding.leafIndex (fun ℓ => Encoding.termAt (finFunctionFinEquiv.symm idx ℓ))).val =
      idx.val := by
  change (finFunctionFinEquiv fun i => Encoding.termDigits.symm (Encoding.termAt
    (finFunctionFinEquiv.symm idx i))).val = idx.val
  have hfn : (fun i => Encoding.termDigits.symm (Encoding.termAt
      (finFunctionFinEquiv.symm idx i))) = finFunctionFinEquiv.symm idx := by
    funext i
    exact Encoding.termDigits.symm_apply_apply _
  rw [hfn, Equiv.apply_symm_apply]
private theorem fullRect_fEnc_abs (rightSide : Bool) {L A : ℕ} (arr : ℕ → ℤ)
    (harr : ∀ i < 7 ^ L, (arr i).natAbs ≤ A) (p : ℕ) :
    (CoordinateTransform.value (CoordinateTransform.table (Encoding.coefficients rightSide))
      L 0 arr p 0).natAbs ≤ 7 ^ L * A := by
  have habs := CoordinateTransform.abs_value_le_of_input
    (fun t0 _ s0 _ => abs_table_coefficients_le_one rightSide t0 s0)
    (Nat.add_zero L) p 0 (by decide) (A := (A : ℤ))
    (fun i hi => by rw [← Int.natCast_natAbs]; exact_mod_cast harr i hi)
  have h1 : ((CoordinateTransform.value (CoordinateTransform.table
      (Encoding.coefficients rightSide)) L 0 arr p 0).natAbs : ℤ) ≤ ((7 ^ L * A : ℕ) : ℤ) :=
    by simpa [Int.natCast_natAbs] using habs
  exact_mod_cast h1
private theorem fullRectPrep_bounds (L k k0 A : ℕ) (hk0 : k0 = K0 L k) :
    2 ^ L ≤ 10 ^ L ∧ 4 ^ L ≤ 10 ^ L ∧ 7 ^ L ≤ 10 ^ L ∧ 1 ≤ 10 ^ L ∧ 1 ≤ 7 ^ L ∧
      A ≤ 10 ^ L * ((7 ^ L * A) * (7 ^ L * A)) ∧ k0 * k0 ≤ 2 ^ L := by
  have h1L : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  have h7pos : 1 ≤ 7 ^ L := Nat.one_le_pow L 7 (by decide)
  refine ⟨Nat.pow_le_pow_left (by decide) L, Nat.pow_le_pow_left (by decide) L,
    Nat.pow_le_pow_left (by decide) L, h1L, h7pos, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos A with rfl | hAp
    · simp
    · exact ((Nat.le_mul_of_pos_left A h7pos).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos h7pos hAp))).trans (Nat.le_mul_of_pos_left _ h1L)
  · rw [hk0, ← sq]
    exact (K0_sq_le_K L k).trans (Nat.choose_le_two_pow L k)
private theorem fullRectPrep_left_spec {w : ℕ} (a : FullRectArgs) (A : ℕ) (s : Memory.State)
    (hk_pos : 1 ≤ a.k) (hN_pos : 0 < a.N) (hdThin : a.dThin = D a.k)
    (hk0 : a.k0 = K0 (10 * a.k) a.k) (hn0 : a.n0 = N0 (10 * a.k) a.k)
    (hpow2 : a.pow2L = 2 ^ (10 * a.k)) (hpow7 : a.pow7L = 7 ^ (10 * a.k))
    (hpow10Prev : a.pow10Prev = 10 ^ (10 * a.k - 1))
    (hmatL : a.matLBase + a.N * a.dThin ≤ a.scratchBase)
    (hmatR : a.matRBase + a.dThin * a.N ≤ a.scratchBase)
    (hscr : a.scratchBase + 5 * 10 ^ (10 * a.k) ≤ a.outBase)
    (hfr : a.outBase + a.N * a.N ≤ s.frontier)
    (hAL : ∀ idx < a.N * a.dThin, s.mem (a.matLBase + idx) ≤ A)
    (hfit : Fits w (32 * (10 ^ (10 * a.k) * ((7 ^ (10 * a.k) * A) * (7 ^ (10 * a.k) * A))) +
      32 * 10 ^ (10 * a.k) + s.frontier + a.dThin * (A * A) + a.k0 * a.n0 + 64)) :
    let L := 10 * a.k
    let hmL : a.k ≤ L := (by omega)
    let pow10L := 10 * a.pow10Prev
    let maskRank := a.scratchBase + pow10L
    let encL := a.scratchBase + 2 * pow10L
    let buf1 := a.scratchBase + 4 * pow10L
    let X : Matrix (Fin a.N) (Fin (D a.k)) ℤ :=
      fun I u => (s.mem (a.matLBase + (I.val * a.dThin + u.val)) : ℤ)
    let fLArgs : FillBandArgs := ⟨L, a.N, a.dThin, a.k0, a.n0, a.matLBase, maskRank, encL⟩
    let progLeft : Memory.Prog Unit := do
      buildMaskTablesProg (⟨L, a.k, a.k0 * a.k0, a.scratchBase, maskRank⟩, a.pow2L)
      fillBandProg false (fLArgs, a.pow7L)
      encodeKronProg false ((L, a.pow7L), (encL, buf1))
    let s1 := (Memory.spec 0).clientState s
      (buildMaskTablesProg (⟨L, a.k, a.k0 * a.k0, a.scratchBase, maskRank⟩, a.pow2L))
    let s2 := (Memory.spec 0).clientState s1 (fillBandProg false (fLArgs, a.pow7L))
    (BuildMaskTablesSafe w (⟨L, a.k, a.k0 * a.k0, a.scratchBase, maskRank⟩, a.pow2L) s ∧
      FillBandSafe false w (fLArgs, a.pow7L) s1 ∧
      EncodeKronSafe false w ((L, a.pow7L), (encL, buf1)) s2) ∧
    Memory.FramedTriple w s progLeft (2 * a.pow2L + 3 * 7 ^ L + 4 * L * 10 ^ L)
      (Set.Ico a.scratchBase (a.outBase + a.N * a.N)) fun _ s3 =>
      s3 = (Memory.spec 0).clientState s2 (encodeKronProg false ((L, a.pow7L), (encL, buf1))) ∧
      s3.frontier = s.frontier ∧
      (∀ x < 2 ^ L, s3.mem (maskRank + x) = MaskTable.lookup L a.k x) ∧
      (∀ idx < a.dThin * a.N, s3.mem (a.matRBase + idx) = s.mem (a.matRBase + idx)) ∧
      (∀ gh : Fin (K0 L a.k) × Fin (K0 L a.k),
        s3.mem (a.scratchBase + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val) ∧
      (∃ fEncL : ℕ → ℤ, (∀ p < 10 ^ L, s3.mem (encL + p) = Signed.encode (fEncL p)) ∧
        (∀ p < 10 ^ L, (fEncL p).natAbs ≤ 7 ^ L * A) ∧ (∀ idx : Fin (10 ^ L),
          fEncL idx.val = encodeLeft
            (fun ℓ => Encoding.termAt (finFunctionFinEquiv.symm idx ℓ))
            (bandArrayL (MaskTable.layout hmL) X 0))) := by
  intro L hmL pow10L maskRank encL buf1 X fLArgs progLeft s1 s2
  have hN2_pos : 1 ≤ a.N * a.N := Nat.mul_pos hN_pos hN_pos
  have hL_lt10 : L < 10 ^ L := Nat.lt_pow_self (by decide : 1 < 10)
  have hL_def : 10 * a.k = L := rfl
  rw [hL_def] at hk0 hn0 hpow2 hpow7 hpow10Prev hscr hfit
  have hEvenL : Even L := ⟨5 * a.k, by omega⟩
  obtain ⟨h2le10, h4le10, h7le10, h1L, h7pos, hA_prod, hk0Sq_le⟩ :=
    fullRectPrep_bounds L a.k a.k0 A hk0
  have hpow10L_eq : pow10L = 10 ^ L := by
    dsimp only [pow10L]
    rw [hpow10Prev, ← pow_succ', show L - 1 + 1 = L by omega]
  let S : Set ℕ := Set.Ico a.scratchBase (a.outBase + a.N * a.N)
  obtain ⟨hsafe1, htr1⟩ := buildMaskTablesProg_spec ⟨L, a.k, a.k0 * a.k0, a.scratchBase, maskRank⟩
    a.pow2L s (by dsimp only; rw [hk0]) hpow2 (by dsimp only [maskRank]; omega)
    (by dsimp only [maskRank]; omega)
    (hfit.of_le (by dsimp only [maskRank, L] at hL_lt10 ⊢; omega))
  obtain ⟨_, _, hmod1, hs1_fr, hs1_rank, hs1_sel⟩ := framedTriple_iff_realization.mp htr1
  have hsub1 : Set.Ico a.scratchBase (a.scratchBase + a.k0 * a.k0) ∪
      Set.Ico maskRank (maskRank + a.pow2L) ⊆ S := fun x hx => by
    dsimp only [S, maskRank] at *
    rcases hx with hx | hx <;> simp at hx ⊢ <;> omega
  have hs1_matL : ∀ idx < a.N * a.dThin, s1.mem (a.matLBase + idx) = s.mem (a.matLBase + idx) :=
    fun idx hidx => hmod1.2 _ (by omega) (fun h => by have := hsub1 h; simp [S] at this; omega)
  have hs1_matR : ∀ idx < a.dThin * a.N, s1.mem (a.matRBase + idx) = s.mem (a.matRBase + idx) :=
    fun idx hidx => hmod1.2 _ (by omega) (fun h => by have := hsub1 h; simp [S] at this; omega)
  obtain ⟨hsafe2, htr2⟩ := fillBandProg_spec false fLArgs a.k A s1 hmL hk0 hn0
    (by dsimp only [fLArgs, maskRank]; rw [hs1_fr]; omega)
    (by dsimp only [fLArgs]; rw [hs1_fr]; omega) (by dsimp only [fLArgs, encL]; rw [hs1_fr]; omega)
    (Or.inl (by dsimp only [fLArgs, maskRank, encL]; omega))
    (Or.inl (by dsimp only [fLArgs, encL]; omega)) hs1_rank
    (fun idx hidx => by dsimp only [fLArgs] at hidx ⊢; rw [hs1_matL idx hidx]; exact hAL idx hidx)
    (hfit.of_le (by dsimp only [fLArgs]; rw [hs1_fr]; omega))
  have htr2' := htr2; conv at htr2' => pattern (fillBandProg _ _); rw [← hpow7]
  obtain ⟨_, _, hmod2, hs2_fr, hs2_band⟩ := framedTriple_iff_realization.mp htr2'
  have hsub2 : Set.Ico encL (encL + 7 ^ L) ⊆ S := fun x hx => by
    dsimp only [S, encL] at *
    simp at hx ⊢
    omega
  let matLFn : ℕ → ℕ → ℤ := fun r inner =>
    if r < a.N ∧ inner < a.dThin then (s1.mem (a.matLBase + (r * a.dThin + inner)) : ℤ) else 0
  let arrL : ℕ → ℤ := fun i => BandPreparation.bandValue L a.k a.N 0 false matLFn i
  have harrL_abs : ∀ i < 7 ^ L, (arrL i).natAbs ≤ A := fun i _ =>
    fullRect_bandValue_natAbs_le false hs1_matL hAL i
  have harrL_eq : ∀ u : Fin L → Fin 7, arrL (finFunctionFinEquiv u).val =
      bandArrayL (MaskTable.layout hmL) X 0 (fun ℓ => Encoding.leftAt (u ℓ)) := fun u => by
    have hb := BandPreparation.bandValue_left hmL X matLFn (fun i u' => by
      have hi2 : u'.val < a.dThin := by rw [hdThin]; exact u'.isLt
      simp only [matLFn, i.isLt, hi2, and_self, ↓reduceIte, X]
      have hlt : i.val * a.dThin + u'.val < a.N * a.dThin := lt_of_lt_of_le
        (Nat.add_lt_add_left hi2 _) ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _ i.isLt)
      exact congrArg Nat.cast (hs1_matL _ hlt)) 0 (finFunctionFinEquiv u)
    simpa only [Equiv.symm_apply_apply] using hb
  obtain ⟨hsafe3, htr3⟩ := encodeKronProg_spec false L encL buf1 arrL A s2 hEvenL
    (Or.inl (by dsimp only [encL, buf1]; omega)) (by dsimp only [encL]; rw [hs2_fr, hs1_fr]; omega)
    (by dsimp only [buf1]; rw [hs2_fr, hs1_fr]; omega) hs2_band harrL_abs
    (hfit.of_le (by
      rw [hs2_fr, hs1_fr]; have hsq :=
        (Nat.le_mul_self (7 ^ L * A)).trans (Nat.le_mul_of_pos_left _ h1L); omega))
  have htr3' := htr3; conv at htr3' => pattern (encodeKronProg _ _); rw [← hpow7]
  obtain ⟨_, _, hmod3, hs3_fr, hs3_enc⟩ := framedTriple_iff_realization.mp htr3'
  have hsub3 : Set.Ico encL (encL + 10 ^ L) ∪ Set.Ico buf1 (buf1 + 10 ^ L) ⊆ S :=
    Set.union_subset
      (Set.Ico_subset_Ico (by dsimp only [encL]; omega) (by dsimp only [encL]; omega))
      (Set.Ico_subset_Ico (by dsimp only [buf1]; omega) (by dsimp only [buf1]; omega))
  let fEncL : ℕ → ℤ := fun p => CoordinateTransform.value (CoordinateTransform.table
    (Encoding.coefficients false)) L 0 arrL p 0
  refine ⟨⟨hsafe1, hpow7 ▸ hsafe2, hpow7 ▸ hsafe3⟩, ?_⟩
  refine (Memory.FramedTriple.seq htr1 hsub1
    (Memory.FramedTriple.seq htr2' hsub2
      ((framedTriple_with_realization (htr3'.frame_mono hsub3)).mono le_rfl fun _ t ⟨_, ht_eq,
        _⟩ => by
        subst ht_eq
        refine ⟨rfl, hs3_fr.trans (hs2_fr.trans hs1_fr), fun x hx => ?_, fun idx hidx => ?_,
          fun gh => ?_, ⟨fEncL, hs3_enc, fun p _ => fullRect_fEnc_abs false arrL harrL_abs p,
            fun idx => by
              dsimp only [fEncL]
              rw [← fullRect_leafIndex_val idx, Encoding.value_final_left _ arrL harrL_eq]
              rfl⟩⟩
        · rw [hmod3.2 _ (by dsimp only [maskRank]; rw [hs2_fr, hs1_fr]; omega)
            (by dsimp only [maskRank, encL, buf1]; simp; omega),
            hmod2.2 _ (by dsimp only [maskRank]; rw [hs1_fr]; omega)
            (by dsimp only [fLArgs, maskRank, encL]; simp; omega)]
          exact hs1_rank x hx
        · rw [hmod3.2 _ (by rw [hs2_fr, hs1_fr]; omega)
              (fun h => by have := hsub3 h; simp [S] at this; omega),
            hmod2.2 _ (by rw [hs1_fr]; omega)
              (fun h => by have := hsub2 h; simp [S] at this; omega)]
          exact hs1_matR idx hidx
        · have hpr : (MaskTable.pairRank gh).val < a.k0 * a.k0 := by
            rw [hk0]
            exact (finProdFinEquiv gh).isLt
          rw [hmod3.2 _ (by rw [hs2_fr, hs1_fr]; omega) (by dsimp only [encL, buf1]; simp; omega),
            hmod2.2 _ (by rw [hs1_fr]; omega) (by dsimp only [fLArgs, encL]; simp; omega)]
          exact hs1_sel gh))).mono (by dsimp only [fLArgs]; omega) fun _ _ => id
private theorem fullRectPrepProg_spec {w : ℕ} (a : FullRectArgs) (A : ℕ) (s : Memory.State) (hk_pos
  : 1 ≤ a.k) (hN_pos : 0 < a.N) (hdThin : a.dThin = D a.k) (hk0 : a.k0 = K0 (10 * a.k) a.k) (hn0 :
  a.n0 = N0 (10 * a.k) a.k) (hpow2 : a.pow2L = 2 ^ (10 * a.k)) (hpow7 : a.pow7L = 7 ^ (10 * a.k))
  (hpow10Prev : a.pow10Prev = 10 ^ (10 * a.k - 1)) (hmatL : a.matLBase + a.N * a.dThin ≤
  a.scratchBase) (hmatR : a.matRBase + a.dThin * a.N ≤ a.scratchBase) (hscr : a.scratchBase + 5 * 10
  ^ (10 * a.k) ≤ a.outBase) (hfr : a.outBase + a.N * a.N ≤ s.frontier) (hAL : ∀ idx < a.N * a.dThin,
  s.mem (a.matLBase + idx) ≤ A) (hAR : ∀ idx < a.dThin * a.N, s.mem (a.matRBase + idx) ≤ A) (hfit :
  Fits w (32 * (10 ^ (10 * a.k) * ((7 ^ (10 * a.k) * A) * (7 ^ (10 * a.k) * A))) + 32 * 10 ^ (10 *
  a.k) + s.frontier + a.dThin * (A * A) + a.k0 * a.n0 + 64)) :
    let L := 10 * a.k
    let hmL : a.k ≤ L := (by omega)
    let pow10L := 10 * a.pow10Prev
    let encL := a.scratchBase + 2 * pow10L
    let buf0 := a.scratchBase + 3 * pow10L
    let X : Matrix (Fin a.N) (Fin (D a.k)) ℤ := fun I u => (s.mem (a.matLBase + (I.val * a.dThin +
     u.val)) : ℤ)
    let Y : Matrix (Fin (D a.k)) (Fin a.N) ℤ := fun u J => (s.mem (a.matRBase + (u.val * a.N +
     J.val)) : ℤ)
    FullRectPrepSafe w a s ∧ Memory.FramedTriple w s (fullRectPrepProg a)
      ((4 * L + 8) * 10 ^ L) (Set.Ico a.scratchBase (a.outBase + a.N * a.N))
      fun _ t =>
        t.frontier = s.frontier ∧ (∀ gh : Fin (K0 L a.k) × Fin (K0 L a.k),
          t.mem (a.scratchBase + (MaskTable.pairRank gh).val) =
            (MaskTable.selectedMask gh).val) ∧
        (∃ fEncL : ℕ → ℤ, (∀ p < 10 ^ L, t.mem (encL + p) = Signed.encode (fEncL p)) ∧
          (∀ p < 10 ^ L, (fEncL p).natAbs ≤ 7 ^ L * A) ∧ (∀ idx : Fin (10 ^ L),
            fEncL idx.val = encodeLeft
              (fun ℓ => Encoding.termAt (finFunctionFinEquiv.symm idx ℓ))
              (bandArrayL (MaskTable.layout hmL) X 0))) ∧
        (∃ arrR : ℕ → ℤ, (∀ i < 7 ^ L, t.mem (buf0 + i) = Signed.encode (arrR i)) ∧
          (∀ i < 7 ^ L, (arrR i).natAbs ≤ A) ∧ (∀ u : Fin L → Fin 7,
            arrR (finFunctionFinEquiv u).val =
              bandArrayR (MaskTable.layout hmL) Y 0 (fun ℓ => Encoding.rightAt (u ℓ)))) := by
  intro L hmL pow10L encL buf0 X Y
  obtain ⟨⟨hsafe1, hsafe2, hsafe3⟩, htrLeft⟩ := fullRectPrep_left_spec a A s hk_pos hN_pos hdThin
    hk0 hn0 hpow2 hpow7 hpow10Prev hmatL hmatR hscr hfr hAL hfit
  have hL_def : 10 * a.k = L := rfl
  rw [hL_def] at hk0 hn0 hpow2 hpow7 hpow10Prev hscr hfit
  have hL_lt10 : L < 10 ^ L := Nat.lt_pow_self (by decide : 1 < 10)
  obtain ⟨h2le10, h4le10, h7le10, h1L, h7pos, hA_prod, hk0Sq_le⟩ :=
    fullRectPrep_bounds L a.k a.k0 A hk0
  have hpow10L_eq : pow10L = 10 ^ L := by
    dsimp only [pow10L]
    rw [hpow10Prev, ← pow_succ', show L - 1 + 1 = L by omega]
  let maskRank := a.scratchBase + pow10L
  let buf1 := a.scratchBase + 4 * pow10L
  let fLArgs : FillBandArgs := ⟨L, a.N, a.dThin, a.k0, a.n0, a.matLBase, maskRank, encL⟩
  let S : Set ℕ := Set.Ico a.scratchBase (a.outBase + a.N * a.N)
  obtain ⟨_, _, _, hs3_eq, hs3_fr_eq, hs3_rank, hs3_matR, hs3_sel,
      ⟨fEncL, hs3_enc, hfEncL_abs, hfEncL_val⟩⟩ := framedTriple_iff_realization.mp htrLeft
  generalize hs3_def : (Memory.spec 0).clientState s _ = s3
    at hs3_eq hs3_fr_eq hs3_rank hs3_matR hs3_sel hs3_enc
  let fRArgs : FillBandArgs := ⟨L, a.N, a.dThin, a.k0, a.n0, a.matRBase, maskRank, buf0⟩
  obtain ⟨hsafe4, htr4⟩ := fillBandProg_spec true fRArgs a.k A s3 hmL hk0 hn0
    (by dsimp only [fRArgs, maskRank]; rw [hs3_fr_eq]; omega)
    (by dsimp only [fRArgs]; rw [hs3_fr_eq, Nat.mul_comm a.N a.dThin]; omega)
    (by dsimp only [fRArgs, buf0]; rw [hs3_fr_eq]; omega)
    (Or.inl (by dsimp only [fRArgs, maskRank, buf0]; omega))
    (Or.inl (by dsimp only [fRArgs, buf0]; rw [Nat.mul_comm a.N a.dThin]; omega))
    hs3_rank (fun idx hidx => by
      dsimp only [fRArgs] at hidx ⊢
      have hidx' : idx < a.dThin * a.N := by rwa [Nat.mul_comm]
      rw [hs3_matR idx hidx']
      exact hAR idx hidx')
    (hfit.of_le (by dsimp only [fRArgs]; rw [hs3_fr_eq]; omega))
  have htr4' := htr4; conv at htr4' => pattern (fillBandProg _ _); rw [← hpow7]
  have hsub4 : Set.Ico buf0 (buf0 + 7 ^ L) ⊆ S := fun x hx => by
    dsimp only [S, buf0] at *
    simp at hx ⊢
    omega
  let matRFn : ℕ → ℕ → ℤ := fun r inner =>
    if r < a.N ∧ inner < a.dThin then (s3.mem (a.matRBase + (inner * a.N + r)) : ℤ) else 0
  let arrR : ℕ → ℤ := fun i => BandPreparation.bandValue L a.k a.N 0 true matRFn i
  have harrR_abs : ∀ i < 7 ^ L, (arrR i).natAbs ≤ A := fun i _ =>
    fullRect_bandValue_natAbs_le true hs3_matR hAR i
  have harrR_eq : ∀ u : Fin L → Fin 7, arrR (finFunctionFinEquiv u).val =
      bandArrayR (MaskTable.layout hmL) Y 0 (fun ℓ => Encoding.rightAt (u ℓ)) := fun u => by
    have hb := BandPreparation.bandValue_right hmL Y matRFn (fun i u' => by
      have hi2 : u'.val < a.dThin := by rw [hdThin]; exact u'.isLt
      simp only [matRFn, i.isLt, hi2, and_self, ↓reduceIte, Y]
      have hlt : u'.val * a.N + i.val < a.dThin * a.N := lt_of_lt_of_le
        (Nat.add_lt_add_left i.isLt _) ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _ hi2)
      exact congrArg Nat.cast (hs3_matR _ hlt)) 0 (finFunctionFinEquiv u)
    simpa only [Equiv.symm_apply_apply] using hb
  have hprepSafe : FullRectPrepSafe w a s := by
    refine ⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [L] at hL_lt10 ⊢; omega),
      hfit.of_le (by omega), hfit.of_le (by dsimp only [pow10L] at hpow10L_eq ⊢; omega), hpow7,
      hsafe1, hsafe2, hsafe3, ?_⟩
    rw [← hs3_eq, hpow7]
    exact hsafe4
  obtain ⟨_, _, hmod4, ht4_fr, ht4_band⟩ := framedTriple_iff_realization.mp htr4'
  refine ⟨hprepSafe, ?_⟩
  unfold fullRectPrepProg
  have hseq_prog : (do
      buildMaskTablesProg (⟨L, a.k, a.k0 * a.k0, a.scratchBase, maskRank⟩, a.pow2L)
      fillBandProg false (fLArgs, a.pow7L)
      encodeKronProg false ((L, a.pow7L), (encL, buf1))
      fillBandProg true (fRArgs, a.pow7L)) =
    (do
      (do
        buildMaskTablesProg (⟨L, a.k, a.k0 * a.k0, a.scratchBase, maskRank⟩, a.pow2L)
        fillBandProg false (fLArgs, a.pow7L)
        encodeKronProg false ((L, a.pow7L), (encL, buf1)))
      fillBandProg true (fRArgs, a.pow7L)) := by simp only [bind_assoc]
  have hcost_prep : 2 * a.pow2L + 3 * 7 ^ L + 4 * L * 10 ^ L + 3 * 7 ^ L ≤ (4 * L +
    8) * 10 ^ L := by
    rw [hpow2]
    have h4L : (4 * L + 8) * 10 ^ L = 4 * (L * 10 ^ L) + 8 * 10 ^ L := by ring
    have h4mul : 4 * L * 10 ^ L = 4 * (L * 10 ^ L) := by ring
    omega
  rw [hseq_prog]
  refine (Memory.FramedTriple.seq htrLeft subset_rfl ?_).mono hcost_prep fun _ _ => id
  rw [hs3_def]
  refine (framedTriple_with_realization (htr4'.frame_mono hsub4)).mono le_rfl fun _ t ⟨_, ht_eq,
    _⟩ => ?_
  subst ht_eq
  refine ⟨ht4_fr.trans hs3_fr_eq, fun gh =>
    ?_, ?_, ⟨arrR, ht4_band, harrR_abs, harrR_eq⟩⟩
  · have hpr : (MaskTable.pairRank gh).val < a.k0 * a.k0 := by
      rw [hk0]
      exact (finProdFinEquiv gh).isLt
    rw [hmod4.2 _ (by rw [hs3_fr_eq]; omega) (by dsimp only [fRArgs, buf0]; simp; omega)]
    exact hs3_sel gh
  · refine ⟨fEncL, fun p hp => ?_, hfEncL_abs, hfEncL_val⟩
    rw [hmod4.2 _ (by dsimp only [encL]; rw [hs3_fr_eq]; omega)
      (by dsimp only [fRArgs, encL, buf0]; simp; omega)]
    exact hs3_enc p hp
private theorem fullRect_XY_fit {w : ℕ} (a : FullRectArgs) (A : ℕ) (s : Memory.State)
    (hdThin : a.dThin = D a.k)
    (hAL : ∀ idx < a.N * a.dThin, s.mem (a.matLBase + idx) ≤ A)
    (hAR : ∀ idx < a.dThin * a.N, s.mem (a.matRBase + idx) ≤ A)
    (hfit : Fits w (a.dThin * (A * A))) (I J : Fin a.N) :
    Fits w (∑ u : Fin (D a.k), s.mem (a.matLBase + (I.val * a.dThin + u.val)) *
      s.mem (a.matRBase + (u.val * a.N + J.val))) := by
  have hsum_le : (∑ u : Fin (D a.k), s.mem (a.matLBase + (I.val * a.dThin + u.val)) *
      s.mem (a.matRBase + (u.val * a.N + J.val))) ≤ a.dThin * (A * A) := by
    calc _ ≤ ∑ _u : Fin (D a.k), A * A := Finset.sum_le_sum fun u _ => by
            have hu : u.val < a.dThin := by rw [hdThin]; exact u.isLt
            have h1 : I.val * a.dThin + u.val < a.N * a.dThin :=
              lt_of_lt_of_le (Nat.add_lt_add_left hu _)
                ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _ I.isLt)
            have h2 : u.val * a.N + J.val < a.dThin * a.N :=
              lt_of_lt_of_le (Nat.add_lt_add_left J.isLt _)
                ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _ hu)
            exact Nat.mul_le_mul (hAL _ h1) (hAR _ h2)
      _ = a.dThin * (A * A) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdThin]
  exact hfit.of_le hsum_le
private theorem fullRect_cost_le {k N : ℕ} (hk : 1 ≤ k) :
    let L := 10 * k
    (4 * L + 8) * 10 ^ L + (4 * L * 10 ^ L + (3 * 10 ^ L + (11 * L * 10 ^ (L - 1) + 3 * (N * N)))) ≤
      (100 * k + 12) * 10 ^ L + 3 * (N * N) := by
  intro L
  have h10Prev : 10 * 10 ^ (L - 1) = 10 ^ L := by rw [← pow_succ', show L - 1 + 1 = L by omega]
  have h11 : 11 * L * 10 ^ (L - 1) ≤ 2 * (L * 10 ^ L) := by
    have : 11 * 10 ^ (L - 1) ≤ 2 * (10 * 10 ^ (L - 1)) := by omega
    rw [h10Prev] at this
    calc 11 * L * 10 ^ (L - 1) = L * (11 * 10 ^ (L - 1)) := by ring
      _ ≤ L * (2 * 10 ^ L) := Nat.mul_le_mul_left _ this
      _ = 2 * (L * 10 ^ L) := by ring
  have hrhs : (100 * k + 12) * 10 ^ L = 10 * (L * 10 ^ L) + 12 * 10 ^ L := by
    dsimp only [L]
    ring
  have hl1 : (4 * L + 8) * 10 ^ L = 4 * (L * 10 ^ L) + 8 * 10 ^ L := by ring
  have hl2 : 4 * L * 10 ^ L = 4 * (L * 10 ^ L) := by ring
  rw [hrhs, hl1, hl2]
  omega
private theorem fullRect_encodeR_mul_spec {w : ℕ} (a : FullRectArgs) (A : ℕ) (s s4 : Memory.State)
    (hk_pos : 1 ≤ a.k) (hN_pos : 0 < a.N) (_hdThin : a.dThin = D a.k)
    (hk0 : a.k0 = K0 (10 * a.k) a.k)
    (hpow7 : a.pow7L = 7 ^ (10 * a.k)) (hpow10Prev : a.pow10Prev = 10 ^ (10 * a.k - 1))
    (hscr : a.scratchBase + 5 * 10 ^ (10 * a.k) ≤ a.outBase)
    (hfr : a.outBase + a.N * a.N ≤ s.frontier)
    (hfit : Fits w (32 * (10 ^ (10 * a.k) * ((7 ^ (10 * a.k) * A) * (7 ^ (10 * a.k) * A))) +
      32 * 10 ^ (10 * a.k) + s.frontier + a.dThin * (A * A) + a.k0 * a.n0 + 64))
    (hs4_fr : s4.frontier = s.frontier)
    (hs4_sel : ∀ gh : Fin (K0 (10 * a.k) a.k) × Fin (K0 (10 * a.k) a.k),
      s4.mem (a.scratchBase + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val)
    (fEncL : ℕ → ℤ) (arrR : ℕ → ℤ)
    (hs4_encL : ∀ p < 10 ^ (10 * a.k), s4.mem (a.scratchBase + 2 * (10 * a.pow10Prev) + p) =
      Signed.encode (fEncL p))
    (hfEncL_abs : ∀ p < 10 ^ (10 * a.k), (fEncL p).natAbs ≤ 7 ^ (10 * a.k) * A)
    (hfEncL_val : ∀ idx : Fin (10 ^ (10 * a.k)), fEncL idx.val = encodeLeft
      (fun ℓ => Encoding.termAt (finFunctionFinEquiv.symm idx ℓ))
      (bandArrayL (MaskTable.layout (by omega : a.k ≤ 10 * a.k))
        (fun (I : Fin a.N) (u : Fin (D a.k)) =>
          (s.mem (a.matLBase + (I.val * a.dThin + u.val)) : ℤ)) 0))
    (hs4_band : ∀ i < 7 ^ (10 * a.k), s4.mem (a.scratchBase + 3 * (10 * a.pow10Prev) + i) =
      Signed.encode (arrR i))
    (harrR_abs : ∀ i < 7 ^ (10 * a.k), (arrR i).natAbs ≤ A)
    (harrR_eq : ∀ u : Fin (10 * a.k) → Fin 7, arrR (finFunctionFinEquiv u).val =
      bandArrayR (MaskTable.layout (by omega : a.k ≤ 10 * a.k))
        (fun (u : Fin (D a.k)) (J : Fin a.N) =>
          (s.mem (a.matRBase + (u.val * a.N + J.val)) : ℤ)) 0
        (fun ℓ => Encoding.rightAt (u ℓ))) :
    let L := 10 * a.k
    let hmL : a.k ≤ L := by omega
    let pow10L := 10 * a.pow10Prev
    let encL := a.scratchBase + 2 * pow10L
    let buf0 := a.scratchBase + 3 * pow10L
    let buf1 := a.scratchBase + 4 * pow10L
    let X : Matrix (Fin a.N) (Fin (D a.k)) ℤ := fun I u =>
      (s.mem (a.matLBase + (I.val * a.dThin + u.val)) : ℤ)
    let Y : Matrix (Fin (D a.k)) (Fin a.N) ℤ := fun u J =>
      (s.mem (a.matRBase + (u.val * a.N + J.val)) : ℤ)
    let fLeaf : (Fin L → Fin 10) → ℤ := fun w0 => encodeLeft (fun ℓ => Encoding.termAt (w0 ℓ))
      (bandArrayL (MaskTable.layout hmL) X 0) * encodeRight (fun ℓ => Encoding.termAt (w0 ℓ))
      (bandArrayR (MaskTable.layout hmL) Y 0)
    let s5 := (Memory.spec 0).clientState s4 (encodeKronProg true ((L, a.pow7L), (buf0, buf1)))
    EncodeKronSafe true w ((L, a.pow7L), (buf0, buf1)) s4 ∧
    iterationSafe pointwiseMulStep PointwiseMulStepSafe w (encL, buf0) pow10L 0 s5 ∧
    Memory.FramedTriple w s4 (do
        encodeKronProg true ((L, a.pow7L), (buf0, buf1))
        pointwiseMulProg ((encL, buf0), pow10L))
      (4 * L * 10 ^ L + 3 * 10 ^ L) (Set.Ico a.scratchBase (a.outBase + a.N * a.N))
      fun _ s6 => s6.frontier = s.frontier ∧
        (∀ idx : Fin (10 ^ L), s6.mem (buf0 + idx.val) =
          Signed.encode (fLeaf (finFunctionFinEquiv.symm idx))) ∧
        (∀ w0 : Fin L → Fin 10, (fLeaf w0).natAbs ≤ (7 ^ L * A) * (7 ^ L * A)) ∧
        (∀ gh : Fin (K0 L a.k) × Fin (K0 L a.k),
          s6.mem (a.scratchBase + (MaskTable.pairRank gh).val) =
            (MaskTable.selectedMask gh).val) := by
  intro L hmL pow10L encL buf0 buf1 X Y fLeaf s5
  have hL_def : 10 * a.k = L := rfl
  rw [hL_def] at hk0 hpow7 hpow10Prev hscr hfit hs4_sel hs4_encL hfEncL_abs hs4_band harrR_abs
  have hEvenL : Even L := ⟨5 * a.k, by omega⟩
  have hpow10L : pow10L = 10 ^ L := by
    dsimp only [pow10L]; rw [hpow10Prev, ← pow_succ', show L - 1 + 1 = L by omega]
  have h1L : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
  have hN2_pos : 1 ≤ a.N * a.N := Nat.mul_pos hN_pos hN_pos
  have hk0Sq_le : a.k0 * a.k0 ≤ 2 ^ L := by
    rw [hk0, ← sq]; exact (K0_sq_le_K L a.k).trans (Nat.choose_le_two_pow L a.k)
  have h2le10 : 2 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) L
  let S : Set ℕ := Set.Ico a.scratchBase (a.outBase + a.N * a.N)
  have hfit5 : Fits w (16 * (7 ^ L * A) + 16 * 10 ^ L + s4.frontier + 32) := hfit.of_le (by
    rw [hs4_fr]
    have := (Nat.le_mul_self (7 ^ L * A)).trans (Nat.le_mul_of_pos_left _ h1L)
    omega)
  obtain ⟨hsafe5, htr5⟩ := encodeKronProg_spec true L buf0 buf1 arrR A s4 hEvenL
    (Or.inl (by dsimp only [buf0, buf1]; rw [hpow10L]; omega))
    (by dsimp only [buf0]; rw [hpow10L, hs4_fr]; omega)
    (by dsimp only [buf1]; rw [hpow10L, hs4_fr]; omega) hs4_band harrR_abs hfit5
  have htr5' := htr5; conv at htr5' => pattern (encodeKronProg _ _); rw [← hpow7]
  obtain ⟨_, _, hmod5, hs5_fr, hs5_enc⟩ := framedTriple_iff_realization.mp htr5'
  generalize hs5_def : (Memory.spec 0).clientState s4
    (encodeKronProg true ((L, a.pow7L), (buf0, buf1))) = s5'
    at hmod5 hs5_fr hs5_enc
  have hs5_fr_eq : s5'.frontier = s.frontier := hs5_fr.trans hs4_fr
  have hsub5 : Set.Ico buf0 (buf0 + 10 ^ L) ∪ Set.Ico buf1 (buf1 + 10 ^ L) ⊆ S :=
    Set.union_subset
      (Set.Ico_subset_Ico (by dsimp only [buf0]; omega) (by dsimp only [buf0]; rw [hpow10L]; omega))
      (Set.Ico_subset_Ico (by dsimp only [buf1]; omega) (by dsimp only [buf1]; rw [hpow10L]; omega))
  let fEncR : ℕ → ℤ := fun p => CoordinateTransform.value (CoordinateTransform.table
    (Encoding.coefficients true)) L 0 arrR p 0
  have hs5_encL : ∀ p < 10 ^ L, s5'.mem (encL + p) = Signed.encode (fEncL p) := fun p hp => by
    rw [hmod5.2 _ (by dsimp only [encL]; rw [hpow10L, hs4_fr]; omega)
      (by dsimp only [encL, buf0, buf1]; simp; omega)]
    exact hs4_encL p hp
  have hfEncR_abs : ∀ p < 10 ^ L, (fEncR p).natAbs ≤ 7 ^ L * A := fun p _ =>
    fullRect_fEnc_abs true arrR harrR_abs p
  obtain ⟨hsafe6, htr6⟩ := pointwiseMulProg_spec encL buf0 (10 ^ L) (7 ^ L * A) fEncL fEncR s5'
    (Or.inl (by dsimp only [encL, buf0]; rw [hpow10L]; omega))
    (by dsimp only [encL]; rw [hpow10L, hs5_fr_eq]; omega)
    (by dsimp only [buf0]; rw [hpow10L, hs5_fr_eq]; omega) hs5_encL hs5_enc hfEncL_abs hfEncR_abs
    (hfit.of_le (by rw [hs5_fr_eq]; have :=
      Nat.le_mul_of_pos_left ((7 ^ L * A) * (7 ^ L * A)) h1L; omega))
  have htr6' := htr6; conv at htr6' => pattern (pointwiseMulProg _); rw [← hpow10L]
  obtain ⟨_, _, hmod6, _, _⟩ := framedTriple_iff_realization.mp htr6'
  have hsub6 : Set.Ico buf0 (buf0 + 10 ^ L) ⊆ S :=
    Set.Ico_subset_Ico (by dsimp only [buf0]; omega) (by dsimp only [buf0]; rw [hpow10L]; omega)
  refine ⟨by rw [hpow7]; exact hsafe5, by dsimp only [s5]; rw [hs5_def, hpow10L]; exact hsafe6,
    ?_⟩
  refine Memory.FramedTriple.seq htr5' hsub5 ?_
  rw [hs5_def]
  refine (framedTriple_with_realization (htr6'.frame_mono hsub6)).mono le_rfl
    fun _ s6 ⟨_, hs6_eq, hs6_fr, hs6_mul⟩ => ?_
  rw [← hs6_eq] at hmod6
  have hs6_leaf : ∀ idx : Fin (10 ^ L), s6.mem (buf0 + idx.val) =
      Signed.encode (fLeaf (finFunctionFinEquiv.symm idx)) := fun idx => by
    rw [hs6_mul idx.val idx.isLt]; congr 1; rw [hfEncL_val idx]; dsimp only [fEncR, fLeaf]
    rw [← fullRect_leafIndex_val idx, Encoding.value_final_right _ arrR harrR_eq]; rfl
  refine ⟨hs6_fr.trans hs5_fr_eq, hs6_leaf, fun w0 => ?_, fun gh => ?_⟩
  · let idx := finFunctionFinEquiv w0
    have heq := Signed.encode_injective ((hs6_mul idx.val idx.isLt).symm.trans (hs6_leaf idx))
    rw [finFunctionFinEquiv.symm_apply_apply] at heq; rw [← heq, Int.natAbs_mul]
    exact Nat.mul_le_mul (hfEncL_abs idx.val idx.isLt) (hfEncR_abs idx.val idx.isLt)
  · have hpr : (MaskTable.pairRank gh).val < a.k0 * a.k0 := by
      rw [hk0]; exact (finProdFinEquiv gh).isLt
    rw [hmod6.2 _ (by rw [hs5_fr_eq]; omega) (by dsimp only [buf0]; simp; omega),
      hmod5.2 _ (by rw [hs4_fr]; omega) (by dsimp only [buf0, buf1]; simp; omega)]
    exact hs4_sel gh

/-- Specification of `fullRectProg`: writes exact `N × D k × N` inner products to `outBase`. -/
theorem fullRectProg_spec {w : ℕ} (a : FullRectArgs) (A : ℕ) (s : Memory.State) (hk_pos : 1 ≤ a.k)
  (hN_pos : 0 < a.N) (hN_le : a.N ≤ bandSize (10 * a.k) a.k) (hdThin : a.dThin = D a.k) (hk0 : a.k0
  = K0 (10 * a.k) a.k) (hn0 : a.n0 = N0 (10 * a.k) a.k) (hpow2 : a.pow2L = 2 ^ (10 * a.k)) (hpow7 :
  a.pow7L = 7 ^ (10 * a.k)) (hpow10Prev : a.pow10Prev = 10 ^ (10 * a.k - 1)) (hmatL : a.matLBase +
  a.N * a.dThin ≤ a.scratchBase) (hmatR : a.matRBase + a.dThin * a.N ≤ a.scratchBase) (hscr :
  a.scratchBase + 5 * 10 ^ (10 * a.k) ≤ a.outBase) (hfr : a.outBase + a.N * a.N ≤ s.frontier) (hAL :
  ∀ idx < a.N * a.dThin, s.mem (a.matLBase + idx) ≤ A) (hAR : ∀ idx < a.dThin * a.N, s.mem
  (a.matRBase + idx) ≤ A) (hfit : Fits w (32 * (10 ^ (10 * a.k) * ((7 ^ (10 * a.k) * A) * (7 ^ (10 *
  a.k) * A))) + 32 * 10 ^ (10 * a.k) + s.frontier + a.dThin * (A * A) + a.k0 * a.n0 + 64)) :
  FullRectSafe w a s ∧ Memory.FramedTriple w s (fullRectProg a) ((100 * a.k + 12) * 10 ^ (10 * a.k)
  + 3 * (a.N * a.N)) (Set.Ico a.scratchBase (a.outBase + a.N * a.N)) fun _ t => t.frontier =
  s.frontier ∧ ∀ I J : Fin a.N, t.mem (a.outBase + (I.val * a.N + J.val)) = ∑ u : Fin (D a.k), s.mem
  (a.matLBase + (I.val * a.dThin + u.val)) * s.mem (a.matRBase + (u.val * a.N + J.val)) := by
  let L := 10 * a.k
  have hmL : a.k ≤ L := by omega
  have hL_lt10 : L < 10 ^ L := Nat.lt_pow_self (by decide : 1 < 10)
  have h2le10 : 2 ^ L ≤ 10 ^ L := Nat.pow_le_pow_left (by decide) L
  let pow10L := 10 * a.pow10Prev
  have hpow10L : pow10L = 10 ^ L := by
    dsimp only [pow10L]; rw [hpow10Prev, ← pow_succ', show L - 1 + 1 = L by omega]
  let encL := a.scratchBase + 2 * pow10L
  let buf0 := a.scratchBase + 3 * pow10L
  let buf1 := a.scratchBase + 4 * pow10L
  let S : Set ℕ := Set.Ico a.scratchBase (a.outBase + a.N * a.N)
  let X : Matrix (Fin a.N) (Fin (D a.k)) ℤ := fun I u =>
    (s.mem (a.matLBase + (I.val * a.dThin + u.val)) : ℤ)
  let Y : Matrix (Fin (D a.k)) (Fin a.N) ℤ := fun u J =>
    (s.mem (a.matRBase + (u.val * a.N + J.val)) : ℤ)
  have hk0Sq_le : a.k0 * a.k0 ≤ 2 ^ L := by
    rw [hk0, ← sq]; exact (K0_sq_le_K L a.k).trans (Nat.choose_le_two_pow L a.k)
  obtain ⟨hprepSafe, htrPrep⟩ := fullRectPrepProg_spec a A s hk_pos hN_pos hdThin hk0 hn0 hpow2
    hpow7 hpow10Prev hmatL hmatR hscr hfr hAL hAR hfit
  have hL_def : 10 * a.k = L := rfl
  rw [hL_def] at hN_le hk0 hn0 hpow2 hpow7 hpow10Prev hscr hfit
  obtain ⟨_, _, _, hs4_fr, hs4_sel, ⟨fEncL, hs4_encL, hfEncL_abs, hfEncL_val⟩,
    ⟨arrR, hs4_band, harrR_abs, harrR_eq⟩⟩ := framedTriple_iff_realization.mp htrPrep
  generalize hs4_def : (Memory.spec 0).clientState s (fullRectPrepProg a) = s4
    at hs4_fr hs4_sel hs4_encL hs4_band
  obtain ⟨hsafe5, hsafe6, htr56⟩ := fullRect_encodeR_mul_spec a A s s4 hk_pos hN_pos hdThin hk0
    hpow7 hpow10Prev hscr hfr hfit hs4_fr hs4_sel fEncL arrR hs4_encL hfEncL_abs hfEncL_val hs4_band
    harrR_abs harrR_eq
  obtain ⟨_, _, _, hs6_fr_eq, hs6_leaf, hfLeaf_abs, hs6_sel⟩ :=
    framedTriple_iff_realization.mp htr56
  generalize hs6_def : (Memory.spec 0).clientState s4 (do
      encodeKronProg true ((L, a.pow7L), (buf0, buf1))
      pointwiseMulProg ((encL, buf0), pow10L)) = s6 at hs6_fr_eq hs6_leaf hs6_sel
  have hs6_chain : (Memory.spec 0).clientState ((Memory.spec 0).clientState s4
      (encodeKronProg true ((L, a.pow7L), (buf0, buf1)))) (pointwiseMulProg ((encL, buf0), pow10L))
      = s6 := hs6_def ▸ ((Memory.spec 0).clientState_bind
    (encodeKronProg true ((L, a.pow7L), (buf0, buf1))) (fun _ => pointwiseMulProg ((encL, buf0),
      pow10L)) s4).symm
  let fLeaf : (Fin L → Fin 10) → ℤ := fun w0 => encodeLeft (fun ℓ => Encoding.termAt (w0 ℓ))
    (bandArrayL (MaskTable.layout hmL) X 0) * encodeRight (fun ℓ => Encoding.termAt (w0 ℓ))
    (bandArrayR (MaskTable.layout hmL) Y 0)
  obtain ⟨hsafe7, htr7⟩ := decodeKronProg_spec L buf0 ((7 ^ L * A) * (7 ^ L * A)) fLeaf s6
    (by dsimp only [buf0]; rw [hpow10L, hs6_fr_eq]; omega) hs6_leaf hfLeaf_abs
    (hfit.of_le (by rw [hs6_fr_eq]; omega))
  have htr7' := htr7; conv at htr7' => pattern (decodeKronProg _); rw [← hpow10Prev]
  obtain ⟨_, _, hmod7, hs7_fr, hs7_dec⟩ := framedTriple_iff_realization.mp htr7'
  generalize hs7_def : (Memory.spec 0).clientState s6 (decodeKronProg ((buf0, a.pow10Prev), L)) = s7
    at hmod7 hs7_fr hs7_dec
  have hs7_fr_eq : s7.frontier = s.frontier := hs7_fr.trans hs6_fr_eq
  have hs7_sel : ∀ gh : Fin (K0 L a.k) × Fin (K0 L a.k),
      s7.mem (a.scratchBase + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val :=
        fun gh => by
    have hpr : (MaskTable.pairRank gh).val < a.k0 * a.k0 := by
      rw [hk0]; exact (finProdFinEquiv gh).isLt
    rw [hmod7.2 _ (by rw [hs6_fr_eq]; omega) (by dsimp only [buf0]; simp; omega)]
    exact hs6_sel gh
  have hXY_eq : ∀ I J : Fin a.N, (X * Y) I J = ((∑ u : Fin (D a.k), s.mem (a.matLBase +
      (I.val * a.dThin + u.val)) * s.mem (a.matRBase + (u.val * a.N + J.val)) : ℕ) : ℤ) :=
    fun I J => by rw [Matrix.mul_apply]; push_cast; rfl
  let eArgs : ExtractArgs := ⟨L, a.N, a.k0, a.n0, a.scratchBase, buf0, a.outBase⟩
  obtain ⟨hsafe8, htr8⟩ := extractOutputsProg_spec eArgs a.k X Y s7 hmL hN_pos hN_le hk0 hn0
    (by dsimp only [eArgs]; rw [hs7_fr_eq]; omega)
    (by dsimp only [eArgs, buf0]; rw [hpow10L, hs7_fr_eq]; omega)
    (by dsimp only [eArgs]; rw [hs7_fr_eq]; omega) (Or.inl (by dsimp only [eArgs]; omega))
    (Or.inl (by dsimp only [eArgs, buf0]; rw [hpow10L]; omega)) hs7_sel
    (fun idx => by rw [hs7_dec idx, decodeVal_final])
    (fun I J => by rw [hXY_eq]; exact Nat.cast_nonneg _)
    (fun I J => by
      rw [hXY_eq, Int.toNat_natCast]
      exact fullRect_XY_fit a A s hdThin hAL hAR (hfit.of_le (by omega)) I J)
    (hfit.of_le (by dsimp only [eArgs]; rw [hs7_fr_eq]; omega))
  refine ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [L] at hL_lt10 ⊢; omega),
    hfit.of_le (by omega), hfit.of_le (by dsimp only [pow10L] at hpow10L ⊢; omega), hpow7,
    hprepSafe, by rw [hs4_def]; exact hsafe5, by rw [hs4_def]; exact hsafe6,
    (by rw [hs4_def, hs6_chain]
        change iterationSafe decodeStageStep DecodeStageStepSafe w (buf0, a.pow10Prev) L 1 s6
        rw [hpow10Prev]; exact hsafe7.2),
    by rw [hs4_def, hs6_chain, hs7_def]; exact hsafe8⟩, ?_⟩
  have hseq56 : fullRectProg a = (do
      fullRectPrepProg a
      (do encodeKronProg true ((L, a.pow7L), (buf0, buf1))
          pointwiseMulProg ((encL, buf0), pow10L))
      decodeKronProg ((buf0, a.pow10Prev), L)
      extractOutputsProg (eArgs, a.N * a.N)) := by
    unfold fullRectProg; dsimp only [L, pow10L, encL, buf0, buf1, eArgs]; simp only [bind_assoc]
  rw [hseq56]
  refine (Memory.FramedTriple.seq htrPrep subset_rfl (by
    rw [hs4_def]
    refine Memory.FramedTriple.seq htr56 subset_rfl (by
      rw [hs6_def]
      refine Memory.FramedTriple.seq htr7' (Set.Ico_subset_Ico (by dsimp only [buf0]; omega)
          (by dsimp only [buf0]; rw [hpow10L]; omega)) (by
        rw [hs7_def]
        exact (htr8.frame_mono (Set.Ico_subset_Ico (by dsimp only [eArgs]; omega) le_rfl)).mono
          le_rfl fun _ t ⟨htfr, hmem⟩ =>
            ⟨htfr.trans hs7_fr_eq, fun I J => by rw [hmem I J, hXY_eq I J, Int.toNat_natCast]⟩)))
    ).mono (by have := fullRect_cost_le (N := a.N) hk_pos; dsimp only [L, eArgs] at this ⊢; omega)
      fun _ _ => id
end
end Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
