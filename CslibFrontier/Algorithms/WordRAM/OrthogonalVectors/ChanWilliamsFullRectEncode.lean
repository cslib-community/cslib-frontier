/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Full
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.QueryDigits
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.SplitDigits
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Tiling
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.BandMeaning
public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Schonhage.Encoding
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
public import CslibFrontier.Computability.WordRAM.Realization.Signed
public import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsArith
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.NatLog
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.While
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! # `WordRAM` Schönhage `FullRect` encoding, mask-table, and band-preparation stages
Verified `Memory.Prog` helpers (`signedMulProg`, `packProg`, `buildMaskTablesProg`, `fillBandProg`,
`encodeKronProg`) for Schönhage (1981) `α = 1/9` rectangular matrix multiplication. -/
namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.Realization.Signed
open Cslib.DataStructure Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage Finset
public section
/-- Signed zig-zag integer multiplication program. -/
def signedMulProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  let u := (Prod.fst d)
  let v := (Prod.snd
    d)
  let m := ((u / 2) * (v / 2))
  if m = 0 then pure 0 else if u % 2 = v % 2 then pure (2 * m)
  else pure (2 * m + 1)
/-- Uniform `Realizes .exact` certificate for `signedMulProg`. -/
theorem signedMulProg_realizes : Realizes .exact signedMulProg (appendWords wordWords
  wordWords) wordWords (fun w d _ => Fits w 2 ∧ Fits w (2 * ((Prod.fst d / 2) * (Prod.snd d / 2)) +
  1)) (fun _ _ => 0) := by
  unfold signedMulProg
  realize
  all_goals first | omega | exact h.1 | exact h.2.of_le (by omega)
/-- Exact signed-multiplication specification for `signedMulProg`. -/
theorem signedMulProg_spec {w : ℕ} (s : Memory.State) (a b : ℤ) (hfit2 : Fits w 2) (hfit :
  Fits w (2 * (a.natAbs * b.natAbs) + 1)) : (Fits w 2 ∧ Fits w (2 * ((Signed.encode a / 2) *
  (Signed.encode b / 2)) + 1)) ∧ Memory.FramedTriple w s (signedMulProg (Signed.encode a,
  Signed.encode b)) 0 ∅ fun r t => r = Signed.encode (a * b) ∧ t = s := by
  simp only [Signed.encode_div_two]
  refine ⟨⟨hfit2, hfit⟩, ?_⟩
  have hres : signedMulProg (Signed.encode a, Signed.encode b) = pure (Signed.encode (a * b)) := by
    unfold signedMulProg
    dsimp only
    rw [Signed.encode_div_two, Signed.encode_div_two,
     Signed.encode_mod_two, Signed.encode_mod_two]
    by_cases ha : a = 0
    · subst ha
      simp [Signed.encode]
    · by_cases hb : b = 0
      · subst hb
        simp [Signed.encode]
      · have hne0 : a.natAbs * b.natAbs ≠ 0 := Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr ha)
         (Int.natAbs_ne_zero.mpr hb)
        rw [ite_eq_right hne0]
        unfold Signed.encode
        rw
         [Int.natAbs_mul]
        by_cases ha0 : a < 0 <;> by_cases hb0 : b < 0
        · have hpos : ¬(a * b < 0) := not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos ha0.le hb0.le)
          simp [ha0, hb0, hpos]
        · have hneg : a * b < 0 := mul_neg_of_neg_of_pos ha0 (by omega)
          simp [ha0, hb0, hneg]
        · have hneg : a * b < 0 := mul_neg_of_pos_of_neg (by omega) hb0
          simp [ha0, hb0, hneg]
        · have hpos : ¬(a * b < 0) := not_lt.mpr (mul_nonneg (by omega) (by omega))
          simp [ha0, hb0,
           hpos]
  rw [hres]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
private def popcountStep (q : Unit × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := pure (Prod.fst (Prod.snd q) /
  2, Prod.snd (Prod.snd q) + Prod.fst (Prod.snd q) % 2)
private abbrev PopcountStepSafe (w : ℕ) (q : Unit × (ℕ × ℕ)) (_ : Memory.State) : Prop := Fits w 2 ∧
  Fits w (Prod.snd (Prod.snd q) + 1)
private theorem popcountStep_realizes : Realizes .exact popcountStep WordEncoding.encode
  WordEncoding.encode PopcountStepSafe (fun _ _ => 0) := by
  unfold popcountStep; realize; all_goals first
    | omega | exact h.1 | exact h.2.of_le (by have := Nat.mod_lt d.2.1 (by decide : 0 < 2); omega)
private def popcountProg (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let res ← iterate popcountStep () (Prod.fst d) (Prod.snd d, 0)
  pure (Prod.snd res)
private theorem popcountProg_realizes : Realizes .exact popcountProg WordEncoding.encode
  WordEncoding.encode (fun w d s => iterationSafe popcountStep PopcountStepSafe w () (Prod.fst d)
  (Prod.snd d, 0) s) (fun d _ => Prod.fst d + 1) := by
  unfold popcountProg
  realize [popcountStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    omega
private theorem popcountProg_spec {w : ℕ} (L a : ℕ) (s : Memory.State) (hfit2 : Fits w 2) (hfitL :
  Fits w (L + 1)) : iterationSafe popcountStep PopcountStepSafe w () L (a, 0) s ∧
  Memory.FramedTriple w s (popcountProg (L, a)) 0 ∅ fun r t => r = MaskTable.population L a ∧ t = s
  := by
  have hloop := Memory.FramedTriple.iterate (body := popcountStep) (safe := PopcountStepSafe)
    (w := w) (d := ()) (c := 0) (n := L) (a₀ := (a, 0)) (s := s) (S := ∅)
    (Q := fun r t => Prod.snd r = MaskTable.population L a ∧ t = s)
    (fun k st t => t = s ∧ Prod.snd st ≤ k ∧
      Prod.snd st + MaskTable.population (L - k) (Prod.fst st) = MaskTable.population L a)
    ⟨rfl, le_rfl, by simp⟩
    (fun k hk st t ⟨ht, hle, hinv⟩ _ => by
      subst ht
      refine ⟨⟨hfit2, hfitL.of_le (by dsimp only; omega)⟩, Memory.FramedTriple.pure ⟨rfl,
       ?_, ?_⟩⟩
      · have := Nat.mod_lt (Prod.fst st) (by decide : 0 < 2)
        dsimp only
        omega
      · dsimp only
        have hsub : L - k = (L - (k + 1)) + 1 := (by omega)
        rw [hsub,
         MaskTable.population_succ] at hinv
        omega)
    (fun st t ⟨ht, _, hinv⟩ _ => ⟨by simpa [MaskTable.population_zero] using hinv, ht⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold popcountProg
  refine
   (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0) h).mono
   (by simp) fun _ _ => id
private structure PartsState where (cur mask outer inner p2 p3 p4 : ℕ)
private word_enc_structure encPartsState : PartsState where
  cur : wordWords, mask : wordWords, outer : wordWords, inner : wordWords,
  p2 : wordWords, p3 : wordWords, p4 : wordWords
private instance : WordEncoding PartsState := ⟨7, encPartsState⟩
private def partsStep (q : Unit × PartsState) : Memory.Prog PartsState :=
  let st := (Prod.snd q)
  let dig := (st.cur % 7)
  let nxt := (st.cur / 7)
  if dig < 3 then pure ⟨nxt, st.mask, st.outer +
  dig * st.p3, st.inner, st.p2 * 2, st.p3 * 3, st.p4⟩ else pure ⟨nxt, st.mask + st.p2, st.outer,
  st.inner + (dig - 3) * st.p4, st.p2 * 2, st.p3, st.p4 * 4⟩
private abbrev PartsStepSafe (w : ℕ) (q : Unit × PartsState) (_ : Memory.State) : Prop := let st :=
  (Prod.snd q); Fits w 7 ∧ Fits w (st.mask + st.p2) ∧ Fits w (st.p2 * 2) ∧ Fits w (st.outer + 3 *
  st.p3) ∧ Fits w (st.p3 * 3) ∧ Fits w (st.inner + 4 * st.p4) ∧ Fits w (st.p4 * 4)
private theorem partsStep_realizes : Realizes .exact partsStep WordEncoding.encode
  WordEncoding.encode PartsStepSafe (fun _ _ => 0) := by
  unfold partsStep
  realize
  all_goals
    first
    | omega
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2.2.1
    | exact h.2.2.2.2.2.2
    | exact h.2.2.2.1.of_le (by have := Nat.mod_lt d.2.cur (by decide : 0 < 7); nlinarith)
    | exact h.2.2.2.2.2.1.of_le (by
        have hlt := Nat.mod_lt d.2.cur (by decide : 0 < 7); have hmul : (d.2.cur % 7 - 3) * d.2.p4 ≤
         4 * d.2.p4 := Nat.mul_le_mul_right d.2.p4 (by omega)
        omega)
    | exact h.1.of_le (by omega)
private def partsProg (d : ℕ × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let st ← iterate partsStep () (Prod.fst d) ⟨Prod.snd d, 0, 0, 0, 1, 1, 1⟩
  pure (st.mask, (st.outer, st.inner))
private theorem partsProg_realizes : Realizes .exact partsProg WordEncoding.encode
  WordEncoding.encode (fun w d s => Fits w 1 ∧ iterationSafe partsStep PartsStepSafe w () (Prod.fst
  d) ⟨Prod.snd d, 0, 0, 0, 1, 1, 1⟩ s) (fun d _ => Prod.fst d + 1) := by
  unfold partsProg
  realize [partsStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    omega
private theorem partsProg_spec {w : ℕ} (L a : ℕ) (s : Memory.State) (hfit7 : Fits w 7) (hfit4 : Fits
  w (5 * 4 ^ L + 4)) : (Fits w 1 ∧ iterationSafe partsStep PartsStepSafe w () L ⟨a, 0, 0, 0, 1, 1,
  1⟩ s) ∧ Memory.FramedTriple w s (partsProg (L, a)) 0 ∅ fun r t => r = ((BandDigits.parts L
  a).mask, ((BandDigits.parts L a).outer, (BandDigits.parts L a).inner)) ∧ t = s := by
  have hloop := Memory.FramedTriple.iterate (body := partsStep) (safe := PartsStepSafe)
    (w := w) (d := ()) (c := 0) (n := L) (a₀ := ⟨a, 0, 0, 0, 1, 1, 1⟩) (s := s) (S := ∅)
    (Q := fun st t => st.mask = (BandDigits.parts L a).mask ∧
      st.outer = (BandDigits.parts L a).outer ∧ st.inner = (BandDigits.parts L a).inner ∧ t = s)
    (fun k st t => t = s ∧ st.p2 ≤ 2 ^ k ∧ st.p3 ≤ 3 ^ k ∧ st.p4 ≤ 4 ^ k ∧
      st.mask < st.p2 ∧ st.outer < st.p3 ∧ st.inner < st.p4 ∧ st.mask + st.p2 *
      (BandDigits.parts (L - k) st.cur).mask = (BandDigits.parts L a).mask ∧ st.outer + st.p3 *
      (BandDigits.parts (L - k) st.cur).outer = (BandDigits.parts L a).outer ∧
      st.inner + st.p4 * (BandDigits.parts (L - k) st.cur).inner = (BandDigits.parts L a).inner)
    ⟨rfl, by simp, by simp, by simp, Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one,
      by simp, by simp, by simp⟩
    (fun k hk st t ⟨ht, hp2, hp3, hp4, hm, ho, hi, hvm, hvo, hvi⟩ _ => by
      subst ht
      have h2le : 2 ^ k ≤ 4 ^ L := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k).trans
       (Nat.pow_le_pow_right (by decide) hk.le)
      have h3le : 3 ^ k ≤ 4 ^ L := (Nat.pow_le_pow_left
       (by decide : 3 ≤ 4) k).trans (Nat.pow_le_pow_right (by decide) hk.le)
      have h4le : 4 ^ k ≤ 4
       ^ L := Nat.pow_le_pow_right (by decide) hk.le
      refine ⟨⟨hfit7, hfit4.of_le
       (by dsimp only; omega), hfit4.of_le (by dsimp only; omega), hfit4.of_le
       (by dsimp only; omega), hfit4.of_le (by dsimp only; omega), hfit4.of_le
       (by dsimp only; omega), hfit4.of_le (by dsimp only; omega)⟩, ?_⟩
      have hsub : L - k = (L - (k
       + 1)) + 1 := (by omega)
      rw [hsub, BandDigits.parts] at hvm hvo hvi
      unfold partsStep
      dsimp
       only
      split_ifs with hd
      · simp only [hd, ↓reduceIte] at hvm hvo hvi
        exact Memory.FramedTriple.pure ⟨rfl,
         (by dsimp only; rw [pow_succ]; omega), (by dsimp only; rw [pow_succ]; omega), hp4.trans
         (Nat.pow_le_pow_right (by decide) (by omega)), (by dsimp only; omega),
         (by dsimp only; nlinarith), hi, (by dsimp only; linarith), (by dsimp only; linarith), hvi⟩
      · simp only [hd, ↓reduceIte] at hvm hvo hvi
        have hd7 : st.cur % 7 < 7 := Nat.mod_lt _
         (by decide)
        have hdmul : (st.cur % 7 - 3) * st.p4 ≤ 3 * st.p4 := Nat.mul_le_mul_right
         st.p4 (by omega)
        exact Memory.FramedTriple.pure ⟨rfl,
          by dsimp only; rw [pow_succ]; omega,
          hp3.trans (Nat.pow_le_pow_right (by decide) (by omega)),
          by dsimp only; rw [pow_succ]; omega,
          by dsimp only; omega, ho, by dsimp only; omega,
          by dsimp only; linarith, hvo, by dsimp only; linarith⟩)
    (fun st t ⟨ht, _, _, _, _, _, _, hvm, hvo, hvi⟩ _ => by
      simp only [Nat.sub_self, BandDigits.parts, mul_zero, add_zero] at hvm hvo hvi
      exact ⟨hvm,
        hvo, hvi, ht⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit7.of_le (by decide), hsafe⟩, ?_⟩
  unfold partsProg
  refine (Memory.FramedTriple.call htr subset_rfl fun _ _ ⟨h1, h2, h3, ht⟩ _ =>
   Memory.FramedTriple.pure (c := 0) ⟨(by rw [h1, h2, h3]), ht⟩).mono (by simp) fun _ _ => id
private structure PackState where (mask rOff cOff code p10 : ℕ)
private word_enc_structure encPackState : PackState where
  mask : wordWords, rOff : wordWords, cOff : wordWords, code : wordWords, p10 : wordWords
private instance : WordEncoding PackState := ⟨5, encPackState⟩
private def packStep (q : Unit × PackState) : Memory.Prog PackState :=
  let st := Prod.snd q
  if st.mask % 2 = 0 then
    let dig := (st.rOff % 3) * 3 + st.cOff % 3
    pure ⟨st.mask / 2, st.rOff / 3, st.cOff / 3, st.code + dig * st.p10, st.p10 * 10⟩
  else
    pure ⟨st.mask / 2, st.rOff, st.cOff, st.code + 9 * st.p10, st.p10 * 10⟩
private abbrev PackStepSafe (w : ℕ) (q : Unit × PackState) (_ : Memory.State) : Prop := let st :=
  (Prod.snd q); Fits w 10 ∧ Fits w (st.code + 9 * st.p10) ∧ Fits w (st.p10 * 10)
private theorem packStep_realizes : Realizes .exact packStep WordEncoding.encode WordEncoding.encode
  PackStepSafe (fun _ _ => 0) := by
  unfold packStep
  realize
  all_goals
    first
    | omega
    | exact h.1
    | exact h.2.1
    | exact h.2.2
    | exact h.1.of_le (by omega)
    | exact h.2.1.of_le (by
        have h1 := Nat.mod_lt d.2.rOff (by decide : 0 < 3); have h2 := Nat.mod_lt d.2.cOff
         (by decide : 0 < 3)
        nlinarith)
private def packProgImpl (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let L := Prod.fst (Prod.fst d)
  let mask := Prod.snd (Prod.fst d)
  let rOff := Prod.fst (Prod.snd d)
  let cOff := Prod.snd (Prod.snd d)
  let st ← iterate packStep () L ⟨mask, rOff, cOff, 0, 1⟩
  pure st.code
/-- Base-10 query-digit packing program computing `QueryDigits.pack`. -/
def packProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := packProgImpl d
private def PackSafeImpl (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe packStep PackStepSafe w () (Prod.fst (Prod.fst d))
    ⟨Prod.snd (Prod.fst d), Prod.fst (Prod.snd d), Prod.snd (Prod.snd d), 0, 1⟩ s
/-- Realization safety predicate for `packProg`. -/
def PackSafe (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop := PackSafeImpl w d s
/-- Uniform `Realizes .exact` certificate for `packProg`. -/
theorem packProg_realizes : Realizes .exact packProg WordEncoding.encode WordEncoding.encode
    PackSafe (fun ⟨⟨L, _⟩, _⟩ _ => L + 1) := by
  unfold packProg packProgImpl
  realize [packStep_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · rcases d with ⟨⟨L, mask⟩, ⟨rOff, cOff⟩⟩
    simp only [iterationWork_zero]
    omega
/-- Exact specification for `packProg`. -/
theorem packProg_spec {w : ℕ} (L mask rOff cOff : ℕ) (s : Memory.State) (hfit10 : Fits w 10)
    (hfitPow : Fits w (10 * 10 ^ L)) : PackSafe w ((L, mask), (rOff, cOff)) s ∧
    Memory.FramedTriple w s (packProg ((L, mask), (rOff, cOff))) 0 ∅ fun r t =>
  r = QueryDigits.pack L mask rOff cOff ∧ t = s := by
  have hloop := Memory.FramedTriple.iterate (body := packStep) (safe := PackStepSafe) (w := w)
    (d := ()) (c := 0) (n := L) (a₀ := ⟨mask, rOff, cOff, 0, 1⟩) (s := s) (S := ∅)
    (Q := fun st t => st.code = QueryDigits.pack L mask rOff cOff ∧ t = s)
    (fun k st t => t = s ∧ st.p10 = 10 ^ k ∧ st.code < st.p10 ∧
      st.code + st.p10 * QueryDigits.pack (L - k) st.mask st.rOff st.cOff =
        QueryDigits.pack L mask rOff cOff)
    ⟨rfl, by simp, Nat.zero_lt_one, by simp⟩
    (fun k hk st t ⟨ht, hp10, hlt, hinv⟩ _ => by
      subst ht
      have h10le : 10 ^ k ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) hk.le
      refine
       ⟨⟨hfit10, hfitPow.of_le (by dsimp only; rw [hp10] at hlt ⊢; nlinarith), hfitPow.of_le
       (by dsimp only; rw [hp10]; nlinarith)⟩, ?_⟩
      have hsub : L - k = (L - (k + 1)) + 1 :=
       (by omega)
      rw [hsub, QueryDigits.pack] at hinv
      unfold packStep
      dsimp only
      split_ifs with
       hm
      · simp only [hm, ↓reduceIte] at hinv
        have h1 := Nat.mod_lt st.rOff (by decide : 0 < 3)
        have
         h2 := Nat.mod_lt st.cOff (by decide : 0 < 3)
        exact Memory.FramedTriple.pure ⟨rfl,
         (by rw [hp10, pow_succ]), (by nlinarith), (by linarith)⟩
      · simp only [hm, ↓reduceIte] at hinv
        exact Memory.FramedTriple.pure ⟨rfl, by rw [hp10, pow_succ], by nlinarith, by linarith⟩)
    (fun st t ⟨ht, _, _, hinv⟩ _ => by
      simp only [Nat.sub_self, QueryDigits.pack, mul_zero, add_zero] at hinv
      exact ⟨hinv, ht⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit10.of_le (by decide), hsafe⟩, ?_⟩
  unfold packProg packProgImpl
  refine (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0)
   h).mono (by simp) fun _ _ => id
private theorem clientResult_signedNegProg_le (s : Memory.State) (u : ℕ) : (Memory.spec
  0).clientResult s (signedNegProg u) ≤ u + 1 := by
  unfold signedNegProg
  split_ifs <;> simp only [StateTransitionSpec.clientResult_pure] <;> omega
private theorem clientResult_signedAddProg_le (s : Memory.State) (u v : ℕ) : (Memory.spec
  0).clientResult s (signedAddProg (u, v)) ≤ u + v + 1 := by
  unfold signedAddProg
  dsimp only
  split_ifs <;> simp only [StateTransitionSpec.clientResult_pure]
   <;> omega
private theorem clientResult_signedSubProg_le (s : Memory.State) (u v : ℕ) : (Memory.spec
  0).clientResult s (signedSubProg (u, v)) ≤ u + v + 2 := by
  unfold signedSubProg
  change (Memory.spec 0).clientResult s (signedNegProg v >>= fun nb =>
   signedAddProg (u, nb)) ≤ _
  rw [StateTransitionSpec.clientResult_bind, clientState_signedNegProg]
  have h1 := clientResult_signedAddProg_le s u ((Memory.spec 0).clientResult s (signedNegProg v))
  have h2 := clientResult_signedNegProg_le s v
  omega
/-- Upper bound on `iterationWork` under a uniform per-step work cap `K`. -/
theorem iterationWork_le_mul {δ α : Type} {body : δ × α → Memory.Prog α} {work : δ × α →
  Memory.State → ℕ} {d : δ} {K : ℕ} (hK : ∀ a s, work (d, a) s ≤ K) (n : ℕ) (a : α) (s :
  Memory.State) : iterationWork body work d n a s ≤ n * (K + 1) := by
  induction n generalizing a s with
  | zero => simp [iterationWork]
  | succ n ih =>
    simp only [iterationWork]
    have h1 := hK a s
    have h2 := ih ((Memory.spec 0).clientResult s
     (body (d, a))) ((Memory.spec 0).clientState s (body (d, a)))
    rw [Nat.succ_mul]
    omega
/-- Arguments for building the `MaskTable` selected-mask and rank lookup tables. -/
structure MaskTableArgs where
  /-- Kronecker power `L`. -/
  L : ℕ
  /-- Mask Hamming weight `m`. -/
  m : ℕ
  /-- Table size `k0 * k0`. -/
  k0Sq : ℕ
  /-- Base address for selected-mask table. -/
  maskSelBase : ℕ
  /-- Base address for mask-rank lookup table. -/
  maskRankBase : ℕ
/-- Word-level encoding of `MaskTableArgs`. -/
word_enc_structure encMaskTableArgs : MaskTableArgs where
  L : wordWords, m : wordWords, k0Sq : wordWords, maskSelBase : wordWords, maskRankBase : wordWords
instance : WordEncoding MaskTableArgs := ⟨5, encMaskTableArgs⟩
private def maskTableStep (q : MaskTableArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := Prod.fst q
  let mask := Prod.fst (Prod.snd q)
  let cnt := Prod.snd (Prod.snd q)
  let pop ← popcountProg (a.L, mask)
  if pop = a.m ∧ cnt < a.k0Sq then
    Memory.write (a.maskSelBase + cnt) mask
    Memory.write (a.maskRankBase + mask) (cnt + 1)
    pure (mask + 1, cnt + 1)
  else
    Memory.write (a.maskRankBase + mask) 0
    pure (mask + 1, cnt)
private abbrev MaskTableStepSafe (w : ℕ) (q : MaskTableArgs × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let a := (Prod.fst q)
  let mask := (Prod.fst (Prod.snd q))
  let cnt := (Prod.snd (Prod.snd q))
  iterationSafe popcountStep PopcountStepSafe w () a.L (mask, 0) s ∧ Fits w (a.maskSelBase + cnt) ∧
  Fits w (a.maskRankBase + mask) ∧ Fits w (mask + 1) ∧ Fits w (cnt + 1)
private theorem maskTableStep_realizes : Realizes .exact maskTableStep WordEncoding.encode
  WordEncoding.encode MaskTableStepSafe (fun q _ => (Prod.fst q).L + 1) := by
  unfold maskTableStep; realize [popcountProg_realizes]; all_goals first
    | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2
/-- Program populating the `MaskTable` rank and selected-mask arrays. -/
def buildMaskTablesProg (d : MaskTableArgs × ℕ) : Memory.Prog Unit := do
  let _ ← iterate maskTableStep (Prod.fst d) (Prod.snd d) (0, 0)
  pure ()
/-- Realization safety predicate for `buildMaskTablesProg`. -/
def BuildMaskTablesSafe (w : ℕ) (d : MaskTableArgs × ℕ) (s : Memory.State) : Prop :=
  iterationSafe maskTableStep MaskTableStepSafe w (Prod.fst d) (Prod.snd d) (0, 0) s
/-- Uniform `Realizes .exact` certificate for `buildMaskTablesProg`. -/
theorem buildMaskTablesProg_realizes : Realizes .exact buildMaskTablesProg
    WordEncoding.encode WordEncoding.encode BuildMaskTablesSafe
    (fun d _ => Prod.snd d * ((Prod.fst d).L + 2)) := by
  unfold buildMaskTablesProg
  realize [maskTableStep_realizes]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
  · rw [iterationWork_fst (f := fun a : MaskTableArgs => a.L + 1)]
private theorem maskTableStep_hit_post {w : ℕ} (a : MaskTableArgs) (pow2 mask cnt : ℕ)
    (s t : Memory.State) (hk0 : a.k0Sq = K0 a.L a.m * K0 a.L a.m) (hpow2 : pow2 = 2 ^ a.L)
    (hdisj : a.maskSelBase + a.k0Sq ≤ a.maskRankBase)
    (hfr : a.maskRankBase + pow2 ≤ s.frontier)
    (hfit : Fits w (a.maskRankBase + pow2 + a.L + a.k0Sq + 4))
    (hk : mask < pow2) (htfr : t.frontier = s.frontier)
    (hcnt : cnt = min (MaskTable.prefixCount a.L a.m mask) a.k0Sq)
    (hrank : ∀ x < mask, t.mem (a.maskRankBase + x) = MaskTable.lookup a.L a.m x)
    (hsel : ∀ gh : Fin (K0 a.L a.m) × Fin (K0 a.L a.m), (MaskTable.selectedMask gh).val < mask →
      t.mem (a.maskSelBase + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val)
    (hcond : MaskTable.population a.L mask = a.m ∧ cnt < a.k0Sq) :
    let S : Set ℕ := Set.Ico a.maskSelBase (a.maskSelBase + a.k0Sq) ∪
      Set.Ico a.maskRankBase (a.maskRankBase + pow2)
    Memory.FramedTriple w t (do
      Memory.write (a.maskSelBase + cnt) mask
      Memory.write (a.maskRankBase + mask) (cnt + 1)
      pure (mask + 1, cnt + 1)) 2 S fun st' t' =>
      t'.frontier = s.frontier ∧ Prod.fst st' = mask + 1 ∧
      Prod.snd st' = min (MaskTable.prefixCount a.L a.m (mask + 1)) a.k0Sq ∧
      (∀ x < mask + 1, t'.mem (a.maskRankBase + x) = MaskTable.lookup a.L a.m x) ∧
      (∀ gh : Fin (K0 a.L a.m) × Fin (K0 a.L a.m), (MaskTable.selectedMask gh).val < mask + 1 →
        t'.mem (a.maskSelBase + (MaskTable.pairRank gh).val) =
          (MaskTable.selectedMask gh).val) := by
  intro S
  have hpc_lt : MaskTable.prefixCount a.L a.m mask < a.k0Sq := by rw [hcnt] at hcond; omega
  have hcnt_eq : cnt = MaskTable.prefixCount a.L a.m mask := by
    rw [hcnt]
    exact Nat.min_eq_left hpc_lt.le
  refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => do
      Memory.write (a.maskRankBase + mask) (cnt + 1)
      pure (mask + 1, cnt + 1)) (by omega) (hfit.of_le (by omega))
      (Or.inl ⟨by omega, by omega⟩)
    (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (mask + 1, cnt + 1))
      (by dsimp only; omega) (hfit.of_le (by omega)) (Or.inr ⟨by omega, by omega⟩)
      (Memory.FramedTriple.pure (c := 0) ?_))).mono (by omega) fun _ _ => id
  refine ⟨htfr, rfl, ?_, ?_, ?_⟩
  · dsimp only
    rw [MaskTable.prefixCount_succ, ite_eq_left hcond.1]
    omega
  · intro x hx
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hrank x hlt
    · rw [Function.update_self]
      unfold MaskTable.lookup
      rw [ite_eq_left ⟨by omega, hcond.1, hk0 ▸ hpc_lt⟩, hcnt_eq]
  · intro gh hgh
    dsimp only
    have hpr : (MaskTable.pairRank gh).val < a.k0Sq := by
      rw [hk0]
      exact (finProdFinEquiv gh).isLt
    rw [Function.update_of_ne (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hgh with hlt | heq
    · have hpop_gh : MaskTable.population a.L (MaskTable.selectedMask gh).val = a.m :=
        (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (MaskTable.validMasks a.L a.m)
          (MaskTable.card_validMasks a.L a.m) (MaskTable.pairRank gh))).2
      have hpr_ne : (MaskTable.pairRank gh).val ≠ cnt := by
        rw [hcnt_eq, ← MaskTable.prefixCount_selectedMask gh]
        exact Nat.ne_of_lt (MaskTable.prefixCount_lt hpop_gh hlt)
      rw [Function.update_of_ne (by omega)]
      exact hsel gh hlt
    · have hpr_eq : (MaskTable.pairRank gh).val = cnt := by
        rw [hcnt_eq, ← heq, MaskTable.prefixCount_selectedMask gh]
      rw [hpr_eq, Function.update_self, heq]

private theorem maskTableStep_miss_post {w : ℕ} (a : MaskTableArgs) (pow2 mask cnt : ℕ)
    (s t : Memory.State) (hk0 : a.k0Sq = K0 a.L a.m * K0 a.L a.m) (hpow2 : pow2 = 2 ^ a.L)
    (hdisj : a.maskSelBase + a.k0Sq ≤ a.maskRankBase)
    (hfr : a.maskRankBase + pow2 ≤ s.frontier)
    (hfit : Fits w (a.maskRankBase + pow2 + a.L + a.k0Sq + 4))
    (hk : mask < pow2) (htfr : t.frontier = s.frontier)
    (hcnt : cnt = min (MaskTable.prefixCount a.L a.m mask) a.k0Sq)
    (hrank : ∀ x < mask, t.mem (a.maskRankBase + x) = MaskTable.lookup a.L a.m x)
    (hsel : ∀ gh : Fin (K0 a.L a.m) × Fin (K0 a.L a.m), (MaskTable.selectedMask gh).val < mask →
      t.mem (a.maskSelBase + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val)
    (hcond : ¬(MaskTable.population a.L mask = a.m ∧ cnt < a.k0Sq)) :
    let S : Set ℕ := Set.Ico a.maskSelBase (a.maskSelBase + a.k0Sq) ∪
      Set.Ico a.maskRankBase (a.maskRankBase + pow2)
    Memory.FramedTriple w t (do
      Memory.write (a.maskRankBase + mask) 0
      pure (mask + 1, cnt)) 2 S fun st' t' =>
      t'.frontier = s.frontier ∧ Prod.fst st' = mask + 1 ∧
      Prod.snd st' = min (MaskTable.prefixCount a.L a.m (mask + 1)) a.k0Sq ∧
      (∀ x < mask + 1, t'.mem (a.maskRankBase + x) = MaskTable.lookup a.L a.m x) ∧
      (∀ gh : Fin (K0 a.L a.m) × Fin (K0 a.L a.m), (MaskTable.selectedMask gh).val < mask + 1 →
        t'.mem (a.maskSelBase + (MaskTable.pairRank gh).val) =
          (MaskTable.selectedMask gh).val) := by
  intro S
  refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (mask + 1, cnt))
    (by omega) (hfit.of_le (by omega)) (Or.inr ⟨by omega, by omega⟩)
    (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
  refine ⟨htfr, rfl, ?_, ?_, ?_⟩
  · dsimp only
    rw [MaskTable.prefixCount_succ]
    by_cases hp : MaskTable.population a.L mask = a.m
    · have hge : a.k0Sq ≤ cnt := by omega
      rw [ite_eq_left hp]
      rw [hcnt] at hge ⊢
      omega
    · rw [ite_eq_right hp, Nat.add_zero]
      exact hcnt
  · intro x hx
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | hxeq
    · rw [Function.update_of_ne (by omega)]
      exact hrank x hlt
    · rw [hxeq, Function.update_self]
      unfold MaskTable.lookup
      have hnot : ¬(mask < 2 ^ a.L ∧ MaskTable.population a.L mask = a.m ∧
          MaskTable.prefixCount a.L a.m mask < K0 a.L a.m * K0 a.L a.m) := by
        intro ⟨_, hp, hlt⟩
        rw [← hk0] at hlt
        exact hcond ⟨hp, by rw [hcnt]; omega⟩
      rw [ite_eq_right hnot]
  · intro gh hgh
    dsimp only
    have hpr : (MaskTable.pairRank gh).val < a.k0Sq := by
      rw [hk0]
      exact (finProdFinEquiv gh).isLt
    rw [Function.update_of_ne (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hgh with hlt | heq
    · exact hsel gh hlt
    · exfalso
      have hp : MaskTable.population a.L mask = a.m := by
        rw [← heq]
        exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (MaskTable.validMasks a.L a.m)
          (MaskTable.card_validMasks a.L a.m) (MaskTable.pairRank gh))).2
      have hlt_pr : MaskTable.prefixCount a.L a.m mask < a.k0Sq := by
        rw [← heq, MaskTable.prefixCount_selectedMask gh, hk0]
        exact (finProdFinEquiv gh).isLt
      exact hcond ⟨hp, by rw [hcnt]; omega⟩

/-- Exact specification for `buildMaskTablesProg`. -/
theorem buildMaskTablesProg_spec {w : ℕ} (a : MaskTableArgs) (pow2 : ℕ) (s : Memory.State)
    (hk0 : a.k0Sq = K0 a.L a.m * K0 a.L a.m) (hpow2 : pow2 = 2 ^ a.L)
    (hdisj : a.maskSelBase + a.k0Sq ≤ a.maskRankBase) (hfr : a.maskRankBase + pow2 ≤ s.frontier)
    (hfit : Fits w (a.maskRankBase + pow2 + a.L + a.k0Sq + 4)) :
    BuildMaskTablesSafe w (a, pow2) s ∧
  Memory.FramedTriple w s (buildMaskTablesProg (a, pow2)) (2 * pow2) (Set.Ico a.maskSelBase
  (a.maskSelBase + a.k0Sq) ∪ Set.Ico a.maskRankBase (a.maskRankBase + pow2)) fun _ t => t.frontier =
  s.frontier ∧ (∀ x < 2 ^ a.L, t.mem (a.maskRankBase + x) = MaskTable.lookup a.L a.m x) ∧ (∀ gh :
  Fin (K0 a.L a.m) × Fin (K0 a.L a.m), t.mem (a.maskSelBase + (MaskTable.pairRank gh).val) =
  (MaskTable.selectedMask gh).val) := by
  let S : Set ℕ := Set.Ico a.maskSelBase (a.maskSelBase + a.k0Sq) ∪ Set.Ico a.maskRankBase
   (a.maskRankBase + pow2)
  have hloop := Memory.FramedTriple.iterate (body := maskTableStep) (safe := MaskTableStepSafe)
    (w := w) (d := a) (c := 2) (n := pow2) (a₀ := (0, 0)) (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧
      (∀ x < 2 ^ a.L, t.mem (a.maskRankBase + x) = MaskTable.lookup a.L a.m x) ∧
      (∀ gh : Fin (K0 a.L a.m) × Fin (K0 a.L a.m),
        t.mem (a.maskSelBase + (MaskTable.pairRank gh).val) =
          (MaskTable.selectedMask gh).val))
    (fun k st t => t.frontier = s.frontier ∧ Prod.fst st = k ∧
      Prod.snd st = min (MaskTable.prefixCount a.L a.m k) a.k0Sq ∧
      (∀ x < k, t.mem (a.maskRankBase + x) = MaskTable.lookup a.L a.m x) ∧
      (∀ gh : Fin (K0 a.L a.m) × Fin (K0 a.L a.m), (MaskTable.selectedMask gh).val < k →
        t.mem (a.maskSelBase + (MaskTable.pairRank gh).val) = (MaskTable.selectedMask gh).val))
    ⟨rfl, rfl, by simp [MaskTable.prefixCount_zero], fun _ h => by omega, fun _ h => by omega⟩
    (fun k hk st t ⟨htfr, hmk, hcnt, hrank, hsel⟩ _ => by
      obtain ⟨mask, cnt⟩ := st
      dsimp only at hmk hcnt
      subst hmk
      have hcnt_le : cnt ≤ a.k0Sq := by rw [hcnt]; exact Nat.min_le_right _ _
      obtain ⟨hpop_safe, hpop⟩ := popcountProg_spec a.L mask t (hfit.of_le (by omega))
        (hfit.of_le (by omega))
      refine ⟨⟨hpop_safe, hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega)⟩, ?_⟩
      unfold maskTableStep
      dsimp only
      refine (Memory.FramedTriple.call_eq hpop (Set.empty_subset S) (c₂ := 2) ?_).mono
        (by omega) fun _ _ => id
      by_cases hcond : MaskTable.population a.L mask = a.m ∧ cnt < a.k0Sq
      · rw [ite_eq_left hcond]
        exact maskTableStep_hit_post a pow2 mask cnt s t hk0 hpow2 hdisj hfr hfit hk htfr hcnt
          hrank hsel hcond
      · rw [ite_eq_right hcond]
        exact maskTableStep_miss_post a pow2 mask cnt s t hk0 hpow2 hdisj hfr hfit hk htfr hcnt
          hrank hsel hcond)
    (fun _ t ⟨htfr, _, _, hrank, hsel⟩ _ =>
      ⟨htfr, fun x hx => hrank x (by omega),
        fun gh => hsel gh (by rw [hpow2]; exact (MaskTable.selectedMask gh).isLt)⟩)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨hsafe, ?_⟩
  unfold buildMaskTablesProg
  refine (Memory.FramedTriple.call htr subset_rfl fun _ _ h _ => Memory.FramedTriple.pure (c := 0)
    h).mono (by omega) fun _ _ => id
/-- Arguments for preparing a single Schönhage band array from a matrix buffer. -/
structure FillBandArgs where
  /-- Kronecker power `L`. -/
  L : ℕ
  /-- Outer matrix dimension `N`. -/
  N : ℕ
  /-- Inner thin dimension `D`. -/
  D : ℕ
  /-- Block count parameter `k0`. -/
  k0 : ℕ
  /-- Block side parameter `n0`. -/
  n0 : ℕ
  /-- Base address of the input matrix buffer. -/
  matBase : ℕ
  /-- Base address of the mask-rank table. -/
  rankBase : ℕ
  /-- Base address of the output `7^L` band array. -/
  bandBase : ℕ
/-- Word-level encoding of `FillBandArgs`. -/
word_enc_structure encFillBandArgs : FillBandArgs where
  L : wordWords, N : wordWords, D : wordWords, k0 : wordWords,
  n0 : wordWords, matBase : wordWords, rankBase : wordWords, bandBase : wordWords
instance : WordEncoding FillBandArgs := ⟨8, encFillBandArgs⟩
private def fillBandStepLeft (q : FillBandArgs × ℕ) : Memory.Prog ℕ := do
  let f := Prod.fst q
  let a := Prod.snd q
  let p ← partsProg (f.L, a)
  let mask := Prod.fst p
  let outer := Prod.fst (Prod.snd p)
  let inner := Prod.snd (Prod.snd p)
  let qv ← Memory.read (f.rankBase + mask)
  if qv = 0 then
    Memory.write (f.bandBase + a) 0
    pure (a + 1)
  else
    let b := (qv - 1) / f.k0
    let r := b * f.n0 + outer
    if r < f.N ∧ inner < f.D then
      let v ← Memory.read (f.matBase + (r * f.D + inner))
      Memory.write (f.bandBase + a) (2 * v)
      pure (a + 1)
    else
      Memory.write (f.bandBase + a) 0
      pure (a + 1)
private def fillBandStepRight (q : FillBandArgs × ℕ) : Memory.Prog ℕ := do
  let f := Prod.fst q
  let a := Prod.snd q
  let p ← partsProg (f.L, a)
  let mask := Prod.fst p
  let outer := Prod.fst (Prod.snd p)
  let inner := Prod.snd (Prod.snd p)
  let qv ← Memory.read (f.rankBase + mask)
  if qv = 0 then
    Memory.write (f.bandBase + a) 0
    pure (a + 1)
  else
    let b := (qv - 1) % f.k0
    let r := b * f.n0 + outer
    if r < f.N ∧ inner < f.D then
      let v ← Memory.read (f.matBase + (inner * f.N + r))
      Memory.write (f.bandBase + a) (2 * v)
      pure (a + 1)
    else
      Memory.write (f.bandBase + a) 0
      pure (a + 1)
private abbrev FillBandStepSafe (rightSide : Bool) (w : ℕ) (q : FillBandArgs × ℕ)
    (s : Memory.State) : Prop :=
  let f := Prod.fst q
  let a := Prod.snd q
  let p := BandDigits.parts f.L a
  let qv := s.mem (f.rankBase + p.mask)
  let b := if rightSide then (qv - 1) % f.k0 else (qv - 1) / f.k0
  let r := b * f.n0 + p.outer
  Fits w 2 ∧ iterationSafe partsStep PartsStepSafe w () f.L ⟨a, 0, 0, 0, 1, 1, 1⟩ s ∧
  0 < f.k0 ∧ Fits w (f.rankBase + p.mask) ∧ Fits w (f.bandBase + a) ∧ Fits w (a + 1) ∧ Fits w r ∧
  (qv ≠ 0 → r < f.N → p.inner < f.D →
    let addr := f.matBase + (if rightSide then p.inner * f.N + r else r * f.D + p.inner)
    Fits w addr ∧ Fits w (2 * s.mem addr)) ∧
  (Memory.spec 0).clientResult s (partsProg (f.L, a)) = (p.mask, (p.outer, p.inner)) ∧
  (Memory.spec 0).clientState s (partsProg (f.L, a)) = s
private theorem fillBandStepLeft_realizes : Realizes .exact fillBandStepLeft WordEncoding.encode
  WordEncoding.encode (FillBandStepSafe false) (fun q _ => (Prod.fst q).L + 1) := by
  unfold fillBandStepLeft; realize [partsProg_realizes]; all_goals
    rcases h with ⟨h1, h2, hk0, h3, h4, h5, h6, h7, hres, hst⟩
    simp only [hres, hst,
     Bool.false_eq_true, ↓reduceIte] at *
    first
    | exact h1.of_le (by omega) | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
    | exact (h7 ‹_› ‹_› ‹_›).1 | exact (h7 ‹_› ‹_› ‹_›).2 | omega
private theorem fillBandStepRight_realizes : Realizes .exact fillBandStepRight WordEncoding.encode
  WordEncoding.encode (FillBandStepSafe true) (fun q _ => (Prod.fst q).L + 1) := by
  unfold fillBandStepRight; realize [partsProg_realizes]; all_goals
    rcases h with ⟨h1, h2, hk0, h3, h4, h5, h6, h7, hres, hst⟩
    simp only [hres, hst, ↓reduceIte]
     at *
    first
    | exact h1.of_le (by omega) | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
    | exact (h7 ‹_› ‹_› ‹_›).1 | exact (h7 ‹_› ‹_› ‹_›).2 | omega
/-- Program populating the left (`false`) or right (`true`) `7^L` Schönhage band array. -/
def fillBandProg (rightSide : Bool) (d : FillBandArgs × ℕ) : Memory.Prog Unit := do
  let _ ← iterate (if rightSide then fillBandStepRight else fillBandStepLeft) (Prod.fst d)
    (Prod.snd d) 0
  pure ()
/-- Realization safety predicate for `fillBandProg`. -/
def FillBandSafe (rightSide : Bool) (w : ℕ) (d : FillBandArgs × ℕ) (s : Memory.State) : Prop :=
  iterationSafe (if rightSide then fillBandStepRight else fillBandStepLeft)
    (FillBandStepSafe rightSide) w (Prod.fst d) (Prod.snd d) 0 s
/-- Uniform `Realizes .exact` certificate for `fillBandProg`. -/
theorem fillBandProg_realizes (rightSide : Bool) : Realizes .exact (fillBandProg rightSide)
    WordEncoding.encode WordEncoding.encode (FillBandSafe rightSide)
    (fun d _ => Prod.snd d * ((Prod.fst d).L + 2)) := by
  cases rightSide
  · unfold fillBandProg
    simp only [Bool.false_eq_true, ↓reduceIte]
    realize
     [fillBandStepLeft_realizes]
    · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
    · rw [iterationWork_fst (f := fun a : FillBandArgs => a.L + 1)]
  · unfold fillBandProg
    simp only [↓reduceIte]
    realize [fillBandStepRight_realizes]
    · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
    · rw [iterationWork_fst (f := fun a : FillBandArgs => a.L + 1)]
private theorem fillBandStep_write_branch {w : ℕ} (rightSide : Bool) (f : FillBandArgs) (m A k : ℕ)
    (s t : Memory.State) (hk0 : f.k0 = K0 f.L m) (hn0 : f.n0 = N0 f.L m)
    (hmat_fr : f.matBase + f.N * f.D ≤ s.frontier) (hdisj_mat : f.matBase + f.N * f.D ≤ f.bandBase ∨
      f.bandBase + 7 ^ f.L ≤ f.matBase)
    (hmat_le : ∀ idx < f.N * f.D, s.mem (f.matBase + idx) ≤ A)
    (hfit : Fits w (2 * A + 5 * 4 ^ f.L + s.frontier + f.k0 * f.n0 + 16))
    (htfr : t.frontier = s.frontier)
    (hframe : ∀ x < s.frontier, x ∉ Set.Ico f.bandBase (f.bandBase + 7 ^ f.L) → t.mem x = s.mem x)
    (hrank_mem : t.mem (f.rankBase + (BandDigits.parts f.L k).mask) =
      MaskTable.lookup f.L m (BandDigits.parts f.L k).mask)
    (hidx_lt : ∀ r inner, r < f.N → inner < f.D →
      (if rightSide then inner * f.N + r else r * f.D + inner) < f.N * f.D)
    (hpost_write : ∀ val : ℕ,
      val = Signed.encode (BandPreparation.bandValue f.L m f.N 0 rightSide
        (fun r inner => if r < f.N ∧ inner < f.D then
          (s.mem (f.matBase + if rightSide then inner * f.N + r else r * f.D + inner) : ℤ)
          else 0) k) → Fits w val →
      Memory.FramedTriple w t (do Memory.write (f.bandBase + k) val; pure (k + 1)) 1
        (Set.Ico f.bandBase (f.bandBase + 7 ^ f.L))
        fun a' t' => t'.frontier = s.frontier ∧ a' = k + 1 ∧ ∀ j < k + 1, t'.mem (f.bandBase + j) =
          Signed.encode (BandPreparation.bandValue f.L m f.N 0 rightSide
            (fun r inner => if r < f.N ∧ inner < f.D then
              (s.mem (f.matBase + if rightSide then inner * f.N + r else r * f.D + inner) : ℤ)
              else 0) j)) :
    let q := t.mem (f.rankBase + (BandDigits.parts f.L k).mask)
    let b := if rightSide then (q - 1) % f.k0 else (q - 1) / f.k0
    let r := b * f.n0 + (BandDigits.parts f.L k).outer
    let inner := (BandDigits.parts f.L k).inner
    Memory.FramedTriple w t
      (if q = 0 then do Memory.write (f.bandBase + k) 0; pure (k + 1)
       else if r < f.N ∧ inner < f.D then do
         let v ← Memory.read (f.matBase + if rightSide then inner * f.N + r else r * f.D + inner)
         Memory.write (f.bandBase + k) (2 * v)
         pure (k + 1)
       else do Memory.write (f.bandBase + k) 0; pure (k + 1))
      2 (Set.Ico f.bandBase (f.bandBase + 7 ^ f.L))
      fun a' t' => t'.frontier = s.frontier ∧ a' = k + 1 ∧ ∀ j < k + 1, t'.mem (f.bandBase + j) =
        Signed.encode (BandPreparation.bandValue f.L m f.N 0 rightSide
          (fun r inner => if r < f.N ∧ inner < f.D then
            (s.mem (f.matBase + if rightSide then inner * f.N + r else r * f.D + inner) : ℤ)
            else 0) j) := by
  intro q b r inner
  let matFn : ℕ → ℕ → ℤ := fun r inner =>
    if r < f.N ∧ inner < f.D then
      (s.mem (f.matBase + if rightSide then inner * f.N + r else r * f.D + inner) : ℤ) else 0
  let S : Set ℕ := Set.Ico f.bandBase (f.bandBase + 7 ^ f.L)
  have hzero_enc : (0 : ℕ) = Signed.encode 0 := rfl
  have hpos_enc : ∀ n : ℕ, 2 * n = Signed.encode (n : ℤ) := fun n => by
    unfold Signed.encode
    simp
  by_cases hq0 : q = 0
  · rw [ite_eq_left hq0]
    refine (hpost_write 0 ?_ (hfit.of_le (by omega))).mono (by omega) fun _ _ => id
    dsimp only [q] at hq0
    dsimp only [BandPreparation.bandValue]
    rw [← hrank_mem, hq0, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right hq0]
    dsimp only [q] at hq0
    by_cases hbounds : r < f.N ∧ inner < f.D
    · rw [ite_eq_left hbounds]
      have hlt := hidx_lt r inner hbounds.1 hbounds.2
      have hmem_eq : t.mem (f.matBase + if rightSide then inner * f.N + r else r * f.D + inner) =
          s.mem (f.matBase + if rightSide then inner * f.N + r else r * f.D + inner) :=
        hframe _ (by omega)
          (by rcases hdisj_mat with h | h <;> simp only [Set.mem_Ico] <;> omega)
      have hvle := hmat_le _ hlt
      refine (Memory.FramedTriple.read_bind (by rw [htfr]; omega) (c := 1) ?_).mono
        (by omega) fun _ _ => id
      refine hpost_write _ ?_ (by rw [hmem_eq]; exact hfit.of_le (by omega))
      rw [hmem_eq, hpos_enc]
      congr 1
      dsimp only [BandPreparation.bandValue]
      rw [← hrank_mem, ite_eq_right hq0]
      cases rightSide <;>
        simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, ← hk0, ← hn0] <;>
        (change _ = if r < f.N then matFn r inner else 0; rw [ite_eq_left hbounds.1];
         simp only [matFn, hbounds, and_self, ↓reduceIte, Bool.false_eq_true])
    · rw [ite_eq_right hbounds]
      refine (hpost_write 0 ?_ (hfit.of_le (by omega))).mono (by omega) fun _ _ => id
      conv_lhs => rw [hzero_enc]
      congr 1
      dsimp only [BandPreparation.bandValue]
      rw [← hrank_mem, ite_eq_right hq0]
      cases rightSide <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, ← hk0, ← hn0];
         change 0 = if r < f.N then matFn r inner else 0;
         by_cases hr : r < f.N
         · rw [ite_eq_left hr]; simp only [matFn, hbounds, ↓reduceIte]
         · rw [ite_eq_right hr])
private theorem fillBand_idx_lt (rightSide : Bool) {N D r inner : ℕ} (hr : r < N)
    (hi : inner < D) : (if rightSide then inner * N + r else r * D + inner) < N * D := by
  cases rightSide <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · calc r * D + inner < (r + 1) * D := by nlinarith
      _ ≤ N * D := Nat.mul_le_mul_right D hr
  · calc inner * N + r < (inner + 1) * N := by nlinarith
      _ ≤ D * N := Nat.mul_le_mul_right N hi
      _ = N * D := Nat.mul_comm _ _

private theorem fillBandStep_safe_k {w : ℕ} (rightSide : Bool) (f : FillBandArgs) (m A k : ℕ)
    (s t : Memory.State) (hk0_pos : 0 < f.k0) (hk0 : f.k0 = K0 f.L m)
    (hrank_fr : f.rankBase + 2 ^ f.L ≤ s.frontier)
    (hmat_fr : f.matBase + f.N * f.D ≤ s.frontier) (hband_fr : f.bandBase + 7 ^ f.L ≤ s.frontier)
    (hdisj_mat : f.matBase + f.N * f.D ≤ f.bandBase ∨ f.bandBase + 7 ^ f.L ≤ f.matBase)
    (hmat_le : ∀ idx < f.N * f.D, s.mem (f.matBase + idx) ≤ A)
    (hfit : Fits w (2 * A + 5 * 4 ^ f.L + s.frontier + f.k0 * f.n0 + 16))
    (hk : k < 7 ^ f.L) (htfr : t.frontier = s.frontier)
    (hframe : ∀ x < s.frontier, x ∉ Set.Ico f.bandBase (f.bandBase + 7 ^ f.L) →
      t.mem x = s.mem x)
    (hrank_mem : t.mem (f.rankBase + (BandDigits.parts f.L k).mask) =
      MaskTable.lookup f.L m (BandDigits.parts f.L k).mask)
    (hp_safe : Fits w 1 ∧
      iterationSafe partsStep PartsStepSafe w () f.L ⟨k, 0, 0, 0, 1, 1, 1⟩ t)
    (hp_res : (Memory.spec w).clientResult t (partsProg (f.L, k)) =
      ((BandDigits.parts f.L k).mask,
        ((BandDigits.parts f.L k).outer, (BandDigits.parts f.L k).inner)) ∧
      (Memory.spec w).clientState t (partsProg (f.L, k)) = t) :
    FillBandStepSafe rightSide w (f, k) t := by
  have hpb := BandDigits.parts_bounds f.L k
  have hqv_le : t.mem (f.rankBase + (BandDigits.parts f.L k).mask) ≤ f.k0 * f.k0 := by
    rw [hrank_mem]
    unfold MaskTable.lookup
    split_ifs with hc
    · rw [hk0]
      omega
    · omega
  have hb_lt : (if rightSide then (t.mem (f.rankBase + (BandDigits.parts f.L k).mask) - 1) % f.k0
      else (t.mem (f.rankBase + (BandDigits.parts f.L k).mask) - 1) / f.k0) < f.k0 := by
    cases rightSide
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hk0sq : 1 ≤ f.k0 * f.k0 := Nat.mul_pos hk0_pos hk0_pos
      exact Nat.div_lt_of_lt_mul (by omega)
    · simp only [↓reduceIte]
      exact Nat.mod_lt _ hk0_pos
  have hr_le : (if rightSide then (t.mem (f.rankBase + (BandDigits.parts f.L k).mask) - 1) % f.k0
      else (t.mem (f.rankBase + (BandDigits.parts f.L k).mask) - 1) / f.k0) * f.n0 +
      (BandDigits.parts f.L k).outer ≤ f.k0 * f.n0 + 4 ^ f.L := by
    have h1 : _ * f.n0 ≤ f.k0 * f.n0 := Nat.mul_le_mul_right f.n0 hb_lt.le
    have h2 : (BandDigits.parts f.L k).outer < 4 ^ f.L :=
      hpb.2.1.trans_le (Nat.pow_le_pow_left (by decide : 3 ≤ 4) f.L)
    omega
  have h2le : 2 ^ f.L ≤ 4 ^ f.L := Nat.pow_le_pow_left (by decide : 2 ≤ 4) f.L
  have hres0 : (Memory.spec 0).clientResult t (partsProg (f.L, k)) = ((BandDigits.parts f.L k).mask,
      ((BandDigits.parts f.L k).outer, (BandDigits.parts f.L k).inner)) := by
    rw [← clientResult_width w]
    exact hp_res.1
  have hst0 : (Memory.spec 0).clientState t (partsProg (f.L, k)) = t := by
    rw [← clientState_width w]
    exact hp_res.2
  refine ⟨hfit.of_le (by omega), hp_safe.2, hk0_pos, hfit.of_le (by dsimp only; omega),
    hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
    hfit.of_le (by dsimp only; exact hr_le.trans (by omega)), fun _ hr hi => ?_, hres0, hst0⟩
  dsimp only at hr hi ⊢
  set idx := if rightSide then (BandDigits.parts f.L k).inner * f.N + ((if rightSide then
    (t.mem (f.rankBase + (BandDigits.parts f.L k).mask) - 1) % f.k0 else (t.mem (f.rankBase +
    (BandDigits.parts f.L k).mask) - 1) / f.k0) * f.n0 + (BandDigits.parts f.L k).outer) else
    ((if rightSide then (t.mem (f.rankBase + (BandDigits.parts f.L k).mask) - 1) % f.k0 else
    (t.mem (f.rankBase + (BandDigits.parts f.L k).mask) - 1) / f.k0) * f.n0 + (BandDigits.parts f.L
    k).outer) * f.D + (BandDigits.parts f.L k).inner
  have hlt : idx < f.N * f.D := fillBand_idx_lt rightSide hr hi
  have hmem_eq : t.mem (f.matBase + idx) = s.mem (f.matBase + idx) :=
    hframe _ (by omega) (by rcases hdisj_mat with h | h <;> simp <;> omega)
  have hvle := hmat_le _ hlt
  rw [hmem_eq]
  exact ⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩

/-- Exact specification for `fillBandProg`. -/
theorem fillBandProg_spec {w : ℕ} (rightSide : Bool) (f : FillBandArgs) (m A : ℕ) (s :
  Memory.State) (hmL : m ≤ f.L) (hk0 : f.k0 = K0 f.L m) (hn0 : f.n0 = N0 f.L m) (hrank_fr :
  f.rankBase + 2 ^ f.L ≤ s.frontier) (hmat_fr : f.matBase + f.N * f.D ≤ s.frontier) (hband_fr :
  f.bandBase + 7 ^ f.L ≤ s.frontier) (hdisj_rank : f.rankBase + 2 ^ f.L ≤ f.bandBase ∨ f.bandBase +
  7 ^ f.L ≤ f.rankBase) (hdisj_mat : f.matBase + f.N * f.D ≤ f.bandBase ∨ f.bandBase + 7 ^ f.L ≤
  f.matBase) (hrank : ∀ x < 2 ^ f.L, s.mem (f.rankBase + x) = MaskTable.lookup f.L m x) (hmat_le : ∀
  idx < f.N * f.D, s.mem (f.matBase + idx) ≤ A) (hfit : Fits w (2 * A + 5 * 4 ^ f.L + s.frontier +
  f.k0 * f.n0 + 16)) :
    let matFn : ℕ → ℕ → ℤ := fun r inner =>
      if r < f.N ∧ inner < f.D then
        (s.mem (f.matBase + if rightSide then inner * f.N + r else r * f.D + inner) : ℤ)
      else 0
    FillBandSafe rightSide w (f, 7 ^ f.L) s ∧
    Memory.FramedTriple w s (fillBandProg rightSide (f, 7 ^ f.L)) (3 * 7 ^ f.L)
      (Set.Ico f.bandBase (f.bandBase + 7 ^ f.L))
      fun _ t =>
        t.frontier = s.frontier ∧ ∀ a < 7 ^ f.L, t.mem (f.bandBase + a) =
          Signed.encode (BandPreparation.bandValue f.L m f.N 0 rightSide matFn a) := by
  intro matFn
  let S : Set ℕ := Set.Ico f.bandBase (f.bandBase + 7 ^ f.L)
  have hk0_pos : 0 < f.k0 := hk0 ▸ K0_pos hmL
  have hloop := Memory.FramedTriple.iterate
    (body := if rightSide then fillBandStepRight else fillBandStepLeft)
    (safe := FillBandStepSafe rightSide) (w := w) (d := f) (c := 3) (n := 7 ^ f.L) (a₀ := 0)
    (s := s) (S := S)
    (Q := fun _ t => t.frontier = s.frontier ∧ ∀ a < 7 ^ f.L, t.mem (f.bandBase + a) =
        Signed.encode (BandPreparation.bandValue f.L m f.N 0 rightSide matFn a))
    (fun k a t => t.frontier = s.frontier ∧ a = k ∧ ∀ j < k, t.mem (f.bandBase + j) =
        Signed.encode (BandPreparation.bandValue f.L m f.N 0 rightSide matFn j))
    ⟨rfl, rfl, fun _ h => by omega⟩
    (fun k hk a t ⟨htfr, hak, hdone⟩ ⟨_, hframe⟩ => by
      subst a
      obtain ⟨hp_safe, hp_tr⟩ := partsProg_spec f.L k t (hfit.of_le (by omega))
        (hfit.of_le (by omega))
      have hp_res := (framedTriple_with_realization hp_tr).post
      have hpb := BandDigits.parts_bounds f.L k
      have hrank_mem : t.mem (f.rankBase + (BandDigits.parts f.L k).mask) =
          MaskTable.lookup f.L m (BandDigits.parts f.L k).mask := by
        rw [hframe _ (by omega)
          (by dsimp only [S]; rcases hdisj_rank with h | h <;> simp <;> omega)]
        exact hrank _ hpb.1
      have hsafe_k := fillBandStep_safe_k rightSide f m A k s t hk0_pos hk0 hrank_fr hmat_fr
        hband_fr
        hdisj_mat hmat_le hfit hk htfr hframe hrank_mem hp_safe ⟨hp_res.2.2.1, hp_res.2.2.2⟩
      refine ⟨hsafe_k, ?_⟩
      have hpost_write : ∀ (val : ℕ),
          val = Signed.encode (BandPreparation.bandValue f.L m f.N 0 rightSide matFn k) →
          Fits w val →
          Memory.FramedTriple w t (do Memory.write (f.bandBase + k) val; pure (k + 1)) 1 S
            fun a' t' =>
              t'.frontier = s.frontier ∧ a' = k + 1 ∧ ∀ j < k + 1, t'.mem (f.bandBase + j) =
              Signed.encode (BandPreparation.bandValue f.L m f.N 0 rightSide matFn j) := by
        intro val hval hvalfit
        refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (k + 1)) (by omega)
          hvalfit (show f.bandBase + k ∈ S from ⟨by omega, by omega⟩)
          (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
        refine ⟨htfr, rfl, fun j hj => ?_⟩
        dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · rw [Function.update_of_ne (by omega)]
          exact hdone j hlt
        · rw [Function.update_self, hval]
      have hbr := fillBandStep_write_branch rightSide f m A k s t hk0 hn0 hmat_fr hdisj_mat hmat_le
        hfit htfr hframe hrank_mem (fun _ _ hr hi => fillBand_idx_lt rightSide hr hi) hpost_write
      cases rightSide <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hbr ⊢;
         first | unfold fillBandStepLeft | unfold fillBandStepRight;
         dsimp only;
         refine (Memory.FramedTriple.call_eq hp_tr (Set.empty_subset S) (c₂ := 3) ?_).mono
           (by omega) fun _ _ => id;
         exact (Memory.FramedTriple.read_bind (by omega) (c := 2) hbr).mono (by omega) fun _ _ =>
           id))
    (fun _ t ⟨htfr, _, hdone⟩ _ => ⟨htfr, hdone⟩)
  exact ⟨hloop.1, by
    unfold fillBandProg
    exact (framedTriple_discard_unit hloop.2).mono (by omega) fun _ _ => id⟩
private def encodeCellLeft (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let grp := Prod.fst (Prod.fst d)
  let stride := Prod.snd (Prod.fst d)
  let t := Prod.snd d
  if t = 9 then
    let v0 ← Memory.read grp
    let v1 ← Memory.read (grp + stride)
    let v2 ← Memory.read (grp + 2 * stride)
    let s1 ← signedAddProg (v0, v1)
    let s2 ← signedAddProg (s1, v2)
    signedNegProg s2
  else
    let i := t / 3
    let j := t % 3
    let base ← Memory.read (grp + i * stride)
    if j = 2 then pure base
    else if i < 2 then
      let p ← Memory.read (grp + (3 + 2 * i + j) * stride)
      signedAddProg (base, p)
    else
      let p0 ← Memory.read (grp + (3 + j) * stride)
      let p1 ← Memory.read (grp + (5 + j) * stride)
      let s1 ← signedSubProg (base, p0)
      signedSubProg (s1, p1)
private def encodeCellRight (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let grp := Prod.fst (Prod.fst d)
  let stride := Prod.snd (Prod.fst d)
  let t := Prod.snd d
  if t = 9 then
    let v0 ← Memory.read grp
    let v1 ← Memory.read (grp + stride)
    let v2 ← Memory.read (grp + 2 * stride)
    let s1 ← signedAddProg (v0, v1)
    signedAddProg (s1, v2)
  else
    let i := t / 3
    let j := t % 3
    let base ← Memory.read (grp + j * stride)
    if i = 2 then pure base
    else if j < 2 then
      let q ← Memory.read (grp + (3 + 2 * i + j) * stride)
      signedAddProg (base, q)
    else
      let q0 ← Memory.read (grp + (3 + 2 * i) * stride)
      let q1 ← Memory.read (grp + (4 + 2 * i) * stride)
      let s1 ← signedSubProg (base, q0)
      signedSubProg (s1, q1)
private abbrev EncodeCellSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let grp := Prod.fst (Prod.fst d)
  let stride := Prod.snd (Prod.fst d)
  let t := Prod.snd d
  t < 10 ∧ Fits w 9 ∧ Fits w (grp + 7 * stride) ∧
  ∃ B : ℕ, (∀ k < 7, s.mem (grp + k * stride) ≤ B) ∧ Fits w (8 * B + 8)
private theorem encodeCell_safe_basic {w grp stride t : ℕ} {s : Memory.State}
    (h : EncodeCellSafe w ((grp, stride), t) s) :
    t < 10 ∧ (∀ c ≤ 9, Fits w c) ∧ (∀ c ≤ 7, Fits w (grp + c * stride)) ∧
    ∃ B : ℕ, s.mem grp ≤ B ∧ s.mem (grp + stride) ≤ B ∧ s.mem (grp + 2 * stride) ≤ B ∧
      (∀ k < 7, s.mem (grp + k * stride) ≤ B) ∧ Fits w (8 * B + 8) := by
  obtain ⟨ht, hf9, hfa, B, hB, hfB⟩ := h
  refine ⟨ht, fun _ hc => hf9.of_le hc,
    fun _ hc => hfa.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right stride hc) grp),
    B, by simpa using hB 0 (by decide), by simpa using hB 1 (by decide), hB 2 (by decide),
    hB, hfB⟩
private theorem encodeCellLeft_realizes : Realizes .exact encodeCellLeft WordEncoding.encode
  WordEncoding.encode EncodeCellSafe (fun _ _ => 0) := by
  unfold encodeCellLeft
  realize [signedAddProg_realizes, signedSubProg_realizes, signedNegProg_realizes]
  all_goals
    rcases d with ⟨⟨grp, stride⟩, t⟩
    obtain ⟨ht10, hfc, hfa, B, h0, h1, h2, hB, hfitB⟩ := encodeCell_safe_basic h
    try dsimp only at *
    first
    | omega
    | exact hfc _ (by omega)
    | exact hfa _ (by omega)
    | exact h.2.2.1.of_le (by nlinarith)
    | (have ha1 := clientResult_signedAddProg_le s (s.mem grp) (s.mem (grp + stride))
       have ha2 := clientResult_signedAddProg_le
         ((Memory.spec 0).clientState s (signedAddProg (s.mem grp, s.mem (grp + stride))))
         ((Memory.spec 0).clientResult s (signedAddProg (s.mem grp, s.mem (grp + stride))))
         (s.mem (grp + 2 * stride))
       first
       | exact hfitB.of_le (by omega)
       | (have hbi := hB (t / 3) (by omega)
          have hp := hB (3 + 2 * (t / 3) + t % 3) (by omega)
          exact hfitB.of_le (by omega))
       | (have hbi := hB (t / 3) (by omega)
          have hp0 := hB (3 + t % 3) (by omega)
          have hp1 := hB (5 + t % 3) (by omega)
          have hs1 := clientResult_signedSubProg_le s (s.mem (grp + t / 3 * stride))
            (s.mem (grp + (3 + t % 3) * stride))
          exact hfitB.of_le (by omega)))
private theorem encodeCellRight_realizes : Realizes .exact encodeCellRight WordEncoding.encode
  WordEncoding.encode EncodeCellSafe (fun _ _ => 0) := by
  unfold encodeCellRight
  realize [signedAddProg_realizes, signedSubProg_realizes]
  all_goals
    rcases d with ⟨⟨grp, stride⟩, t⟩
    obtain ⟨ht10, hfc, hfa, B, h0, h1, h2, hB, hfitB⟩ := encodeCell_safe_basic h
    try dsimp only at *
    first
    | exact hfc _ (by omega)
    | exact hfa _ (by omega)
    | exact h.2.2.1.of_le (by nlinarith)
    | omega
    | (have ha1 := clientResult_signedAddProg_le s (s.mem grp) (s.mem (grp + stride))
       have hbj := hB (t % 3) (by omega)
       first
       | exact hfitB.of_le (by omega)
       | (have hq := hB (3 + 2 * (t / 3) + t % 3) (by omega)
          exact hfitB.of_le (by omega))
       | (have hq0 := hB (3 + 2 * (t / 3)) (by omega)
          have hq1 := hB (4 + 2 * (t / 3)) (by omega)
          have hs1 := clientResult_signedSubProg_le s (s.mem (grp + t % 3 * stride))
            (s.mem (grp + (3 + 2 * (t / 3)) * stride))
          exact hfitB.of_le (by omega)))
/-- Framed-triple specification for signed zig-zag integer addition. -/
theorem signedAdd_ft {w : ℕ} (s : Memory.State) (a b : ℤ) :
    Memory.FramedTriple w s (signedAddProg (Signed.encode a, Signed.encode b)) 0 ∅
      fun r st => r = Signed.encode (a + b) ∧ st = s :=
  framedTriple_iff_realization.mpr ⟨validHistory_signedAddProg w s _,
    (memoryCost_signedAddProg _ s).le,
    (congrArg (Memory.Modifies ∅ s) (clientState_signedAddProg s _)).mpr (.refl ∅ s),
    clientResult_signedAddProg s a b, clientState_signedAddProg s _⟩
private theorem signedSub_ft {w : ℕ} (s : Memory.State) (a b : ℤ) :
    Memory.FramedTriple w s (signedSubProg (Signed.encode a, Signed.encode b)) 0 ∅
      fun r st => r = Signed.encode (a - b) ∧ st = s :=
  framedTriple_iff_realization.mpr ⟨validHistory_signedSubProg w s _,
    (memoryCost_signedSubProg _ s).le,
    (congrArg (Memory.Modifies ∅ s) (clientState_signedSubProg s _)).mpr (.refl ∅ s),
    clientResult_signedSubProg s a b, clientState_signedSubProg s _⟩
private theorem signedNeg_ft {w : ℕ} (s : Memory.State) (a : ℤ) :
    Memory.FramedTriple w s (signedNegProg (Signed.encode a)) 0 ∅
      fun r st => r = Signed.encode (-a) ∧ st = s :=
  framedTriple_iff_realization.mpr ⟨validHistory_signedNegProg w s _,
    (memoryCost_signedNegProg _ s).le,
    (congrArg (Memory.Modifies ∅ s) (clientState_signedNegProg s _)).mpr (.refl ∅ s),
    clientResult_signedNegProg s a, clientState_signedNegProg s _⟩
private theorem read2_add_ft {w : ℕ} {s : Memory.State} {addr1 addr2 : ℕ} {a b : ℤ}
    (h1 : addr1 < s.frontier) (h2 : addr2 < s.frontier)
    (hm1 : s.mem addr1 = Signed.encode a) (hm2 : s.mem addr2 = Signed.encode b) :
    Memory.FramedTriple w s
      (do let u ← Memory.read addr1; let v ← Memory.read addr2; signedAddProg (u, v))
      3 ∅ fun r st => r = Signed.encode (a + b) ∧ st = s :=
  (Memory.FramedTriple.read_bind h1 (Memory.FramedTriple.read_bind h2
    (by simpa only [hm1, hm2] using signedAdd_ft (w := w) s a b))).mono (by omega) fun _ _ => id
private theorem read3_sub_ft {w : ℕ} {s : Memory.State} {a1 a2 a3 : ℕ} {v1 v2 v3 : ℤ}
    (h1 : a1 < s.frontier) (h2 : a2 < s.frontier) (h3 : a3 < s.frontier)
    (hm1 : s.mem a1 = Signed.encode v1) (hm2 : s.mem a2 = Signed.encode v2)
    (hm3 : s.mem a3 = Signed.encode v3) :
    Memory.FramedTriple w s
      (do
        let u1 ← Memory.read a1; let u2 ← Memory.read a2; let u3 ← Memory.read a3
        let d1 ← signedSubProg (u1, u2); signedSubProg (d1, u3))
      3 ∅ fun r st => r = Signed.encode (v1 - v2 - v3) ∧ st = s :=
  (Memory.FramedTriple.read_bind h1 (Memory.FramedTriple.read_bind h2
    (Memory.FramedTriple.read_bind h3 (Memory.FramedTriple.call_eq
      (by simpa only [hm1, hm2] using signedSub_ft (w := w) s v1 v2) (Set.empty_subset _)
      (by simpa only [hm3] using signedSub_ft (w := w) s (v1 - v2) v3))))).mono
    (by omega) fun _ _ => id
private theorem encodeCell_coeff_eval (rightSide : Bool) (vals : ℕ → ℤ) (t0 : Fin 10) :
    (∑ k ∈ Finset.range 7, CoordinateTransform.table (Encoding.coefficients rightSide) t0.val k *
      vals k) =
    if rightSide then
      match t0.val with
      | 0 => vals 0 + vals 3 | 1 => vals 1 + vals 4 | 2 => vals 2 - vals 3 - vals 4
      | 3 => vals 0 + vals 5 | 4 => vals 1 + vals 6 | 5 => vals 2 - vals 5 - vals 6
      | 6 => vals 0 | 7 => vals 1 | 8 => vals 2 | _ => vals 0 + vals 1 + vals 2
    else
      match t0.val with
      | 0 => vals 0 + vals 3 | 1 => vals 0 + vals 4 | 2 => vals 0
      | 3 => vals 1 + vals 5 | 4 => vals 1 + vals 6 | 5 => vals 1
      | 6 => vals 2 - vals 3 - vals 5 | 7 => vals 2 - vals 4 - vals 6 | 8 => vals 2
      | _ => -(vals 0 + vals 1 + vals 2) := by
  have hsum7 : ∀ f : ℕ → ℤ, ∑ k ∈ Finset.range 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
    fun f => by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [hsum7]
  cases rightSide <;> fin_cases t0
  all_goals
    simp only [CoordinateTransform.table, Encoding.coefficients, Encoding.termAt, Encoding.leftAt,
      Encoding.rightAt, phi, xForm, pHat, pForm, psi, yForm, qHat, qForm, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte]
    simp only [sub_eq_add_neg, neg_add]
    norm_num
private theorem encodeCellRight_lt6_ft {w : ℕ} {grp stride t : ℕ} {vals : ℕ → ℤ} {s : Memory.State}
    (ht : t < 6) (haddr : ∀ k < 7, grp + k * stride < s.frontier)
    (hmem : ∀ k < 7, s.mem (grp + k * stride) = Signed.encode (vals k)) :
    Memory.FramedTriple w s (encodeCellRight ((grp, stride), t)) 3 ∅ fun r st =>
      r = Signed.encode (match t with
        | 0 => vals 0 + vals 3 | 1 => vals 1 + vals 4 | 2 => vals 2 - vals 3 - vals 4
        | 3 => vals 0 + vals 5 | 4 => vals 1 + vals 6 | _ => vals 2 - vals 5 - vals 6) ∧
      st = s := by
  unfold encodeCellRight
  dsimp only
  have hne9 : t ≠ 9 := by omega
  have hi2 : t / 3 ≠ 2 := by omega
  rw [ite_eq_right hne9]
  simp_rw [ite_eq_right hi2]
  by_cases hj2 : t % 3 < 2
  · simp_rw [ite_eq_left hj2]
    have hft := read2_add_ft (w := w) (haddr (t % 3) (by omega))
      (haddr (3 + 2 * (t / 3) + t % 3) (by omega))
      (hmem (t % 3) (by omega)) (hmem (3 + 2 * (t / 3) + t % 3) (by omega))
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl <;>
      simpa only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
        Nat.zero_mul, Nat.add_zero, Nat.one_mul] using hft
  · simp_rw [ite_eq_right hj2]
    have hft := read3_sub_ft (w := w) (haddr (t % 3) (by omega))
      (haddr (3 + 2 * (t / 3)) (by omega)) (haddr (4 + 2 * (t / 3)) (by omega))
      (hmem (t % 3) (by omega)) (hmem (3 + 2 * (t / 3)) (by omega))
      (hmem (4 + 2 * (t / 3)) (by omega))
    rcases (by omega : t = 2 ∨ t = 5) with rfl | rfl <;>
      simpa only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd,
        Nat.zero_mul, Nat.add_zero, Nat.one_mul] using hft

private theorem encodeCell_spec {w : ℕ} (rightSide : Bool) (grp stride t : ℕ) (vals : ℕ → ℤ) (s :
  Memory.State) (ht : t < 10) (hfr : grp + 7 * stride < s.frontier) (hmem : ∀ k < 7, s.mem (grp + k
  * stride) = Signed.encode (vals k)) (B : ℕ) (hB : ∀ k < 7, (vals k).natAbs ≤ B) (hfit : Fits w (16
  * B + 16 + grp + 7 * stride)) : EncodeCellSafe w ((grp, stride), t) s ∧ Memory.FramedTriple w s
  ((if rightSide then encodeCellRight else encodeCellLeft) ((grp, stride), t)) 3 ∅ fun r st => r =
  Signed.encode (∑ k ∈ Finset.range 7, CoordinateTransform.table (Encoding.coefficients rightSide) t
  k * vals k) ∧ st = s := by
  have hsafe : EncodeCellSafe w ((grp, stride), t) s := by
    refine ⟨ht, hfit.of_le (by omega), hfit.of_le (by dsimp only; omega), 2 * B + 1, fun k hk => ?_,
      hfit.of_le (by omega)⟩
    rw [hmem k hk]
    exact Signed.encode_le_two_mul_add_one (hB k hk)
  refine ⟨hsafe, ?_⟩
  have hmem0 : s.mem grp = Signed.encode (vals 0) := by simpa using hmem 0 (by decide)
  have hmem1 : s.mem (grp + stride) = Signed.encode (vals 1) := by simpa using hmem 1 (by decide)
  have haddr : ∀ k < 7, grp + k * stride < s.frontier := fun k hk => by
    have : k * stride ≤ 7 * stride := Nat.mul_le_mul_right stride (by omega)
    omega
  have hcoeff := encodeCell_coeff_eval rightSide vals ⟨t, ht⟩
  cases rightSide <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcoeff ⊢ <;> rw [hcoeff]
  · unfold encodeCellLeft
    dsimp only
    interval_cases t <;> simp only [Nat.reduceEqDiff, Nat.reduceDiv, Nat.reduceMod, Nat.reduceLT,
      Nat.reduceMul, Nat.reduceAdd, Nat.zero_mul, Nat.add_zero, Nat.one_mul, ↓reduceIte]
    · exact read2_add_ft (by simpa using haddr 0 (by decide)) (haddr 3 (by decide)) hmem0 (hmem 3
        (by decide))
    · exact read2_add_ft (by simpa using haddr 0 (by decide)) (haddr 4 (by decide)) hmem0 (hmem 4
        (by decide))
    · exact (Memory.FramedTriple.read_bind (by simpa using haddr 0 (by decide))
        (Memory.FramedTriple.pure (c := 0) ⟨hmem0, rfl⟩)).mono (by omega) fun _ _ => id
    · exact read2_add_ft (by simpa using haddr 1 (by decide)) (haddr 5 (by decide)) hmem1 (hmem 5
        (by decide))
    · exact read2_add_ft (by simpa using haddr 1 (by decide)) (haddr 6 (by decide)) hmem1 (hmem 6
        (by decide))
    · exact (Memory.FramedTriple.read_bind (by simpa using haddr 1 (by decide))
        (Memory.FramedTriple.pure (c := 0) ⟨hmem1, rfl⟩)).mono (by omega) fun _ _ => id
    · exact read3_sub_ft (haddr 2 (by decide)) (haddr 3 (by decide)) (haddr 5 (by decide))
        (hmem 2 (by decide)) (hmem 3 (by decide)) (hmem 5 (by decide))
    · exact read3_sub_ft (haddr 2 (by decide)) (haddr 4 (by decide)) (haddr 6 (by decide))
        (hmem 2 (by decide)) (hmem 4 (by decide)) (hmem 6 (by decide))
    · exact (Memory.FramedTriple.read_bind (haddr 2 (by decide))
        (Memory.FramedTriple.pure (c := 0) ⟨hmem 2 (by decide), rfl⟩)).mono (by omega) fun _ _ => id
    · exact (Memory.FramedTriple.read_bind (by simpa using haddr 0 (by decide))
        (Memory.FramedTriple.read_bind (by simpa using haddr 1 (by decide))
          (Memory.FramedTriple.read_bind (haddr 2 (by decide))
            (Memory.FramedTriple.call_eq (k := fun s1 => do
              let s2 ← signedAddProg (s1, s.mem (grp + 2 * stride))
              signedNegProg s2)
              (by simpa only [hmem0, hmem1] using signedAdd_ft s (vals 0) (vals 1))
              (Set.empty_subset _)
              (Memory.FramedTriple.call_eq (k := fun s2 => signedNegProg s2)
                (by simpa only [hmem 2 (by decide)] using signedAdd_ft s (vals 0 + vals 1) (vals 2))
                (Set.empty_subset _) (signedNeg_ft s (vals 0 + vals 1 + vals 2))))))).mono
        (by omega) fun _ _ => id
  · by_cases ht6 : t < 6
    · have hft := encodeCellRight_lt6_ft (w := w) ht6 haddr hmem
      interval_cases t <;> exact hft
    · unfold encodeCellRight
      dsimp only
      interval_cases t <;> simp only [Nat.reduceEqDiff, Nat.reduceDiv, Nat.reduceMod,
        Nat.zero_mul, Nat.add_zero, Nat.one_mul, ↓reduceIte]
      · exact (Memory.FramedTriple.read_bind (by simpa using haddr 0 (by decide))
          (Memory.FramedTriple.pure (c := 0) ⟨hmem0, rfl⟩)).mono (by omega) fun _ _ => id
      · exact (Memory.FramedTriple.read_bind (by simpa using haddr 1 (by decide))
          (Memory.FramedTriple.pure (c := 0) ⟨hmem1, rfl⟩)).mono (by omega) fun _ _ => id
      · exact (Memory.FramedTriple.read_bind (haddr 2 (by decide))
          (Memory.FramedTriple.pure (c := 0) ⟨hmem 2 (by decide), rfl⟩)).mono
          (by omega) fun _ _ => id
      · exact (Memory.FramedTriple.read_bind (by simpa using haddr 0 (by decide))
          (Memory.FramedTriple.read_bind (by simpa using haddr 1 (by decide))
            (Memory.FramedTriple.read_bind (haddr 2 (by decide)) (Memory.FramedTriple.call_eq
              (by simpa only [hmem0, hmem1] using signedAdd_ft (w := w) s (vals 0) (vals 1))
              (Set.empty_subset _)
              (by simpa only [hmem 2 (by decide)] using
                signedAdd_ft (w := w) s (vals 0 + vals 1) (vals 2)))))).mono
          (by omega) fun _ _ => id
private structure EncodeStageArgs where (src dst stride : ℕ)
private word_enc_structure encEncodeStageArgs : EncodeStageArgs where
  src : wordWords, dst : wordWords, stride : wordWords
private instance : WordEncoding EncodeStageArgs := ⟨3, encEncodeStageArgs⟩
private def encodeStageStep (rightSide : Bool) (q : EncodeStageArgs × ℕ) : Memory.Prog ℕ := do
  let e := Prod.fst q
  let cell := Prod.snd q
  let blk := cell / (10 * e.stride)
  let t := (cell / e.stride) % 10
  let suf := cell % e.stride
  let grp := e.src + (blk * 7 * e.stride + suf)
  let val ← (if rightSide then encodeCellRight else encodeCellLeft) ((grp, e.stride), t)
  Memory.write (e.dst + cell) val
  pure (cell + 1)
private abbrev EncodeStageStepSafe (w : ℕ) (q : EncodeStageArgs × ℕ) (s : Memory.State) : Prop :=
  let e := (Prod.fst q)
  let cell := (Prod.snd q)
  let blk := (cell / (10 * e.stride))
  let t :=
  ((cell / e.stride) % 10); let suf := (cell % e.stride); let grp := (e.src + (blk * 7 * e.stride +
  suf))
  0 < e.stride ∧ Fits w (10 * e.stride) ∧ Fits w (e.dst + cell) ∧ Fits w (cell + 1) ∧
  EncodeCellSafe w ((grp, e.stride), t) s
private theorem encodeStageStep_realizes (rightSide : Bool) : Realizes .exact (encodeStageStep
  rightSide) WordEncoding.encode WordEncoding.encode EncodeStageStepSafe (fun _ _ => 0) := by
  have hle : ∀ {w : ℕ} {d : EncodeStageArgs × ℕ} {s : Memory.State},
      EncodeStageStepSafe w d s →
      0 < d.1.stride ∧ Fits w (10 * d.1.stride) ∧ Fits w (d.1.dst + d.2) ∧ Fits w (d.2 + 1) ∧
      EncodeCellSafe w ((d.1.src + (d.2 / (10 * d.1.stride) * 7 * d.1.stride + d.2 % d.1.stride),
        d.1.stride), (d.2 / d.1.stride) % 10) s ∧
      d.2 / (10 * d.1.stride) * 7 ≤ d.2 / (10 * d.1.stride) * 7 * d.1.stride := fun h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, Nat.le_mul_of_pos_right _ h.1⟩
  cases rightSide
  · unfold encodeStageStep
    simp only [Bool.false_eq_true, ↓reduceIte]
    realize [encodeCellLeft_realizes]
    all_goals rcases hle h with ⟨_, h10, _, _, hc, _⟩; dsimp only [EncodeCellSafe] at hc; first
      | omega | exact h10.of_le (by omega) | exact hc.2.2.1.of_le (by omega)
  · unfold encodeStageStep
    simp only [↓reduceIte]
    realize [encodeCellRight_realizes]
    all_goals rcases hle h with ⟨_, h10, _, _, hc, _⟩; dsimp only [EncodeCellSafe] at hc; first
      | omega | exact h10.of_le (by omega) | exact hc.2.2.1.of_le (by omega)
private def encodeStageProg (rightSide : Bool) (d : EncodeStageArgs × ℕ) : Memory.Prog Unit := do
  let _ ← iterate (encodeStageStep rightSide) (Prod.fst d) (Prod.snd d) 0
  pure ()
private theorem encodeStageProg_realizes (rightSide : Bool) : Realizes .exact (encodeStageProg
  rightSide) WordEncoding.encode WordEncoding.encode (fun w d s => iterationSafe (encodeStageStep
  rightSide) EncodeStageStepSafe w (Prod.fst d) (Prod.snd d) 0 s) (fun d _ => Prod.snd d) := by
  unfold encodeStageProg
  realize [encodeStageStep_realizes rightSide]
  · exact iterationSafe_imp h (fun _ => rfl) (fun _ _ hs => hs)
private structure EncodeKronState where (src dst prefixes stride : ℕ)
private word_enc_structure encEncodeKronState : EncodeKronState where
  src : wordWords, dst : wordWords, prefixes : wordWords, stride : wordWords
private instance : WordEncoding EncodeKronState := ⟨4, encEncodeKronState⟩
private def encodeKronStep (rightSide : Bool) (q : Unit × EncodeKronState) :
    Memory.Prog EncodeKronState := do
  let st := Prod.snd q
  let stride' := st.stride / 7
  let nextPref := st.prefixes * 10
  let stageSize := nextPref * stride'
  encodeStageProg rightSide (⟨st.src, st.dst, stride'⟩, stageSize)
  pure ⟨st.dst, st.src, nextPref, stride'⟩
private abbrev EncodeKronStepSafe (rightSide : Bool) (w : ℕ) (q : Unit × EncodeKronState) (s :
  Memory.State) : Prop :=
  let st := (Prod.snd q)
  let stride' := (st.stride / 7)
  let nextPref :=
  (st.prefixes * 10); let stageSize := (nextPref * stride'); Fits w 10 ∧ Fits w nextPref ∧ Fits w
  stageSize ∧ iterationSafe (encodeStageStep rightSide) EncodeStageStepSafe w ⟨st.src, st.dst,
  stride'⟩ stageSize 0 s
private theorem encodeKronStep_realizes (rightSide : Bool) : Realizes .exact (encodeKronStep
  rightSide) WordEncoding.encode WordEncoding.encode (EncodeKronStepSafe rightSide) (fun q _ =>
  (Prod.snd q).prefixes * 10 * ((Prod.snd q).stride / 7)) := by
  unfold encodeKronStep; realize [encodeStageProg_realizes rightSide]; all_goals first
    | omega | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2 | exact h.1.of_le (by omega)
private def encodeKronProgImpl (rightSide : Bool) (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit := do
  let L := Prod.fst (Prod.fst d)
  let pow7 := Prod.snd (Prod.fst d)
  let buf0 := Prod.fst (Prod.snd d)
  let buf1 := Prod.snd (Prod.snd d)
  let _ ← iterate (encodeKronStep rightSide) () L ⟨buf0, buf1, 1, pow7⟩
  pure ()
/-- Kronecker coordinate-transform encoder mapping a `7^L` band array to a `10^L` leaf array. -/
def encodeKronProg (rightSide : Bool) (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog Unit :=
  encodeKronProgImpl rightSide d
private def EncodeKronSafeImpl (rightSide : Bool) (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  Fits w 1 ∧ Prod.snd (Prod.fst d) = 7 ^ Prod.fst (Prod.fst d) ∧
    iterationSafe (encodeKronStep rightSide) (EncodeKronStepSafe rightSide) w ()
      (Prod.fst (Prod.fst d)) ⟨Prod.fst (Prod.snd d), Prod.snd (Prod.snd d), 1,
        Prod.snd (Prod.fst d)⟩ s
/-- Realization safety predicate for `encodeKronProg`. -/
def EncodeKronSafe (rightSide : Bool) (w : ℕ) (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  EncodeKronSafeImpl rightSide w d s
/-- Uniform `Realizes .exact` certificate for `encodeKronProg`. -/
theorem encodeKronProg_realizes (rightSide : Bool) : Realizes .exact (encodeKronProg rightSide)
    WordEncoding.encode WordEncoding.encode (EncodeKronSafe rightSide)
    (fun ⟨⟨L, _⟩, _⟩ _ => L * (10 ^ L + 1)) := by
  unfold encodeKronProg encodeKronProgImpl
  realize [encodeKronStep_realizes rightSide]
  · exact h.1
  · exact iterationSafe_imp h.2.2 (fun _ => rfl) (fun _ _ hs => hs)
  · rcases d with ⟨⟨L, pow7⟩, ⟨buf0, buf1⟩⟩
    have hpow7 : pow7 = 7 ^ L := h.2.1
    have hbound : ∀ (n : ℕ) (st : EncodeKronState) (t : Memory.State),
        (∀ m ≤ n, st.prefixes * 10 ^ m * (st.stride / 7 ^ m) ≤ 10 ^ L) → iterationWork
        (encodeKronStep rightSide)
          (fun q _ => (Prod.snd q).prefixes * 10 * ((Prod.snd q).stride / 7)) () n st t ≤
          n * (10 ^ L + 1) := by
      intro n
      induction n with
      | zero => intro _ _ _; simp [iterationWork]
      | succ n ih =>
        intro st t hpow
        simp only [iterationWork]
        have hstep : st.prefixes * 10 * (st.stride / 7)
         ≤ 10 ^ L := (by simpa using hpow 1 (by omega))
        have hnxt_res : (Memory.spec
         0).clientResult t (encodeKronStep rightSide ((), st)) = ⟨st.dst, st.src, st.prefixes * 10,
         st.stride / 7⟩ := (by
         unfold encodeKronStep encodeStageProg; simp only [StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure])
        rw [hnxt_res]
        have hih := ih ⟨st.dst, st.src, st.prefixes * 10, st.stride / 7⟩
          ((Memory.spec 0).clientState t (encodeKronStep rightSide ((), st)))
          (fun m hm => by
            dsimp only
            have h1 := hpow (m + 1) (by omega)
            rw [Nat.div_div_eq_div_mul, ←
              pow_succ', mul_assoc st.prefixes 10 (10 ^ m), ← pow_succ']
            exact h1)
        rw [Nat.succ_mul]
        omega
    refine hbound L ⟨buf0, buf1, 1, pow7⟩ s fun m hm => ?_
    dsimp only
    rw [hpow7, one_mul,
     Nat.pow_div hm (by decide : 0 < 7)]
    simpa only [Nat.add_sub_of_le hm] using
     CoordinateTransform.stageSize_le m (L - m)
/-- Every Schönhage encoding table entry has absolute value at most `1`. -/
theorem abs_table_coefficients_le_one (rightSide : Bool) (t s : ℕ) :
  |CoordinateTransform.table (Encoding.coefficients rightSide) t s| ≤ 1 := by
  unfold CoordinateTransform.table Encoding.coefficients
  cases rightSide
  · simpa using abs_phi_le_one _ _
  · simpa using abs_psi_le_one _ _
private theorem encodeStage_val_natAbs_le (rightSide : Bool) {L j A : ℕ} (hj : j ≤ L)
    (arr : ℕ → ℤ) (hA : ∀ i < 7 ^ L, (arr i).natAbs ≤ A) (p r : ℕ) (hr : r < 7 ^ (L - j)) :
    (CoordinateTransform.value (CoordinateTransform.table (Encoding.coefficients rightSide))
      j (L - j) arr p r).natAbs ≤ 7 ^ L * A := by
  have habs := CoordinateTransform.abs_value_le_of_input
    (fun t0 _ s0 _ => abs_table_coefficients_le_one rightSide t0 s0)
    (Nat.add_sub_of_le hj) p r hr (A := (A : ℤ))
    (fun i hi => by rw [← Int.natCast_natAbs]; exact_mod_cast hA i hi)
  have h1 : ((CoordinateTransform.value (CoordinateTransform.table
      (Encoding.coefficients rightSide)) j (L - j) arr p r).natAbs : ℤ) ≤ ((7 ^ j * A : ℕ) : ℤ) :=
    by simpa [Int.natCast_natAbs] using habs
  have hnat : (CoordinateTransform.value (CoordinateTransform.table
      (Encoding.coefficients rightSide)) j (L - j) arr p r).natAbs ≤ 7 ^ j * A := by
        exact_mod_cast h1
  exact hnat.trans (Nat.mul_le_mul_right A (Nat.pow_le_pow_right (by decide) hj))
private theorem encodeStageStep_cell_setup {w : ℕ} (rightSide : Bool) (L j src dst cell : ℕ)
    (arr : ℕ → ℤ) (A : ℕ) (t u : Memory.State) (hj : j < L)
    (hsrc_fr : src + 10 ^ L < t.frontier)
    (hdisj : src + 10 ^ L ≤ dst ∨ dst + 10 ^ L ≤ src)
    (hmem : ∀ p < 10 ^ j, ∀ r < 7 ^ (L - j), t.mem (src + (p * 7 ^ (L - j) + r)) =
      Signed.encode (CoordinateTransform.value
        (CoordinateTransform.table (Encoding.coefficients rightSide)) j (L - j) arr p r))
    (hA : ∀ i < 7 ^ L, (arr i).natAbs ≤ A)
    (hfit : Fits w (16 * (7 ^ L * A) + 16 * 10 ^ L + t.frontier + 32))
    (hcell : cell < 10 ^ (j + 1) * 7 ^ (L - (j + 1))) (hufr : u.frontier = t.frontier)
    (huframe : ∀ x < t.frontier, x ∉ Set.Ico dst (dst + 10 ^ (j + 1) * 7 ^ (L - (j + 1))) →
      u.mem x = t.mem x) :
    let tbl := CoordinateTransform.table (Encoding.coefficients rightSide)
    let stride' := 7 ^ (L - (j + 1))
    let blk := cell / (10 * stride')
    let dig := (cell / stride') % 10
    let suf := cell % stride'
    EncodeCellSafe w ((src + (blk * 7 * stride' + suf), stride'), dig) u ∧
    Memory.FramedTriple w u
      ((if rightSide then encodeCellRight else encodeCellLeft)
        ((src + (blk * 7 * stride' + suf), stride'), dig))
      3 ∅ fun r st => r = Signed.encode (CoordinateTransform.value tbl (j + 1) (L - (j + 1))
        arr (cell / stride') suf) ∧ st = u := by
  intro tbl stride' blk dig suf
  have hsub : L - j = (L - (j + 1)) + 1 := by omega
  have hstr_pos : 0 < stride' := Nat.pow_pos (by decide)
  have hstage_le : 10 ^ (j + 1) * stride' ≤ 10 ^ L := by
    simpa only [stride', Nat.add_sub_of_le (Nat.succ_le_of_lt hj)] using
      CoordinateTransform.stageSize_le (j + 1) (L - (j + 1))
  have hblk_lt : blk < 10 ^ j := by
    dsimp only [blk, stride']
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 10 ^ j * (10 * 7 ^ (L - (j + 1))) = 10 ^ (j + 1) * 7 ^ (L - (j + 1)) := by
      rw [pow_succ]; ring
    omega
  have hdig_lt : dig < 10 := Nat.mod_lt _ (by decide)
  have hsuf_lt : suf < stride' := Nat.mod_lt _ hstr_pos
  have hgrp_end : src + (blk * 7 * stride' + suf) + 7 * stride' < u.frontier := by
    have h1 : (blk + 1) * 7 ≤ 10 ^ j * 7 := Nat.mul_le_mul_right 7 hblk_lt
    have h2 : 10 ^ j * 7 + 1 ≤ 10 ^ (j + 1) := by
      have hp : 1 ≤ 10 ^ j := Nat.one_le_pow j 10 (by decide)
      rw [pow_succ]
      omega
    have h3 : blk * 7 * stride' + suf + 7 * stride' < (10 ^ j * 7 + 1) * stride' := by nlinarith
    have h4 : (10 ^ j * 7 + 1) * stride' ≤ 10 ^ L :=
      (Nat.mul_le_mul_right stride' h2).trans hstage_le
    omega
  let vals : ℕ → ℤ := fun s' =>
    CoordinateTransform.value tbl j (L - j) arr blk (s' * stride' + suf)
  have h7eq : 7 * stride' = 7 ^ (L - j) := by dsimp only [stride']; rw [hsub, pow_succ]; ring
  have hvals_mem : ∀ k < 7, u.mem (src + (blk * 7 * stride' + suf) + k * stride') =
      Signed.encode (vals k) := fun k hk => by
    have haddr_eq : src + (blk * 7 * stride' + suf) + k * stride' =
        src + (blk * 7 ^ (L - j) + (k * stride' + suf)) := by rw [← h7eq]; ring
    have hr_lt : k * stride' + suf < 7 ^ (L - j) := by nlinarith
    have hidx_lt : blk * 7 ^ (L - j) + (k * stride' + suf) < 10 ^ L := by
      have h1 : (blk + 1) * 7 ^ (L - j) ≤ 10 ^ j * 7 ^ (L - j) := Nat.mul_le_mul_right _ hblk_lt
      have h2 : 10 ^ j * 7 ^ (L - j) ≤ 10 ^ L := by
        simpa only [Nat.add_sub_of_le hj.le] using CoordinateTransform.stageSize_le j (L - j)
      nlinarith
    have hnot_dst : src + (blk * 7 ^ (L - j) + (k * stride' + suf)) ∉
        Set.Ico dst (dst + 10 ^ (j + 1) * stride') := by
      rcases hdisj with h | h <;> simp <;> omega
    rw [haddr_eq, huframe _ (by omega) hnot_dst]
    exact hmem blk hblk_lt (k * stride' + suf) hr_lt
  have hvals_B : ∀ k < 7, (vals k).natAbs ≤ 7 ^ L * A := fun k hk =>
    encodeStage_val_natAbs_le rightSide hj.le arr hA blk (k * stride' + suf) (by nlinarith)
  obtain ⟨hcell_safe, hcell_tr⟩ := encodeCell_spec rightSide (src + (blk * 7 * stride' + suf))
    stride' dig vals u hdig_lt hgrp_end hvals_mem (7 ^ L * A) hvals_B (hfit.of_le (by omega))
  have hstep_val : (∑ k ∈ Finset.range 7, tbl dig k * vals k) = CoordinateTransform.value tbl (j +
      1) (L - (j + 1)) arr (blk * 10 + dig) suf := by
    symm
    simpa only [vals, stride', ← hsub] using
      CoordinateTransform.value_step tbl j (L - (j + 1)) arr blk suf hdig_lt
  have hcell_div : cell / stride' = blk * 10 + dig := by
    dsimp only [blk, dig]
    rw [Nat.mul_comm 10 stride', ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod' (cell / stride') 10).symm
  refine ⟨hcell_safe, hcell_tr.mono le_rfl fun r st ⟨hr, hst⟩ => ⟨?_, hst⟩⟩
  rw [hr, hstep_val, ← hcell_div]

private theorem encodeStageProg_spec {w : ℕ} (rightSide : Bool) (L j src dst : ℕ) (arr : ℕ → ℤ) (A :
  ℕ) (t : Memory.State) (hj : j < L) (hsrc_fr : src + 10 ^ L < t.frontier) (hdst_fr : dst + 10 ^ L <
  t.frontier) (hdisj : src + 10 ^ L ≤ dst ∨ dst + 10 ^ L ≤ src) (hmem : ∀ p < 10 ^ j, ∀ r < 7 ^ (L -
  j), t.mem (src + (p * 7 ^ (L - j) + r)) = Signed.encode (CoordinateTransform.value
  (CoordinateTransform.table (Encoding.coefficients rightSide)) j (L - j) arr p r)) (hA : ∀ i < 7 ^
  L, (arr i).natAbs ≤ A) (hfit : Fits w (16 * (7 ^ L * A) + 16 * 10 ^ L + t.frontier + 32)) :
    let tbl := CoordinateTransform.table (Encoding.coefficients rightSide)
    let stride' := 7 ^ (L - (j + 1))
    let stageSz := 10 ^ (j + 1) * stride'
    iterationSafe (encodeStageStep rightSide) EncodeStageStepSafe
      w ⟨src, dst, stride'⟩ stageSz 0 t ∧
    Memory.FramedTriple w t (encodeStageProg rightSide (⟨src, dst, stride'⟩, stageSz))
      (4 * stageSz) (Set.Ico dst (dst + stageSz)) fun _ u => u.frontier = t.frontier ∧
        ∀ p < 10 ^ (j + 1), ∀ r < stride', u.mem (dst + (p * stride' + r)) =
            Signed.encode (CoordinateTransform.value tbl (j + 1) (L - (j + 1)) arr p r) := by
  intro tbl stride' stageSz
  have hstr_pos : 0 < stride' := Nat.pow_pos (by decide)
  have hstage_le : stageSz ≤ 10 ^ L := by
    simpa only [stageSz, stride', Nat.add_sub_of_le (Nat.succ_le_of_lt hj)] using
      CoordinateTransform.stageSize_le (j + 1) (L - (j + 1))
  have h10str_le : 10 * stride' ≤ 10 ^ L :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 1 ≤ 10) (by omega : 1 ≤ j +
      1))).trans
      (by simpa using hstage_le)
  let Sdst := Set.Ico dst (dst + stageSz)
  have hloop := Memory.FramedTriple.iterate (body := encodeStageStep rightSide)
    (safe := EncodeStageStepSafe) (w := w) (d := ⟨src, dst, stride'⟩) (c := 4) (n := stageSz)
    (a₀ := 0) (s := t) (S := Sdst)
    (Q := fun _ u => u.frontier = t.frontier ∧ ∀ p < 10 ^ (j + 1), ∀ r < stride',
        u.mem (dst + (p * stride' + r)) =
          Signed.encode (CoordinateTransform.value tbl (j + 1) (L - (j + 1)) arr p r))
    (fun cell cur u => u.frontier = t.frontier ∧ cur = cell ∧ ∀ idx < cell,
        u.mem (dst + idx) = Signed.encode (CoordinateTransform.value tbl (j + 1)
          (L - (j + 1)) arr (idx / stride') (idx % stride')))
    ⟨rfl, rfl, fun _ h => by omega⟩
    (fun cell hcell cur u ⟨hufr, hcur, hdone⟩ ⟨_, huframe⟩ => by
      subst cur
      obtain ⟨hcell_safe, hcell_tr⟩ := encodeStageStep_cell_setup rightSide L j src dst cell arr A
        t u hj hsrc_fr hdisj hmem hA hfit hcell hufr huframe
      have hval_fit : Fits w (Signed.encode (CoordinateTransform.value tbl (j + 1)
          (L - (j + 1)) arr (cell / stride') (cell % stride'))) := hfit.of_le (by
        have hle := Signed.encode_le_two_mul_add_one
          (encodeStage_val_natAbs_le rightSide (by omega : j + 1 ≤ L) arr hA (cell / stride')
            (cell % stride') (Nat.mod_lt _ hstr_pos))
        dsimp only [tbl]; omega)
      refine ⟨⟨hstr_pos, hfit.of_le (by dsimp only; omega), hfit.of_le (by dsimp only; omega),
        hfit.of_le (by dsimp only; omega), hcell_safe⟩, ?_⟩
      unfold encodeStageStep
      dsimp only
      refine (Memory.FramedTriple.call_eq hcell_tr (Set.empty_subset Sdst) (c₂ := 1) ?_).mono
        (by omega) fun _ _ => id
      refine (Memory.FramedTriple.write_bind_of_mem (k := fun _ => pure (cell + 1)) (by omega)
        hval_fit (show dst + cell ∈ Sdst from ⟨by omega, by omega⟩)
        (Memory.FramedTriple.pure (c := 0) ?_)).mono (by omega) fun _ _ => id
      refine ⟨hufr, rfl, fun idx hidx => ?_⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | hxeq
      · rw [Function.update_of_ne (by omega)]
        exact hdone idx hlt
      · rw [hxeq, Function.update_self])
    (fun _ u ⟨hufr, _, hdone⟩ _ => ⟨hufr, fun p hp r hr => by
      have hidx : p * stride' + r < stageSz := by
        dsimp only [stageSz]
        have : (p + 1) * stride' ≤ 10 ^ (j + 1) * stride' := Nat.mul_le_mul_right _ hp
        nlinarith
      have hdiv : (p * stride' + r) / stride' = p := by
        rw [Nat.mul_comm, Nat.mul_add_div hstr_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
      have hmod : (p * stride' + r) % stride' = r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simpa only [hdiv, hmod] using hdone _ hidx⟩)
  exact ⟨hloop.1, by
    unfold encodeStageProg
    exact (framedTriple_discard_unit hloop.2).mono (by omega) fun _ _ => id⟩
/-- Exact specification for `encodeKronProg`. -/
theorem encodeKronProg_spec {w : ℕ} (rightSide : Bool) (L buf0 buf1 : ℕ) (arr : ℕ → ℤ) (A : ℕ)
    (s : Memory.State) (hEven : Even L) (hdisj : buf0 + 10 ^ L ≤ buf1 ∨ buf1 + 10 ^ L ≤ buf0)
    (hfr0 : buf0 + 10 ^ L < s.frontier) (hfr1 : buf1 + 10 ^ L < s.frontier)
    (hinit : ∀ i < 7 ^ L, s.mem (buf0 + i) = Signed.encode (arr i))
    (hA : ∀ i < 7 ^ L, (arr i).natAbs ≤ A)
    (hfit : Fits w (16 * (7 ^ L * A) + 16 * 10 ^ L + s.frontier + 32)) :
    EncodeKronSafe rightSide w ((L, 7 ^ L), (buf0, buf1)) s ∧
  Memory.FramedTriple w s (encodeKronProg rightSide ((L, 7 ^ L), (buf0, buf1))) (4 * L * 10 ^ L)
  (Set.Ico buf0 (buf0 + 10 ^ L) ∪ Set.Ico buf1 (buf1 + 10 ^ L)) fun _ t => t.frontier = s.frontier ∧
  ∀ p < 10 ^ L, t.mem (buf0 + p) = Signed.encode (CoordinateTransform.value
  (CoordinateTransform.table (Encoding.coefficients rightSide)) L 0 arr p 0) := by
  let S : Set ℕ := Set.Ico buf0 (buf0 + 10 ^ L) ∪ Set.Ico buf1 (buf1 + 10 ^ L)
  let tbl := CoordinateTransform.table (Encoding.coefficients rightSide)
  have hloop := Memory.FramedTriple.iterate (body := encodeKronStep rightSide)
    (safe := EncodeKronStepSafe rightSide) (w := w) (d := ()) (c := 4 * 10 ^ L) (n := L)
    (a₀ := ⟨buf0, buf1, 1, 7 ^ L⟩) (s := s) (S := S)
    (Q := fun st t => t.frontier = s.frontier ∧ st.src = buf0 ∧
      ∀ p < 10 ^ L, t.mem (buf0 + p) = Signed.encode (CoordinateTransform.value tbl L 0 arr p 0))
    (fun j st t => t.frontier = s.frontier ∧ st.prefixes = 10 ^ j ∧ st.stride = 7 ^ (L - j) ∧
      st.src = (if j % 2 = 0 then buf0 else buf1) ∧ st.dst = (if j % 2 = 0 then buf1 else buf0) ∧ ∀
      p < 10 ^ j, ∀ r < 7 ^ (L - j), t.mem (st.src + (p * 7 ^ (L - j) + r)) =
          Signed.encode (CoordinateTransform.value tbl j (L - j) arr p r))
    ⟨rfl, by simp, by simp, by simp, by simp, fun p hp r hr => by
      have hp0 : p = 0 := (by simp at hp; omega)
      subst hp0
      simp only [Nat.sub_zero, zero_mul,
        zero_add, CoordinateTransform.value_zero]
      exact hinit r hr⟩
    (fun j hj st t ⟨htfr, hpref, hstr, hsrc, hdst, hmem⟩ _ => by
      have hsub : L - j = (L - (j + 1)) + 1 := (by omega)
      have hstr' : st.stride / 7 = 7 ^ (L - (j
       + 1)) := (by rw [hstr, hsub, pow_succ, Nat.mul_div_cancel _ (by decide)])
      have hnextPref :
       st.prefixes * 10 = 10 ^ (j + 1) := (by rw [hpref, pow_succ])
      have hstageSz : st.prefixes *
       10 * (st.stride / 7) = 10 ^ (j + 1) * 7 ^ (L - (j + 1)) := (by rw [hnextPref, hstr'])
      have
       hstage_le : 10 ^ (j + 1) * 7 ^ (L - (j + 1)) ≤ 10 ^ L := (by
       simpa only [Nat.add_sub_of_le (Nat.succ_le_of_lt hj)] using CoordinateTransform.stageSize_le
        (j + 1) (L - (j + 1)))
      have hsrc_fr : st.src + 10 ^ L < t.frontier :=
       (by rw [hsrc, htfr]; split_ifs <;> omega)
      have hdst_fr : st.dst + 10 ^ L < t.frontier :=
       (by rw [hdst, htfr]; split_ifs <;> omega)
      have hsd_disj : st.src + 10 ^ L ≤ st.dst ∨ st.dst
       + 10 ^ L ≤ st.src := (by rw [hsrc, hdst]; split_ifs <;> [exact hdisj; exact hdisj.symm])
      obtain ⟨hsafe_in, htr_in⟩ := encodeStageProg_spec rightSide L j st.src st.dst arr A t hj
       hsrc_fr hdst_fr hsd_disj hmem hA (by rw [htfr]; exact hfit)
      have hdst_sub : Set.Ico st.dst (st.dst + 10 ^ (j + 1) * 7 ^ (L - (j + 1))) ⊆ S := by
        intro x hx
        dsimp only [S]
        rw [hdst] at hx
        split_ifs at hx
        · exact Or.inr ⟨hx.1, lt_of_lt_of_le hx.2 (by omega)⟩
        · exact Or.inl ⟨hx.1, lt_of_lt_of_le hx.2 (by omega)⟩
      have h10j1 : 10 ^ (j + 1) ≤ 10 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      refine
       ⟨⟨hfit.of_le (by omega), hfit.of_le (by dsimp only; rw [hnextPref]; omega), hfit.of_le
       (by dsimp only; rw [hstageSz]; omega),
       (by dsimp only; rw [hstr', hnextPref]; exact hsafe_in)⟩, ?_⟩
      unfold encodeKronStep
      dsimp
       only
      rw [hstr', hnextPref]
      refine (Memory.FramedTriple.call htr_in hdst_sub fun _ u ⟨hufr, humem⟩ _ =>
        Memory.FramedTriple.pure (c := 0) ⟨hufr.trans htfr, rfl, rfl,
          by dsimp only; rw [hdst]; split_ifs <;> omega,
          by dsimp only; rw [hsrc]; split_ifs <;> omega,
          fun p hp r hr => humem p hp r hr⟩).mono (by nlinarith) fun _ _ => id)
    (fun st t ⟨htfr, _, _, hsrc, _, hmem⟩ _ => by
      have hsrc0 : st.src = buf0 := (by rw [hsrc, ite_eq_left (Nat.even_iff.mp hEven)])
      refine
        ⟨htfr, hsrc0, fun p hp => ?_⟩
      have h := hmem p hp 0 (by simp)
      simpa only [hsrc0,
        Nat.sub_self, pow_zero, mul_one, add_zero] using h)
  obtain ⟨hsafe, htr⟩ := hloop
  refine ⟨⟨hfit.of_le (by omega), rfl, hsafe⟩, ?_⟩
  unfold encodeKronProg encodeKronProgImpl
  refine (Memory.FramedTriple.call htr subset_rfl fun _ _ ⟨htfr, _, hm⟩ _ =>
   Memory.FramedTriple.pure (c := 0) ⟨htfr, hm⟩).mono (by nlinarith) fun _ _ => id
end
end Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
