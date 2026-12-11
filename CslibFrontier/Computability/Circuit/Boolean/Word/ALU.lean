/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Word.Rewire
public import Mathlib.Data.BitVec
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unsigned word ALU synthesis over the De Morgan basis

Shared De Morgan (`{AND, OR, NOT}`) synthesis bounds extending `Word` and `Word.Rewire`:
`Synthesis.word_ule` (`5 * w + 3`), `Synthesis.word_eq` (`6 * w + 1`), schoolbook
`Synthesis.word_mul` (`w * (13 * w + 2)`), and restoring `Synthesis.word_divMod`
(`24 * (w + 1) ^ 2`).
-/

public section

namespace Cslib.Circuits

namespace Synthesis

open Boolean

variable {n w : ℕ} {s : Set (BooleanFunction n)}

/-- Unsigned `a ≤ b` comparison on `w`-bit words in `5 * w + 3` De Morgan gates (`!(b.ult a)`). -/
theorem word_ule (a b : BitString n → BitVec w)
    (ha : ∀ i : Fin w, (fun x => (a x).getLsbD i.val) ∈ s)
    (hb : ∀ i : Fin w, (fun x => (b x).getLsbD i.val) ∈ s) :
    Synthesis interpretation s {fun x => (a x).ule (b x)} (5 * w + 3) := by
  refine Synthesis.congr_iff (word_ult b a hb ha).not fun x => ?_
  simp only [BitVec.ult, BitVec.ule, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt]

/-- Bitwise equality `decide (a = b)` on `w`-bit words in `6 * w + 1` De Morgan gates. -/
theorem word_eq (a b : BitString n → BitVec w)
    (ha : ∀ i : Fin w, (fun x => (a x).getLsbD i.val) ∈ s)
    (hb : ∀ i : Fin w, (fun x => (b x).getLsbD i.val) ∈ s) :
    Synthesis interpretation s {fun x => decide (a x = b x)} (6 * w + 1) := by
  have hall := forall_mem (s := s) (Finset.univ : Finset (Fin w))
    (fun i x => !((a x).getLsbD i.val ^^ (b x).getLsbD i.val)) (fun _ => 5) fun i _ =>
      ((of_mem (ha i)).xor (of_mem (hb i))).not
  refine Synthesis.congr_iff (hall.mono Set.Subset.rfl Set.Subset.rfl ?_) fun x => ?_
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, le_refl]
  · simp only [Finset.mem_univ, forall_true_left, Bool.not_eq_true', decide_eq_true_eq]
    have hxor : ∀ p q : Bool, (p ^^ q) = false ↔ p = q := fun p q => by
      cases p <;> cases q <;> decide
    simp_rw [hxor]
    exact ⟨fun h => BitVec.eq_of_getLsbD_eq fun i hi => h ⟨i, hi⟩,
      fun h i => congrArg (·.getLsbD i.val) h⟩

/-! ### Schoolbook shift-and-add multiplication -/

private def mulAcc (a b : BitString n → BitVec w) : ℕ → BitString n → BitVec w
  | 0, _ => 0#w
  | t + 1, x => mulAcc a b t x + if (b x).getLsbD t then a x <<< t else 0#w

private theorem mulAcc_eq_mul (a b : BitString n → BitVec w) :
    mulAcc a b w = fun x => a x * b x := by
  funext x; apply BitVec.eq_of_toNat_eq
  have hsum : ∀ t : ℕ, (mulAcc a b t x).toNat =
      (∑ j ∈ Finset.range t, if (b x).getLsbD j then (a x).toNat * 2 ^ j else 0) % 2 ^ w := by
    intro t; induction t with
    | zero => simp [mulAcc]
    | succ t ih =>
      dsimp only [mulAcc]; rw [BitVec.toNat_add, ih, Finset.sum_range_succ]
      by_cases hbit : (b x).getLsbD t = true
      · simp only [hbit, ↓reduceIte, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        rw [Nat.mod_add_mod, Nat.add_mod_mod]
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
          add_zero, Nat.mod_mod]
  have hb_eq : (b x).toNat = ∑ j ∈ Finset.range w, if (b x).getLsbD j then 2 ^ j else 0 := by
    have h1 := BitString.val_equivFin_eq_sum (BitString.equivBitVec.symm (b x))
    rw [← BitString.toNat_equivBitVec_eq_equivFin, Equiv.apply_symm_apply] at h1
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun j => if (b x).getLsbD j then 2 ^ j else 0) w]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BitString.equivBitVec_symm_apply, ← BitVec.getLsbD_eq_getElem j.isLt]
    cases (b x).getLsbD j.val <;> simp
  rw [hsum w, BitVec.toNat_mul, hb_eq, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- Schoolbook unsigned multiplication `a * b` on `w`-bit words in `w * (13 * w + 2)` De Morgan
gates (keeping only the low `w` bits; exact on natural numbers when `a.toNat * b.toNat < 2 ^ w`,
using `wordWires_shiftLeft_subset` and `Synthesis.word_mask`). -/
theorem word_mul (a b : BitString n → BitVec w)
    (ha : ∀ i : Fin w, (fun x => (a x).getLsbD i.val) ∈ s)
    (hb : ∀ i : Fin w, (fun x => (b x).getLsbD i.val) ∈ s) :
    Synthesis interpretation s (wordWires fun x => a x * b x) (w * (13 * w + 2)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact of_subset (by rintro _ ⟨i, _⟩; exact i.elim0)
  · let s0 := s ∪ {fun _ => false}
    have hz0 : (fun _ : BitString n => false) ∈ s0 := Or.inr rfl
    let q (t : ℕ) : Set (BooleanFunction n) := wordWires (mulAcc a b t)
    have h0 : q 0 ⊆ s0 := by
      rintro _ ⟨i, rfl⟩; simpa only [mulAcc, BitVec.getLsbD_zero] using hz0
    have hstep : ∀ t < w, Synthesis interpretation (s0 ∪ stages q t) (q (t + 1)) (13 * w + 1) := by
      intro t ht
      let base := s0 ∪ stages q t
      let term : BitString n → BitVec w := fun x => if (b x).getLsbD t then a x <<< t else 0
      have hmask : Synthesis interpretation base (wordWires term) w :=
        word_mask (Or.inl (Or.inl (hb ⟨t, ht⟩)))
          (wordWires_shiftLeft_subset
            ((wordWires_subset_iff.mpr ha).trans
              (Set.subset_union_left.trans Set.subset_union_left))
            (Or.inl (Or.inr rfl)))
      have hadd := word_add (s := base ∪ wordWires term) (mulAcc a b t) term
        (fun i => Or.inl (Or.inr (subset_stages q le_rfl ⟨i, rfl⟩))) (fun i => Or.inr ⟨i, rfl⟩)
      exact (hmask.trans hadd).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hall := (Synthesis.const (s := s) false).trans
      (steps (I := interpretation) (s := s0) q (13 * w + 1) w h0 hstep)
    refine hall.mono Set.Subset.rfl ?_ (by nlinarith)
    rw [← mulAcc_eq_mul a b]; exact subset_stages q le_rfl

/-! ### Restoring unsigned division and remainder -/

private def divStepRem {w : ℕ} (b : BitVec w) (r : BitVec (w + 1)) (bit : Bool) : BitVec (w + 1) :=
  let rs := (r.setWidth w).concat bit; let b' := b.setWidth (w + 1)
  if rs.ult b' then rs else rs - b'

private def divStepQuot {w : ℕ} (b : BitVec w) (r : BitVec (w + 1)) (bit : Bool) : Bool :=
  !((r.setWidth w).concat bit).ult (b.setWidth (w + 1))

private def divRemAt {w : ℕ} (a b : BitVec w) : ℕ → BitVec (w + 1)
  | 0 => 0#(w + 1)
  | t + 1 => divStepRem b (divRemAt a b t) (a.getLsbD (w - 1 - t))

private def divQuotNat {w : ℕ} (a b : BitVec w) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 2 * divQuotNat a b t +
      (divStepQuot b (divRemAt a b t) (a.getLsbD (w - 1 - t))).toNat

private theorem divRemQuot_inv {w : ℕ} (a b : BitVec w) (hb : 0 < b.toNat) :
    ∀ t ≤ w, (divRemAt a b t).toNat < b.toNat ∧
      divQuotNat a b t * b.toNat + (divRemAt a b t).toNat = a.toNat / 2 ^ (w - t)
  | 0, _ => by
    simp only [divRemAt, divQuotNat, BitVec.toNat_ofNat, Nat.zero_mod, zero_mul, add_zero,
      Nat.sub_zero, Nat.div_eq_of_lt a.isLt, hb, and_self]
  | t + 1, ht => by
    obtain ⟨hr_lt, hinv⟩ := divRemQuot_inv a b hb t (by omega)
    have hb_w1 : (b.setWidth (w + 1)).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (b.isLt.trans
        (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self w)))]
    set bit := a.getLsbD (w - 1 - t)
    set rs := ((divRemAt a b t).setWidth w).concat bit
    have hrs : rs.toNat = 2 * (divRemAt a b t).toNat + bit.toNat := by
      rw [BitVec.toNat_concat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (hr_lt.trans b.isLt)]; omega
    have hbit_le : bit.toNat ≤ 1 := by cases bit <;> decide
    have hpref : a.toNat / 2 ^ (w - (t + 1)) = 2 * (a.toNat / 2 ^ (w - t)) + bit.toNat :=
      Nat.div_two_pow_sub_succ a.toNat w t (by omega)
    simp only [divRemAt, divQuotNat, divStepRem, divStepQuot]
    change (if rs.ult (b.setWidth (w + 1)) then rs else rs - b.setWidth (w + 1)).toNat < b.toNat ∧
      (2 * divQuotNat a b t + (!rs.ult (b.setWidth (w + 1))).toNat) * b.toNat +
        (if rs.ult (b.setWidth (w + 1)) then rs else rs - b.setWidth (w + 1)).toNat =
        a.toNat / 2 ^ (w - (t + 1))
    by_cases hlt : rs.toNat < b.toNat
    · have hult : rs.ult (b.setWidth (w + 1)) = true := by
        rw [BitVec.ult_eq_decide, hb_w1]; exact decide_eq_true hlt
      rw [hult, hpref, ← hinv]
      simp only [↓reduceIte, Bool.not_true, Bool.toNat_false, add_zero, hrs]
      exact ⟨by omega, by ring⟩
    · have hult : rs.ult (b.setWidth (w + 1)) = false := by
        rw [BitVec.ult_eq_decide, hb_w1]; exact decide_eq_false hlt
      have hsub : (rs - b.setWidth (w + 1)).toNat = rs.toNat - b.toNat := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hb_w1]; omega)), hb_w1]
      rw [hult, hpref, ← hinv]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.toNat_true, hsub, hrs]
      refine ⟨by omega, ?_⟩
      have hge : b.toNat ≤ 2 * (divRemAt a b t).toNat + bit.toNat := by omega
      zify [hge]; ring

private theorem testBit_divQuotNat {w : ℕ} (a b : BitVec w) :
    ∀ t k, k < t → (divQuotNat a b t).testBit k =
      divStepQuot b (divRemAt a b (t - 1 - k)) (a.getLsbD (w - 1 - (t - 1 - k)))
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | t + 1, 0, _ => by
    simp only [divQuotNat, Nat.sub_zero, Nat.add_sub_cancel, Nat.testBit_zero]
    cases divStepQuot b (divRemAt a b t) (a.getLsbD (w - 1 - t)) <;> simp
  | t + 1, k + 1, hk => by
    have hdiv : (divQuotNat a b (t + 1)) / 2 = divQuotNat a b t := by
      simp only [divQuotNat]
      cases divStepQuot b (divRemAt a b t) (a.getLsbD (w - 1 - t)) <;>
        simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    rw [Nat.testBit_succ, hdiv, testBit_divQuotNat a b t k (by omega),
      show t + 1 - 1 - (k + 1) = t - 1 - k by omega]

private theorem divMod_eq_restoring {w : ℕ} (a b : BitVec w) :
    a / b = (if decide (b = 0#w) then 0#w else BitString.equivBitVec fun i : Fin w =>
        divStepQuot b (divRemAt a b (w - 1 - i.val)) (a.getLsbD i.val)) ∧
    a % b = (if decide (b = 0#w) then a else (divRemAt a b w).setWidth w) := by
  by_cases hb0 : b = 0#w
  · subst hb0; simp only [decide_true, ↓reduceIte]
    exact ⟨BitVec.eq_of_toNat_eq (by simp), BitVec.eq_of_toNat_eq (by simp)⟩
  · have hb_pos : 0 < b.toNat :=
      Nat.pos_of_ne_zero fun h => hb0 (BitVec.eq_of_toNat_eq (by simpa using h))
    simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hr_lt, hinv⟩ := divRemQuot_inv a b hb_pos w le_rfl
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at hinv
    have hq_eq : a.toNat / b.toNat = divQuotNat a b w := by
      rw [← hinv, mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt hr_lt, add_zero]
    have hr_eq : a.toNat % b.toNat = (divRemAt a b w).toNat := by
      rw [← hinv, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    refine ⟨BitVec.eq_of_getLsbD_eq fun i hi => ?_, BitVec.eq_of_toNat_eq ?_⟩
    · rw [BitString.getLsbD_equivBitVec _ ⟨i, hi⟩]
      change (a.toNat / b.toNat).testBit i = _
      rw [hq_eq, testBit_divQuotNat a b w i hi, show w - 1 - (w - 1 - i) = i by omega]
    · rw [BitVec.toNat_umod, hr_eq, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (hr_lt.trans b.isLt)]

private def divStage (a b : BitString n → BitVec w) (t : ℕ) : Set (BooleanFunction n) :=
  wordWires (fun x => divRemAt (a x) (b x) t) ∪
    if 1 ≤ t then
      {fun x => divStepQuot (b x) (divRemAt (a x) (b x) (t - 1)) ((a x).getLsbD (w - t))}
    else ∅

private theorem word_divMod_step (a b : BitString n → BitVec w)
    (ha : ∀ i : Fin w, (fun x => (a x).getLsbD i.val) ∈ s)
    (hb : ∀ i : Fin w, (fun x => (b x).getLsbD i.val) ∈ s)
    {t : ℕ} (ht : t < w) :
    let s0 := s ∪ {fun _ => false}
    Synthesis interpretation (s0 ∪ stages (divStage a b) t)
      (divStage a b (t + 1)) (22 * w + 26) := by
  intro s0
  let base := s0 ∪ stages (divStage a b) t
  have hbit : (fun x => (a x).getLsbD (w - 1 - t)) ∈ base :=
    Or.inl (Or.inl (ha ⟨w - 1 - t, by omega⟩))
  let rsFn (x : BitString n) : BitVec (w + 1) :=
    ((divRemAt (a x) (b x) t).setWidth w).concat ((a x).getLsbD (w - 1 - t))
  let bFn (x : BitString n) : BitVec (w + 1) := (b x).setWidth (w + 1)
  have hrs : ∀ i : Fin (w + 1), (fun x => (rsFn x).getLsbD i.val) ∈ base := fun ⟨i, hi⟩ => by
    cases i with
    | zero => simpa only [rsFn, BitVec.getLsbD_concat, ↓reduceIte] using hbit
    | succ k =>
      have hk : k < w := by omega
      have heq : (fun x => (rsFn x).getLsbD (k + 1)) =
          fun x => (divRemAt (a x) (b x) t).getLsbD k := funext fun x => by
        simp only [rsFn, BitVec.getLsbD_concat, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
      exact heq ▸ Or.inr (subset_stages (divStage a b) le_rfl (Or.inl ⟨⟨k, by omega⟩, rfl⟩))
  have hb' : ∀ i : Fin (w + 1), (fun x => (bFn x).getLsbD i.val) ∈ base :=
    wordWires_subset_iff.mp (wordWires_setWidth_subset
      ((wordWires_subset_iff.mpr hb).trans (Set.subset_union_left.trans Set.subset_union_left))
      (Or.inl (Or.inr rfl)))
  let sb0 := Builder.start interpretation base
  let sb1 := sb0.add (word_ult rsFn bFn hrs hb')
  let sb2 := sb1.add (of_mem (s := sb1.wires) (Or.inr rfl)).not
  let sb3 := sb2.add (word_sub (s := sb2.wires) rsFn bFn
    (fun i => Or.inl (Or.inl (hrs i))) (fun i => Or.inl (Or.inl (hb' i))))
  let sb4 := sb3.add (word_mux (s := sb3.wires) rsFn (fun x => rsFn x - bFn x)
    (fun x => (rsFn x).ult (bFn x)) (Or.inl (Or.inl (Or.inr rfl)))
    (fun i => Or.inl (Or.inl (Or.inl (hrs i)))) (fun i => Or.inr ⟨i, rfl⟩))
  refine sb4.finish ?_ (by
    dsimp only [sb4, sb3, sb2, sb1, sb0, Builder.start, Builder.add]; omega)
  rintro _ (⟨i, rfl⟩ | hq)
  · exact Or.inr ⟨i, rfl⟩
  · simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Set.mem_singleton_iff,
      show w - (t + 1) = w - 1 - t by omega] at hq
    subst hq; exact Or.inl (Or.inl (Or.inr rfl))

/-- **Unsigned `w`-bit quotient and remainder in `≤ 24 * (w + 1) ^ 2` De Morgan gates**
(matching Lean's `BitVec` semantics `a / 0 = 0`, `a % 0 = a`). -/
theorem word_divMod (a b : BitString n → BitVec w)
    (ha : ∀ i : Fin w, (fun x => (a x).getLsbD i.val) ∈ s)
    (hb : ∀ i : Fin w, (fun x => (b x).getLsbD i.val) ∈ s) :
    Synthesis interpretation s
      (wordWires (fun x => a x / b x) ∪ wordWires (fun x => a x % b x))
      (24 * (w + 1) ^ 2) := by
  let s0 := s ∪ {fun _ => false}
  have hz0 : (fun _ : BitString n => false) ∈ s0 := Or.inr rfl
  have hzero : divStage a b 0 ⊆ s0 := by
    rintro _ (⟨i, rfl⟩ | h)
    · simpa only [divRemAt, BitVec.getLsbD_zero] using hz0
    · simp only [show ¬1 ≤ 0 by omega, ↓reduceIte, Set.mem_empty_iff_false] at h
  let bld := ((Builder.start interpretation s).add (Synthesis.const false)).add
    (steps (I := interpretation) (s := s0) (divStage a b) (22 * w + 26) w hzero
      fun _ ht => word_divMod_step a b ha hb ht)
  let qRaw (x : BitString n) : BitVec w := BitString.equivBitVec fun i : Fin w =>
    divStepQuot (b x) (divRemAt (a x) (b x) (w - 1 - i.val)) ((a x).getLsbD i.val)
  let rRaw (x : BitString n) : BitVec w := (divRemAt (a x) (b x) w).setWidth w
  have hqRaw : ∀ i : Fin w, (fun x => (qRaw x).getLsbD i.val) ∈ bld.wires := fun i => by
    have hmem : (fun x => divStepQuot (b x) (divRemAt (a x) (b x) (w - 1 - i.val))
        ((a x).getLsbD i.val)) ∈ divStage a b (w - 1 - i.val + 1) := by
      refine Or.inr ?_
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Set.mem_singleton_iff,
        show w - (w - 1 - i.val + 1) = i.val by omega]
    have heq : (fun x => (qRaw x).getLsbD i.val) = _ :=
      funext fun x => BitString.getLsbD_equivBitVec _ i
    exact heq ▸ Or.inr (subset_stages (divStage a b) (by omega) hmem)
  have hrRaw : ∀ i : Fin w, (fun x => (rRaw x).getLsbD i.val) ∈ bld.wires :=
    wordWires_subset_iff.mp (wordWires_setWidth_subset
      (fun _ hf => Or.inr (subset_stages (divStage a b) le_rfl (Or.inl hf))) (Or.inl (Or.inr rfl)))
  have hz_in : (fun _ : BitString n => false) ∈ bld.wires := Or.inl (Or.inr rfl)
  let bld := bld.add (word_eq_const (s := bld.wires) b (fun i => Or.inl (Or.inl (hb i))) 0#w)
  let bld := bld.add (word_mux (s := bld.wires) (fun _ => 0#w) qRaw
    (fun x => decide (b x = 0#w)) (Or.inr rfl)
    (fun i => Or.inl (by simpa only [BitVec.getLsbD_zero] using hz_in))
    (fun i => Or.inl (hqRaw i)))
  let bld := bld.add (word_mux (s := bld.wires) a rRaw
    (fun x => decide (b x = 0#w)) (Or.inl (Or.inr rfl))
    (fun i => Or.inl (Or.inl (Or.inl (Or.inl (ha i))))) (fun i => Or.inl (Or.inl (hrRaw i))))
  refine bld.finish ?_ (by
    change 0 + 1 + w * (22 * w + 26) + (2 * w + 1) + 4 * w + 4 * w ≤ 24 * (w + 1) ^ 2; nlinarith)
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, funext fun x =>
      congrArg (·.getLsbD i.val) (divMod_eq_restoring (a x) (b x)).1.symm⟩)
  · exact Or.inr ⟨i, funext fun x =>
      congrArg (·.getLsbD i.val) (divMod_eq_restoring (a x) (b x)).2.symm⟩

end Synthesis

end Cslib.Circuits
