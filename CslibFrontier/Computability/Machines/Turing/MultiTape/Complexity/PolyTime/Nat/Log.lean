/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Polynomial-time logarithms and bounded powers

The base-two logarithm is the binary representation's length minus one, with truncated
subtraction handling zero. Unary input first uses the certified unary-to-binary conversion.
Other fixed bases use repeated division with a linear bound on the encoded state. Ceiling
logarithms follow from floor logarithms; raising a fixed factor to a ceiling logarithm uses the
existing polynomial bound on logarithmically many multiplications. These latter certificates
charge unary counter lengths; the bounded-power rule also accepts any caller's encoding with
a certified unary size function.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.binary_log_two`: compute the logarithm of a
  binary natural, returning its unary value.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_log_two`: the unary-input version.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_log_const`, `.unary_clog_const`:
  floor and ceiling logarithms in any fixed base on unary counters.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_pow_clog_const`: a fixed factor raised to
  a fixed-base ceiling logarithm, with unary output and complete intermediate-size bounds.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_pow_clog_const`: the same bounded power for plain
  certificates.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- The base-two logarithm is polynomial-time on binary naturals, with its result in unary. -/
@[fun_prop]
theorem binary_log_two : ComputableInPolyTime (Nat.log 2) encNat encUnary := by
  have heq (n : ℕ) : (encNat n).length - 1 = Nat.log 2 n := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    rcases n.eq_zero_or_pos with rfl | hn
    · rfl
    · have hs := Nat.size_pos.mpr hn
      symm
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact Nat.lt_size.mp (Nat.sub_lt hs Nat.zero_lt_one)
      · simpa only [Nat.sub_add_cancel hs] using Nat.lt_size_self n
  simpa only [Function.comp_def, heq] using
    unary_sub.comp ((encoding_length encNat).prod (const 1))

/-- The base-two logarithm is polynomial-time with both input and output in unary. -/
@[fun_prop]
theorem unary_log_two : ComputableInPolyTime (Nat.log 2) encUnary encUnary :=
  binary_log_two.comp unary_to_binary

/-- Fixed-base logarithms are polynomial-time on unary counters, including bases zero and one.
The division loop maintains the logarithm identity and a linear bound on its complete state. -/
@[fun_prop]
theorem unary_log_const (base : ℕ) :
    ComputableInPolyTime (Nat.log base) encUnary encUnary := by
  rcases le_or_gt base 1 with hb | hb
  · convert (const (encIn := encUnary) (encOut := encUnary) 0) using 1
    exact funext (Nat.log_of_left_le_one hb)
  let step (state : ℕ × ℕ) :=
    if base ≤ state.1 then (state.1 / base, state.2 + 1) else state
  have hstep : ComputableInPolyTime step (encProd encUnary encUnary)
      (encProd encUnary encUnary) := by
    have h1 := fst encUnary encUnary
    have h2 := snd encUnary encUnary
    simpa only [step, Function.comp_def, decide_eq_true_eq] using
      ite' (unary_le.comp ((const base).prod h1))
        ((unary_div_const base |>.comp h1).prod (unary_add' h2 (const 1))) id'
  have hbound : PolyBounded (fun n : ℕ => (encUnary n).length) (fun n => 3 * n + 1) :=
    polyBounded (unary_add' (unary_mul' (const 3) id') (const 1))
  obtain ⟨hefficient, hspec⟩ := iterate_spec (count := id) (init := fun n => (n, 0))
    (encIn := encUnary) id' (id'.prod (const 0)) hstep
    (fun n i state => state.1 ≤ n ∧ state.2 ≤ i ∧
      (state.1 < base ∨ state.1 + i ≤ n) ∧
      Nat.log base state.1 + state.2 = Nat.log base n)
    (fun n => ⟨Nat.le_refl n, Nat.le_refl 0, Or.inr (Nat.le_refl n), Nat.add_zero _⟩)
    (fun n i state _ h => by
      dsimp only [step]
      split
      · rename_i htest
        have hdrop := Nat.div_lt_self (lt_of_lt_of_le (Nat.zero_lt_of_lt hb) htest) hb
        have hprogress : state.1 + i ≤ n := h.2.2.1.resolve_left (Nat.not_lt.mpr htest)
        have hlog := Nat.log_of_one_lt_of_le hb htest
        refine ⟨(Nat.div_le_self _ _).trans h.1, Nat.add_le_add_right h.2.1 1,
          Or.inr ?_, ?_⟩
        · dsimp only
          rw [Nat.add_comm i 1, ← Nat.add_assoc]
          exact (Nat.add_le_add_right hdrop i).trans hprogress
        · dsimp only
          rw [Nat.add_comm state.2 1, ← Nat.add_assoc, ← hlog, h.2.2.2]
      · rename_i htest
        exact ⟨h.1, Nat.le_succ_of_le h.2.1, Or.inl (Nat.lt_of_not_ge htest), h.2.2.2⟩)
    (size := fun n => 3 * n + 1) hbound (fun n _ state hi h => by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      have h1 : state.1 ≤ n := h.1
      have h2 : state.2 ≤ n := h.2.1.trans hi
      omega)
  have hresult (n : ℕ) : (step^[n] (n, 0)).2 = Nat.log base n := by
    have h := hspec n
    have hsmall : (step^[n] (n, 0)).1 < base := by
      rcases h.2.2.1 with hsmall | hsmall
      · exact hsmall
      · have hz : (step^[n] (n, 0)).1 = 0 := Nat.eq_zero_of_le_zero
          (Nat.le_of_add_le_add_right (b := n) (by simpa only [id_eq, Nat.zero_add] using hsmall))
        exact hz.symm ▸ Nat.zero_lt_of_lt hb
    simpa only [id_eq, Nat.log_of_lt hsmall, zero_add] using h.2.2.2
  simpa only [Function.comp_def, id_eq, hresult] using hefficient.snd'

/-- Ceiling logarithms in any fixed base are polynomial-time on unary counters. -/
@[fun_prop]
theorem unary_clog_const (base : ℕ) :
    ComputableInPolyTime (Nat.clog base) encUnary encUnary := by
  rcases le_or_gt base 1 with hb | hb
  · convert (const (encIn := encUnary) (encOut := encUnary) 0) using 1
    exact funext (Nat.clog_of_left_le_one hb)
  have heq (n : ℕ) : Nat.clog base n =
      if n ≤ 1 then 0 else Nat.log base (n - 1) + 1 := by
    split
    · rename_i hn
      exact Nat.clog_of_right_le_one hn base
    · rename_i hn
      have hgt : 1 < n := Nat.lt_of_not_ge hn
      apply le_antisymm
      · rw [Nat.clog_le_iff_le_pow hb]
        have h := Nat.lt_pow_succ_log_self hb (n - 1)
        exact Nat.sub_add_cancel (Nat.le_of_lt hgt) ▸ h
      · apply Nat.succ_le_of_lt
        rw [Nat.lt_clog_iff_pow_lt hb]
        exact (Nat.pow_log_le_self base (Nat.sub_ne_zero_of_lt hgt)).trans_lt
          (Nat.sub_lt (Nat.zero_lt_of_lt hgt) Nat.zero_lt_one)
  have hcomp : ComputableInPolyTime
      (fun n : ℕ => if n ≤ 1 then 0 else Nat.log base (n - 1) + 1) encUnary encUnary := by
    simpa only [Function.comp_def, decide_eq_true_eq] using
      ite' (unary_le.comp (id'.prod (const 1))) (const 0)
        (unary_add' ((unary_log_const base).comp (unary_sub' id' (const 1))) (const 1))
  convert hcomp using 1
  exact funext heq

/-- Given an efficient unary size function, a fixed factor raised to its fixed-base ceiling
logarithm has a polynomial-time unary output in the caller's original encoding. The bound charges
every intermediate power, including the initial one when the factor is zero. -/
@[fun_prop]
theorem unary_pow_clog_const {α : Type} {input : α ↪ List Bool} {size : α → ℕ}
    (hsize : ComputableInPolyTime size input encUnary) (factor base : ℕ) :
    ComputableInPolyTime (fun x => factor ^ Nat.clog base (size x)) input encUnary := by
  suffices ComputableInPolyTime (fun n : ℕ => factor ^ Nat.clog base n)
      encUnary encUnary from this.comp hsize
  rcases le_or_gt base 1 with hb | hb
  · simpa only [Nat.clog_of_left_le_one hb, pow_zero] using
      (const (encIn := encUnary) (encOut := encUnary) 1)
  obtain ⟨hefficient, hspec⟩ := iterate_spec (count := Nat.clog base) (init := fun _ => 1)
    (step := fun state => state * factor) (encIn := encUnary) (encState := encUnary)
    (unary_clog_const base) (by fun_prop) (by fun_prop)
    (fun _ i state => state = factor ^ i) (fun _ => rfl)
    (fun _ _ _ _ h => by rw [h, pow_succ])
    (size := fun n => base ^ Nat.clog base (max factor 1) *
      (n + 1) ^ Nat.clog base (max factor 1)) (polyBounded (by fun_prop)) (fun n i state hi h => by
      simp only [encUnary_apply, List.length_replicate, h]
      calc factor ^ i ≤ max factor 1 ^ i := Nat.pow_le_pow_left (Nat.le_max_left _ _) _
        _ ≤ max factor 1 ^ Nat.clog base (n + 1) :=
          Nat.pow_le_pow_right (Nat.le_max_right _ _)
            (hi.trans (Nat.clog_mono_right base (Nat.le_succ n)))
        _ ≤ _ := Nat.pow_clog_le_pow_clog_mul_pow_clog hb _ (Nat.succ_ne_zero n))
  simpa only [hspec] using hefficient

end Turing.MultiTapeTM.ComputableInPolyTime
