/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-!
# Polynomial-Time Summation of Rational Lists

Provides `Turing.MultiTapeTM.ComputableInPolyTime.rat_listSum`: summing a list `l : List ℚ` under
`encList encRat` is computable in polynomial time by accumulating an unnormalized
numerator–denominator pair `(a, b) : ℤ × ℕ` with linearly bounded bit length and normalizing once
via `Rat.divInt`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.rat_listSum`: polynomial-time rational list summation.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

private def unnormRatAdd (acc : ℤ × ℕ) (q : ℚ) : ℤ × ℕ :=
  (acc.1 * (q.den : ℤ) + q.num * (acc.2 : ℤ), acc.2 * q.den)

private theorem unnormRatAdd_fold_eq (xs : List ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b) :
    let r := xs.foldl unnormRatAdd (a, b)
    0 < r.2 ∧ Rat.divInt r.1 (r.2 : ℤ) = Rat.divInt a (b : ℤ) + xs.sum := by
  induction xs generalizing a b with
  | nil => exact ⟨hb, by simp⟩
  | cons q tl ih =>
    simp only [List.foldl_cons, List.sum_cons]
    obtain ⟨hpos, heq⟩ := ih (a * (q.den : ℤ) + q.num * (b : ℤ)) (b * q.den)
      (Nat.mul_pos hb q.den_pos)
    refine ⟨hpos, heq.trans ?_⟩
    have hadd : Rat.divInt (a * (q.den : ℤ) + q.num * (b : ℤ)) ((b * q.den : ℕ) : ℤ) =
        Rat.divInt a (b : ℤ) + q := by
      conv_rhs => rw [← Rat.num_divInt_den q]
      rw [Rat.divInt_add_divInt _ _ (Nat.cast_ne_zero.mpr hb.ne')
        (Nat.cast_ne_zero.mpr q.den_pos.ne')]
      push_cast; rfl
    rw [hadd, add_assoc]

/-- Summing a framed list of rational numbers `List.sum : List ℚ → ℚ` is computable in polynomial
time under `encList encRat` and `encRat`. -/
@[fun_prop]
theorem rat_listSum : ComputableInPolyTime (List.sum : List ℚ → ℚ) (encList encRat) encRat := by
  have hstep : ComputableInPolyTime
      (fun p : (ℤ × ℕ) × ℚ => unnormRatAdd p.1 p.2)
      (encPair (encPair encIntBin encNat) encRat) (encPair encIntBin encNat) := by
    unfold unnormRatAdd; fun_prop
  have hfold : ComputableInPolyTime
      (fun l : List ℚ => l.foldl unnormRatAdd (0, 1))
      (encList encRat) (encPair encIntBin encNat) := by
    have hsize_encNat : ∀ n : ℕ, n.size = (encNat n).length := fun n => by
      rw [encNat_apply, Nat.size_eq_bits_len]
    have hlen_ratd : ∀ (a : ℤ) (b : ℕ), (encPair encIntBin encNat (a, b)).length =
        3 + 2 * a.natAbs.size + b.size := fun a b => by
      rw [length_encPair]; dsimp only; rw [length_encIntBin, ← hsize_encNat]; omega
    refine ComputableInPolyTime.foldl' id' (const ((0 : ℤ), (1 : ℕ))) hstep
      (B := fun l => 16 * ((encList encRat l).length + 1) ^ 1)
      (PolyBounded.of_forall_le 16 1 fun _ => le_rfl) fun l i _ => ?_
    have hsz : ∀ (xs : List ℚ) (a : ℤ) (b : ℕ),
        let r := xs.foldl unnormRatAdd (a, b)
        r.2.size ≤ b.size + (encList encRat xs).length ∧
        r.1.natAbs.size ≤ max a.natAbs.size b.size + (encList encRat xs).length := by
      intro xs; induction xs with
      | nil => intro a b; exact ⟨by simp, by simp⟩
      | cons q tl ih =>
        intro a b
        simp only [List.foldl_cons, encList_cons, List.length_append]
        have hqlen : q.num.natAbs.size + q.den.size + 1 ≤
            (MultiTapeTM.frame (encRat q)).length := by
          rw [length_frame, encRat_apply, show encRatData (q.num, q.den) =
            encPair encIntBin encNat (q.num, q.den) from rfl, hlen_ratd]; omega
        let a' : ℤ := a * (q.den : ℤ) + q.num * (b : ℤ)
        let b' : ℕ := b * q.den
        have hb' : b'.size ≤ b.size + q.den.size := Nat.size_mul_le b q.den
        have ha' : a'.natAbs.size ≤
            max a.natAbs.size b.size + q.num.natAbs.size + q.den.size + 1 := by
          have htri : a'.natAbs ≤ a.natAbs * q.den + q.num.natAbs * b := by
            simpa [a', Int.natAbs_mul] using Int.natAbs_add_le (a * q.den) (q.num * b)
          have hs1 := (Nat.size_le_size htri).trans (Nat.size_add_le_max _ _)
          have hs2 := Nat.size_mul_le a.natAbs q.den
          have hs3 := Nat.size_mul_le q.num.natAbs b
          exact hs1.trans (by
            have : max (a.natAbs * q.den).size (q.num.natAbs * b).size ≤
                max a.natAbs.size b.size + q.num.natAbs.size + q.den.size :=
              max_le (hs2.trans (by have := le_max_left a.natAbs.size b.size; omega))
                (hs3.trans (by have := le_max_right a.natAbs.size b.size; omega))
            omega)
        obtain ⟨h1, h2⟩ := ih a' b'
        refine ⟨h1.trans (by omega), h2.trans ?_⟩
        have hm : max a'.natAbs.size b'.size ≤
            max a.natAbs.size b.size + (MultiTapeTM.frame (encRat q)).length :=
          max_le (ha'.trans (by omega))
            (hb'.trans (by have := le_max_right a.natAbs.size b.size; omega))
        omega
    obtain ⟨hb_sz, ha_sz⟩ := hsz (l.take i) 0 1
    set r := (l.take i).foldl unnormRatAdd (0, 1)
    have htake := length_encList_sublist encRat (List.take_sublist i l)
    have h1 : r.2.size ≤ 1 + (encList encRat (l.take i)).length := by
      simpa [show (1 : ℕ).size = 1 by decide] using hb_sz
    have h2 : r.1.natAbs.size ≤ 1 + (encList encRat (l.take i)).length := by
      simpa [show (0 : ℕ).size = 0 by decide, show (1 : ℕ).size = 1 by decide] using ha_sz
    rw [show r = (r.1, r.2) from rfl, hlen_ratd, pow_one]; omega
  have hdiv : ComputableInPolyTime (fun p : ℤ × ℕ => Rat.divInt p.1 (p.2 : ℤ))
      (encPair encIntBin encNat) encRat := by fun_prop
  refine (hdiv.comp hfold).of_enc_eq fun l => congrArg encRat ?_
  have h := (unnormRatAdd_fold_eq l 0 1 Nat.one_pos).2
  dsimp only [Function.comp_apply]
  rw [h, Rat.zero_divInt, zero_add]

end Turing.MultiTapeTM.ComputableInPolyTime
