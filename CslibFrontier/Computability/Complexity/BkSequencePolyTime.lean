/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Additive.BkSequence
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time constructibility of Sergeev's explicit `B_k`-sequence

Sergeev ([Sergeev2023BkSequence], Abstract and pp. 2–3) shows that the size-`n` `B_k`-sequence
`H[n, k]` (`Cslib.sergeevBkSequence n k`) is computable in time `(n + k) ^ O(1)` with output
elements represented in binary:

1. The first `n` odd primes (`Cslib.firstOddPrimes n`) lie below
   `Cslib.primeSearchBound n = (n + 2) * (2 * ⌊log₂(n + 2)⌋ + 4)` and are found in unary
   polynomial time by trial division (`Cslib.Complexity.computableInPolyTime_firstOddPrimes`).
2. Given modulus exponent `r` in unary and odd input `x` in binary, the base-`5` discrete logarithm
   `Cslib.dlogFiveModTwoPow r x` extracts `r - 2` binary digits sequentially via modular
   exponentiation modulo `2 ^ r`, maintaining an accumulator strictly below `2 ^ r`
   (`Cslib.Complexity.computableInPolyTime_dlogFiveModTwoPow`).
3. Combining the unary modulus exponent `Cslib.sergeevModulusExp n k = O(k log(n + 2))` with
   `dlogFiveModTwoPow` over `firstOddPrimes n` certifies `Cslib.sergeevBkSequence` from unary
   `(n, k)` (`encProd encUnary encUnary`) to a framed list of binary naturals (`encList encNat`)
   (`Cslib.Complexity.computableInPolyTime_sergeevBkSequence`).

## Main results

* `Cslib.Complexity.computableInPolyTime_firstOddPrimes`: `firstOddPrimes` is computable in
  polynomial time from unary `n` to unary prime entries.
* `Cslib.Complexity.computableInPolyTime_dlogFiveModTwoPow`: `dlogFiveModTwoPow` is computable in
  polynomial time from `(r, x)` under `encProd encUnary encNat` to `encNat`.
* `Cslib.Complexity.computableInPolyTime_sergeevModulusExp`: `sergeevModulusExp` is computable in
  polynomial time from unary `(n, k)` (`encProd encUnary encUnary`) to `encUnary`.
* `Cslib.Complexity.computableInPolyTime_sergeevBkSequence`: `sergeevBkSequence` is computable in
  polynomial time from unary `(n, k)` (`encProd encUnary encUnary`) to binary entries
  (`encList encNat`).

## References

* [I. S. Sergeev, *An Explicit Finite $B_k$-Sequence*][Sergeev2023BkSequence], arXiv:2304.03988v1,
  pp. 1–3.
-/

public section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local fun_prop] binary_mod'

namespace Cslib.Complexity

/-- Computing the first `n` odd primes from unary `n` (`encUnary`) produces a framed list of unary
primes (`encList encUnary`) in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_firstOddPrimes :
    ComputableInPolyTime firstOddPrimes encUnary (encList encUnary) := by
  unfold firstOddPrimes primeSearchBound
  fun_prop

/-- Computing Sergeev's base-`5` discrete logarithm `dlogFiveModTwoPow r x` from unary modulus
exponent `r` and binary integer `x` (`encProd encUnary encNat`) produces a binary natural
(`encNat`) in polynomial time ([Sergeev2023BkSequence], pp. 2–3). -/
@[fun_prop]
theorem computableInPolyTime_dlogFiveModTwoPow :
    ComputableInPolyTime (fun p : ℕ × ℕ => dlogFiveModTwoPow p.1 p.2)
      (encProd encUnary encNat) encNat := by
  have := binary_two_pow
  let normX : ℕ × ℕ → ℕ := fun p =>
    if p.2 % 4 = 1 then p.2 % 2 ^ p.1 else (2 ^ p.1 - p.2 % 2 ^ p.1) % 2 ^ p.1
  have hnormX : ComputableInPolyTime normX (encProd encUnary encNat) encNat := by
    polytime [normX]
  let encQ := encProd (encProd (encProd encUnary encNat) encNat) encUnary
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => dlogFiveStep q.1.1.1 q.1.1.2 q.1.2 q.2) encQ encNat := by
    have h2r : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 ^ q.1.1.1) encQ encNat := by
      polytime
    let inv5a (q : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ :=
      Nat.powMod 5 (2 ^ (q.1.1.1 - 2) - q.1.2) (2 ^ q.1.1.1)
    have hinv5a : ComputableInPolyTime inv5a encQ encNat :=
      (binary_powMod (.const 5)
        (by polytime : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
          2 ^ (q.1.1.1 - 2) - q.1.2) encQ encNat)
        h2r fun _ => Nat.two_pow_pos _).of_enc_eq fun _ => by simp only [inv5a, Nat.powMod_def]
    let u (q : ((ℕ × ℕ) × ℕ) × ℕ) : ℕ :=
      Nat.powMod (inv5a q * q.1.1.2 % 2 ^ q.1.1.1) (2 ^ (q.1.1.1 - 3 - q.2)) (2 ^ q.1.1.1)
    have hu : ComputableInPolyTime u encQ encNat :=
      (binary_powMod
        (by polytime : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
          inv5a q * q.1.1.2 % 2 ^ q.1.1.1) encQ encNat)
        (by polytime : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
          2 ^ (q.1.1.1 - 3 - q.2)) encQ encNat)
        h2r fun _ => Nat.two_pow_pos _).of_enc_eq fun _ => by simp only [u, Nat.powMod_def]
    exact ((hu.decide_eq' (by polytime)).ite_decide (by polytime) (by polytime)).of_enc_eq
      fun _ => rfl
  exact foldlWith (encP := encProd encUnary encNat) (encA := encUnary)
    (encL := encList encUnary) (encB := encNat)
    (par := fun p : ℕ × ℕ => (p.1, normX p)) (list := fun p : ℕ × ℕ => List.range (p.1 - 2))
    (step := fun (rx : ℕ × ℕ) (a i : ℕ) => dlogFiveStep rx.1 rx.2 a i)
    (by polytime) (by polytime)
    (.const 0) hstep (B := fun p => (encProd encUnary encNat p).length) PolyBounded.self
    fun p j hj => by
      rw [List.length_range] at hj
      have hlt : ((List.range (p.1 - 2)).take j).foldl (dlogFiveStep p.1 (normX p)) 0 < 2 ^ p.1 :=
        (foldl_dlogFiveStep_take_lt p.1 (normX p) (p.1 - 2) j hj).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega))
      calc (encNat (((List.range (p.1 - 2)).take j).foldl (dlogFiveStep p.1 (normX p)) 0)).length
          = (((List.range (p.1 - 2)).take j).foldl (dlogFiveStep p.1 (normX p)) 0).size := by
            rw [encNat_apply, Nat.size_eq_bits_len]
        _ ≤ p.1 := Nat.size_le.mpr hlt
        _ = (encUnary p.1).length := by simp only [encUnary_apply, List.length_replicate]
        _ ≤ (encProd encUnary encNat p).length := length_le_encProd_left encUnary encNat p

/-- Computing Sergeev's modulus exponent `sergeevModulusExp n k` from unary `(n, k)`
(`encProd encUnary encUnary`) produces a unary exponent (`encUnary`) in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sergeevModulusExp :
    ComputableInPolyTime (fun p : ℕ × ℕ => sergeevModulusExp p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [sergeevModulusExp]

/-- **Explicitness of Sergeev's `B_k`-sequence** ([Sergeev2023BkSequence], Abstract and pp. 2–3):
given `(n, k)` in unary (`encProd encUnary encUnary`), `sergeevBkSequence n k` is computable in
polynomial time (`(n + k) ^ O(1)` steps) as a framed list of binary naturals (`encList encNat`). -/
@[fun_prop]
theorem computableInPolyTime_sergeevBkSequence :
    ComputableInPolyTime (fun p : ℕ × ℕ => sergeevBkSequence p.1 p.2)
      (encProd encUnary encUnary) (encList encNat) := by
  polytime [sergeevBkSequence]

end Cslib.Complexity

end
