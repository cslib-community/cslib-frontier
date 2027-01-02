/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Padding.Tally
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier

/-!
# Hartmanis--Immerman--Sewelson equivalence for tally languages in `NP`

`CslibFrontier.Computability.Complexity.Classes.Padding.Tally` proves one direction of the tally
equivalence of Hartmanis, Immerman and Sewelson (`Cslib.Complexity.E_eq_NE_of_tally`): if every
tally language in `NP` lies in `P`, then `E = NE` (and `EXP = NEXP`). This module proves the
converse inclusion and records the complete equivalence between:

1. linear exponential time collapse `E encBits = NE encBits`;
2. polynomial-time decidability of every tally language in `NP`
   (`∀ L ∈ TALLY, L ∈ NP encBits → L ∈ P encBits`);
3. collapse of unary polynomial-time classes `P encUnary = NP encUnary`.

The passage between unary and binary numbers holds set by set. A number `n` has about `log₂ n`
binary digits, so a time bound polynomial in `n` is a time bound `2 ^ O(ℓ)` in the number `ℓ` of its
digits, and `NP encUnary = NE encNat` (`Cslib.Complexity.NP_encUnary_eq_NE_encNat`).

In [Hartmanis, Immerman and Sewelson, Introduction and Outline of Results, Corollary, printed
p. 162][HartmanisImmermanSewelson1985] (where the paper writes `EXPTIME = ⋃_{c > 0} TIME[2^{cn}]`
and `NEXPTIME = ⋃_{c > 0} NTIME[2^{cn}]`, matching `Cslib.Complexity.E` and `Cslib.Complexity.NE`
rather than `EXP` and `NEXP`), the corollary states that for any oracle `A`, there are sparse sets
in `NP^A \ P^A` iff there are tally sets in `NP^A \ P^A` iff `EXPTIME^A ≠ NEXPTIME^A`.
`Cslib.Complexity.E_eq_NE_iff_tally` formalizes the collapse (contrapositive) form of the
unrelativized instance, restricted to the tally-language equivalence on binary words; the
sparse-set equivalence (Theorem 1, printed p. 163) and oracle relativization are not formalized
here.

## Main results

* `Cslib.Complexity.mem_P_encUnary_preimage_iff_of_mem_TALLY`,
  `Cslib.Complexity.mem_NP_encUnary_preimage_iff_of_mem_TALLY`: a tally language lies in `P`
  (resp. `NP`) iff its `encUnary` preimage lies in `P encUnary` (resp. `NP encUnary`).
* `Cslib.Complexity.image_encUnary_mem_P_iff`, `Cslib.Complexity.image_encUnary_mem_NP_iff`:
  `encUnary '' A` is in `P encBits` (resp. `NP encBits`) iff `A` is in `P encUnary`
  (resp. `NP encUnary`).
* `Cslib.Complexity.preimage_mem_NE_of_mem_NP_encUnary`: a set of numbers in `NP encUnary` pulls
  back to `NE` along a polynomial-time map with values at most exponential in the input length.
* `Cslib.Complexity.preimage_mem_NP_encUnary_of_mem_NE`: a problem in `NE` pulls back to
  `NP encUnary` along a polynomial-time map whose value at `n` has a code of length `O(log n)`.
* `Cslib.Complexity.NP_encUnary_eq_NE_encNat`: `NP` for unary numbers is `NE` for binary numbers.
* `Cslib.Complexity.P_encUnary_eq_NP_encUnary_iff_tally`: `P encUnary = NP encUnary` iff every
  tally problem in `NP encBits` lies in `P encBits`.
* `Cslib.Complexity.E_eq_NE_iff_tally`,
  `Cslib.Complexity.P_encUnary_eq_NP_encUnary_iff_E_eq_NE`,
  `Cslib.Complexity.P_ne_NP_of_P_encUnary_ne_NP_encUnary`: the unrelativized
  Hartmanis--Immerman--Sewelson tally characterization and its `P ≠ NP` consequence.

## References

* [J. Hartmanis, N. Immerman, V. Sewelson, *Sparse sets in NP − P: EXPTIME versus NEXPTIME*,
  Information and Control 65(2--3), 158--181, 1985, Corollary, printed
  p. 162][HartmanisImmermanSewelson1985]
* [N. Immerman, *Descriptive Complexity*][Immerman1999]
-/

public section

namespace Cslib.Complexity

open Filter Turing.MultiTapeTM

private theorem mem_tally_iff_length {L : Set (List Bool)} (hT : L ∈ TALLY) (x : List Bool) :
    x ∈ L ↔ (∀ b ∈ x, b = true) ∧ encUnary x.length ∈ L := by
  constructor
  · intro hx
    have hall : ∀ b ∈ x, b = true := hT x hx
    have hrep : x = List.replicate x.length true := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    exact ⟨hall, by simpa only [encUnary_apply, ← hrep] using hx⟩
  · rintro ⟨hall, hlen⟩
    have hrep : x = List.replicate x.length true := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    simpa only [encUnary_apply, ← hrep] using hlen

/-- A tally language `L ∈ TALLY` lies in `P encBits` iff its unary preimage `encUnary ⁻¹' L` lies
in `P encUnary`. -/
theorem mem_P_encUnary_preimage_iff_of_mem_TALLY {L : Set (List Bool)} (hT : L ∈ TALLY) :
    encUnary ⁻¹' L ∈ P encUnary ↔ L ∈ P encBits := by
  constructor
  · rintro ⟨dec, hdec, hiff⟩
    have hlen : ComputableInPolyTime (fun x : List Bool => dec x.length) encBits encBool :=
      hdec.comp (ComputableInPolyTime.encoding_length encBits)
    refine ⟨fun x => decide (x = List.replicate x.length true) && dec x.length,
      ComputableInPolyTime.bool_and' computableInPolyTime_allTrue hlen, fun x => ?_⟩
    rw [mem_tally_iff_length hT, ← Set.mem_preimage, hiff x.length, Bool.and_eq_true,
      decide_eq_true_eq, List.eq_replicate_iff]
    simp
  · intro hL
    exact PolyTimeReducible.mem_P ⟨encUnary, ComputableInPolyTime.of_eq fun _ => rfl,
      fun _ => Iff.rfl⟩ hL

/-- A tally language `L ∈ TALLY` lies in `NP encBits` iff its unary preimage `encUnary ⁻¹' L` lies
in `NP encUnary`. -/
theorem mem_NP_encUnary_preimage_iff_of_mem_TALLY {L : Set (List Bool)} (hT : L ∈ TALLY) :
    encUnary ⁻¹' L ∈ NP encUnary ↔ L ∈ NP encBits := by
  constructor
  · intro hpre
    have hlen : {x : List Bool | x.length ∈ encUnary ⁻¹' L} ∈ NP encBits :=
      PolyTimeReducible.mem_NP ⟨List.length, ComputableInPolyTime.encoding_length encBits,
        fun _ => Iff.rfl⟩ hpre
    have heq : L = {x : List Bool | ∀ b ∈ x, b = true} ∩
        {x : List Bool | x.length ∈ encUnary ⁻¹' L} :=
      Set.ext fun x => mem_tally_iff_length hT x
    rw [heq]
    exact inter_mem_NP (P_subset_NP allTrue_mem_P) hlen
  · intro hL
    exact PolyTimeReducible.mem_NP ⟨encUnary, ComputableInPolyTime.of_eq fun _ => rfl,
      fun _ => Iff.rfl⟩ hL

/-- For every set `A : Set ℕ`, the tally language `encUnary '' A` lies in `P encBits` iff
`A ∈ P encUnary`. -/
theorem image_encUnary_mem_P_iff {A : Set ℕ} :
    encUnary '' A ∈ P encBits ↔ A ∈ P encUnary := by
  have hpre : encUnary ⁻¹' (encUnary '' A) = A := Set.preimage_image_eq A encUnary.injective
  simpa only [hpre] using
    (mem_P_encUnary_preimage_iff_of_mem_TALLY (image_encUnary_mem_TALLY A)).symm

/-- For every set `A : Set ℕ`, the tally language `encUnary '' A` lies in `NP encBits` iff
`A ∈ NP encUnary`. -/
theorem image_encUnary_mem_NP_iff {A : Set ℕ} :
    encUnary '' A ∈ NP encBits ↔ A ∈ NP encUnary := by
  have hpre : encUnary ⁻¹' (encUnary '' A) = A := Set.preimage_image_eq A encUnary.injective
  simpa only [hpre] using
    (mem_NP_encUnary_preimage_iff_of_mem_TALLY (image_encUnary_mem_TALLY A)).symm

/-- `P encUnary = NP encUnary` iff every tally language in `NP encBits` lies in `P encBits`. -/
theorem P_encUnary_eq_NP_encUnary_iff_tally :
    P encUnary = NP encUnary ↔ ∀ L ∈ TALLY, L ∈ NP encBits → L ∈ P encBits := by
  constructor
  · intro hEq L hT hNP
    rw [← mem_P_encUnary_preimage_iff_of_mem_TALLY hT, hEq,
      mem_NP_encUnary_preimage_iff_of_mem_TALLY hT]
    exact hNP
  · intro hTally
    refine P_subset_NP.antisymm fun A hA => ?_
    rw [← image_encUnary_mem_P_iff]
    exact hTally (encUnary '' A) (image_encUnary_mem_TALLY A) (image_encUnary_mem_NP_iff.mpr hA)

/-- **From `NP` in unary to `NE`.** Let `A` be a set of numbers in `NP encUnary`, and let `g` be a
polynomial-time map into binary numbers whose values are at most exponential in the input length.
Then `g ⁻¹' A` is in `NE`: writing `g a` in unary takes time `2 ^ O((enc a).length)`, and the
machine for `A` then runs in time polynomial in `g a`. -/
theorem preimage_mem_NE_of_mem_NP_encUnary {α : Type} {enc : α ↪ List Bool} {A : Set ℕ}
    {g : α → ℕ} {C : ℕ} (hA : A ∈ NP encUnary) (hg : ComputableInPolyTime g enc encNat)
    (hle : ∀ a, g a ≤ 2 ^ (C * ((enc a).length + 1))) : g ⁻¹' A ∈ NE enc := by
  obtain ⟨t, s, ht, -, hts⟩ := hg
  obtain ⟨K, hK⟩ := ht.exists_le_mul_two_pow
  have hbin : ComputableInOWithOutput g enc encNat (fun a => t (enc a).length)
      (fun a => s (enc a).length + (encNat (g a)).length) :=
    .of_bounds hts 1 (fun a => by omega) (fun a => by omega) fun a => by omega
  have hunary := (ComputableInOWithOutput.natToUnary.comp hbin).of_enc_eq
    (g := fun a => encUnary (g a)) (encC := encBits) fun _ => rfl
  have htime (a : α) : t (enc a).length + g a ≤
      (K + 1) * (2 ^ ((C + 1) * ((enc a).length + 1)) + 1) := by
    have h₁ : g a ≤ 2 ^ ((C + 1) * ((enc a).length + 1)) :=
      (hle a).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ C.le_succ))
    have h₂ := (hK (enc a).length).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right two_pos
      (show (enc a).length ≤ (C + 1) * ((enc a).length + 1) by nlinarith)))
    linarith
  obtain ⟨d, hd⟩ := preimage_mem_NTIME_of_mem_NP (image_encUnary_mem_NP_iff.mpr hA)
    (T₀ := fun m => 2 ^ ((C + 1) * (m + 1)))
    (hunary.mono (K + 1) htime fun a => Nat.le_trans (Nat.le_succ _)
      (Nat.le_mul_of_pos_left _ K.succ_pos))
  have hpre : (fun a => encUnary (g a)) ⁻¹' (encUnary '' A) = g ⁻¹' A := by
    ext a
    simp
  rw [← hpre]
  refine mem_NE_iff.mpr ⟨(C + 2) * d, NTIME_mono_of_eventually_le ?_ hd⟩
  filter_upwards [eventually_ge_atTop (C + 2)] with m hm
  calc (2 ^ ((C + 1) * (m + 1)) + 1) ^ d ≤ (2 ^ ((C + 2) * m)) ^ d :=
        Nat.pow_le_pow_left (Nat.pow_lt_pow_right one_lt_two (by nlinarith)) d
    _ = 2 ^ ((C + 2) * d * m) := by rw [← pow_mul]; ring_nf

/-- **From `NE` to `NP` in unary.** Let `B` be a problem in `NE`, and let `h` be a polynomial-time
map from unary numbers such that the code of `h n` has length `O(log n)`. Then `h ⁻¹' B` is in
`NP encUnary`: on a code of length `O(log n)`, time `2 ^ O((enc (h n)).length)` is polynomial in
`n`. -/
theorem preimage_mem_NP_encUnary_of_mem_NE {α : Type} {enc : α ↪ List Bool} {B : Set α}
    {h : ℕ → α} {C : ℕ} (hB : B ∈ NE enc) (hh : ComputableInPolyTime h encUnary enc)
    (hlen : ∀ n, (enc (h n)).length ≤ C * (n.size + 1)) : h ⁻¹' B ∈ NP encUnary := by
  obtain ⟨k, hk⟩ := mem_NE_iff.mp hB
  obtain ⟨V, c, hV, hVB⟩ := exists_verifier_of_mem_NTIME hk
  have hV' : ComputableInPolyTime V (encProd enc encBits) encBool :=
    hV.computableInPolyTime (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
  obtain ⟨q, hq⟩ := (show PolynomiallyBounded fun n => c * (4 * n + 2) ^ (k * C) + c by
    fun_prop).exists_polynomial_le
  refine mem_NP.mpr ⟨q, fun x => V (h x.1, x.2), by fun_prop, fun n => hVB (h n) _ ?_⟩
  have hpow : 2 ^ (k * (enc (h n)).length) ≤ (4 * n + 2) ^ (k * C) :=
    calc 2 ^ (k * (enc (h n)).length) ≤ 2 ^ ((n.size + 1) * (k * C)) :=
          Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left k (hlen n)])
      _ ≤ (4 * n + 2) ^ (k * C) := by
          rw [pow_mul]
          exact Nat.pow_le_pow_left (by have := Nat.two_pow_size_le n; rw [pow_succ]; omega) _
  simpa using (Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) c).trans (hq n).2

/-- **`NP` in unary is `NE` in binary.** A set of numbers is in `NP` for the unary encoding exactly
when it is in `NE` for the binary encoding
[Immerman, Exercise 7.26, hint to part 3, p. 155][Immerman1999]. -/
theorem NP_encUnary_eq_NE_encNat : NP encUnary = NE encNat := by
  refine Set.Subset.antisymm (fun A hA => ?_) fun A hA => ?_
  · exact preimage_mem_NE_of_mem_NP_encUnary (g := fun n => n) (C := 1) hA (by fun_prop) fun n =>
      n.lt_size_self.le.trans (Nat.pow_le_pow_right two_pos (by
        rw [encNat_apply, Nat.size_eq_bits_len]; omega))
  · exact preimage_mem_NP_encUnary_of_mem_NE (h := fun n => n) (C := 1) hA (by fun_prop) fun n => by
      rw [encNat_apply, Nat.size_eq_bits_len]; omega

private theorem P_encUnary_eq_NP_encUnary_of_E_eq_NE (hE : E encBits = NE encBits) :
    P encUnary = NP encUnary := by
  refine P_subset_NP.antisymm fun A hA => ?_
  have hBinNE : ofBits ⁻¹' A ∈ NE encBits :=
    preimage_mem_NE_of_mem_NP_encUnary (C := 1) hA .bitsToNat fun w =>
      (ofBits_lt_two_pow w).le.trans
        (Nat.pow_le_pow_right two_pos (by simp [encBits_apply]))
  rw [← hE] at hBinNE
  obtain ⟨k, hk⟩ := mem_E_iff.mp hBinNE
  have htoBitsO : ComputableInOWithOutput (fun n : ℕ => n.bits) encUnary encBits
      (fun n => 2 * n) (fun n => 2 * n) := by
    refine ((ComputableInOWithOutput.of_eq (f := encNat) (encIn := encNat) (encMid := encBits)
      fun _ => rfl).comp ComputableInOWithOutput.unaryToNat).mono_le (fun n => ?_) (fun n => ?_) <;>
    · have hsz : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
      rw [← Nat.size_eq_bits_len] at hsz
      simp only [encNat_apply]; omega
  have hpreA : A = (fun n : ℕ => n.bits) ⁻¹' (ofBits ⁻¹' A) := by
    ext n
    simp [ofBits_bits]
  let M : ℕ := max 1 k
  refine mem_P_iff_exists_mem_DTIME.mpr ⟨M + 1, ?_⟩
  rw [hpreA]
  refine DTIME_mono_of_eventually_le (t₁ := fun n => 2 * n + (2 * n + 1) ^ k) ?_
    (preimage_mem_DTIME (C := 1) hk htoBitsO fun n => ?_)
  · filter_upwards [eventually_ge_atTop (2 + 3 ^ k + 1)] with n hn
    have hn1 : 1 ≤ n := by have : 0 ≤ 3 ^ k := Nat.zero_le _; omega
    have h1 : n ≤ n ^ M := by
      simpa using Nat.pow_le_pow_right hn1 (le_max_left 1 k)
    have h2 : (2 * n + 1) ^ k ≤ 3 ^ k * n ^ M := by
      calc (2 * n + 1) ^ k ≤ (3 * n) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 3 ^ k * n ^ k := Nat.mul_pow 3 n k
        _ ≤ 3 ^ k * n ^ M :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right 1 k))
    calc 2 * n + (2 * n + 1) ^ k
        ≤ (2 + 3 ^ k) * n ^ M := by nlinarith
      _ ≤ n * n ^ M := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n ^ (M + 1) := by rw [pow_succ']
  · simp only [encUnary_apply, List.length_replicate, encBits_apply]
    have hsz : 2 ^ (k * n.bits.length) ≤ (2 * n + 1) ^ k := by
      rw [Nat.size_eq_bits_len, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.two_pow_size_le n) k
    omega

/-- **Hartmanis--Immerman--Sewelson tally equivalence**: `E encBits = NE encBits` iff every tally
language in `NP encBits` belongs to `P encBits`
[Hartmanis, Immerman and Sewelson, Corollary, printed p. 162][HartmanisImmermanSewelson1985].

This is the collapse (contrapositive) form of the unrelativized instance of the Corollary on
printed p. 162 (where the paper's `EXPTIME` and `NEXPTIME` denote single-exponential time
`⋃ c > 0, TIME[2^(c * n)]` and `⋃ c > 0, NTIME[2^(c * n)]`, i.e., `E` and `NE`), restricted to the
equivalence between single-exponential time collapse on binary words and every all-ones `NP`
language lying in `P` (without the sparse-set equivalence or oracle relativization). -/
theorem E_eq_NE_iff_tally :
    E encBits = NE encBits ↔ ∀ L ∈ TALLY, L ∈ NP encBits → L ∈ P encBits :=
  ⟨fun hE => P_encUnary_eq_NP_encUnary_iff_tally.mp (P_encUnary_eq_NP_encUnary_of_E_eq_NE hE),
    E_eq_NE_of_tally⟩

/-- **Hartmanis--Immerman--Sewelson tally equivalence (unary form)**: `P encUnary = NP encUnary` iff
`E encBits = NE encBits`, the unary-encoding reformulation of `E_eq_NE_iff_tally`
[Hartmanis, Immerman and Sewelson, Corollary, printed p. 162][HartmanisImmermanSewelson1985]. -/
theorem P_encUnary_eq_NP_encUnary_iff_E_eq_NE :
    P encUnary = NP encUnary ↔ E encBits = NE encBits :=
  P_encUnary_eq_NP_encUnary_iff_tally.trans E_eq_NE_iff_tally.symm

/-- Separation `P encUnary ≠ NP encUnary` implies standard binary separation
`P encBits ≠ NP encBits`. -/
theorem P_ne_NP_of_P_encUnary_ne_NP_encUnary (h : P encUnary ≠ NP encUnary) :
    P encBits ≠ NP encBits := fun hEq =>
  (P_encUnary_eq_NP_encUnary_iff_E_eq_NE.not.mp h) (E_eq_NE_of_P_eq_NP hEq)

end Cslib.Complexity
