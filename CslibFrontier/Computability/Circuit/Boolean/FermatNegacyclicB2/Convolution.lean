/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.FermatNegacyclicB2.RingArithmetic
public import CslibFrontier.Foundations.Algebra.Negacyclic
import CslibFrontier.Foundations.Algebra.DFT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Negacyclic Convolution over `ZMod (2 ^ m + 1)` and `ZMod (2 ^ (k + 2))`

This module establishes `B₂` `Synthesis` bounds for the two negacyclic convolution legs
combined by Garner CRT in each Schönhage–Strassen recursive stage:

1. **Fermat-ring negacyclic FFT (`synthesis_b2_fermatNegacyclicMul`):** radix-2 Cooley–Tukey DFT
   and twisted negacyclic convolution in `ZMod (2 ^ m + 1)` using power-of-2 roots of unity and
   zero integer multiplications outside the recursive pointwise calls, costing at most
   `2 ^ k * mulCost + 120 * k * 2 ^ k * (m + 1)` `B₂` gates.
2. **Kronecker-packed `mod 2 ^ (k + 2)` negacyclic convolution
   (`synthesis_b2_modPow2NegacyclicMul`):** packs `2 ^ k` residues of width `k + 2` at stride
   `3 * k + 4`, computes one Karatsuba wide integer product, and subtracts the wraparound slots
   in `Karatsuba.gates (2 ^ k * (3 * k + 4)) + 1 + 6 * 2 ^ k * (k + 2)` `B₂` gates.

## Main definitions

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.vecFermatWires`: wire set of a `Fin R`-indexed
  vector of canonical Fermat words.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.packWords`: zero-gate stride-`s` radix packing of
  `R` words of width `w` into an `(R * s)`-bit word.

## Main results

* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_fermatNegacyclicMul`: `B₂`
  `Synthesis` bound for negacyclic convolution over `ZMod (2 ^ m + 1)` via Cooley–Tukey
  butterflies.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.toNat_packWords`: radix-`2 ^ s` evaluation of
  `packWords`.
* `Cslib.Circuits.Boolean.FermatNegacyclicB2.synthesis_b2_modPow2NegacyclicMul`: `B₂`
  `Synthesis` bound for negacyclic convolution modulo `2 ^ (k + 2)` via Kronecker substitution
  and Karatsuba multiplication.

## Implementation notes

* `packWords` is kept non-exposed with explicit interface lemmas (`getLsbD_packWords`,
  `wordWires_packWords_subset`, `toNat_packWords`) so downstream modules can reason about packed
  radix sums without unfolding bit-indexing arithmetic.
* The radix upper bound `radixSum_lt` is factored out once and shared between `toNat_packWords`
  and `radix_extract_slot`.
-/

public section

namespace Cslib.Circuits.Boolean.FermatNegacyclicB2

open Cslib.Circuits Cslib.Circuits.Boolean
open Finset

/-! ### 1. Radix-2 Cooley–Tukey DFT and negacyclic convolution in `ZMod (2 ^ m + 1)` -/

/-- The union of `wordWires` over a `Fin R`-indexed vector of canonical Fermat words. -/
abbrev vecFermatWires {n m R : ℕ} (a : Fin R → BitString n → ZMod (2 ^ m + 1)) :
    Set (BooleanFunction n) :=
  ⋃ j : Fin R, wordWires fun x => canonicalFermatWord m (a j x)

/-- Principal half-order identity `((2 ^ (2 * e)) ^ (2 ^ (k - 1))) = -1` in `ZMod (2 ^ m + 1)`
when `1 ≤ k` and `e * 2 ^ k = m`. -/
private theorem two_pow_two_mul_half_eq_neg_one {m k e : ℕ} (hk : 1 ≤ k) (he : e * 2 ^ k = m) :
    ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) ^ (2 ^ (k - 1)) = -1 := by
  have hexp : 2 * e * 2 ^ (k - 1) = m := by
    calc 2 * e * 2 ^ (k - 1) = e * (2 * 2 ^ (k - 1)) := by ring
      _ = e * 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      _ = m := he
  rw [← pow_mul, hexp, two_pow_eq_neg_one_zmod]

section FermatDFT

variable {n m : ℕ}

/-- Single radix-2 Cooley–Tukey butterfly stage over `ZMod (2 ^ m + 1)` (`m ≥ 1`): given even and
odd half-DFT wire vectors `E, O`, synthesizes all `2 ^ k` butterfly pairs
`(E j + O j * 2 ^ (e * j), E j - O j * 2 ^ (e * j))` in `2 ^ k * (50 * (m + 1))` `B₂` gates. -/
private theorem synthesis_b2_fermatButterfly {k e : ℕ} (hm : 1 ≤ m)
    {s : Set (BooleanFunction n)}
    (E O : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (hE : vecFermatWires E ⊆ s) (hO : vecFermatWires O ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (⋃ j : Fin (2 ^ k),
        wordWires (fun x =>
          canonicalFermatWord m (E j x + O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))) ∪
        wordWires (fun x =>
          canonicalFermatWord m (E j x - O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))))
      (2 ^ k * (50 * (m + 1))) := by
  have hfam := Synthesis.iUnion (I := B2Interp) (s := s)
    (fun j : Fin (2 ^ k) =>
      wordWires (fun x =>
        canonicalFermatWord m (E j x + O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))) ∪
      wordWires (fun x =>
        canonicalFermatWord m (E j x - O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val))))
    (fun _ => 50 * (m + 1)) fun j => by
      let Tw : BitString n → ZMod (2 ^ m + 1) :=
        fun x => O j x * (2 : ZMod (2 ^ m + 1)) ^ (e * j.val)
      have hEj : wordWires (fun x => canonicalFermatWord m (E j x)) ⊆ s :=
        (Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (E i x)) j).trans hE
      have hOj : wordWires (fun x => canonicalFermatWord m (O j x)) ⊆ s :=
        (Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (O i x)) j).trans hO
      have hTw := synthesis_b2_fermatMulPow2 hm (e * j.val) (O j) hOj hF hT
      have hAdd := synthesis_b2_fermatAdd
        (s := s ∪ wordWires fun x => canonicalFermatWord m (Tw x))
        (E j) Tw (hEj.trans Set.subset_union_left) Set.subset_union_right
        (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
      have hSub := synthesis_b2_fermatSub
        (s := s ∪ wordWires fun x => canonicalFermatWord m (Tw x))
        (E j) Tw (hEj.trans Set.subset_union_left) Set.subset_union_right
        (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
      exact (hTw.trans (hAdd.union hSub)).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hfam

/-- Radix-2 Cooley–Tukey DFT synthesis over `ZMod (2 ^ m + 1)` (`m ≥ 1`) for length `2 ^ k`
with power-of-2 root `ω = 2 ^ e` satisfying `ω ^ (2 ^ (k - 1)) = -1` (when `k ≥ 1`).
Uses `≤ 25 * k * 2 ^ k * (m + 1)` `B₂` gates and zero integer multiplications. -/
private theorem synthesis_b2_fermatDFT (hm : 1 ≤ m) :
    ∀ (k e : ℕ), (1 ≤ k → ((2 : ZMod (2 ^ m + 1)) ^ e) ^ (2 ^ (k - 1)) = -1) →
      ∀ {s : Set (BooleanFunction n)} (a : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1)),
      vecFermatWires a ⊆ s → (fun _ => false) ∈ s → (fun _ => true) ∈ s →
      Synthesis B2Interp s
        (vecFermatWires fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ e) (fun i => a i x) j)
        (25 * k * 2 ^ k * (m + 1))
  | 0, e, _, s, a, ha, _, _ => by
    refine (Synthesis.of_subset ?_).mono Set.Subset.rfl Set.Subset.rfl (by simp)
    refine Set.Subset.trans ?_ ha
    intro f hf
    obtain ⟨j, ⟨i, rfl⟩⟩ := Set.mem_iUnion.mp hf
    refine Set.mem_iUnion.mpr ⟨j, ⟨i, funext fun x => ?_⟩⟩
    dsimp only
    exact congrArg (fun z => (canonicalFermatWord m z).getLsbD i.val)
      (congrFun (Cslib.dft_fin_one _ (fun l => a l x)) j).symm
  | k + 1, e, hω, s, a, ha, hF, hT => by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have hω_half : ((2 : ZMod (2 ^ m + 1)) ^ e) ^ (2 ^ k) = -1 := by
      simpa only [Nat.add_sub_cancel] using hω (Nat.succ_le_succ (Nat.zero_le k))
    have hω2 : 1 ≤ k → ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) ^ (2 ^ (k - 1)) = -1 := by
      intro hk
      rw [mul_comm 2 e, pow_mul, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hk]
      exact hω_half
    -- Split `a` into even and odd sub-vectors and run two half-size DFTs in parallel.
    let evenIdx : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun i => ⟨2 * i.val, by omega⟩
    let oddIdx : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun i => ⟨2 * i.val + 1, by omega⟩
    let aEven : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) := fun i x => a (evenIdx i) x
    let aOdd : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) := fun i x => a (oddIdx i) x
    have haEven : vecFermatWires aEven ⊆ s := Set.iUnion_subset fun i =>
      (Set.subset_iUnion (fun l => wordWires fun x => canonicalFermatWord m (a l x))
        (evenIdx i)).trans ha
    have haOdd : vecFermatWires aOdd ⊆ s := Set.iUnion_subset fun i =>
      (Set.subset_iUnion (fun l => wordWires fun x => canonicalFermatWord m (a l x))
        (oddIdx i)).trans ha
    let E : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) :=
      fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) (fun i => aEven i x) j
    let O : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1) :=
      fun j x => Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e)) (fun i => aOdd i x) j
    have hEO := (synthesis_b2_fermatDFT hm k (2 * e) hω2 aEven haEven hF hT).union
      (synthesis_b2_fermatDFT hm k (2 * e) hω2 aOdd haOdd hF hT)
    -- Combine half-DFTs through one Cooley–Tukey butterfly stage.
    have hB := synthesis_b2_fermatButterfly (e := e) hm E O
      (Set.subset_union_left.trans Set.subset_union_right)
      (Set.subset_union_right.trans Set.subset_union_right)
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    refine (hEO.trans hB).mono Set.Subset.rfl ?_ ?_
    · intro f hf
      obtain ⟨j, ⟨bit, rfl⟩⟩ := Set.mem_iUnion.mp hf
      have hsq : ((2 : ZMod (2 ^ m + 1)) ^ e) ^ 2 = (2 : ZMod (2 ^ m + 1)) ^ (2 * e) := by
        rw [← pow_mul, mul_comm]
      by_cases hj : j.val < 2 ^ k
      · refine Set.mem_iUnion.mpr ⟨⟨j.val, hj⟩, Set.mem_union_left _ ⟨bit, funext fun x => ?_⟩⟩
        dsimp only
        congr 1
        have hct := Cslib.dft_eq_add_of_lt (n := 2 ^ (k + 1)) (m := 2 ^ k) hpow
          ((2 : ZMod (2 ^ m + 1)) ^ e) (fun i => a i x) j hj
        rw [hsq] at hct
        rw [hct, ← pow_mul, mul_comm (O ⟨j.val, hj⟩ x)]
      · have hjSub : j.val - 2 ^ k < 2 ^ k := by omega
        refine Set.mem_iUnion.mpr
          ⟨⟨j.val - 2 ^ k, hjSub⟩, Set.mem_union_right _ ⟨bit, funext fun x => ?_⟩⟩
        dsimp only
        congr 1
        have hct := Cslib.dft_eq_sub_of_le (n := 2 ^ (k + 1)) (m := 2 ^ k) hpow
          hω_half (fun i => a i x) j (by omega)
        rw [hsq] at hct
        rw [hct, ← pow_mul, mul_comm (O ⟨j.val - 2 ^ k, hjSub⟩ x)]
    · rw [hpow]
      ring_nf
      omega

/-- Negacyclic convolution equals twisted cyclic convolution when `ψ ^ R = -1`. -/
private theorem negacyclicMul_eq_inv_twist_cyclicConv {R : ℕ} {A : Type*} [CommRing A]
    {ψ : A} (hψ : ψ ^ R = -1) (a b : Fin R → A) (r : Fin R) :
    ψ ^ r.val * Cslib.negacyclicMul a b r =
      Cslib.cyclicConv (fun i => a i * ψ ^ i.val) (fun j => b j * ψ ^ j.val) r := by
  rw [Cslib.negacyclicMul_comm, Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct,
    Cslib.cyclicConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply]
  split_ifs with hle
  · have hfin : r - i = ⟨r.val - i.val, by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_sub, sub_add_mod_self hle r.isLt]
    rw [hfin]
    have hexp : ψ ^ i.val * ψ ^ (r.val - i.val) = ψ ^ r.val := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    calc ψ ^ r.val * (b ⟨r.val - i.val, by omega⟩ * a i)
        = (ψ ^ i.val * ψ ^ (r.val - i.val)) * (b ⟨r.val - i.val, by omega⟩ * a i) := by rw [hexp]
      _ = a i * ψ ^ i.val * (b ⟨r.val - i.val, by omega⟩ * ψ ^ (r.val - i.val)) := by ring
  · have hfin : r - i = ⟨R + r.val - i.val, by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_sub]
      have hrew : R - i.val + r.val = R + r.val - i.val := by omega
      rw [hrew, Nat.mod_eq_of_lt (by omega)]
    rw [hfin]
    have hidx : i.val + (R + r.val - i.val) = R + r.val := by omega
    have hexp : ψ ^ i.val * ψ ^ (R + r.val - i.val) = -ψ ^ r.val := by
      rw [← pow_add, hidx, pow_add, hψ, neg_one_mul]
    calc ψ ^ r.val * (-b ⟨R + r.val - i.val, by omega⟩ * a i)
        = (-ψ ^ r.val) * (b ⟨R + r.val - i.val, by omega⟩ * a i) := by ring
      _ = (ψ ^ i.val * ψ ^ (R + r.val - i.val)) * (b ⟨R + r.val - i.val, by omega⟩ * a i) := by
          rw [hexp]
      _ = a i * ψ ^ i.val * (b ⟨R + r.val - i.val, by omega⟩ * ψ ^ (R + r.val - i.val)) := by ring

/-- Algebraic inversion identity for twisted length-`2 ^ k` negacyclic DFT over
`ZMod (2 ^ m + 1)` with `e * 2 ^ k = m`. -/
private theorem fermat_negacyclic_dft_inversion {k e : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) (he : e * 2 ^ k = m)
    (a b : Fin (2 ^ k) → ZMod (2 ^ m + 1)) (r : Fin (2 ^ k)) :
    haveI : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
    Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e))
      (fun l =>
        Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e))
          (fun i => a i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)) l *
        Cslib.dft ((2 : ZMod (2 ^ m + 1)) ^ (2 * e))
          (fun i => b i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)) l) (-r) *
      (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val) =
      Cslib.negacyclicMul a b r := by
  let R := 2 ^ k
  have : NeZero R := ⟨(Nat.two_pow_pos k).ne'⟩
  let ψ : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ e
  let ω : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ (2 * e)
  let a' : Fin R → ZMod (2 ^ m + 1) := fun i => a i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  let b' : Fin R → ZMod (2 ^ m + 1) := fun i => b i * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  have hψ : ψ ^ R = -1 := by
    simp only [ψ, R, ← pow_mul, he, two_pow_eq_neg_one_zmod]
  have hω_half : ω ^ (2 ^ (k - 1)) = -1 := two_pow_two_mul_half_eq_neg_one hk he
  have hω_princ : IsPrincipalRoot ω R := by
    have hR : R = 2 ^ ((k - 1) + 1) := by simp only [R, Nat.sub_add_cancel hk]
    rw [hR]
    exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one hω_half
  have hC_eq : (fun l => Cslib.dft ω a' l * Cslib.dft ω b' l) =
      Cslib.dft ω (Cslib.cyclicConv a' b') := funext fun l =>
    (Cslib.dft_cyclicConv hω_princ.pow_eq_one a' b' l).symm
  have hD_neg : Cslib.dft ω (fun l => Cslib.dft ω a' l * Cslib.dft ω b' l) (-r) =
      (R : ZMod (2 ^ m + 1)) * Cslib.cyclicConv a' b' r := by
    rw [hC_eq]
    exact Cslib.dft_dft_neg hω_princ _ r
  have hconv : Cslib.cyclicConv a' b' r = ψ ^ r.val * Cslib.negacyclicMul a b r := by
    simpa only [a', b', ψ, ← pow_mul] using (negacyclicMul_eq_inv_twist_cyclicConv hψ a b r).symm
  have hepos : 0 < e := by
    by_contra h0
    have : e = 0 := by omega
    rw [this, zero_mul] at he
    omega
  have her : e * r.val < m := (Nat.mul_lt_mul_of_pos_left r.isLt hepos).trans_eq he
  have hcancel : ((R : ZMod (2 ^ m + 1)) * ψ ^ r.val) *
      (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val) = 1 := by
    have hRcast : (R : ZMod (2 ^ m + 1)) = (2 : ZMod (2 ^ m + 1)) ^ k := by
      simp only [R, Nat.cast_pow, Nat.cast_ofNat]
    have hψr : ψ ^ r.val = (2 : ZMod (2 ^ m + 1)) ^ (e * r.val) := by
      simp only [ψ, ← pow_mul]
    have hexp : k + e * r.val + (4 * m - k - e * r.val) = 2 * (2 * m) := by omega
    rw [hRcast, hψr, ← pow_add, ← pow_add, hexp, pow_mul', two_pow_two_mul_eq_one_zmod, one_pow]
  change Cslib.dft ω (fun l => Cslib.dft ω a' l * Cslib.dft ω b' l) (-r) *
    (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val) = _
  rw [hD_neg, hconv]
  calc (R : ZMod (2 ^ m + 1)) * (ψ ^ r.val * Cslib.negacyclicMul a b r) *
          (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val)
      = ((R : ZMod (2 ^ m + 1)) * ψ ^ r.val *
          (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val)) * Cslib.negacyclicMul a b r := by ring
    _ = Cslib.negacyclicMul a b r := by rw [hcancel, one_mul]

/-- Length-`2 ^ k` negacyclic convolution in `ZMod (2 ^ m + 1)` via radix-2 Cooley–Tukey DFT
with `e * 2 ^ k = m` (`k ≥ 1`, `m ≥ 1`), given a pointwise `ZMod (2 ^ m + 1)` multiplier of cost
`mulCost`. Costs at most `2 ^ k * mulCost + 120 * k * 2 ^ k * (m + 1)` `B₂` gates. -/
theorem synthesis_b2_fermatNegacyclicMul {k e mulCost : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) (he : e * 2 ^ k = m)
    (hMul : ∀ {s' : Set (BooleanFunction n)} (u v : BitString n → ZMod (2 ^ m + 1)),
      wordWires (fun x => canonicalFermatWord m (u x)) ⊆ s' →
      wordWires (fun x => canonicalFermatWord m (v x)) ⊆ s' →
      (fun _ => false) ∈ s' → (fun _ => true) ∈ s' →
      Synthesis B2Interp s' (wordWires fun x => canonicalFermatWord m (u x * v x)) mulCost)
    {s : Set (BooleanFunction n)}
    (a b : Fin (2 ^ k) → BitString n → ZMod (2 ^ m + 1))
    (ha : vecFermatWires a ⊆ s) (hb : vecFermatWires b ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (vecFermatWires fun r x => Cslib.negacyclicMul (fun i => a i x) (fun j => b j x) r)
      (2 ^ k * mulCost + 120 * k * 2 ^ k * (m + 1)) := by
  let R := 2 ^ k
  have : NeZero R := ⟨(Nat.two_pow_pos k).ne'⟩
  let ω : ZMod (2 ^ m + 1) := (2 : ZMod (2 ^ m + 1)) ^ (2 * e)
  have hω_half : ω ^ (2 ^ (k - 1)) = -1 := two_pow_two_mul_half_eq_neg_one hk he
  -- Phase 1: forward negacyclic twiddle twists on `a` and `b`.
  let a' : Fin R → BitString n → ZMod (2 ^ m + 1) :=
    fun i x => a i x * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  let b' : Fin R → BitString n → ZMod (2 ^ m + 1) :=
    fun i x => b i x * (2 : ZMod (2 ^ m + 1)) ^ (e * i.val)
  have hTwistA : Synthesis B2Interp s (vecFermatWires a') (R * (14 * m + 15)) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s)
      (fun i : Fin R => wordWires fun x => canonicalFermatWord m (a' i x))
      (fun _ => 14 * m + 15) fun i =>
        synthesis_b2_fermatMulPow2 hm (e * i.val) (a i) ((Set.subset_iUnion _ i).trans ha) hF hT
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  have hTwistB : Synthesis B2Interp s (vecFermatWires b') (R * (14 * m + 15)) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s)
      (fun i : Fin R => wordWires fun x => canonicalFermatWord m (b' i x))
      (fun _ => 14 * m + 15) fun i =>
        synthesis_b2_fermatMulPow2 hm (e * i.val) (b i) ((Set.subset_iUnion _ i).trans hb) hF hT
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  -- Phase 2: two forward Cooley–Tukey DFTs and `R` pointwise recursive multiplications.
  let A : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun i => a' i x) j
  let B : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun i => b' i x) j
  have hFwd := (hTwistA.union hTwistB).trans
    ((synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) a'
        (Set.subset_union_left.trans Set.subset_union_right)
        (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)).union
      (synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) b'
        (Set.subset_union_right.trans Set.subset_union_right)
        (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)))
  let s₂ := s ∪ (vecFermatWires A ∪ vecFermatWires B)
  let C : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => A j x * B j x
  have hPt : Synthesis B2Interp s₂ (vecFermatWires C) (R * mulCost) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s₂)
      (fun j : Fin R => wordWires fun x => canonicalFermatWord m (C j x))
      (fun _ => mulCost) fun j =>
        hMul (A j) (B j)
          ((Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (A i x)) j).trans
            (Set.subset_union_left.trans Set.subset_union_right))
          ((Set.subset_iUnion (fun i => wordWires fun x => canonicalFermatWord m (B i x)) j).trans
            (Set.subset_union_right.trans Set.subset_union_right))
          (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  -- Phase 3: inverse DFT (via negated output index) and power-of-2 untwist/scaling.
  let D : Fin R → BitString n → ZMod (2 ^ m + 1) := fun j x => Cslib.dft ω (fun l => C l x) j
  have hInv : Synthesis B2Interp (s ∪ vecFermatWires C) (vecFermatWires D) (25 * k * R * (m + 1)) :=
    synthesis_b2_fermatDFT hm k (2 * e) (fun _ => hω_half) C Set.subset_union_right
      (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
  let out : Fin R → BitString n → ZMod (2 ^ m + 1) :=
    fun r x => D (-r) x * (2 : ZMod (2 ^ m + 1)) ^ (4 * m - k - e * r.val)
  have hUntw : Synthesis B2Interp (s ∪ vecFermatWires D) (vecFermatWires out)
      (R * (14 * m + 15)) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s ∪ vecFermatWires D)
      (fun r : Fin R => wordWires fun x => canonicalFermatWord m (out r x))
      (fun _ => 14 * m + 15) fun r =>
        synthesis_b2_fermatMulPow2 hm (4 * m - k - e * r.val) (D (-r))
          ((Set.subset_iUnion
              (fun i => wordWires fun x => canonicalFermatWord m (D i x)) (-r)).trans
            Set.subset_union_right)
          (Set.mem_union_left _ hF) (Set.mem_union_left _ hT)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  have hout_eq : out = fun r x => Cslib.negacyclicMul (fun i => a i x) (fun j => b j x) r :=
    funext fun r => funext fun x =>
      fermat_negacyclic_dft_inversion hm hk hkm he (fun i => a i x) (fun j => b j x) r
  rw [← hout_eq]
  refine (((hFwd.trans hPt).trans hInv).trans hUntw).mono Set.Subset.rfl Set.Subset.rfl ?_
  -- Phase 4: tally total gate budget across the 3 twists and 3 DFTs.
  have h45 : 3 * (14 * m + 15) ≤ 45 * k * (m + 1) := by
    calc 3 * (14 * m + 15) ≤ 45 * (m + 1) := by omega
      _ = 45 * 1 * (m + 1) := by ring
      _ ≤ 45 * k * (m + 1) := Nat.mul_le_mul_right (m + 1) (Nat.mul_le_mul_left 45 hk)
  have hmul_le : R * (3 * (14 * m + 15)) ≤ 45 * k * R * (m + 1) := by
    calc R * (3 * (14 * m + 15)) ≤ R * (45 * k * (m + 1)) := Nat.mul_le_mul_left R h45
      _ = 45 * k * R * (m + 1) := by ring
  have hsum_eq : R * (14 * m + 15) + R * (14 * m + 15) +
      (25 * k * R * (m + 1) + 25 * k * R * (m + 1)) + R * mulCost +
      25 * k * R * (m + 1) + R * (14 * m + 15) =
      R * mulCost + 75 * k * R * (m + 1) + R * (3 * (14 * m + 15)) := by ring
  dsimp only [R] at hmul_le hsum_eq ⊢
  linarith [hmul_le, hsum_eq]

end FermatDFT

/-! ### 2. Kronecker-packed `mod 2 ^ (k + 2)` negacyclic convolution via Karatsuba -/

/-- Pack `R` words of width `w` at stride `s` (`w ≤ s`) into an `(R * s)`-bit word with zero
padding in bits `[w, s)` of each slot. -/
@[expose] def packWords {R w s : ℕ} (a : Fin R → BitVec w) : BitVec (R * s) :=
  BitString.equivBitVec fun i : Fin (R * s) =>
    if hs : s = 0 then false
    else if i.val % s < w then
      (a ⟨i.val / s, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hs)).mpr i.isLt⟩).getLsbD
        (i.val % s)
    else false

/-- Bit-level specification of `packWords` at any in-range index `idx < R * s` when `0 < s`. -/
theorem getLsbD_packWords {R w s : ℕ} (hs : 0 < s) (a : Fin R → BitVec w)
    {idx : ℕ} (hidx : idx < R * s) :
    (packWords (s := s) a).getLsbD idx =
      if idx % s < w then
        (a ⟨idx / s, (Nat.div_lt_iff_lt_mul hs).mpr hidx⟩).getLsbD (idx % s)
      else false := by
  rw [packWords, BitString.getLsbD_equivBitVec _ ⟨idx, hidx⟩]
  simp only [hs.ne', ↓reduceDIte]

/-- `packWords` only rewires bits of `a` and the `false` constant (zero gates). -/
theorem wordWires_packWords_subset {n R w s : ℕ} {avail : Set (BooleanFunction n)}
    (a : Fin R → BitString n → BitVec w)
    (ha : ∀ i : Fin R, wordWires (a i) ⊆ avail) (hF : (fun _ => false) ∈ avail) :
    wordWires (fun x => packWords (s := s) (fun i => a i x)) ⊆ avail := by
  rintro _ ⟨idx, rfl⟩
  dsimp only
  by_cases hs : s = 0
  · have hfn : (fun x => (packWords (s := s) (fun i => a i x)).getLsbD idx.val) =
        fun _ => false := by
      funext x
      simp only [packWords, BitString.getLsbD_equivBitVec, hs, ↓reduceDIte]
    rw [hfn]
    exact hF
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    by_cases hrem : idx.val % s < w
    · let slot : Fin R := ⟨idx.val / s, (Nat.div_lt_iff_lt_mul hspos).mpr idx.isLt⟩
      let bit : Fin w := ⟨idx.val % s, hrem⟩
      have hfn : (fun x => (packWords (s := s) (fun i => a i x)).getLsbD idx.val) =
          fun x => (a slot x).getLsbD bit.val := by
        funext x
        rw [getLsbD_packWords hspos _ idx.isLt]
        simp only [hrem, ↓reduceIte, slot, bit]
      rw [hfn]
      exact ha slot ⟨bit, rfl⟩
    · have hfn : (fun x => (packWords (s := s) (fun i => a i x)).getLsbD idx.val) =
          fun _ => false := by
        funext x
        rw [getLsbD_packWords hspos _ idx.isLt]
        simp only [hrem, ↓reduceIte]
      rw [hfn]
      exact hF

/-- Radix-`2 ^ s` upper bound: if every digit `f i < 2 ^ s`, then
`∑ i : Fin m, f i * 2 ^ (i * s) < 2 ^ (m * s)`. -/
private theorem radixSum_lt (s : ℕ) :
    ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < 2 ^ s) →
      ∑ i : Fin m, f i * 2 ^ (i.val * s) < 2 ^ (m * s)
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [Fin.sum_univ_castSucc]
    have h1 := radixSum_lt s m (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 : f (Fin.last m) ≤ 2 ^ s - 1 := Nat.le_sub_one_of_lt (hf (Fin.last m))
    have h3 : (2 ^ s - 1) * 2 ^ (m * s) + 2 ^ (m * s) = 2 ^ ((m + 1) * s) := by
      have hexp : s + m * s = (m + 1) * s := by ring
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos s)),
        ← pow_add, hexp]
    have h4 : f (Fin.last m) * 2 ^ (m * s) ≤ (2 ^ s - 1) * 2 ^ (m * s) :=
      Nat.mul_le_mul_right _ h2
    calc ∑ i : Fin m, f i.castSucc * 2 ^ (i.castSucc.val * s) +
            f (Fin.last m) * 2 ^ ((Fin.last m).val * s)
        < 2 ^ (m * s) + (2 ^ s - 1) * 2 ^ (m * s) := Nat.add_lt_add_of_lt_of_le h1 h4
      _ = (2 ^ s - 1) * 2 ^ (m * s) + 2 ^ (m * s) := Nat.add_comm _ _
      _ = 2 ^ ((m + 1) * s) := h3

/-- Bit `j` of `a + 2 ^ k * b` when `a < 2 ^ k` splits cleanly at bit position `k`. -/
private theorem testBit_add_two_pow_mul {a b k : ℕ} (ha : a < 2 ^ k) (j : ℕ) :
    (a + 2 ^ k * b).testBit j = if j < k then a.testBit j else b.testBit (j - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjk.le]
    have hdiv : (a + 2 ^ k * b) / 2 ^ j = a / 2 ^ j + 2 ^ (k - j) * b := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have heven : 2 ∣ 2 ^ (k - j) * b :=
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) b
    rw [hdiv, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp heven, add_zero, Nat.mod_mod]
  · simp only [hjk, ↓reduceIte]
    have hkj : k ≤ j := by omega
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkj]
    have hdiv : (a + 2 ^ k * b) / 2 ^ j = b / 2 ^ (j - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

/-- Bit `j` of a radix-`2 ^ s` sum reads bit `j % s` of slot `j / s`. -/
private theorem testBit_radixSum {s : ℕ} (hs : 0 < s) :
    ∀ (m : ℕ) (f : Fin m → ℕ), (∀ i, f i < 2 ^ s) → ∀ j (hj : j < m * s),
      (∑ i : Fin m, f i * 2 ^ (i.val * s)).testBit j =
        (f ⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩).testBit (j % s)
  | 0, _, _, _, hj => by omega
  | m + 1, f, hf, j, hj => by
    rw [Fin.sum_univ_castSucc]
    have hlow_lt := radixSum_lt s m (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have hdiv_eq : (∑ i : Fin m, f i.castSucc * 2 ^ (i.val * s) +
        f (Fin.last m) * 2 ^ (m * s)) =
        (∑ i : Fin m, f i.castSucc * 2 ^ (i.val * s)) +
          2 ^ (m * s) * f (Fin.last m) := by ring
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [hdiv_eq, testBit_add_two_pow_mul hlow_lt]
    by_cases hjm : j < m * s
    · simp only [hjm, ↓reduceIte]
      have hfin : (⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩ : Fin (m + 1)) =
          (⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hjm⟩ : Fin m).castSucc := rfl
      rw [hfin]
      exact testBit_radixSum hs m (fun i => f i.castSucc) (fun i => hf i.castSucc) j hjm
    · simp only [hjm, ↓reduceIte]
      have h1 : m ≤ j / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
      have h2 : j / s < m + 1 := (Nat.div_lt_iff_lt_mul hs).mpr hj
      have hdiv : j / s = m := by omega
      have hrem : j - m * s = j % s := by
        have hdm := (Nat.div_add_mod j s).symm
        rw [hdiv, mul_comm] at hdm
        omega
      have hfin : (⟨j / s, (Nat.div_lt_iff_lt_mul hs).mpr hj⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext hdiv
      rw [hrem, hfin]

/-- Natural-number value of `packWords`: `∑ i : Fin R, (a i).toNat * 2 ^ (i * s)` when `w ≤ s`. -/
theorem toNat_packWords {R w s : ℕ} (hws : w ≤ s) (hs : 0 < s) (a : Fin R → BitVec w) :
    (packWords (s := s) a).toNat = ∑ i : Fin R, (a i).toNat * 2 ^ (i.val * s) := by
  have hf_lt : ∀ i : Fin R, (a i).toNat < 2 ^ s := fun i =>
    lt_of_lt_of_le (a i).isLt (Nat.pow_le_pow_right (by decide) hws)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < R * s
  · rw [BitVec.testBit_toNat, getLsbD_packWords hs a hj,
      testBit_radixSum hs R (fun i => (a i).toNat) hf_lt j hj]
    by_cases hrem : j % s < w
    · simp only [hrem, ↓reduceIte, BitVec.testBit_toNat]
    · simp only [hrem, ↓reduceIte]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (a _).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (packWords (s := s) a).isLt
        (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (radixSum_lt s R (fun i => (a i).toNat) hf_lt)
        (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- Extracting slot `t` from a base-`2 ^ s` radix sum recovers coefficient `c t` when every
coefficient is strictly less than `2 ^ s`. -/
private theorem radix_extract_slot {M s : ℕ} (c : Fin M → ℕ) (hc : ∀ i, c i < 2 ^ s) (t : Fin M) :
    ((∑ i : Fin M, c i * 2 ^ (i.val * s)) / 2 ^ (t.val * s)) % 2 ^ s = c t := by
  -- Bound the low slots `< t` strictly below `2 ^ (t * s)`.
  have hlow_lt : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val),
      c i * 2 ^ (i.val * s) < 2 ^ (t.val * s) := by
    let g : Fin t.val → ℕ := fun i => c ⟨i.val, lt_trans i.isLt t.isLt⟩
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val), c i * 2 ^ (i.val * s) =
        ∑ i : Fin t.val, g i * 2 ^ (i.val * s) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ =>
          ⟨⟨j.val, lt_trans j.isLt t.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact radixSum_lt s t.val g (fun i => hc _)
  -- Factor `2 ^ ((t + 1) * s)` out of the high slots `> t`.
  have hhi_dvd : 2 ^ ((t.val + 1) * s) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin M => t.val < i.val), c i * 2 ^ (i.val * s) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hti : t.val < i.val := (Finset.mem_filter.mp hi).2
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Nat.mul_le_mul_right s hti)) _
  obtain ⟨Q, hQ⟩ := hhi_dvd
  have hpart : ∑ i : Fin M, c i * 2 ^ (i.val * s) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val), c i * 2 ^ (i.val * s)) +
      c t * 2 ^ (t.val * s) + 2 ^ ((t.val + 1) * s) * Q := by
    rw [← hQ]
    have h1 : (Finset.univ : Finset (Fin M)) =
        Finset.univ.filter (fun i : Fin M => i.val < t.val) ∪
        ({t} ∪ Finset.univ.filter (fun i : Fin M => t.val < i.val)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy i.val t.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin M => i.val < t.val))
        ({t} ∪ Finset.univ.filter (fun i : Fin M => t.val < i.val)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have := (Finset.mem_filter.mp hi1).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hi2
      rcases hi2 with rfl | ⟨_, h⟩ <;> omega
    have hd2 : Disjoint ({t} : Finset (Fin M))
        (Finset.univ.filter (fun i : Fin M => t.val < i.val)) := by
      rw [Finset.disjoint_singleton_left]
      simp
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, add_assoc]
  have hpow_split : 2 ^ ((t.val + 1) * s) = 2 ^ (t.val * s) * 2 ^ s := by
    have hexp : t.val * s + s = (t.val + 1) * s := by ring
    rw [← pow_add, hexp]
  have hrearr : (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val),
        c i * 2 ^ (i.val * s)) + c t * 2 ^ (t.val * s) + 2 ^ (t.val * s) * 2 ^ s * Q =
      (∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < t.val), c i * 2 ^ (i.val * s)) +
      2 ^ (t.val * s) * (c t + 2 ^ s * Q) := by ring
  rw [hpart, hpow_split, hrearr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hlow_lt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc t)]

/-- Wide integer product of two Kronecker-packed `2 ^ k`-vectors of `(k + 2)`-bit words at stride
`3 * k + 4`. -/
private def kroneckerProd {k : ℕ} (aLow bLow : Fin (2 ^ k) → BitVec (k + 2)) :
    BitVec (2 ^ k * (3 * k + 4) + 2 ^ k * (3 * k + 4)) :=
  let pw := 2 ^ k * (3 * k + 4)
  (packWords (s := 3 * k + 4) aLow).setWidth (pw + pw) *
    (packWords (s := 3 * k + 4) bLow).setWidth (pw + pw)

/-- Slot extraction from the Kronecker-packed product of two `R = 2 ^ k`-vectors of
`(k + 2)`-bit words at stride `3 * k + 4`: slot `t` holds the linear convolution coefficient
modulo `2 ^ (k + 2)`. -/
private theorem kronecker_linear_conv_slot {k : ℕ}
    (aLow bLow : Fin (2 ^ k) → BitVec (k + 2)) (t : Fin (2 * 2 ^ k)) :
    ((kroneckerProd aLow bLow >>> (t.val * (3 * k + 4))).setWidth (k + 2)).toNat =
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
        if i.val + j.val = t.val then (aLow i).toNat * (bLow j).toNat else 0) % 2 ^ (k + 2) := by
  let R := 2 ^ k
  let d := k + 2
  let stride := 3 * k + 4
  let packWidth := R * stride
  have hds : d ≤ stride := by omega
  have hsp : 0 < stride := by omega
  let coeff : Fin (2 * R) → ℕ := fun t' =>
    ∑ i : Fin R, ∑ j : Fin R,
      if i.val + j.val = t'.val then (aLow i).toNat * (bLow j).toNat else 0
  -- Bound each linear convolution coefficient strictly below `2 ^ stride`.
  have hcoeff_lt : ∀ t' : Fin (2 * R), coeff t' < 2 ^ stride := fun t' => by
    have hterm : ∀ i : Fin R, (∑ j : Fin R, if i.val + j.val = t'.val then
        (aLow i).toNat * (bLow j).toNat else 0) < 2 ^ (2 * d) := fun i => by
      by_cases hj : i.val ≤ t'.val ∧ t'.val - i.val < R
      · let j0 : Fin R := ⟨t'.val - i.val, hj.2⟩
        have hsingle : (∑ j : Fin R, if i.val + j.val = t'.val then
            (aLow i).toNat * (bLow j).toNat else 0) = (aLow i).toNat * (bLow j0).toNat := by
          rw [Finset.sum_eq_single j0]
          · simp only [j0, show i.val + (t'.val - i.val) = t'.val by omega, ↓reduceIte]
          · intro j _ hne
            have hne' : i.val + j.val ≠ t'.val := fun heq => hne <| Fin.ext <| by
              dsimp only [j0]
              omega
            simp only [hne', ↓reduceIte]
          · intro h
            exact absurd (Finset.mem_univ j0) h
        have h2d : 2 * d = d + d := by omega
        rw [hsingle, h2d, pow_add]
        exact Nat.mul_lt_mul'' (aLow i).isLt (bLow j0).isLt
      · have hzero : (∑ j : Fin R, if i.val + j.val = t'.val then
            (aLow i).toNat * (bLow j).toNat else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            have : i.val + j.val ≠ t'.val := fun heq => hj ⟨by omega, by omega⟩
            simp only [this, ↓reduceIte]
        rw [hzero]
        exact Nat.two_pow_pos _
    have hsum : coeff t' < R * 2 ^ (2 * d) := by
      calc coeff t' < ∑ _i : Fin R, 2 ^ (2 * d) :=
            Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.two_pow_pos k⟩⟩)
              (fun i _ => hterm i)
        _ = R * 2 ^ (2 * d) := by simp
    have hpow : R * 2 ^ (2 * d) = 2 ^ stride := by
      simp only [R, d, stride, ← pow_add]
      congr 1
      omega
    omega
  -- Expand the packed integer product into radix-`2 ^ stride` convolution coefficients.
  have hP_val : (kroneckerProd aLow bLow).toNat =
      ∑ t' : Fin (2 * R), coeff t' * 2 ^ (t'.val * stride) := by
    let A : BitVec packWidth := packWords (s := stride) aLow
    let B : BitVec packWidth := packWords (s := stride) bLow
    have hAB_lt : A.toNat * B.toNat < 2 ^ (packWidth + packWidth) :=
      mul_lt_two_pow_add A.isLt B.isLt
    have hpw_le : 2 ^ packWidth ≤ 2 ^ (packWidth + packWidth) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_nat : (kroneckerProd aLow bLow).toNat = A.toNat * B.toNat := by
      simp only [kroneckerProd, A, B, BitVec.toNat_mul, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le A.isLt hpw_le),
        Nat.mod_eq_of_lt (lt_of_lt_of_le B.isLt hpw_le), Nat.mod_eq_of_lt hAB_lt]
    rw [hmul_nat, toNat_packWords hds hsp, toNat_packWords hds hsp, Finset.sum_mul_sum]
    simp_rw [coeff, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    symm
    rw [Finset.sum_eq_single ⟨i.val + j.val, by omega⟩]
    · simp only [↓reduceIte]
      rw [add_mul, pow_add]
      ring
    · intro t' _ hne
      have : i.val + j.val ≠ t'.val := fun heq => hne (Fin.ext heq.symm)
      simp only [this, ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hP_val]
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hds), radix_extract_slot coeff hcoeff_lt t]

/-- Expand `Cslib.negacyclicMul` modulo `2 ^ (k + 2)` as the difference of the non-wrapped
(`i + j = r`) and wrapped (`i + j = r + 2 ^ k`) linear convolution sums on truncated inputs. -/
private theorem negacyclicMul_zmod_eq_sum_sub_sum {k b : ℕ}
    (a bvec : Fin (2 ^ k) → BitVec b) (r : Fin (2 ^ k)) :
    ((Cslib.negacyclicMul (R := ℤ) (fun i => ((a i).toNat : ℤ))
        (fun j => ((bvec j).toNat : ℤ)) r : ℤ) : ZMod (2 ^ (k + 2))) =
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
        if i.val + j.val = r.val then
          (((a i).setWidth (k + 2)).toNat : ZMod (2 ^ (k + 2))) *
            (((bvec j).setWidth (k + 2)).toNat : ZMod (2 ^ (k + 2))) else 0) -
      (∑ i : Fin (2 ^ k), ∑ j : Fin (2 ^ k),
        if i.val + j.val = r.val + 2 ^ k then
          (((a i).setWidth (k + 2)).toNat : ZMod (2 ^ (k + 2))) *
            (((bvec j).setWidth (k + 2)).toNat : ZMod (2 ^ (k + 2))) else 0) := by
  let R := 2 ^ k
  let d := k + 2
  let aLow : Fin R → BitVec d := fun i => (a i).setWidth d
  let bLow : Fin R → BitVec d := fun j => (bvec j).setWidth d
  rw [Cslib.negacyclicMul, Cslib.rotMatrix, Matrix.mulVec, dotProduct]
  push_cast
  have hcast_a : ∀ i : Fin R, ((a i).toNat : ZMod (2 ^ d)) = ((aLow i).toNat : ZMod (2 ^ d)) :=
    fun i => by simp only [aLow, BitVec.toNat_setWidth, ZMod.natCast_mod]
  have hcast_b : ∀ j : Fin R, ((bvec j).toNat : ZMod (2 ^ d)) = ((bLow j).toNat : ZMod (2 ^ d)) :=
    fun j => by simp only [bLow, BitVec.toNat_setWidth, ZMod.natCast_mod]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => if i.val + j.val = r.val then
        ((aLow i).toNat : ZMod (2 ^ d)) * ((bLow j).toNat : ZMod (2 ^ d)) else 0),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => if i.val + j.val = r.val + R then
        ((aLow i).toNat : ZMod (2 ^ d)) * ((bLow j).toNat : ZMod (2 ^ d)) else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : r.val < R := r.isLt
  have hj : j.val < R := j.isLt
  simp only [Matrix.of_apply]
  split_ifs with hle
  · have hzeroHi : ∑ i : Fin R, (if i.val + j.val = r.val + R then
        ((aLow i).toNat : ZMod (2 ^ d)) * ((bLow j).toNat : ZMod (2 ^ d)) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have := i.isLt
        simp only [show i.val + j.val ≠ r.val + R by omega, ↓reduceIte]
    rw [hzeroHi, sub_zero, Finset.sum_eq_single ⟨r.val - j.val, by omega⟩]
    · simp only [Nat.sub_add_cancel hle, ↓reduceIte, Int.cast_natCast, hcast_a, hcast_b]
    · intro i _ hne
      have hne' : i.val + j.val ≠ r.val := fun h =>
        hne (Fin.ext (show i.val = r.val - j.val by omega))
      simp only [hne', ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hzeroLo : ∑ i : Fin R, (if i.val + j.val = r.val then
        ((aLow i).toNat : ZMod (2 ^ d)) * ((bLow j).toNat : ZMod (2 ^ d)) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        simp only [show i.val + j.val ≠ r.val by omega, ↓reduceIte]
    have hsum_eq : R + r.val - j.val + j.val = r.val + R := by omega
    rw [hzeroLo, zero_sub, Finset.sum_eq_single ⟨R + r.val - j.val, by omega⟩]
    · simp only [hsum_eq, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_mul, hcast_a, hcast_b]
      rfl
    · intro i _ hne
      have hne' : i.val + j.val ≠ r.val + R := fun h =>
        hne (Fin.ext (show i.val = R + r.val - j.val by omega))
      simp only [hne', ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Subtracting the wraparound slot `r + R` from slot `r` in the Kronecker-packed product computes
`Cslib.negacyclicMul` modulo `2 ^ (k + 2)`. -/
private theorem kronecker_negacyclic_mod_pow_two {k b : ℕ}
    (a bvec : Fin (2 ^ k) → BitVec b) (r : Fin (2 ^ k)) :
    ((kroneckerProd (fun i => (a i).setWidth (k + 2)) (fun j => (bvec j).setWidth (k + 2)) >>>
        (r.val * (3 * k + 4))).setWidth (k + 2)) -
      (if r.val + 1 < 2 ^ k then
        (kroneckerProd (fun i => (a i).setWidth (k + 2)) (fun j => (bvec j).setWidth (k + 2)) >>>
          ((r.val + 2 ^ k) * (3 * k + 4))).setWidth (k + 2)
      else 0) =
      BitVec.ofNat (k + 2) (((Cslib.negacyclicMul (R := ℤ)
        (fun i => ((a i).toNat : ℤ)) (fun j => ((bvec j).toNat : ℤ)) r : ℤ) :
          ZMod (2 ^ (k + 2)))).val := by
  let R := 2 ^ k
  let d := k + 2
  let stride := 3 * k + 4
  let aLow : Fin R → BitVec d := fun i => (a i).setWidth d
  let bLow : Fin R → BitVec d := fun j => (bvec j).setWidth d
  let posChunk : BitVec d := (kroneckerProd aLow bLow >>> (r.val * stride)).setWidth d
  let negChunk : BitVec d :=
    if r.val + 1 < R then (kroneckerProd aLow bLow >>> ((r.val + R) * stride)).setWidth d else 0
  have hpos_val : posChunk.toNat = (∑ i : Fin R, ∑ j : Fin R,
      if i.val + j.val = r.val then (aLow i).toNat * (bLow j).toNat else 0) % 2 ^ d :=
    kronecker_linear_conv_slot aLow bLow ⟨r.val, by omega⟩
  have hneg_val : negChunk.toNat = (if r.val + 1 < R then ∑ i : Fin R, ∑ j : Fin R,
      if i.val + j.val = r.val + R then (aLow i).toNat * (bLow j).toNat else 0 else 0) % 2 ^ d := by
    dsimp only [negChunk]
    split_ifs with hlt
    · exact kronecker_linear_conv_slot aLow bLow ⟨r.val + R, by omega⟩
    · simp
  apply BitVec.eq_of_toNat_eq
  -- Compare both sides as elements of `ZMod (2 ^ d)`.
  have hcast_eq : (((posChunk - negChunk).toNat : ℕ) : ZMod (2 ^ d)) =
      ((Cslib.negacyclicMul (R := ℤ) (fun i => ((a i).toNat : ℤ))
        (fun j => ((bvec j).toNat : ℤ)) r : ℤ) : ZMod (2 ^ d)) := by
    have hsub_cast : (((posChunk - negChunk).toNat : ℕ) : ZMod (2 ^ d)) =
        (posChunk.toNat : ZMod (2 ^ d)) - (negChunk.toNat : ZMod (2 ^ d)) := by
      rw [BitVec.toNat_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub negChunk.isLt.le,
        ZMod.natCast_self, zero_sub]
      ring
    rw [hsub_cast, hpos_val, hneg_val, ZMod.natCast_mod, ZMod.natCast_mod,
      negacyclicMul_zmod_eq_sum_sub_sum]
    congr 1
    · simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, aLow, bLow, R, d]
    · split_ifs with hlt
      · simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, aLow, bLow, R, d]
      · simp only [Nat.cast_zero]
        symm
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          have := i.isLt
          have := j.isLt
          simp only [show i.val + j.val ≠ r.val + 2 ^ k by omega, ↓reduceIte]
  have h1 := congrArg ZMod.val hcast_eq
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (posChunk - negChunk).isLt] at h1
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-- Kronecker-packed `mod 2 ^ (k + 2)` negacyclic convolution of two `R = 2 ^ k` vectors of
`b`-bit words using one Karatsuba multiplication of width `R * (3 * k + 4)` plus `6 * R * (k + 2)`
gates for the wraparound subtractions. -/
theorem synthesis_b2_modPow2NegacyclicMul {n k b : ℕ}
    {s : Set (BooleanFunction n)}
    (a bvec : Fin (2 ^ k) → BitString n → BitVec b)
    (ha : ∀ i, wordWires (a i) ⊆ s) (hb : ∀ i, wordWires (bvec i) ⊆ s)
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    Synthesis B2Interp s
      (⋃ r : Fin (2 ^ k), wordWires fun x =>
        BitVec.ofNat (k + 2)
          (((Cslib.negacyclicMul (R := ℤ)
              (fun i => ((a i x).toNat : ℤ))
              (fun j => ((bvec j x).toNat : ℤ)) r : ℤ) : ZMod (2 ^ (k + 2)))).val)
      (Karatsuba.gates (2 ^ k * (3 * k + 4)) + 1 + 6 * 2 ^ k * (k + 2)) := by
  let R := 2 ^ k
  let d := k + 2
  let stride := 3 * k + 4
  let packWidth := R * stride
  let aLow : Fin R → BitString n → BitVec d := fun i x => (a i x).setWidth d
  let bLow : Fin R → BitString n → BitVec d := fun j x => (bvec j x).setWidth d
  let A : BitString n → BitVec packWidth := fun x => packWords (s := stride) (fun i => aLow i x)
  let B : BitString n → BitVec packWidth := fun x => packWords (s := stride) (fun i => bLow i x)
  have hA : wordWires A ⊆ s :=
    wordWires_packWords_subset aLow (fun i => wordWires_setWidth_subset (ha i) hF) hF
  have hB : wordWires B ⊆ s :=
    wordWires_packWords_subset bLow (fun i => wordWires_setWidth_subset (hb i) hF) hF
  let P : BitString n → BitVec (packWidth + packWidth) :=
    fun x => kroneckerProd (fun i => aLow i x) (fun j => bLow j x)
  have hMul : Synthesis B2Interp s (wordWires P) (Karatsuba.gates packWidth + 1) :=
    synthesis_b2_word_mul_karatsuba A B hA hB
  let posChunk : Fin R → BitString n → BitVec d :=
    fun r x => (P x >>> (r.val * stride)).setWidth d
  let negChunk : Fin R → BitString n → BitVec d :=
    fun r x => if r.val + 1 < R then (P x >>> ((r.val + R) * stride)).setWidth d else 0
  let s₁ := s ∪ wordWires P
  have hF₁ : (fun _ => false) ∈ s₁ := Set.mem_union_left _ hF
  have hT₁ : (fun _ => true) ∈ s₁ := Set.mem_union_left _ hT
  have hP₁ : wordWires P ⊆ s₁ := Set.subset_union_right
  have hSubAll : Synthesis B2Interp s₁
      (⋃ r : Fin R, wordWires fun x => posChunk r x - negChunk r x) (6 * R * d) := by
    have h := Synthesis.iUnion (I := B2Interp) (s := s₁)
      (fun r : Fin R => wordWires fun x => posChunk r x - negChunk r x)
      (fun _ => 6 * d) fun r => by
        have hpos : wordWires (posChunk r) ⊆ s₁ :=
          wordWires_setWidth_subset (wordWires_ushiftRight_subset hP₁ hF₁) hF₁
        have hneg : wordWires (negChunk r) ⊆ s₁ := by
          dsimp only [negChunk]
          split_ifs
          · exact wordWires_setWidth_subset (wordWires_ushiftRight_subset hP₁ hF₁) hF₁
          · exact wordWires_const_subset 0 hF₁ hT₁
        exact synthesis_b2_word_sub (posChunk r) (negChunk r) hpos hneg hT₁
    refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring_nf
    omega
  refine (hMul.trans hSubAll).mono Set.Subset.rfl ?_ le_rfl
  intro f hf
  obtain ⟨r, ⟨bit, rfl⟩⟩ := Set.mem_iUnion.mp hf
  refine Set.mem_iUnion.mpr ⟨r, ⟨bit, funext fun x => ?_⟩⟩
  exact congrArg (fun w => w.getLsbD bit.val)
    (kronecker_negacyclic_mod_pow_two (fun i => a i x) (fun j => bvec j x) r)

end Cslib.Circuits.Boolean.FermatNegacyclicB2
