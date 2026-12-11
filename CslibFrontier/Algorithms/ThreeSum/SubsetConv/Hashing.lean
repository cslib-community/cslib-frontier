/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ThreeSum.ChanHe.Defs
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Basic
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Instance
public import CslibFrontier.Algorithms.WordRAM.TrimmedYates.Program
public import CslibFrontier.Foundations.BooleanAnalysis.CoveringProduct
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient

/-!
# Algebraic hashing reduction from integer 3SUM to ranked subset convolution

First step toward [ChanItakuraMaYu2026], Theorem 2.3 (§2.2, pp. 7–8; tracked in #4667): this module
defines the algebraic and combinatorial reduction from integer 3SUM (`c ∈ A + B` for `c ∈ C`) to
selected entries of ranked subset convolution, proves zero false positives and exact six-convolution
decomposition for the second-moment filter `(σ, τ)`, and bridges each trial directly to the checked
Word-RAM program `Cslib.Algorithms.WordRAM.TrimmedYates.program` ([ChanItakuraMaYu2026], Theorem
2.2).

This module does not yet supply a standalone randomized Word-RAM program wrapping all outer prime
rounds and inner hash trials (open in #4667); the probabilistic completeness analysis lives in
`CslibFrontier.Algorithms.ThreeSum.SubsetConv.ErrorBound`, and the Corollary 2.4 parameter and
entropy-exponent bounds live in `CslibFrontier.Algorithms.ThreeSum.SubsetConv.Parameters`.

## Main definitions

* `Cslib.Algorithms.ThreeSum.SubsetConv.bitSet`: `d`-bit support set `π(x) ⊆ Fin d` of `x : ℕ`,
  inverse to `TrimmedYates.setMask` on `[0, 2^d)`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.HashParams`, `hashA`, `hashB`, `hashC`: affine scrambling
  triple `(ξ, α, β) ∈ (ZMod p)ˣ × ZMod p × ZMod p` and the three residue maps into `[0, p)`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.activeA`, `activeB`, `activeC`: light elements mapped into
  `[0, 2^d)` with Hamming weight `t` (for `A`, `B`) or `2 * t` (for `C`).
* `Cslib.Algorithms.ThreeSum.SubsetConv.matchingPairs`, `sigma`, `tau`, `trialAccepts`,
  `badAccepts`: the pair count `σ(c)`, second-moment sum `τ(c) = ∑ (a + b - c)^2`, single-trial
  acceptance, and bad-bucket acceptance.
* `Cslib.Algorithms.ThreeSum.SubsetConv.weightFn`, `trialInstance`: weighted set functions and
  sparse `TrimmedYates.Instance` packaging of a single trial.

## Main results

* `Cslib.Algorithms.ThreeSum.SubsetConv.setMask_bitSet`, `bitSet_setMask`,
  `bitSet_add_of_disjoint`: bijection between `[0, 2^d)` and `Finset (Fin d)` and carry-free
  addition `Disjoint (π x) (π y) → π (x + y) = π x ∪ π y`.
* `Cslib.Algorithms.ThreeSum.SubsetConv.hashA_add_hashB_mod`, `hashA_eq_iff_dvd`,
  `hashB_eq_iff_dvd`, `hashC_eq_iff_dvd`, `disjoint_union_bitSet_iff_dvd`: the four algebraic
  identities of [ChanItakuraMaYu2026], §2.2, p. 8.
* `Cslib.Algorithms.ThreeSum.SubsetConv.exists_sum_of_trialAccepts`,
  `exists_sum_of_badAccepts`: zero false positives (one-sided soundness).
* `Cslib.Algorithms.ThreeSum.SubsetConv.subsetConvolution_weightFn`, `sigma_eq_subsetConvolution`,
  `tau_eq_subsetConvolutions`: exact expression of `σ(c)` and `τ(c)` as ranked subset convolutions.
* `Cslib.Algorithms.ThreeSum.SubsetConv.executesList_trialInstance`: Word-RAM execution of each
  trial convolution by `TrimmedYates.program` in
  `250 * (d + 1)^2 * (#A* + #B* + lowCount d s + #C* * highCount (2 * t) s)` instructions.

## References

* [T. M. Chan, R. Itakura, Z. Ma, Y. Yu, *3SUM Made Simpler (Without Matrix Multiplication),
  k-SUM Hypothesis Refuted for Odd k, and Real 3SUM/APSP Derandomized*][ChanItakuraMaYu2026],
  §2.2, pp. 7–8.
-/

public section

namespace Cslib.Algorithms.ThreeSum.SubsetConv

open Finset Cslib.BitString Cslib.WordRAM
open Cslib.Algorithms.ThreeSum.ChanHe
open Cslib.Algorithms.WordRAM.TrimmedYates

/-! ### Bit-position map and carry-free binary addition -/

/-- The set of `1`-bit positions in the `d`-bit binary representation of `x`
(the map `π : [2^d] → 2^[d]` of [ChanItakuraMaYu2026], §2.2, p. 7). -/
@[expose] def bitSet (d x : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => x.testBit i.val

@[simp] theorem mem_bitSet {d x : ℕ} {i : Fin d} :
    i ∈ bitSet d x ↔ x.testBit i.val = true := by
  simp [bitSet]

/-- `setMask` inverts `bitSet` on `[0, 2^d)`. -/
theorem setMask_bitSet {d x : ℕ} (hx : x < 2 ^ d) : setMask (bitSet d x) = x := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < d
  · rw [show k = (⟨k, hk⟩ : Fin d).val from rfl, testBit_setMask]
    simp [mem_bitSet]
  · rw [testBit_setMask_of_ge _ (Nat.le_of_not_lt hk),
      Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_of_not_lt hk)))]

/-- `bitSet` inverts `setMask` on all subsets of `Fin d`. -/
@[simp] theorem bitSet_setMask {d : ℕ} (S : Finset (Fin d)) : bitSet d (setMask S) = S := by
  ext i
  simp [mem_bitSet, testBit_setMask]

/-- `bitSet d` is injective on `[0, 2^d)`. -/
theorem bitSet_injOn (d : ℕ) : Set.InjOn (bitSet d) {x | x < 2 ^ d} := fun x hx y hy h => by
  rw [← setMask_bitSet hx, ← setMask_bitSet hy, h]

/-- If `x` and `y` share no `1`-bit, binary addition has no carries and agrees with bitwise OR. -/
private theorem testBit_add_of_disjoint :
    ∀ n x y : ℕ, x + y ≤ n → (∀ k, ¬(x.testBit k = true ∧ y.testBit k = true)) →
      ∀ k, (x + y).testBit k = (x.testBit k || y.testBit k)
  | 0, x, y, hxy, _, k => by
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    simp
  | n + 1, x, y, hxy, hdisj, k => by
    have h0 : ¬(x % 2 = 1 ∧ y % 2 = 1) := by
      have h := hdisj 0
      simpa [Nat.testBit_zero] using h
    have hcarry : x % 2 + y % 2 ≤ 1 := by omega
    have hdiv : (x + y) / 2 = x / 2 + y / 2 := by omega
    have hmod : (x + y) % 2 = x % 2 + y % 2 := by omega
    cases k with
    | zero =>
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
        simp_all [Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
      refine testBit_add_of_disjoint n (x / 2) (y / 2) (by omega) ?_ k
      intro j
      simpa only [Nat.testBit_succ] using hdisj (j + 1)

/-- Disjoint subsets add without carry under `setMask`:
`setMask (S ∪ T) = setMask S + setMask T`. -/
theorem setMask_union_of_disjoint {d : ℕ} {S T : Finset (Fin d)} (h : Disjoint S T) :
    setMask (S ∪ T) = setMask S + setMask T := by
  have hdisj : ∀ k, ¬((setMask S).testBit k = true ∧ (setMask T).testBit k = true) := by
    intro k ⟨hS, hT⟩
    by_cases hk : k < d
    · rw [show k = (⟨k, hk⟩ : Fin d).val from rfl, testBit_setMask, decide_eq_true_eq] at hS hT
      exact Finset.disjoint_left.mp h hS hT
    · rw [testBit_setMask_of_ge _ (Nat.le_of_not_lt hk)] at hS
      exact Bool.false_ne_true hS
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [testBit_add_of_disjoint (setMask S + setMask T) (setMask S) (setMask T) le_rfl hdisj k]
  by_cases hk : k < d
  · rw [show k = (⟨k, hk⟩ : Fin d).val from rfl, testBit_setMask, testBit_setMask, testBit_setMask]
    simp [Finset.mem_union]
  · rw [testBit_setMask_of_ge _ (Nat.le_of_not_lt hk),
      testBit_setMask_of_ge _ (Nat.le_of_not_lt hk),
      testBit_setMask_of_ge _ (Nat.le_of_not_lt hk)]
    rfl

/-- **Carry-free binary addition** ([ChanItakuraMaYu2026], §2.2, p. 8): if `x, y < 2^d` have
disjoint `1`-bit sets, then `x + y < 2^d` and `bitSet d (x + y) = bitSet d x ∪ bitSet d y`. -/
theorem bitSet_add_of_disjoint {d x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (h : Disjoint (bitSet d x) (bitSet d y)) :
    x + y < 2 ^ d ∧ bitSet d (x + y) = bitSet d x ∪ bitSet d y := by
  have hsum : x + y = setMask (bitSet d x ∪ bitSet d y) := by
    rw [setMask_union_of_disjoint h, setMask_bitSet hx, setMask_bitSet hy]
  refine ⟨hsum ▸ setMask_lt _, ?_⟩
  rw [hsum, bitSet_setMask]

/-! ### Affine scrambling triple over `ZMod p` -/

/-- An affine scrambling triple `(ξ, α, β)` modulo `p` with `ξ` a unit in `ZMod p`
([ChanItakuraMaYu2026], §2.2, p. 7). For prime `p`, `(ZMod p)ˣ` consists of the `p - 1` nonzero
residues modulo `p`, so there are `(p - 1) * p ^ 2` triples. -/
structure HashParams (p : ℕ) where
  /-- Multiplicative scrambling factor `ξ ∈ (ZMod p)ˣ`. -/
  xi : (ZMod p)ˣ
  /-- Additive shift `α ∈ ZMod p` for `A`. -/
  alpha : ZMod p
  /-- Additive shift `β ∈ ZMod p` for `B`. -/
  beta : ZMod p
  deriving DecidableEq

/-- Equivalence between `HashParams p` and `(ZMod p)ˣ × ZMod p × ZMod p`. -/
@[expose] def HashParams.equiv (p : ℕ) : HashParams p ≃ (ZMod p)ˣ × ZMod p × ZMod p where
  toFun h := (h.xi, h.alpha, h.beta)
  invFun
    | (xi, alpha, beta) => ⟨xi, alpha, beta⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeHashParams (p : ℕ) [NeZero p] : Fintype (HashParams p) :=
  Fintype.ofEquiv ((ZMod p)ˣ × ZMod p × ZMod p) (HashParams.equiv p).symm

/-- For prime `p`, there are `(p - 1) * p ^ 2` affine scrambling triples. -/
theorem card_hashParams (p : ℕ) [NeZero p] (hp : p.Prime) :
    Fintype.card (HashParams p) = (p - 1) * p ^ 2 := by
  rw [Fintype.card_congr (HashParams.equiv p), Fintype.card_prod, Fintype.card_prod,
    ZMod.card_units_eq_totient, Nat.totient_prime hp, ZMod.card, sq]

/-- The hash `f(a) = (a ξ + α) mod p ∈ [0, p)` for `A`. -/
@[expose] def hashA {p : ℕ} (h : HashParams p) (a : ℤ) : ℕ :=
  ((a : ZMod p) * h.xi.val + h.alpha).val

/-- The hash `g(b) = (b ξ + β) mod p ∈ [0, p)` for `B`. -/
@[expose] def hashB {p : ℕ} (h : HashParams p) (b : ℤ) : ℕ :=
  ((b : ZMod p) * h.xi.val + h.beta).val

/-- The hash `h(c) = (c ξ + α + β) mod p ∈ [0, p)` for `C`. -/
@[expose] def hashC {p : ℕ} (h : HashParams p) (c : ℤ) : ℕ :=
  ((c : ZMod p) * h.xi.val + h.alpha + h.beta).val

theorem hashA_lt {p : ℕ} [NeZero p] (h : HashParams p) (a : ℤ) : hashA h a < p :=
  ZMod.val_lt _

theorem hashB_lt {p : ℕ} [NeZero p] (h : HashParams p) (b : ℤ) : hashB h b < p :=
  ZMod.val_lt _

theorem hashC_lt {p : ℕ} [NeZero p] (h : HashParams p) (c : ℤ) : hashC h c < p :=
  ZMod.val_lt _

/-- **Additivity modulo `p`** ([ChanItakuraMaYu2026], §2.2, p. 8):
`(f(a) + g(b)) mod p = h(a + b)`. -/
theorem hashA_add_hashB_mod {p : ℕ} [NeZero p] (h : HashParams p) (a b : ℤ) :
    (hashA h a + hashB h b) % p = hashC h (a + b) := by
  unfold hashA hashB hashC
  rw [← ZMod.val_add]
  congr 1
  push_cast
  ring

private theorem zmod_affine_eq_iff_dvd {p : ℕ} (hp : 0 < p) (xi : (ZMod p)ˣ)
    (shift : ZMod p) (x y : ℤ) :
    ((x : ZMod p) * xi.val + shift).val = ((y : ZMod p) * xi.val + shift).val ↔
      (p : ℤ) ∣ x - y := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [(ZMod.val_injective p).eq_iff, add_right_cancel_iff, Units.mul_left_inj, ← sub_eq_zero]
  exact_mod_cast ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p

theorem hashA_eq_iff_dvd {p : ℕ} (hp : 0 < p) (h : HashParams p) (a a' : ℤ) :
    hashA h a = hashA h a' ↔ (p : ℤ) ∣ a - a' :=
  zmod_affine_eq_iff_dvd hp h.xi h.alpha a a'

theorem hashB_eq_iff_dvd {p : ℕ} (hp : 0 < p) (h : HashParams p) (b b' : ℤ) :
    hashB h b = hashB h b' ↔ (p : ℤ) ∣ b - b' :=
  zmod_affine_eq_iff_dvd hp h.xi h.beta b b'

/-- **Congruence characterization of `hashC`** ([ChanItakuraMaYu2026], §2.2, p. 8):
`h(c) = h(c') ↔ c ≡ c' (mod p)`. -/
theorem hashC_eq_iff_dvd {p : ℕ} (hp : 0 < p) (h : HashParams p) (c c' : ℤ) :
    hashC h c = hashC h c' ↔ (p : ℤ) ∣ c - c' := by
  simpa only [hashC, add_assoc] using zmod_affine_eq_iff_dvd hp h.xi (h.alpha + h.beta) c c'

/-- **Carry-free modular sum identity** ([ChanItakuraMaYu2026], §2.2, p. 8): when `2^d < p`,
`f(a), g(b), h(c) < 2^d`, and `π(f(a))` is disjoint from `π(g(b))`, we have
`π(f(a)) ∪ π(g(b)) = π(h(c))` if and only if `a + b ≡ c (mod p)`. -/
theorem disjoint_union_bitSet_iff_dvd {p d : ℕ} (hdp : 2 ^ d < p) (h : HashParams p)
    {a b c : ℤ} (ha : hashA h a < 2 ^ d) (hb : hashB h b < 2 ^ d) (hc : hashC h c < 2 ^ d)
    (hdj : Disjoint (bitSet d (hashA h a)) (bitSet d (hashB h b))) :
    bitSet d (hashA h a) ∪ bitSet d (hashB h b) = bitSet d (hashC h c) ↔
      (p : ℤ) ∣ a + b - c := by
  obtain ⟨hsum_lt, hsum_eq⟩ := bitSet_add_of_disjoint ha hb hdj
  have hp : 0 < p := lt_trans (Nat.two_pow_pos d) hdp
  have : NeZero p := ⟨hp.ne'⟩
  rw [← hsum_eq, (bitSet_injOn d).eq_iff hsum_lt hc,
    ← Nat.mod_eq_of_lt (hsum_lt.trans hdp), hashA_add_hashB_mod, hashC_eq_iff_dvd hp]

/-! ### Active sets, `σ`, `τ`, and zero false positives -/

/-- Light elements of `A` hashed into `[0, 2^d)` with Hamming weight `t` (`A*` in
[ChanItakuraMaYu2026], §2.2, p. 7). -/
@[expose] def activeA (p d t : ℕ) (h : HashParams p) (A : Finset ℤ) : Finset ℤ :=
  (A \ heavy A p).filter fun a => hashA h a < 2 ^ d ∧ #(bitSet d (hashA h a)) = t

/-- Light elements of `B` hashed into `[0, 2^d)` with Hamming weight `t` (`B*` in
[ChanItakuraMaYu2026], §2.2, p. 7). -/
@[expose] def activeB (p d t : ℕ) (h : HashParams p) (B : Finset ℤ) : Finset ℤ :=
  (B \ heavy B p).filter fun b => hashB h b < 2 ^ d ∧ #(bitSet d (hashB h b)) = t

/-- Query elements of `C` hashed into `[0, 2^d)` with Hamming weight `2 * t` (`C*` in
[ChanItakuraMaYu2026], §2.2, p. 8). -/
@[expose] def activeC (p d t : ℕ) (h : HashParams p) (C : Finset ℤ) : Finset ℤ :=
  C.filter fun c => hashC h c < 2 ^ d ∧ #(bitSet d (hashC h c)) = 2 * t

/-- Pairs `(a, b) ∈ A* × B*` whose bit-sets partition `bitSet d (hashC h c)`. -/
@[expose] def matchingPairs (p d t : ℕ) (h : HashParams p) (A B : Finset ℤ) (c : ℤ) :
    Finset (ℤ × ℤ) :=
  (activeA p d t h A ×ˢ activeB p d t h B).filter fun ab =>
    Disjoint (bitSet d (hashA h ab.1)) (bitSet d (hashB h ab.2)) ∧
      bitSet d (hashA h ab.1) ∪ bitSet d (hashB h ab.2) = bitSet d (hashC h c)

/-- Number of matching pairs `σ(c)` in [ChanItakuraMaYu2026], §2.2, p. 7. -/
@[expose] def sigma (p d t : ℕ) (h : HashParams p) (A B : Finset ℤ) (c : ℤ) : ℕ :=
  #(matchingPairs p d t h A B c)

/-- Second-moment sum `τ(c) = ∑ (a + b - c)^2` over matching pairs in
[ChanItakuraMaYu2026], §2.2, p. 7. -/
@[expose] def tau (p d t : ℕ) (h : HashParams p) (A B : Finset ℤ) (c : ℤ) : ℤ :=
  ∑ ab ∈ matchingPairs p d t h A B c, (ab.1 + ab.2 - c) ^ 2

/-- Single-trial acceptance for query `c` ([ChanItakuraMaYu2026], §2.2, step 3, p. 7). -/
@[expose] def trialAccepts (p d t : ℕ) (h : HashParams p) (A B : Finset ℤ) (c : ℤ) : Prop :=
  hashC h c < 2 ^ d ∧ #(bitSet d (hashC h c)) = 2 * t ∧
    0 < sigma p d t h A B c ∧ tau p d t h A B c = 0

instance instDecidableTrialAccepts (p d t : ℕ) (h : HashParams p) (A B : Finset ℤ) (c : ℤ) :
    Decidable (trialAccepts p d t h A B c) := by
  unfold trialAccepts
  infer_instance

/-- Bad-bucket acceptance for query `c`: `c ∈ Abad + B` or `c ∈ A + Bbad`
([ChanItakuraMaYu2026], §2.2, p. 7). -/
@[expose] def badAccepts (p : ℕ) (A B : Finset ℤ) (c : ℤ) : Prop :=
  (∃ a ∈ heavy A p, ∃ b ∈ B, a + b = c) ∨ (∃ a ∈ A, ∃ b ∈ heavy B p, a + b = c)

instance instDecidableBadAccepts (p : ℕ) (A B : Finset ℤ) (c : ℤ) :
    Decidable (badAccepts p A B c) := by
  unfold badAccepts
  infer_instance

theorem tau_nonneg (p d t : ℕ) (h : HashParams p) (A B : Finset ℤ) (c : ℤ) :
    0 ≤ tau p d t h A B c :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **One-sided soundness of a single trial (zero false positives)** ([ChanItakuraMaYu2026], §2.2,
p. 8): if `σ(c) > 0` and `τ(c) = 0`, then `c ∈ A + B`. -/
theorem exists_sum_of_trialAccepts {p d t : ℕ} {h : HashParams p} {A B : Finset ℤ} {c : ℤ}
    (hacc : trialAccepts p d t h A B c) : ∃ a ∈ A, ∃ b ∈ B, a + b = c := by
  obtain ⟨-, -, hpos, hzero⟩ := hacc
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
  have hsq : (a + b - c) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hzero (a, b) hab
  have hmem := (Finset.mem_filter.mp hab).1
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
  exact ⟨a, (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1,
    b, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1, by nlinarith⟩

/-- **One-sided soundness of the bad-bucket phase**: `badAccepts` implies `c ∈ A + B`. -/
theorem exists_sum_of_badAccepts {p : ℕ} {A B : Finset ℤ} {c : ℤ}
    (hbad : badAccepts p A B c) : ∃ a ∈ A, ∃ b ∈ B, a + b = c := by
  rcases hbad with ⟨a, ha, b, hb, hs⟩ | ⟨a, ha, b, hb, hs⟩
  · exact ⟨a, (Finset.mem_filter.mp ha).1, b, hb, hs⟩
  · exact ⟨a, ha, b, (Finset.mem_filter.mp hb).1, hs⟩

/-! ### Exact six-convolution decomposition and Word-RAM bridge -/

/-- Set function aggregating weights `w x` of elements `x ∈ S` mapped to `X` by `phi`. -/
@[expose] def weightFn {d : ℕ} (S : Finset ℤ) (phi : ℤ → Finset (Fin d))
    (w : ℤ → ℤ) (X : Finset (Fin d)) : ℤ :=
  ∑ x ∈ S.filter fun x => phi x = X, w x

theorem weightFn_ranked {d t : ℕ} {S : Finset ℤ} {phi : ℤ → Finset (Fin d)}
    (hcard : ∀ x ∈ S, #(phi x) = t) (w : ℤ → ℤ) (X : Finset (Fin d))
    (hne : weightFn S phi w X ≠ 0) : #X = t := by
  by_contra hXt
  refine hne (Finset.sum_eq_zero fun x hx => ?_)
  obtain ⟨hxS, hphi⟩ := Finset.mem_filter.mp hx
  exact absurd (hphi ▸ hcard x hxS) hXt

/-- **Subset convolution of weighted hash-bucket functions** equals the sum of `wA a * wB b` over
all pairs `(a, b) ∈ S × T` whose images partition `Z`. -/
theorem subsetConvolution_weightFn {d : ℕ} (S T : Finset ℤ)
    (phiA phiB : ℤ → Finset (Fin d)) (wA wB : ℤ → ℤ) (Z : Finset (Fin d)) :
    subsetConvolution (weightFn S phiA wA) (weightFn T phiB wB) Z =
      ∑ ab ∈ (S ×ˢ T).filter fun ab => Disjoint (phiA ab.1) (phiB ab.2) ∧
          phiA ab.1 ∪ phiB ab.2 = Z,
        wA ab.1 * wB ab.2 := by
  rw [subsetConvolution]
  calc
    ∑ X ∈ Z.powerset, weightFn S phiA wA X * weightFn T phiB wB (Z \ X)
        = ∑ X ∈ Z.powerset,
            ∑ ab ∈ (S.filter fun a => phiA a = X) ×ˢ (T.filter fun b => phiB b = Z \ X),
              wA ab.1 * wB ab.2 := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [weightFn, weightFn, Finset.sum_mul_sum, Finset.sum_product]
    _ = ∑ ab ∈ Z.powerset.biUnion (fun X =>
            (S.filter fun a => phiA a = X) ×ˢ (T.filter fun b => phiB b = Z \ X)),
          wA ab.1 * wB ab.2 := by
          symm
          refine Finset.sum_biUnion fun X _ Y _ hXY => ?_
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro ab habX habY
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp habX).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp habY).1).2
          exact hXY (h1.symm.trans h2)
    _ = ∑ ab ∈ (S ×ˢ T).filter fun ab => Disjoint (phiA ab.1) (phiB ab.2) ∧
            phiA ab.1 ∪ phiB ab.2 = Z,
          wA ab.1 * wB ab.2 := by
          congr 1
          ext ⟨a, b⟩
          simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_product,
            Finset.mem_filter]
          constructor
          · rintro ⟨X, hXZ, ⟨haS, rfl⟩, ⟨hbT, hB⟩⟩
            rw [hB]
            exact ⟨⟨haS, hbT⟩, disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hXZ⟩
          · rintro ⟨⟨haS, hbT⟩, hdj, hunion⟩
            refine ⟨phiA a, hunion ▸ Finset.subset_union_left, ⟨haS, rfl⟩, ⟨hbT, ?_⟩⟩
            rw [← hunion, Finset.union_sdiff_cancel_left hdj]

/-- `σ(c)` is the unit-weight ranked subset convolution at `bitSet d (hashC h c)`. -/
theorem sigma_eq_subsetConvolution (p d t : ℕ) (h : HashParams p) (A B : Finset ℤ) (c : ℤ) :
    (sigma p d t h A B c : ℤ) =
      subsetConvolution
        (weightFn (activeA p d t h A) (fun a => bitSet d (hashA h a)) (fun _ => 1))
        (weightFn (activeB p d t h B) (fun b => bitSet d (hashB h b)) (fun _ => 1))
        (bitSet d (hashC h c)) := by
  rw [subsetConvolution_weightFn, sigma]
  simp [matchingPairs]

/-- `τ(c)` decomposes into six ranked subset convolutions ([ChanItakuraMaYu2026], §2.2, p. 7). -/
theorem tau_eq_subsetConvolutions (p d t : ℕ) (h : HashParams p) (A B : Finset ℤ) (c : ℤ) :
    let conv (wA wB : ℤ → ℤ) : ℤ :=
      subsetConvolution
        (weightFn (activeA p d t h A) (fun a => bitSet d (hashA h a)) wA)
        (weightFn (activeB p d t h B) (fun b => bitSet d (hashB h b)) wB)
        (bitSet d (hashC h c))
    tau p d t h A B c =
      conv (fun a => a ^ 2) (fun _ => 1) +
      conv (fun _ => 1) (fun b => b ^ 2) +
      2 * conv (fun a => a) (fun b => b) -
      2 * c * conv (fun a => a) (fun _ => 1) -
      2 * c * conv (fun _ => 1) (fun b => b) +
      c ^ 2 * conv (fun _ => 1) (fun _ => 1) := by
  intro conv
  simp only [conv, subsetConvolution_weightFn, tau, matchingPairs, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ab _ => ?_
  ring

/-- Sparse `TrimmedYates.Instance` for one weighted subset convolution in a single §2.2 trial. -/
@[expose] def trialInstance (p d s : ℕ) (h : HashParams p)
    (wA wB : ℤ → ℤ) (as bs cs : List ℤ) : Instance where
  d := d
  s := s
  leftEntries := as.map fun a => (bitSet d (hashA h a), wA a)
  rightEntries := bs.map fun b => (bitSet d (hashB h b), wB b)
  queries := cs.map fun c => bitSet d (hashC h c)

private theorem evalEntries_map_eq_weightFn {d : ℕ} {xs : List ℤ} (hnd : xs.Nodup)
    (phi : ℤ → Finset (Fin d)) (w : ℤ → ℤ) (X : Finset (Fin d)) :
    evalEntries (xs.map fun x => (phi x, w x)) X = weightFn xs.toFinset phi w X := by
  rw [evalEntries_eq_sum_filter, weightFn]
  have hflt : ((xs.map fun x => (phi x, w x)).filter fun q => decide (q.1 = X)).map Prod.snd =
      (xs.filter fun x => decide (phi x = X)).map w := by
    rw [List.filter_map, List.map_map]
    rfl
  rw [hflt, ← List.sum_toFinset _ (hnd.filter _)]
  congr 1
  ext x
  simp

/-- **Word-RAM bridge to [ChanItakuraMaYu2026], Theorem 2.2**: running `TrimmedYates.program` on
`trialInstance p d s h wA wB as bs cs` computes the exact encoded subset-convolution answers for
`as.toFinset = activeA p d t h A`, `bs.toFinset = activeB p d t h B`, and
`cs.toFinset = activeC p d t h C` in at most
`250 * (d + 1)^2 * (as.length + bs.length + lowCount d s + cs.length * highCount (2 * t) s)`
standard Word-RAM instructions at any admissible word width `w`. -/
theorem executesList_trialInstance {p d t s w : ℕ} {h : HashParams p}
    {wA wB : ℤ → ℤ} {A B C : Finset ℤ} {as bs cs : List ℤ}
    (hndA : as.Nodup) (hndB : bs.Nodup)
    (hA : as.toFinset = activeA p d t h A) (hB : bs.toFinset = activeB p d t h B)
    (hC : ∀ c ∈ cs, c ∈ activeC p d t h C) (hs : s ≤ 2 * t)
    (hfit_space : Fits w (solveSpace
      (10 + 2 * (d + 1) * (as.length + bs.length) + cs.length)
      d s cs.length (highCount (2 * t) s)))
    (hfit_val : Fits w (valueEnvelope d (trialInstance p d s h wA wB as bs cs).weightSum)) :
    ∃ n, ExecutesList w program (.init (trialInstance p d s h wA wB as bs cs).encode)
        ((cs.map fun c => subsetConvolution
            (weightFn (activeA p d t h A) (fun a => bitSet d (hashA h a)) wA)
            (weightFn (activeB p d t h B) (fun b => bitSet d (hashB h b)) wB)
            (bitSet d (hashC h c))).map Signed.encode) n ∧
      n ≤ 250 * (d + 1) ^ 2 *
        (as.length + bs.length + lowCount d s + cs.length * highCount (2 * t) s) := by
  have hleft : ∀ q ∈ (trialInstance p d s h wA wB as bs cs).leftEntries, q.2 ≠ 0 → #q.1 = t := by
    intro q hq _
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    have ha' : a ∈ activeA p d t h A := hA ▸ List.mem_toFinset.mpr ha
    exact (Finset.mem_filter.mp ha').2.2
  have hright : ∀ q ∈ (trialInstance p d s h wA wB as bs cs).rightEntries, q.2 ≠ 0 → #q.1 = t := by
    intro q hq _
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    have hb' : b ∈ activeB p d t h B := hB ▸ List.mem_toFinset.mpr hb
    exact (Finset.mem_filter.mp hb').2.2
  have hqueries : ∀ Q ∈ (trialInstance p d s h wA wB as bs cs).queries, #Q = t + t := by
    intro Q hQ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hQ
    have hc' : #(bitSet d (hashC h c)) = 2 * t := (Finset.mem_filter.mp (hC c hc)).2.2
    exact hc'.trans (two_mul t)
  have hfnL : (trialInstance p d s h wA wB as bs cs).leftFn =
      weightFn (activeA p d t h A) (fun a => bitSet d (hashA h a)) wA := by
    funext (X : Finset (Fin d))
    exact (evalEntries_map_eq_weightFn hndA _ _ X).trans (by rw [hA])
  have hfnR : (trialInstance p d s h wA wB as bs cs).rightFn =
      weightFn (activeB p d t h B) (fun b => bitSet d (hashB h b)) wB := by
    funext (X : Finset (Fin d))
    exact (evalEntries_map_eq_weightFn hndB _ _ X).trans (by rw [hB])
  have hnum : (trialInstance p d s h wA wB as bs cs).numEntries = as.length + bs.length := by
    simp [trialInstance, Instance.numEntries]
  have hqlen : (trialInstance p d s h wA wB as bs cs).queries.length = cs.length := by
    simp [trialInstance]
  have h2t : t + t = 2 * t := by omega
  obtain ⟨n, hex, hn⟩ := executesList_program (t₁ := t) (t₂ := t) (w := w)
    (trialInstance p d s h wA wB as bs cs) hleft hright hqueries (by dsimp [trialInstance]; omega)
    (by
      change Fits w (solveSpace
        (10 + 2 * (d + 1) * (trialInstance p d s h wA wB as bs cs).numEntries +
          (trialInstance p d s h wA wB as bs cs).queries.length)
        d s (trialInstance p d s h wA wB as bs cs).queries.length (highCount (t + t) s))
      rw [hnum, hqlen, h2t]
      exact hfit_space)
    hfit_val
  refine ⟨n, ?_, ?_⟩
  · have hout :
        (((trialInstance p d s h wA wB as bs cs).queries.map
            (subsetConvolution (trialInstance p d s h wA wB as bs cs).leftFn
              (trialInstance p d s h wA wB as bs cs).rightFn)).map Signed.encode) =
          ((cs.map fun c => subsetConvolution
              (weightFn (activeA p d t h A) (fun a => bitSet d (hashA h a)) wA)
              (weightFn (activeB p d t h B) (fun b => bitSet d (hashB h b)) wB)
              (bitSet d (hashC h c))).map Signed.encode) := by
      rw [hfnL, hfnR]
      dsimp only [trialInstance]
      simp only [List.map_map, Function.comp_def]
      rfl
    rwa [hout] at hex
  · change n ≤ 250 * (d + 1) ^ 2 *
      ((trialInstance p d s h wA wB as bs cs).numEntries + lowCount d s +
        (trialInstance p d s h wA wB as bs cs).queries.length * highCount (t + t) s) at hn
    rw [hnum, hqlen, h2t] at hn
    exact hn

end Cslib.Algorithms.ThreeSum.SubsetConv
