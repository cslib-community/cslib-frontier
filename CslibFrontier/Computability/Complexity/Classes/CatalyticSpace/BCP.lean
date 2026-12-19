/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CPrL
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSExt
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.TreeReach
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic Borodin–Cook–Pippenger Theorem (`CPrSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`, KMPS Theorem 6)

Formalizes Theorem 6 of Koucký–Mertz–Pyne–Sami ([KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§1.3 & §3.1): for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n) ≤ 2 ^ s(n)` (without any
space-constructibility assumption on `s` or `c`),

`CPrSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`.

## Proof architecture

1. **One-register carry propagation for binary matrix powering (`carryAt`, `bitAt`, `bcpCol`)**:
   On a small tree (`|treeFinset σ| < K = 2 ^ (2 * b)`), the `K × K` submatrix `C = ptmTreeSub`
   has entries in `{0, 1, 2}` and row sums `≤ 2`, so `(C ^ (2 ^ d)) i j ≤ 2 ^ (2 ^ d)`. For each
   squaring level `d + 1`, the `r`-th binary convolution column
   `bcpCol C d i j r = ∑ k < K, ∑ a ≤ r, bit_a(C^(2^d) i k) * bit_{r-a}(C^(2^d) k j)`
   is bounded by `K * (lPow + 1) ≤ B * (B + 1) = 2 ^ O(s)`, so propagating a single integer carry
   `carry_{r+1} = (carry_r + col_r) / 2 ≤ K * (lPow + 1)` extracts `bit_p((C ^ (2 ^ (d + 1))) i j)`
   using `O(s)` clean bits per recursion level and `dPow = O(s)` stack levels (`O(s^2)` total clean
   space and zero extra catalytic space).
2. **Unified two-phase outer carry loop (`BCPExtra`, `bcpSolveStep`)**:
   Plugs into the lifted `KMPSExt` general-loop harness (`modes 26..29, 36`) at
   `m = lPow = 2 ^ dPow ≥ K`:
   - **Phase 0 (`outerPhase = false`)**: propagates bit columns of
     `Y = ((C ^ lPow) *ᵥ 1) iStart ≤ 2 ^ lPow` up to bit `lPow`; since
     `Y = 2 ^ lPow ↔ Y.testBit lPow = true`, this certifies full stay
     (and rejects invalid `s'` to `mode 51` with `tBit = false`).
   - **Phase 1 (`outerPhase = true`)**: propagates bit columns of
     `X = ((C ^ lPow) *ᵥ e) iStart ≤ 2 ^ lPow` and tests
     `2 ^ (lPow - 1) < X ↔ X.testBit lPow || (X.testBit (lPow - 1) && ∃ r < lPow - 1, X.testBit r)`,
     exiting to `mode 51` with `tBit = true` and exact decision bit `decide (a ∈ A)` via
     `ptmTreeMatrix_cprspace_iff`.
3. **Compilation into `CSPACE`**:
   Combines `reaches_ext_genSLoop`, `stayCount_full_of_valid`, `acceptProb_stay_bounds`,
   `ptmTreeMatrix_cprspace_iff`, and `kmpsExtMachine_mem_CSPACE_sq` to prove
   `CPrSPACE_subset_CSPACE_sq`.

## Main results

* `Cslib.Complexity.CPrSPACE_subset_CSPACE_sq`:
  **`CPrSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`** for all `log n ≤ s ≤ c ≤ 2 ^ s`.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §1.3 & §3.1, Theorem 6, 2025][KouckyMertzPyneSami2025]
* [A. Borodin, S. Cook, N. Pippenger, *Parallel computation for well-endowed rings and
  space-bounded probabilistic machines*, Inf. Control 58(1–3):113–136,
  1983][BorodinCookPippenger1983]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Cslib.Catalytic Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Pure `Nat` carry propagation and binary bit-convolution for matrix squaring -/

/-- Carry entering bit position `n` when summing binary column totals `col : ℕ → ℕ`. -/
private def carryAt (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => (carryAt col r + col r) / 2

/-- Output bit at position `r` produced by carry propagation on column totals `col`. -/
private def bitAt (col : ℕ → ℕ) (r : ℕ) : Bool :=
  decide ((carryAt col r + col r) % 2 = 1)

private theorem carryAt_le {col : ℕ → ℕ} {M n : ℕ} (hcol : ∀ r < n, col r ≤ M) :
    carryAt col n ≤ M := by
  induction n with
  | zero => exact Nat.zero_le M
  | succ r ih =>
    have h1 := ih fun j hj => hcol j (Nat.lt_succ_of_lt hj)
    have h2 := hcol r (Nat.lt_succ_self r)
    dsimp only [carryAt]
    omega

private theorem sum_bits_lt_two_pow (f : ℕ → Bool) (n : ℕ) :
    ∑ r ∈ Finset.range n, (f r).toNat * 2 ^ r < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hb : (f n).toNat ≤ 1 := by cases f n <;> decide
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    nlinarith

private theorem sum_col_eq (col : ℕ → ℕ) (n : ℕ) :
    ∑ r ∈ Finset.range n, col r * 2 ^ r =
      (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) + carryAt col n * 2 ^ n := by
  induction n with
  | zero => simp [carryAt]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hdm : carryAt col n + col n =
        (bitAt col n).toNat + 2 * carryAt col (n + 1) := by
      dsimp only [bitAt, carryAt]
      have hmod : (carryAt col n + col n) % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : (carryAt col n + col n) % 2 <;> simp <;> omega
    calc (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) + carryAt col n * 2 ^ n +
          col n * 2 ^ n
        = (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) +
          (carryAt col n + col n) * 2 ^ n := by ring
      _ = (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) +
          ((bitAt col n).toNat + 2 * carryAt col (n + 1)) * 2 ^ n := by rw [hdm]
      _ = (∑ r ∈ Finset.range n, (bitAt col r).toNat * 2 ^ r) + (bitAt col n).toNat * 2 ^ n +
          carryAt col (n + 1) * 2 ^ (n + 1) := by rw [pow_succ]; ring

private theorem bitAt_eq_testBit {col : ℕ → ℕ} {X N p : ℕ} (hp : p < N)
    (hX : X = ∑ r ∈ Finset.range N, col r * 2 ^ r) :
    bitAt col p = X.testBit p := by
  have hsplit : ∑ r ∈ Finset.range N, col r * 2 ^ r =
      (∑ r ∈ Finset.range (p + 1), col r * 2 ^ r) +
        ∑ j ∈ Finset.range (N - (p + 1)), col (p + 1 + j) * 2 ^ (p + 1 + j) := by
    have hN : p + 1 + (N - (p + 1)) = N := by omega
    conv_lhs => rw [← hN, Finset.sum_range_add]
  have hhi : ∃ Q, ∑ j ∈ Finset.range (N - (p + 1)), col (p + 1 + j) * 2 ^ (p + 1 + j) =
      Q * 2 ^ (p + 1) := by
    refine ⟨∑ j ∈ Finset.range (N - (p + 1)), col (p + 1 + j) * 2 ^ j, ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  obtain ⟨Q, hQ⟩ := hhi
  set lo := ∑ r ∈ Finset.range p, (bitAt col r).toNat * 2 ^ r
  have hlo : lo < 2 ^ p := sum_bits_lt_two_pow (bitAt col) p
  have hdecomp : X = lo + ((bitAt col p).toNat + 2 * (carryAt col (p + 1) + Q)) * 2 ^ p := by
    rw [hX, hsplit, hQ, sum_col_eq col (p + 1), Finset.sum_range_succ, pow_succ]
    ring
  have hdiv : X / 2 ^ p = (bitAt col p).toNat + 2 * (carryAt col (p + 1) + Q) := by
    rw [hdecomp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos p), Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  cases bitAt col p <;> simp

private theorem eq_sum_testBit {x L : ℕ} (hx : x < 2 ^ L) :
    x = ∑ i ∈ Finset.range L, (x.testBit i).toNat * 2 ^ i := by
  induction L generalizing x with
  | zero =>
    have h0 : x = 0 := by rw [pow_zero] at hx; omega
    subst h0; simp
  | succ L ih =>
    have hdiv : x / 2 < 2 ^ L := by rw [pow_succ] at hx; omega
    have hrec := ih hdiv
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range L, (x.testBit (k + 1)).toNat * 2 ^ (k + 1) =
        2 * ∑ k ∈ Finset.range L, ((x / 2).testBit k).toNat * 2 ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.testBit_succ, pow_succ]; ring
    rw [hshift, ← hrec, pow_zero, mul_one, Nat.testBit_zero]
    have hmod : x % 2 < 2 := Nat.mod_lt x (by decide)
    interval_cases h : x % 2 <;> simp <;> omega

private theorem mul_eq_sum_conv {a b L : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    a * b = ∑ r ∈ Finset.range (2 * L),
      (∑ i ∈ Finset.range (r + 1), (a.testBit i && b.testBit (r - i)).toNat) * 2 ^ r := by
  conv_lhs => rw [eq_sum_testBit ha, eq_sum_testBit hb]
  rw [Finset.sum_mul_sum]
  have hzero_a {i : ℕ} (hi : L ≤ i) : a.testBit i = false :=
    Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right (by decide) hi))
  have hzero_b {j : ℕ} (hj : L ≤ j) : b.testBit j = false :=
    Nat.testBit_eq_false_of_lt (hb.trans_le (Nat.pow_le_pow_right (by decide) hj))
  have hinner (r : ℕ) :
      (∑ i ∈ Finset.range (r + 1), (a.testBit i && b.testBit (r - i)).toNat) * 2 ^ r =
      ∑ p ∈ (Finset.range L ×ˢ Finset.range L).filter (fun p => p.1 + p.2 = r),
        ((a.testBit p.1).toNat * 2 ^ p.1) * ((b.testBit p.2).toNat * 2 ^ p.2) := by
    rw [Finset.sum_mul]
    have hterm (i j : ℕ) (hij : i + j = r) :
        (a.testBit i && b.testBit j).toNat * 2 ^ r =
          ((a.testBit i).toNat * 2 ^ i) * ((b.testBit j).toNat * 2 ^ j) := by
      rw [← hij, pow_add]; cases a.testBit i <;> cases b.testBit j <;> simp
    refine (Finset.sum_bij_ne_zero (fun i _ _ => (i, r - i))
      (fun i hi hnz => by
        simp only [Finset.mem_range] at hi
        have hba : a.testBit i = true ∧ b.testBit (r - i) = true := by
          cases ha' : a.testBit i <;> cases hb' : b.testBit (r - i) <;> simp [ha', hb'] at hnz ⊢
        have hiL : i < L := by by_contra hle; rw [hzero_a (not_lt.mp hle)] at hba; cases hba.1
        have hjL : r - i < L := by by_contra hle; rw [hzero_b (not_lt.mp hle)] at hba; cases hba.2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hiL, hjL⟩, by omega⟩)
      (fun _ _ _ _ _ _ h => congrArg Prod.fst h)
      (fun p hp _ => by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact ⟨p.1, Finset.mem_range.mpr (by omega), fun h0 => by
          have : (a.testBit p.1 && b.testBit p.2).toNat * 2 ^ r = 0 := by
            simpa [show r - p.1 = p.2 by omega] using h0
          rw [hterm p.1 p.2 hp.2] at this; exact absurd this (by assumption),
          Prod.ext rfl (by omega)⟩)
      (fun i hi _ => hterm i (r - i) (by simp only [Finset.mem_range] at hi; omega)))
  simp_rw [hinner]
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
    (t := Finset.range (2 * L)) (fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega)]

private theorem matPow_rowSum_le {K : ℕ} {C : Matrix (Fin K) (Fin K) ℕ}
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) :
    ∀ m (u : Fin K), (C ^ m *ᵥ fun _ => 1) u ≤ 2 ^ m
  | 0, u => by simp
  | m + 1, u => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, pow_succ']
    calc (C *ᵥ (C ^ m *ᵥ fun _ => 1)) u
        = ∑ v : Fin K, C u v * (C ^ m *ᵥ fun _ => 1) v := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ v : Fin K, C u v * 2 ^ m :=
          Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (matPow_rowSum_le hrow m v)
      _ = (∑ v : Fin K, C u v) * 2 ^ m := (Finset.sum_mul ..).symm
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_right _ (hrow u)

private theorem matPow_entry_le {K : ℕ} {C : Matrix (Fin K) (Fin K) ℕ}
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) (m : ℕ) (u v : Fin K) :
    (C ^ m) u v ≤ 2 ^ m := by
  have h1 : (C ^ m) u v ≤ ∑ w : Fin K, (C ^ m) u w :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have h2 : ∑ w : Fin K, (C ^ m) u w = (C ^ m *ᵥ fun _ => 1) u := by
    simp [Matrix.mulVec, dotProduct]
  exact h1.trans (h2 ▸ matPow_rowSum_le hrow m u)

/-- Bit-convolution column sum for squaring `C ^ (2 ^ d)` at entry `(i, j)` and bit position `r`. -/
private def bcpCol {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K) (r : ℕ) : ℕ :=
  ∑ k : Fin K, ∑ a ∈ Finset.range (r + 1),
    (((C ^ (2 ^ d)) i k).testBit a && ((C ^ (2 ^ d)) k j).testBit (r - a)).toNat

private theorem bcpCol_le {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K) (r : ℕ) :
    bcpCol C d i j r ≤ K * (r + 1) := by
  unfold bcpCol
  calc ∑ k : Fin K, ∑ a ∈ Finset.range (r + 1),
        (((C ^ (2 ^ d)) i k).testBit a && ((C ^ (2 ^ d)) k j).testBit (r - a)).toNat
      ≤ ∑ _k : Fin K, ∑ _a ∈ Finset.range (r + 1), 1 :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => by
          cases ((C ^ (2 ^ d)) i k).testBit a <;> cases ((C ^ (2 ^ d)) k j).testBit (r - a) <;>
            decide
    _ = K * (r + 1) := by simp

private theorem bitAt_bcpCol_eq {K : ℕ} {C : Matrix (Fin K) (Fin K) ℕ}
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) (d : ℕ) (i j : Fin K) (p : ℕ) :
    bitAt (bcpCol C d i j) p = ((C ^ (2 ^ (d + 1))) i j).testBit p := by
  let L := max (2 ^ d + 1) (p + 1)
  have hL : 2 ^ d + 1 ≤ L := le_max_left _ _
  have hpL : p < 2 * L := by have : p + 1 ≤ L := le_max_right _ _; omega
  have hsq : C ^ (2 ^ (d + 1)) = C ^ (2 ^ d) * C ^ (2 ^ d) := by
    rw [← pow_add, pow_succ, mul_two]
  have hlt (u v : Fin K) : (C ^ (2 ^ d)) u v < 2 ^ L := by
    have h1 := matPow_entry_le hrow (2 ^ d) u v
    have h2 : 2 ^ (2 ^ d) < 2 ^ (2 ^ d + 1) := by
      rw [pow_succ]; have := Nat.two_pow_pos (2 ^ d); omega
    exact (h1.trans_lt h2).trans_le (Nat.pow_le_pow_right (by decide) hL)
  refine bitAt_eq_testBit hpL ?_
  rw [hsq, Matrix.mul_apply]
  have hconv : ∀ k : Fin K, (C ^ (2 ^ d)) i k * (C ^ (2 ^ d)) k j =
      ∑ r ∈ Finset.range (2 * L),
        (∑ a ∈ Finset.range (r + 1),
          (((C ^ (2 ^ d)) i k).testBit a && ((C ^ (2 ^ d)) k j).testBit (r - a)).toNat) * 2 ^ r :=
    fun k => mul_eq_sum_conv (hlt i k) (hlt k j)
  simp_rw [hconv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [bcpCol, Finset.sum_mul]

/-- Outer bit-column sum at position `r` for `Y = (C ^ (2 ^ d) *ᵥ 1) iStart` (`outerPhase = false`)
and `X = (C ^ (2 ^ d) *ᵥ e) iStart` (`outerPhase = true`). -/
private def bcpOuterCol {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (e : Fin K → ℕ)
    (outerPhase : Bool) (d : ℕ) (iStart : Fin K) (r : ℕ) : ℕ :=
  ∑ j : Fin K,
    if outerPhase then (decide (e j % 2 = 1) && ((C ^ (2 ^ d)) iStart j).testBit r).toNat
    else (((C ^ (2 ^ d)) iStart j).testBit r).toNat

private theorem bcpOuterCol_le {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (e : Fin K → ℕ)
    (outerPhase : Bool) (d : ℕ) (iStart : Fin K) (r : ℕ) :
    bcpOuterCol C e outerPhase d iStart r ≤ K := by
  unfold bcpOuterCol
  calc _ ≤ ∑ _j : Fin K, 1 := Finset.sum_le_sum fun j _ => by
        cases outerPhase <;> cases decide (e j % 2 = 1) <;>
          cases ((C ^ (2 ^ d)) iStart j).testBit r <;> decide
    _ = K := by simp

private theorem bitAt_bcpOuterCol_eq {K : ℕ} {C : Matrix (Fin K) (Fin K) ℕ} {e : Fin K → ℕ}
    (hrow : ∀ u : Fin K, ∑ v : Fin K, C u v ≤ 2) (he01 : ∀ j, e j ≤ 1)
    (outerPhase : Bool) (d : ℕ) (iStart : Fin K) (p : ℕ) :
    bitAt (bcpOuterCol C e outerPhase d iStart) p =
      ((C ^ (2 ^ d) *ᵥ (if outerPhase then e else fun _ => 1)) iStart).testBit p := by
  let L := max (2 ^ d + 1) (p + 1)
  have hL : 2 ^ d + 1 ≤ L := le_max_left _ _
  have hpL : p < L := by have : p + 1 ≤ L := le_max_right _ _; omega
  refine bitAt_eq_testBit hpL ?_
  have hlt (j : Fin K) : (C ^ (2 ^ d)) iStart j < 2 ^ L := by
    have h1 := matPow_entry_le hrow (2 ^ d) iStart j
    have h2 : 2 ^ (2 ^ d) < 2 ^ (2 ^ d + 1) := by
      rw [pow_succ]; have := Nat.two_pow_pos (2 ^ d); omega
    exact (h1.trans_lt h2).trans_le (Nat.pow_le_pow_right (by decide) hL)
  simp only [Matrix.mulVec, dotProduct]
  have hterm (j : Fin K) : (C ^ (2 ^ d)) iStart j * (if outerPhase then e else fun _ => 1) j =
      ∑ r ∈ Finset.range L,
        (if outerPhase then (decide (e j % 2 = 1) && ((C ^ (2 ^ d)) iStart j).testBit r).toNat
         else (((C ^ (2 ^ d)) iStart j).testBit r).toNat) * 2 ^ r := by
    cases outerPhase with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      exact eq_sum_testBit (hlt j)
    | true =>
      simp only [↓reduceIte]
      have hj := he01 j
      interval_cases h : e j
      · simp
      · simp only [mul_one, show 1 % 2 = 1 by decide, decide_true, Bool.true_and]
        exact eq_sum_testBit (hlt j)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [bcpOuterCol, Finset.sum_mul]

private theorem eq_two_pow_iff_testBit {Y m : ℕ} (hY : Y ≤ 2 ^ m) :
    Y = 2 ^ m ↔ Y.testBit m = true := by
  constructor
  · rintro rfl; simp
  · intro ht
    have hge : 2 ^ m ≤ Y := by
      by_contra hlt
      rw [Nat.testBit_eq_false_of_lt (not_le.mp hlt)] at ht
      cases ht
    omega

private theorem two_pow_pred_lt_iff_testBit {X m : ℕ} (hm : 1 ≤ m) (hX : X ≤ 2 ^ m) :
    2 ^ (m - 1) < X ↔
      X.testBit m = true ∨ (X.testBit (m - 1) = true ∧ ∃ r < m - 1, X.testBit r = true) := by
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos _
  by_cases htop : X = 2 ^ m
  · subst htop
    simp only [Nat.testBit_two_pow_self, true_or, iff_true]
    omega
  · have hlt : X < 2 ^ m := lt_of_le_of_ne hX htop
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp only [Bool.false_eq_true, false_or]
    have hlo_iff : (∃ r < m - 1, X.testBit r = true) ↔ X % 2 ^ (m - 1) ≠ 0 := by
      constructor
      · rintro ⟨r, hr, htr⟩ h0
        have hbit : (X % 2 ^ (m - 1)).testBit r = X.testBit r := by
          rw [Nat.testBit_mod_two_pow]
          simp [hr]
        rw [h0, Nat.zero_testBit] at hbit
        rw [← hbit] at htr
        cases htr
      · intro hne
        have hltMod : X % 2 ^ (m - 1) < 2 ^ (m - 1) := Nat.mod_lt X hpos
        by_contra hall
        push Not at hall
        have hzero : X % 2 ^ (m - 1) = 0 := by
          rw [eq_sum_testBit hltMod]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrLt : r < m - 1 := Finset.mem_range.mp hr
          have hbit : (X % 2 ^ (m - 1)).testBit r = X.testBit r := by
            rw [Nat.testBit_mod_two_pow]
            simp [hrLt]
          rw [hbit, Bool.eq_false_iff.mpr (hall r hrLt)]
          simp
        exact hne hzero
    rw [hlo_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hdivLt : X / 2 ^ (m - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    have hdm := Nat.div_add_mod X (2 ^ (m - 1))
    constructor
    · intro hgt
      have hdiv1 : X / 2 ^ (m - 1) = 1 := by
        have hpos1 : 1 ≤ X / 2 ^ (m - 1) := Nat.div_pos (by omega) hpos
        omega
      have hrem : X % 2 ^ (m - 1) ≠ 0 := by
        intro h0
        rw [hdiv1, h0, mul_one, add_zero] at hdm
        omega
      exact ⟨by simp [hdiv1], hrem⟩
    · rintro ⟨hmod1, hrem⟩
      have hdiv1 : X / 2 ^ (m - 1) = 1 := by
        rw [Nat.mod_eq_of_lt hdivLt] at hmod1
        exact hmod1
      rw [hdiv1, mul_one] at hdm
      omega

/-! ### Stack frames, extra clean state, and `O(s^2)` encoding length bounds -/

/-- One stack frame of the carry-propagating binary matrix-squaring evaluator. -/
private structure BCPFrame where
  lvl : ℕ
  i : ℕ
  j : ℕ
  p : ℕ
  r : ℕ
  carry : ℕ
  k : ℕ
  a : ℕ
  colSum : ℕ
  stage : Bool

private enc_structure eBCPFrame : BCPFrame where
  lvl : encNat, i : encNat, j : encNat, p : encNat, r : encNat, carry : encNat, k : encNat,
  a : encNat, colSum : encNat, stage : encBool

private def bcpDefaultFrame : BCPFrame :=
  { lvl := 0, i := 0, j := 0, p := 0, r := 0, carry := 0, k := 0, a := 0, colSum := 0,
    stage := false }

/-- Extra clean-tape state for the catalytic BCP solver (`O(s^2)` bits). -/
private structure BCPExtra where
  outerPhase : Bool
  outR : ℕ
  outCarry : ℕ
  outColSum : ℕ
  outJ : ℕ
  seenLo : Bool
  bitHi : Bool
  qryTag : ℕ
  curD : ℕ
  curI : ℕ
  curJ : ℕ
  curP : ℕ
  ret : Bool
  stack : List BCPFrame

private enc_structure eBCPExtra : BCPExtra where
  outerPhase : encBool, outR : encNat, outCarry : encNat, outColSum : encNat, outJ : encNat,
  seenLo : encBool, bitHi : encBool, qryTag : encNat, curD : encNat, curI : encNat,
  curJ : encNat, curP : encNat, ret : encBool, stack : (encList eBCPFrame)

private def bcpInitExtra : BCPExtra :=
  { outerPhase := false, outR := 0, outCarry := 0, outColSum := 0, outJ := 0, seenLo := false,
    bitHi := false, qryTag := 0, curD := 0, curI := 0, curJ := 0, curP := 0, ret := false,
    stack := [] }

/-- Register ceiling on a `BCPFrame`: indices `≤ B`, carry/column sums `≤ B * (B + 1)`. -/
private structure BCPFrame.Bounded (fr : BCPFrame) (B : ℕ) : Prop where
  lvl : fr.lvl ≤ B
  i : fr.i ≤ B
  j : fr.j ≤ B
  p : fr.p ≤ B
  r : fr.r ≤ B
  carry : fr.carry ≤ B * (B + 1)
  k : fr.k ≤ B
  a : fr.a ≤ B
  colSum : fr.colSum ≤ B * (B + 1)

/-- Register and stack-depth bound on `BCPExtra`. -/
private structure BCPExtra.Bounded (ex : BCPExtra) (B Dmax : ℕ) : Prop where
  len : ex.stack.length ≤ Dmax
  mem : ∀ fr ∈ ex.stack, fr.Bounded B
  outR : ex.outR ≤ B
  outCarry : ex.outCarry ≤ B
  outColSum : ex.outColSum ≤ B
  outJ : ex.outJ ≤ B
  qryTag : ex.qryTag ≤ B
  curD : ex.curD ≤ B
  curI : ex.curI ≤ B
  curJ : ex.curJ ≤ B
  curP : ex.curP ≤ B

private theorem bcpInitExtra_bounded (B Dmax : ℕ) : bcpInitExtra.Bounded B Dmax :=
  ⟨Nat.zero_le _, fun _ h => by simp [bcpInitExtra] at h,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

private theorem length_encNat_le_two_mul_of_le_mul_succ {x B : ℕ} (hx : x ≤ B * (B + 1)) :
    (encNat x).length ≤ 2 * (encNat B).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  rcases eq_or_ne B 0 with rfl | hB0
  · have h0 : x = 0 := by rw [zero_mul] at hx; omega
    subst h0; simp
  · refine Nat.size_le.mpr ?_
    have hlt : B < 2 ^ B.size := Nat.lt_size_self B
    have hmul : B * (B + 1) < 2 ^ B.size * 2 ^ B.size :=
      Nat.mul_lt_mul_of_lt_of_le hlt (by omega) (Nat.two_pow_pos _)
    rw [← pow_add, ← two_mul] at hmul
    exact hx.trans_lt hmul

private theorem length_eBCPFrame_le {fr : BCPFrame} {B : ℕ} (hB : fr.Bounded B) :
    (eBCPFrame fr).length ≤ 256 * ((encNat B).length + 1) := by
  rcases hB with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have l1 := length_encNat_mono h1
  have l2 := length_encNat_mono h2
  have l3 := length_encNat_mono h3
  have l4 := length_encNat_mono h4
  have l5 := length_encNat_mono h5
  have l6 := length_encNat_le_two_mul_of_le_mul_succ h6
  have l7 := length_encNat_mono h7
  have l8 := length_encNat_mono h8
  have l9 := length_encNat_le_two_mul_of_le_mul_succ h9
  enc_len [eBCPFrame_apply]

private theorem length_encList_bcpFrame_le {l : List BCPFrame} {B : ℕ}
    (hl : ∀ fr ∈ l, fr.Bounded B) :
    (encList eBCPFrame l).length ≤ l.length * (512 * ((encNat B).length + 1) + 2) + 1 := by
  induction l with
  | nil => simp [encList_nil]
  | cons fr rest ih =>
    have hfr := length_eBCPFrame_le (hl fr (List.mem_cons_self ..))
    have hrest := ih fun x hx => hl x (List.mem_cons_of_mem fr hx)
    simp only [encList_cons, List.length_append, List.length_cons, length_delimit]
    nlinarith

private theorem length_bcpState_le {st : KMPSState} {ex : BCPExtra} {B Dmax : ℕ}
    (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) :
    (encProd eKMPSState eBCPExtra (st, ex)).length ≤
      2048 * (Dmax + 1) * ((encNat B).length + 1) + 1024 := by
  rcases hEx with ⟨hlen, hstk, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hk := length_eKMPSState_le hB
  have hs := length_encList_bcpFrame_le hstk
  have hs' : (encList eBCPFrame ex.stack).length ≤
      Dmax * (512 * ((encNat B).length + 1) + 2) + 1 :=
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)
  have l1 := length_encNat_mono h1
  have l2 := length_encNat_mono h2
  have l3 := length_encNat_mono h3
  have l4 := length_encNat_mono h4
  have l5 := length_encNat_mono h5
  have l6 := length_encNat_mono h6
  have l7 := length_encNat_mono h7
  have l8 := length_encNat_mono h8
  have l9 := length_encNat_mono h9
  have hexLen : (eBCPExtra ex).length ≤
      2 * (encList eBCPFrame ex.stack).length + 256 * ((encNat B).length + 1) + 400 := by
    enc_len [eBCPExtra_apply]
  have hprod : (encProd eKMPSState eBCPExtra (st, ex)).length =
      2 * (eKMPSState st).length + 1 + (eBCPExtra ex).length :=
    length_encProd eKMPSState eBCPExtra (st, ex)
  nlinarith

/-! ### Carry-propagating BCP solver transition (`modes 26..29, 36`) -/

/-- One solver transition of the catalytic BCP evaluator on aligned `modes 26..29, 36`:
- `mode 36`: initialize `BCPExtra` and enter outer loop (`mode 26`).
- `mode 26`: outer carry loop over `outR = 0..lPow`, `outJ = 0..K` in Phase 0 (`Y` stay check)
  and Phase 1 (`X` accept check).
- `mode 28`: `matPowBit curD curI curJ curP` call dispatch (base `curD = 0` queries `C[i, j]` via
  `mode 18` when `curP < 2`; recursive `curD = l + 1` pushes a `BCPFrame` and calls `(l, i, 0, 0)`).
- `mode 27`: receives `st.query.val` from `reaches_ext_queryEntry` (`qryTag = 0` base entry bit,
  `qryTag = 1` outer `e[outJ]` filter).
- `mode 29`: `matPowBit` return handler (updates outer accumulator when `stack = []`, else
  advances `(stage, a, k, r)` or pops the completed frame with `ret := bit`). -/
private def bcpSolveStep (x : StepInput (KMPSState × BCPExtra)) :
    StepAction (KMPSState × BCPExtra) :=
  let st := x.state.1
  let ex := x.state.2
  let K := st.params.kThr
  let L := st.params.lPow
  let go (st' : KMPSState) (ex' : BCPExtra) : StepAction (KMPSState × BCPExtra) :=
    .cont (st', ex') .stay false .stay
  if st.head.mode = 36 then
    go { st with head := { st.head with mode := 26 } } bcpInitExtra
  else if st.head.mode = 26 then
    if ex.outJ < K then
      if !ex.outerPhase then
        go { st with head := { st.head with mode := 28 } }
          { ex with
            stack := [], curD := st.params.dPow, curI := st.stream.iStart, curJ := ex.outJ,
            curP := ex.outR, ret := false }
      else
        go { st with
          head := { st.head with mode := 18 },
          query := { st.query with u := ex.outJ, v := K } } { ex with qryTag := 1 }
    else
      let tot := ex.outCarry + ex.outColSum
      let bit := decide (tot % 2 = 1)
      if ex.outR < L then
        let seen' := ex.seenLo || (decide (ex.outR + 1 < L) && bit)
        let hi' := if ex.outR + 1 = L then bit else ex.bitHi
        go st { ex with
          outR := ex.outR + 1, outCarry := tot / 2, outColSum := 0, outJ := 0,
          seenLo := seen', bitHi := hi' }
      else if !ex.outerPhase then
        if bit then
          go st { ex with
            outerPhase := true, outR := 0, outCarry := 0, outColSum := 0, outJ := 0,
            seenLo := false, bitHi := false }
        else
          go { st with
            head := { st.head with mode := 51 },
            comp := { st.comp with ans := false },
            stream := { st.stream with tBit := false } } bcpInitExtra
      else
        go { st with
          head := { st.head with mode := 51 },
          comp := { st.comp with ans := bit || (ex.bitHi && ex.seenLo) },
          stream := { st.stream with tBit := true } } bcpInitExtra
  else if st.head.mode = 27 then
    if ex.qryTag = 0 then
      let b := if ex.curP = 0 then decide (st.query.val % 2 = 1) else decide (st.query.val / 2 = 1)
      go { st with head := { st.head with mode := 29 } } { ex with ret := b }
    else
      if st.query.val % 2 = 1 then
        go { st with head := { st.head with mode := 28 } }
          { ex with
            stack := [], curD := st.params.dPow, curI := st.stream.iStart, curJ := ex.outJ,
            curP := ex.outR, ret := false }
      else
        go { st with head := { st.head with mode := 26 } } { ex with outJ := ex.outJ + 1 }
  else if st.head.mode = 28 then
    if ex.curD = 0 then
      if ex.curP < 2 then
        go { st with
          head := { st.head with mode := 18 },
          query := { st.query with u := ex.curI, v := ex.curJ } } { ex with qryTag := 0 }
      else
        go { st with head := { st.head with mode := 29 } } { ex with ret := false }
    else
      let l := ex.curD - 1
      let fr : BCPFrame :=
        { lvl := l, i := ex.curI, j := ex.curJ, p := ex.curP, r := 0, carry := 0, k := 0, a := 0,
          colSum := 0, stage := false }
      go st { ex with stack := fr :: ex.stack, curD := l, curJ := 0, curP := 0 }
  else
    if ex.stack.isEmpty then
      go { st with head := { st.head with mode := 26 } }
        { ex with outColSum := ex.outColSum + ex.ret.toNat, outJ := ex.outJ + 1 }
    else
      let fr := ex.stack.headD bcpDefaultFrame
      let rest := ex.stack.tail
      if !fr.stage && ex.ret then
        go { st with head := { st.head with mode := 28 } }
          { ex with
            stack := { fr with stage := true } :: rest,
            curD := fr.lvl, curI := fr.k, curJ := fr.j, curP := fr.r - fr.a }
      else
        let cs' := fr.colSum + (if fr.stage && ex.ret then 1 else 0)
        if fr.a < fr.r then
          go { st with head := { st.head with mode := 28 } }
            { ex with
              stack := { fr with a := fr.a + 1, colSum := cs', stage := false } :: rest,
              curD := fr.lvl, curI := fr.i, curJ := fr.k, curP := fr.a + 1 }
        else if fr.k + 1 < K then
          go { st with head := { st.head with mode := 28 } }
            { ex with
              stack := { fr with k := fr.k + 1, a := 0, colSum := cs', stage := false } :: rest,
              curD := fr.lvl, curI := fr.i, curJ := fr.k + 1, curP := 0 }
        else
          let tot := fr.carry + cs'
          let bit := decide (tot % 2 = 1)
          if fr.r < fr.p then
            go { st with head := { st.head with mode := 28 } }
              { ex with
                stack := { fr with
                  r := fr.r + 1, carry := tot / 2, k := 0, a := 0,
                  colSum := 0, stage := false } :: rest,
                curD := fr.lvl, curI := fr.i, curJ := 0, curP := 0 }
          else
            go st { ex with stack := rest, ret := bit }

private theorem bcpSolveStep_inSpace :
    ComputableInSpaceWithOutput bcpSolveStep
      (encStepInput (encProd eKMPSState eBCPExtra))
      (encStepAction (encProd eKMPSState eBCPExtra))
      fun x => (encStepInput (encProd eKMPSState eBCPExtra) x).length := by
  have h1 := computableInSpace_kmpsExt_fst eBCPExtra
  have h2 := computableInSpace_kmpsExt_snd eBCPExtra
  have hcont := @computableInSpace_kmpsExt_cont _ eBCPExtra
  space [bcpSolveStep, bcpInitExtra, bcpDefaultFrame]

/-! ### Reachability proofs for `bcpSolveStep` -/

/-- Shared context for BCP solver proofs on a fixed small tree at candidate window `s'`. -/
private structure BCPCtx {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w cat : List Bool) (s' c B L Dmax cTot : ℕ) (p : KMPSParams) (actOff : ℕ) : Prop where
  hlenCat : cat.length = cTot
  hp : KMPSCoreParamsOk M eS w s' c p B
  hsmall : ((ptmForest M eS w s' c).treeFinset (catSlice cat actOff c)).card < p.kThr
  hoffB : actOff + c ≤ B
  hoffC : actOff + c ≤ cTot
  hDmax : p.dPow ≤ Dmax
  hlPow_eq : p.lPow = 2 ^ p.dPow
  hlPow_le_B : p.lPow ≤ B
  hL : 2048 * (Dmax + 1) * ((encNat B).length + 1) + 1024 ≤ L

private theorem BCPCtx.enc_le {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    {st : KMPSState} {ex : BCPExtra} (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) :
    (encProd eKMPSState eBCPExtra (st, ex)).length ≤ L :=
  (length_bcpState_le hB hEx).trans ctx.hL

private theorem bcp_step {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    {st : KMPSState} (st' : KMPSState) {ex : BCPExtra} (ex' : BCPExtra)
    {hin : st.head.inPos < w.length + 2}
    (hsol : isKMPSExtSolverMode st = true)
    (hstep : bcpSolveStep ⟨(st, ex), inputSymAt w ⟨st.head.inPos, hin⟩,
      catalyticTape cat (st.head.catPos : ℤ)⟩ = .cont (st', ex') .stay false .stay)
    (hB : st.Bounded B) (hEx : ex.Bounded B Dmax) (hcp : st.head.catPos ≤ cTot)
    (hinEq : st'.head.inPos = st.head.inPos := by rfl)
    (hcatEq : st'.head.catPos = st.head.catPos := by rfl) :
    KMPSExtReaches eBCPExtra
      (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
      w L cTot (extCfg w st ex hin cat) (extCfg w st' ex' (hinEq ▸ hin) cat) :=
  KMPSExtReaches.singleSolver hsol hstep (ctx.enc_le hB hEx) hcp hinEq hcatEq

private theorem BCPExtra.Bounded.pushFrame {ex : BCPExtra} {B Dmax : ℕ}
    (hEx : ex.Bounded B Dmax) {fr : BCPFrame} {rest : List BCPFrame}
    (hlen : rest.length + 1 ≤ Dmax) (hfr : fr.Bounded B) (hrest : ∀ f ∈ rest, f.Bounded B)
    {cd ci cj cp : ℕ} (hcd : cd ≤ B) (hci : ci ≤ B) (hcj : cj ≤ B) (hcp : cp ≤ B) :
    ({ ex with stack := fr :: rest, curD := cd, curI := ci, curJ := cj, curP := cp } :
      BCPExtra).Bounded B Dmax :=
  { hEx with
    len := by simpa using hlen
    mem := fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hm
      · exact hfr
      · exact hrest f hm
    curD := hcd, curI := hci, curJ := hcj, curP := hcp }

private theorem ptmTreeAcceptVec_le_one {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s' c : ℕ) (τFn : Fin c → Bool) (K : ℕ) (j : Fin K) :
    ptmTreeAcceptVec M eS w s' c τFn K j ≤ 1 := by
  dsimp only [ptmTreeAcceptVec, ptmTreeMatrix]
  simp only [Matrix.of_apply, Fin.val_castSucc, j.isLt, ↓reduceIte, Fin.val_last, lt_irrefl]
  cases rankVertex (ptmForest M eS w s' c) τFn j.val with
  | none => exact Nat.zero_le 1
  | some x =>
    dsimp only
    cases x.1 with
    | none => exact Nat.zero_le 1
    | some _ => dsimp only; split_ifs <;> decide

/-- Single product-bit summand `(((C^(2^d)) i k).testBit a && ((C^(2^d)) k j).testBit (r - a))`. -/
private def bcpBitProd {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (k : Fin K) (a : ℕ) : ℕ :=
  (((C ^ (2 ^ d)) i k).testBit a && ((C ^ (2 ^ d)) k j).testBit (r - a)).toNat

/-- Partial column sum inside `bcpCol C d i j r` strictly before `(kIdx, aIdx)`. -/
private def bcpColPart {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) (aIdx : ℕ) : ℕ :=
  (∑ k' : Fin K,
      if k'.val < kIdx.val then ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a' else 0) +
    ∑ a' ∈ Finset.range aIdx, bcpBitProd C d i j r kIdx a'

private theorem bcpColPart_succ_a {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) (aIdx : ℕ) :
    bcpColPart C d i j r kIdx (aIdx + 1) =
      bcpColPart C d i j r kIdx aIdx + bcpBitProd C d i j r kIdx aIdx := by
  simp [bcpColPart, Finset.sum_range_succ, add_assoc]

private theorem bcpColPart_succ_k {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) (hk1 : kIdx.val + 1 < K) :
    bcpColPart C d i j r ⟨kIdx.val + 1, hk1⟩ 0 =
      bcpColPart C d i j r kIdx r + bcpBitProd C d i j r kIdx r := by
  simp only [bcpColPart, Finset.range_zero, Finset.sum_empty, add_zero, add_assoc,
    ← Finset.sum_range_succ]
  have hsplit : ∀ k' : Fin K,
      (if k'.val < kIdx.val + 1 then ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a'
       else 0) =
      (if k'.val < kIdx.val then ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a' else 0) +
      (if k' = kIdx then ∑ a' ∈ Finset.range (r + 1), bcpBitProd C d i j r k' a' else 0) := by
    intro k'
    by_cases hlt : k'.val < kIdx.val
    · have hne : k' ≠ kIdx := fun h => by subst h; omega
      simp [hlt, show k'.val < kIdx.val + 1 by omega, hne]
    · by_cases heq : k' = kIdx
      · subst heq; simp
      · have hge : ¬ k'.val < kIdx.val + 1 := by
          have : k'.val ≠ kIdx.val := fun h => heq (Fin.ext h)
          omega
        simp [hlt, heq, hge]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem bcpColPart_last {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) (hlast : kIdx.val + 1 = K) :
    bcpColPart C d i j r kIdx r + bcpBitProd C d i j r kIdx r = bcpCol C d i j r := by
  simp only [bcpColPart, bcpCol, bcpBitProd, add_assoc, ← Finset.sum_range_succ]
  have hsplit : ∀ k' : Fin K,
      (∑ a' ∈ Finset.range (r + 1),
        (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat) =
      (if k'.val < kIdx.val then ∑ a' ∈ Finset.range (r + 1),
        (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat else 0) +
      (if k' = kIdx then ∑ a' ∈ Finset.range (r + 1),
        (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat
       else 0) := by
    intro k'
    by_cases hlt : k'.val < kIdx.val
    · have hne : k' ≠ kIdx := fun h => by subst h; omega
      simp [hlt, hne]
    · have heq : k' = kIdx := Fin.ext (by omega)
      subst heq; simp
  conv_rhs => arg 2; ext k'; rw [hsplit k']
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

private theorem bcpColPart_le {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (d : ℕ) (i j : Fin K)
    (r : ℕ) (kIdx : Fin K) {aIdx : ℕ} (ha : aIdx ≤ r) :
    bcpColPart C d i j r kIdx aIdx + bcpBitProd C d i j r kIdx aIdx ≤ bcpCol C d i j r := by
  simp only [bcpColPart, bcpCol, bcpBitProd, add_assoc, ← Finset.sum_range_succ]
  have hsubA : ∑ a' ∈ Finset.range (aIdx + 1),
      (((C ^ (2 ^ d)) i kIdx).testBit a' && ((C ^ (2 ^ d)) kIdx j).testBit (r - a')).toNat ≤
      ∑ a' ∈ Finset.range (r + 1),
      (((C ^ (2 ^ d)) i kIdx).testBit a' && ((C ^ (2 ^ d)) kIdx j).testBit (r - a')).toNat :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hsum : (∑ k' : Fin K, if k'.val < kIdx.val then ∑ a' ∈ Finset.range (r + 1),
        (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat else 0) +
      ∑ a' ∈ Finset.range (r + 1),
        (((C ^ (2 ^ d)) i kIdx).testBit a' && ((C ^ (2 ^ d)) kIdx j).testBit (r - a')).toNat ≤
      ∑ k' : Fin K, ∑ a' ∈ Finset.range (r + 1),
        (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat := by
    have hite : ∀ k' : Fin K,
        (if k'.val < kIdx.val then ∑ a' ∈ Finset.range (r + 1),
          (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat else 0) +
        (if k' = kIdx then ∑ a' ∈ Finset.range (r + 1),
          (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat
         else 0) ≤
        ∑ a' ∈ Finset.range (r + 1),
          (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat := by
      intro k'
      by_cases hlt : k'.val < kIdx.val
      · have hne : k' ≠ kIdx := fun h => by subst h; omega
        simp [hlt, hne]
      · by_cases heq : k' = kIdx
        · subst heq; simp
        · simp [hlt, heq]
    calc _ = ∑ k' : Fin K,
          ((if k'.val < kIdx.val then ∑ a' ∈ Finset.range (r + 1),
              (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat
            else 0) +
           (if k' = kIdx then ∑ a' ∈ Finset.range (r + 1),
              (((C ^ (2 ^ d)) i k').testBit a' && ((C ^ (2 ^ d)) k' j).testBit (r - a')).toNat
            else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      _ ≤ _ := Finset.sum_le_sum fun k' _ => hite k'
  omega

/-- Preservation of all seven outer-loop registers across a recursive `matPowBit` call. -/
private structure BCPOuterEq (ex1 ex2 : BCPExtra) : Prop where
  outerPhase : ex1.outerPhase = ex2.outerPhase
  outR : ex1.outR = ex2.outR
  outCarry : ex1.outCarry = ex2.outCarry
  outColSum : ex1.outColSum = ex2.outColSum
  outJ : ex1.outJ = ex2.outJ
  seenLo : ex1.seenLo = ex2.seenLo
  bitHi : ex1.bitHi = ex2.bitHi

private theorem BCPOuterEq.trans {a b c : BCPExtra} (h1 : BCPOuterEq a b) (h2 : BCPOuterEq b c) :
    BCPOuterEq a c :=
  ⟨h1.outerPhase.trans h2.outerPhase, h1.outR.trans h2.outR, h1.outCarry.trans h2.outCarry,
    h1.outColSum.trans h2.outColSum, h1.outJ.trans h2.outJ, h1.seenLo.trans h2.seenLo,
    h1.bitHi.trans h2.bitHi⟩

/-- Recursive evaluator specification at squaring depth `d`: from aligned `mode 28`, reaches aligned
`mode 29` with `exOut.ret = ((C ^ (2 ^ d)) i j).testBit bitP`, restoring `stack` and outer state. -/
private def BCPEvalSpec {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (_ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) (d : ℕ) : Prop :=
  ∀ (i j : Fin p.kThr) (bitP : ℕ) (st : KMPSState) (ex : BCPExtra)
    (hin : st.head.inPos < w.length + 2),
    d + ex.stack.length ≤ Dmax → bitP ≤ p.lPow → st.params = p → st.comp.actOff = actOff →
    st.head.mode = 28 → st.head.inPos = st.head.tgtIn → st.head.catPos = st.head.tgtCat →
    st.head.catPos ≤ cTot → st.Bounded B → ex.Bounded B Dmax →
    ex.curD = d → ex.curI = i.val → ex.curJ = j.val → ex.curP = bitP →
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
      (exOut : BCPExtra),
      cat' ≤ cTot ∧ BCPOuterEq exOut ex ∧ exOut.stack = ex.stack ∧
      exOut.ret = ((ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr ^ (2 ^ d)) i j).testBit
        bitP ∧
      exOut.Bounded B Dmax ∧
      KMPSExtReaches eBCPExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
        w L cTot (extCfg w st ex hin cat)
        (extCfg w (st.atMode 29 in' cat' q' tr') exOut hin' cat) ∧
      (st.atMode 29 in' cat' q' tr').Bounded B

private theorem bcpEval_zero {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) :
    BCPEvalSpec ctx 0 := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hrow := ptmTreeSub_rowSum_le_two M eS w s' c (catSlice cat actOff c) p.kThr
  intro i j bitP st ex hin _ _ hp hoff hm hi hc hcp hB hEx hcd hci hcj hcpE
  have hsol28 : isKMPSExtSolverMode st = true := by simp [isKMPSExtSolverMode, hi, hc, hm]
  have hC_le2 : C i j ≤ 2 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hrow i)
  by_cases hlt2 : bitP < 2
  · let st18 : KMPSState :=
      { st with
        head := { st.head with mode := 18 }, query := { st.query with u := i.val, v := j.val } }
    let ex18 : BCPExtra := { ex with qryTag := 0 }
    have hEx18 : ex18.Bounded B Dmax := { hEx with qryTag := Nat.zero_le _ }
    obtain ⟨_, _, hq3, hq4, hq5, hq6⟩ := hB.query_le
    have hB18 : st18.Bounded B :=
      (hB.with_head_mode (by omega)).with_query (i.isLt.le.trans hKB) (j.isLt.le.trans hKB)
        hq3 hq4 hq5 hq6
    have hr1 := bcp_step ctx st18 ex18 (hin := hin) hsol28
      (by simp [bcpSolveStep, hm, hcd, hlt2, hci, hcj, hcpE, st18, ex18]) hB hEx hcp
    obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQ, hB27⟩ :=
      reaches_ext_querySub (D_c := kmpsGenCatFactor k (Fintype.card State))
        (initEx := bcpInitExtra) (encEx := eBCPExtra) (solveStep := bcpSolveStep)
        st18 ex18 i j ctx.hlenCat ctx.hp hp hoff rfl rfl rfl ctx.hsmall ctx.hoffB ctx.hoffC
        hB18 (fun _ hB' => ctx.enc_le hB' hEx18) hin (hi ▸ hin) hcp (hc ▸ hcp)
    let st27 := st18.atMode 27 in27 cat27 q27 tr27
    let bBit := if bitP = 0 then decide (q27.val % 2 = 1) else decide (q27.val / 2 = 1)
    let ex29 : BCPExtra := { ex18 with ret := bBit }
    have hbitEq : bBit = ((C ^ 1) i j).testBit bitP := by
      rw [pow_one]; dsimp only [bBit]; rw [hval27]
      change (if bitP = 0 then decide (C i j % 2 = 1) else decide (C i j / 2 = 1)) =
        (C i j).testBit bitP
      interval_cases bitP <;> interval_cases h : C i j <;> decide
    have hr2 := bcp_step ctx (st := st27) (st.atMode 29 in27 cat27 q27 tr27) (ex := ex18) ex29
      (hin := hin27) (by simp [isKMPSExtSolverMode, st27])
      (by simp [bcpSolveStep, st27, st18, ex18, ex29, hcpE, bBit, KMPSState.atMode])
      hB27 hEx18 hcat27
    exact ⟨in27, cat27, q27, tr27, hin27, ex29, hcat27, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      by simpa [ex29] using hbitEq, { hEx18 with }, (hr1.trans hrQ).trans hr2,
      by simpa [KMPSState.atMode, st27, st18] using hB27.with_head_mode (by omega)⟩
  · let ex29 : BCPExtra := { ex with ret := false }
    have hfalse : false = ((C ^ 1) i j).testBit bitP := by
      rw [pow_one, Nat.testBit_eq_false_of_lt]
      have h4 : 4 ≤ 2 ^ bitP := (show 4 ≤ 2 ^ 2 by decide).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hr1 := bcp_step ctx (st.atMode 29 st.head.inPos st.head.catPos st.query st.tour) ex29
      (hin := hin) hsol28
      (by rw [st.with_head_same 29 hi hc]; simp [bcpSolveStep, hm, hcd, hlt2, hcpE, ex29])
      hB hEx hcp
    exact ⟨st.head.inPos, st.head.catPos, st.query, st.tour, hin, ex29, hcp,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, by simpa [ex29] using hfalse, { hEx with }, hr1,
      by rw [st.with_head_same 29 hi hc]; exact hB.with_head_mode (by omega)⟩

/-- Evaluate one product-bit pair `(kIdx, aIdx)` inside frame `fr` (`stage = false`),
short-circuiting when the first bit is `false` and otherwise querying the second bit with
`stage = true`. -/
private theorem bcpEval_pair {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) {d : ℕ} (ih : BCPEvalSpec ctx d)
    (i j kIdx : Fin p.kThr) {r aIdx : ℕ} (har : aIdx ≤ r) (hrL : r ≤ p.lPow)
    {fr : BCPFrame} {rest : List BCPFrame}
    (hfr_lvl : fr.lvl = d) (hfr_j : fr.j = j.val) (hfr_r : fr.r = r)
    (hfr_k : fr.k = kIdx.val) (hfr_a : fr.a = aIdx) (hfr_st : fr.stage = false)
    (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2)
    (hdep : d + rest.length + 1 ≤ Dmax) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    (hm : st.head.mode = 28) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B)
    (hEx : ex.Bounded B Dmax) (hstk : ex.stack = fr :: rest)
    (hcd : ex.curD = d) (hci : ex.curI = i.val) (hcj : ex.curJ = kIdx.val) (hcpE : ex.curP = aIdx) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
      (ex' : BCPExtra) (stF retF : Bool),
      cat' ≤ cTot ∧ BCPOuterEq ex' ex ∧ ex'.stack = { fr with stage := stF } :: rest ∧
      ex'.ret = retF ∧ ¬ (!stF && retF) ∧
      (if stF && retF then 1 else 0) = bcpBitProd C d i j r kIdx aIdx ∧
      ex'.Bounded B Dmax ∧
      KMPSExtReaches eBCPExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
        w L cTot (extCfg w st ex hin cat)
        (extCfg w (st.atMode 29 in' cat' q' tr') ex' hin' cat) ∧
      (st.atMode 29 in' cat' q' tr').Bounded B := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  obtain ⟨inA, catA, qA, trA, hinA, exA, hcatA, hoA, hstkA, hretA, hExA, hrA, hBA⟩ :=
    ih i kIdx aIdx st ex hin (by rw [hstk]; simp; omega) (by omega) hp hoff hm hi hc hcp hB hEx
      hcd hci hcj hcpE
  let stA := st.atMode 29 inA catA qA trA
  cases hbitA : ((C ^ (2 ^ d)) i kIdx).testBit aIdx with
  | false =>
    rw [hbitA] at hretA
    have hfrEq : { fr with stage := false } = fr := by
      cases fr; dsimp only at hfr_st; subst hfr_st; rfl
    exact ⟨inA, catA, qA, trA, hinA, exA, false, false, hcatA, hoA, by rw [hfrEq, hstkA, hstk],
      hretA, by decide, by simp [bcpBitProd, C, hbitA], hExA, hrA, hBA⟩
  | true =>
    rw [hbitA] at hretA
    let stB0 := stA.atMode 28 inA catA qA trA
    let exB0 : BCPExtra :=
      { exA with
        stack := { fr with stage := true } :: rest,
        curD := d, curI := kIdx.val, curJ := j.val, curP := r - aIdx }
    have hfrB : fr.Bounded B := hEx.mem fr (hstk ▸ List.mem_cons_self ..)
    have hrestB : ∀ f ∈ rest, f.Bounded B := fun f hf =>
      hEx.mem f (hstk ▸ List.mem_cons_of_mem fr hf)
    have hExB0 : exB0.Bounded B Dmax :=
      hExA.pushFrame (fr := { fr with stage := true }) (by omega)
        ⟨hfrB.lvl, hfrB.i, hfrB.j, hfrB.p, hfrB.r, hfrB.carry, hfrB.k, hfrB.a, hfrB.colSum⟩ hrestB
        (hfr_lvl ▸ hfrB.lvl) (kIdx.isLt.le.trans hKB) (j.isLt.le.trans hKB)
        ((Nat.sub_le r aIdx).trans (hrL.trans ctx.hlPow_le_B))
    have hrToB := bcp_step ctx (st := stA) stB0 (ex := exA) exB0 (hin := hinA)
      (by simp [isKMPSExtSolverMode, stA])
      (by simp [bcpSolveStep, stA, stB0, exB0, hstkA, hstk, hretA, hfr_lvl, hfr_j, hfr_r, hfr_k,
        hfr_a, hfr_st, KMPSState.atMode]) hBA hExA hcatA
    obtain ⟨inB, catB, qB, trB, hinB, exB, hcatB, hoB, hstkB, hretB, hExB, hrB, hBB⟩ :=
      ih kIdx j (r - aIdx) stB0 exB0 hinA (by simp [exB0]; omega) (by omega)
        (by simpa [stB0, stA] using hp) (by simpa [stB0, stA] using hoff) rfl rfl rfl hcatA
        (by simpa [stB0, stA, KMPSState.atMode] using hBA.with_head_mode (by omega)) hExB0 rfl rfl
        rfl rfl
    exact ⟨inB, catB, qB, trB, hinB, exB, true, ((C ^ (2 ^ d)) kIdx j).testBit (r - aIdx), hcatB,
      (hoB.trans (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BCPOuterEq exB0 exA)).trans hoA,
      by simpa [exB0] using hstkB, hretB, by simp,
      by
        dsimp only [bcpBitProd, C]; rw [hbitA]
        cases ((ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr ^ 2 ^ d) kIdx j).testBit
          (r - aIdx) <;> rfl,
      hExB, (hrA.trans hrToB).trans (by simpa [stB0, stA, KMPSState.atMode] using hrB),
      by simpa [stB0, stA, KMPSState.atMode] using hBB⟩

/-- Run the inner `a = aIdx..r` loop for fixed `(r, kIdx)`, stopping at aligned `mode 29` right
after evaluating `(kIdx, r)`. -/
private theorem bcpEval_aLoop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) {d : ℕ} (ih : BCPEvalSpec ctx d)
    (i j kIdx : Fin p.kThr) {r : ℕ} (hrL : r ≤ p.lPow)
    {frBase : BCPFrame} {rest : List BCPFrame}
    (hfr_lvl : frBase.lvl = d) (hfr_i : frBase.i = i.val) (hfr_j : frBase.j = j.val)
    (hfr_r : frBase.r = r) (hfr_k : frBase.k = kIdx.val)
    (hdep : d + rest.length + 1 ≤ Dmax) (hrestB : ∀ f ∈ rest, f.Bounded B) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    ∀ (remA aIdx : ℕ), aIdx + remA = r →
      ∀ (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2),
        st.params = p → st.comp.actOff = actOff → st.head.mode = 28 →
        st.head.inPos = st.head.tgtIn → st.head.catPos = st.head.tgtCat →
        st.head.catPos ≤ cTot → st.Bounded B → ex.Bounded B Dmax →
        ex.stack = { frBase with
          a := aIdx, colSum := bcpColPart C d i j r kIdx aIdx, stage := false } :: rest →
        ex.curD = d → ex.curI = i.val → ex.curJ = kIdx.val → ex.curP = aIdx →
        ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
          (ex' : BCPExtra) (stF retF : Bool),
          cat' ≤ cTot ∧ BCPOuterEq ex' ex ∧
          ex'.stack = { frBase with
            a := r, colSum := bcpColPart C d i j r kIdx r, stage := stF } :: rest ∧
          ex'.ret = retF ∧ ¬ (!stF && retF) ∧
          bcpColPart C d i j r kIdx r + (if stF && retF then 1 else 0) =
            bcpColPart C d i j r kIdx r + bcpBitProd C d i j r kIdx r ∧
          ex'.Bounded B Dmax ∧
          KMPSExtReaches eBCPExtra
            (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
              bcpInitExtra bcpSolveStep)
            w L cTot (extCfg w st ex hin cat)
            (extCfg w (st.atMode 29 in' cat' q' tr') ex' hin' cat) ∧
          (st.atMode 29 in' cat' q' tr').Bounded B := by
  intro C
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hcolB : bcpCol C d i j r ≤ B * (B + 1) :=
    (bcpCol_le C d i j r).trans (Nat.mul_le_mul hKB (by have := ctx.hlPow_le_B; omega))
  intro remA
  induction remA with
  | zero =>
    intro aIdx haEq st ex hin hp hoff hm hi hc hcp hB hEx hstk hcd hci hcj hcpE
    obtain rfl : r = aIdx := by omega
    obtain ⟨in', cat', q', tr', hin', ex', stF, retF, hcat', ho', hstk', hret', hnotB, hbit,
      hEx', hr', hB'⟩ :=
      bcpEval_pair ctx ih i j kIdx le_rfl hrL
        (fr := { frBase with a := r, colSum := bcpColPart C d i j r kIdx r, stage := false })
        hfr_lvl hfr_j hfr_r hfr_k rfl rfl st ex hin hdep hp hoff hm hi hc hcp hB hEx hstk hcd hci
        hcj hcpE
    exact ⟨in', cat', q', tr', hin', ex', stF, retF, hcat', ho', hstk', hret', hnotB,
      congrArg (bcpColPart C d i j r kIdx r + ·) hbit, hEx', hr', hB'⟩
  | succ remA ihA =>
    intro aIdx haEq st ex hin hp hoff hm hi hc hcp hB hEx hstk hcd hci hcj hcpE
    have haLt : aIdx < r := by omega
    obtain ⟨in1, cat1, q1, tr1, hin1, ex1, stF, retF, hcat1, ho1, hstk1, hret1, hnotB, hbit,
      hEx1, hr1, hB1⟩ :=
      bcpEval_pair ctx ih i j kIdx haLt.le hrL
        (fr := { frBase with a := aIdx, colSum := bcpColPart C d i j r kIdx aIdx, stage := false })
        hfr_lvl hfr_j hfr_r hfr_k rfl rfl st ex hin hdep hp hoff hm hi hc hcp hB hEx hstk hcd hci
        hcj hcpE
    let st1 := st.atMode 29 in1 cat1 q1 tr1
    let frCur : BCPFrame :=
      { frBase with a := aIdx, colSum := bcpColPart C d i j r kIdx aIdx, stage := false }
    let frN : BCPFrame :=
      { frBase with a := aIdx + 1, colSum := bcpColPart C d i j r kIdx (aIdx + 1), stage := false }
    let stN := st1.atMode 28 in1 cat1 q1 tr1
    let exN : BCPExtra :=
      { ex1 with
        stack := frN :: rest, curD := d, curI := i.val, curJ := kIdx.val, curP := aIdx + 1 }
    have hfrB : frCur.Bounded B := hEx.mem frCur (hstk ▸ List.mem_cons_self ..)
    have hfrNB : frN.Bounded B :=
      { hfrB with
        a := (by omega : aIdx + 1 ≤ r).trans (hrL.trans ctx.hlPow_le_B),
        colSum := by
          dsimp only [frN]; rw [bcpColPart_succ_a]
          exact (bcpColPart_le C d i j r kIdx haLt.le).trans hcolB }
    have hExN : exN.Bounded B Dmax :=
      hEx1.pushFrame (by omega) hfrNB hrestB (hfr_lvl ▸ hfrB.lvl) (i.isLt.le.trans hKB)
        (kIdx.isLt.le.trans hKB) ((by omega : aIdx + 1 ≤ r).trans (hrL.trans ctx.hlPow_le_B))
    have hcsEq : bcpColPart C d i j r kIdx aIdx + (if stF && retF then 1 else 0) =
        bcpColPart C d i j r kIdx (aIdx + 1) := by
      rw [hbit, ← bcpColPart_succ_a]
    have hrStep := bcp_step ctx (st := st1) stN (ex := ex1) exN (hin := hin1)
      (by simp [isKMPSExtSolverMode, st1])
      (by
        simp [bcpSolveStep, st1, stN, exN, hstk1, hret1, hnotB, hfr_lvl, hfr_i, hfr_r, hfr_k,
          haLt, frN, KMPSState.atMode]
        simpa using hcsEq) hB1 hEx1 hcat1
    obtain ⟨in', cat', q', tr', hin', ex', stF', retF', hcat', ho', hstk', hret', hnotB', hsum',
      hEx', hr2, hB'⟩ :=
      ihA (aIdx + 1) (by omega) stN exN hin1 (by simpa [stN, st1] using hp)
        (by simpa [stN, st1] using hoff) rfl rfl rfl hcat1
        (by simpa [stN, st1, KMPSState.atMode] using hB1.with_head_mode (by omega)) hExN rfl rfl
        rfl rfl rfl
    exact ⟨in', cat', q', tr', hin', ex', stF', retF', hcat',
      (ho'.trans (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BCPOuterEq exN ex1)).trans ho1, hstk',
      hret', hnotB', hsum', hEx',
      (hr1.trans hrStep).trans (by simpa [stN, st1, KMPSState.atMode] using hr2),
      by simpa [stN, st1, KMPSState.atMode] using hB'⟩

/-- Run the `k = kIdx..K-1` loop for fixed bit column `r`, stopping at aligned `mode 29` right
after evaluating `(K - 1, r)` with total column sum `bcpCol C d i j r`. -/
private theorem bcpEval_kLoop {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) {d : ℕ} (ih : BCPEvalSpec ctx d)
    (i j : Fin p.kThr) {r : ℕ} (hrL : r ≤ p.lPow)
    {frBase : BCPFrame} {rest : List BCPFrame}
    (hfr_lvl : frBase.lvl = d) (hfr_i : frBase.i = i.val) (hfr_j : frBase.j = j.val)
    (hfr_r : frBase.r = r) (hdep : d + rest.length + 1 ≤ Dmax)
    (hrestB : ∀ f ∈ rest, f.Bounded B) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    ∀ (remK : ℕ) (kIdx : Fin p.kThr), kIdx.val + 1 + remK = p.kThr →
      ∀ (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2),
        st.params = p → st.comp.actOff = actOff → st.head.mode = 28 →
        st.head.inPos = st.head.tgtIn → st.head.catPos = st.head.tgtCat →
        st.head.catPos ≤ cTot → st.Bounded B → ex.Bounded B Dmax →
        ex.stack = { frBase with
          k := kIdx.val, a := 0, colSum := bcpColPart C d i j r kIdx 0, stage := false } :: rest →
        ex.curD = d → ex.curI = i.val → ex.curJ = kIdx.val → ex.curP = 0 →
        ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
          (ex' : BCPExtra) (stF retF : Bool) (kLast : Fin p.kThr),
          cat' ≤ cTot ∧ BCPOuterEq ex' ex ∧ kLast.val + 1 = p.kThr ∧
          ex'.stack = { frBase with
            k := kLast.val, a := r, colSum := bcpColPart C d i j r kLast r,
            stage := stF } :: rest ∧
          ex'.ret = retF ∧ ¬ (!stF && retF) ∧
          bcpColPart C d i j r kLast r + (if stF && retF then 1 else 0) = bcpCol C d i j r ∧
          ex'.Bounded B Dmax ∧
          KMPSExtReaches eBCPExtra
            (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State))
              bcpInitExtra bcpSolveStep)
            w L cTot (extCfg w st ex hin cat)
            (extCfg w (st.atMode 29 in' cat' q' tr') ex' hin' cat) ∧
          (st.atMode 29 in' cat' q' tr').Bounded B := by
  intro C
  have h64 : 64 ≤ B := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := by have := ctx.hp.two_kThr_le_B; omega
  have hcolB : bcpCol C d i j r ≤ B * (B + 1) :=
    (bcpCol_le C d i j r).trans (Nat.mul_le_mul hKB (by have := ctx.hlPow_le_B; omega))
  intro remK
  induction remK with
  | zero =>
    intro kIdx hkEq st ex hin hp hoff hm hi hc hcp hB hEx hstk hcd hci hcj hcpE
    have hlast : kIdx.val + 1 = p.kThr := by omega
    obtain ⟨in', cat', q', tr', hin', ex', stF, retF, hcat', ho', hstk', hret', hnotB, hsum',
      hEx', hr', hB'⟩ :=
      bcpEval_aLoop ctx ih i j kIdx hrL (frBase := { frBase with k := kIdx.val })
        hfr_lvl hfr_i hfr_j hfr_r rfl hdep hrestB r 0 (Nat.zero_add _) st ex hin hp hoff hm hi hc
        hcp hB hEx hstk hcd hci hcj hcpE
    exact ⟨in', cat', q', tr', hin', ex', stF, retF, kIdx, hcat', ho', hlast, hstk', hret', hnotB,
      hsum'.trans (bcpColPart_last C d i j r kIdx hlast), hEx', hr', hB'⟩
  | succ remK ihK =>
    intro kIdx hkEq st ex hin hp hoff hm hi hc hcp hB hEx hstk hcd hci hcj hcpE
    have hk1 : kIdx.val + 1 < p.kThr := by omega
    let kNext : Fin p.kThr := ⟨kIdx.val + 1, hk1⟩
    obtain ⟨in1, cat1, q1, tr1, hin1, ex1, stF, retF, hcat1, ho1, hstk1, hret1, hnotB, hsum1,
      hEx1, hr1, hB1⟩ :=
      bcpEval_aLoop ctx ih i j kIdx hrL (frBase := { frBase with k := kIdx.val })
        hfr_lvl hfr_i hfr_j hfr_r rfl hdep hrestB r 0 (Nat.zero_add _) st ex hin hp hoff hm hi hc
        hcp hB hEx hstk hcd hci hcj hcpE
    let st1 := st.atMode 29 in1 cat1 q1 tr1
    let frCur : BCPFrame :=
      { frBase with k := kIdx.val, a := 0, colSum := bcpColPart C d i j r kIdx 0, stage := false }
    let frN : BCPFrame :=
      { frBase with k := kNext.val, a := 0, colSum := bcpColPart C d i j r kNext 0, stage := false }
    let stN := st1.atMode 28 in1 cat1 q1 tr1
    let exN : BCPExtra :=
      { ex1 with stack := frN :: rest, curD := d, curI := i.val, curJ := kNext.val, curP := 0 }
    have hfrB : frCur.Bounded B := hEx.mem frCur (hstk ▸ List.mem_cons_self ..)
    have hfrNB : frN.Bounded B :=
      { hfrB with
        k := hk1.le.trans hKB, a := Nat.zero_le _,
        colSum := by
          dsimp only [frN, kNext]; rw [bcpColPart_succ_k C d i j r kIdx hk1]
          exact (bcpColPart_le C d i j r kIdx le_rfl).trans hcolB }
    have hExN : exN.Bounded B Dmax :=
      hEx1.pushFrame (by omega) hfrNB hrestB (hfr_lvl ▸ hfrB.lvl) (i.isLt.le.trans hKB)
        (hk1.le.trans hKB) (Nat.zero_le _)
    have hcsEq : bcpColPart C d i j r kIdx r + (if stF && retF then 1 else 0) =
        bcpColPart C d i j r kNext 0 := hsum1.trans (bcpColPart_succ_k C d i j r kIdx hk1).symm
    have hrStep := bcp_step ctx (st := st1) stN (ex := ex1) exN (hin := hin1)
      (by simp [isKMPSExtSolverMode, st1])
      (by
        simp [bcpSolveStep, st1, stN, exN, hp, hstk1, hret1, hnotB, hfr_lvl, hfr_i, hfr_r, hk1,
          frN, kNext, KMPSState.atMode]
        simpa using hcsEq) hB1 hEx1 hcat1
    obtain ⟨in', cat', q', tr', hin', ex', stF', retF', kLast, hcat', ho', hlast, hstk', hret',
      hnotB', hsum', hEx', hr2, hB'⟩ :=
      ihK kNext (by dsimp only [kNext]; omega) stN exN hin1 (by simpa [stN, st1] using hp)
        (by simpa [stN, st1] using hoff) rfl rfl rfl hcat1
        (by simpa [stN, st1, KMPSState.atMode] using hB1.with_head_mode (by omega)) hExN rfl rfl
        rfl rfl rfl
    exact ⟨in', cat', q', tr', hin', ex', stF', retF', kLast, hcat',
      (ho'.trans (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BCPOuterEq exN ex1)).trans ho1, hlast,
      hstk', hret', hnotB', hsum', hEx',
      (hr1.trans hrStep).trans (by simpa [stN, st1, KMPSState.atMode] using hr2),
      by simpa [stN, st1, KMPSState.atMode] using hB'⟩

/-- Recursive carry-propagating evaluator correctness for all squaring depths `d`: evaluates
`((C ^ (2 ^ d)) i j).testBit bitP` using stack depth `≤ d`. -/
private theorem reaches_bcpEval {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff) (d : ℕ) :
    BCPEvalSpec ctx d := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  let m := kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have hKpos : 0 < p.kThr := lt_of_lt_of_le (by decide) ctx.hp.kThr_ge
  have hrow := ptmTreeSub_rowSum_le_two M eS w s' c (catSlice cat actOff c) p.kThr
  induction d with
  | zero => exact bcpEval_zero ctx
  | succ d ih =>
    intro i j bitP st ex hin hdep hbitP hp hoff hm hi hc hcp hB hEx hcd hci hcj hcpE
    have hcarB (r : ℕ) (hr : r ≤ p.lPow) : carryAt (bcpCol C d i j) r ≤ B * (B + 1) :=
      carryAt_le fun r' hr' => (bcpCol_le C d i j r').trans (Nat.mul_le_mul hKB
        (Nat.add_le_add_right ((by omega : r' ≤ p.lPow).trans ctx.hlPow_le_B) 1))
    let fr0 : BCPFrame :=
      { lvl := d, i := i.val, j := j.val, p := bitP, r := 0, carry := 0, k := 0, a := 0,
        colSum := 0, stage := false }
    have hdB : d ≤ B := (Nat.le_succ d).trans (show d + 1 ≤ B from hcd ▸ hEx.curD)
    have hbitPB : bitP ≤ B := hbitP.trans ctx.hlPow_le_B
    let exPush : BCPExtra :=
      { ex with stack := fr0 :: ex.stack, curD := d, curI := i.val, curJ := 0, curP := 0 }
    have hExPush : exPush.Bounded B Dmax := hEx.pushFrame (by omega)
      ⟨hdB, i.isLt.le.trans hKB, j.isLt.le.trans hKB, hbitPB, Nat.zero_le _, Nat.zero_le _,
        Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
      hEx.mem hdB (i.isLt.le.trans hKB) (Nat.zero_le _) (Nat.zero_le _)
    have hRLoop : ∀ (remR r : ℕ), r + remR = bitP →
        ∀ (stR : KMPSState) (exR : BCPExtra) (hinR : stR.head.inPos < w.length + 2),
          stR.params = p → stR.comp.actOff = actOff → stR.head.mode = 28 →
          stR.head.inPos = stR.head.tgtIn → stR.head.catPos = stR.head.tgtCat →
          stR.head.catPos ≤ cTot → stR.Bounded B → exR.Bounded B Dmax →
          exR.stack = { fr0 with r := r, carry := carryAt (bcpCol C d i j) r } :: ex.stack →
          exR.curD = d → exR.curI = i.val → exR.curJ = 0 → exR.curP = 0 →
          ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
            (exOut : BCPExtra),
            cat' ≤ cTot ∧ BCPOuterEq exOut exR ∧ exOut.stack = ex.stack ∧
            exOut.ret = bitAt (bcpCol C d i j) bitP ∧ exOut.Bounded B Dmax ∧
            KMPSExtReaches eBCPExtra m w L cTot (extCfg w stR exR hinR cat)
              (extCfg w (stR.atMode 29 in' cat' q' tr') exOut hin' cat) ∧
            (stR.atMode 29 in' cat' q' tr').Bounded B := by
      intro remR
      induction remR using Nat.strongRecOn with
      | _ remR ihR =>
        intro r hrEq stR exR hinR hpR hoffR hmR hiR hcR hcpR hBR hExR hstkR hcdR hciR hcjR hcpER
        obtain ⟨in1, cat1, q1, tr1, hin1, ex1, stF, retF, kLast, hcat1, ho1, hlast, hstk1, hret1,
          hnotB, hsum1, hEx1, hr1, hB1⟩ :=
          bcpEval_kLoop ctx ih i j ((by omega : r ≤ bitP).trans hbitP)
            (frBase := { fr0 with r := r, carry := carryAt (bcpCol C d i j) r })
            rfl rfl rfl rfl (by omega) hEx.mem (p.kThr - 1) ⟨0, hKpos⟩ (by dsimp only; omega)
            stR exR hinR hpR hoffR hmR hiR hcR hcpR hBR hExR
            (by simpa [bcpColPart] using hstkR) hcdR hciR hcjR hcpER
        let st1 := stR.atMode 29 in1 cat1 q1 tr1
        cases remR with
        | zero =>
          obtain rfl : r = bitP := by omega
          let exOut : BCPExtra := { ex1 with stack := ex.stack, ret := bitAt (bcpCol C d i j) r }
          exact ⟨in1, cat1, q1, tr1, hin1, exOut, hcat1,
            (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BCPOuterEq exOut ex1).trans ho1, rfl, rfl,
            { hEx1 with len := hEx.len, mem := hEx.mem }, hr1.trans
              (bcp_step ctx (st := st1) st1 (ex := ex1) exOut (hin := hin1)
                (by simp [isKMPSExtSolverMode, st1]) (by
                  simp only [bcpSolveStep, st1, KMPSState.atMode, hpR, hstk1, hret1, hnotB, hlast,
                    exOut, bitAt, fr0, C, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                    Bool.false_eq_true, lt_irrefl, ↓reduceIte, Nat.reduceEqDiff]
                  congr 3
                  rw [hsum1]) hB1 hEx1 hcat1), hB1⟩
        | succ remR' =>
          have hrLt : r < bitP := by omega
          let frN : BCPFrame := { fr0 with r := r + 1, carry := carryAt (bcpCol C d i j) (r + 1) }
          let stN := st1.atMode 28 in1 cat1 q1 tr1
          let exN : BCPExtra :=
            { ex1 with stack := frN :: ex.stack, curD := d, curI := i.val, curJ := 0, curP := 0 }
          have hExN : exN.Bounded B Dmax := hEx1.pushFrame (by omega)
            ⟨hdB, i.isLt.le.trans hKB, j.isLt.le.trans hKB, hbitPB,
              (Nat.succ_le_of_lt hrLt).trans hbitPB, hcarB (r + 1) (by omega),
              Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
            hEx.mem hdB (i.isLt.le.trans hKB) (Nat.zero_le _) (Nat.zero_le _)
          have hrAdv := bcp_step ctx (st := st1) stN (ex := ex1) exN (hin := hin1)
            (by simp [isKMPSExtSolverMode, st1]) (by
              simp only [bcpSolveStep, st1, stN, KMPSState.atMode, hpR, hstk1, hret1, hnotB, hlast,
                hrLt, exN, frN, carryAt, fr0, C, List.isEmpty_cons, List.headD_cons, List.tail_cons,
                Bool.false_eq_true, lt_irrefl, ↓reduceIte, Nat.reduceEqDiff]
              congr 4
              rw [hsum1]) hB1 hEx1 hcat1
          obtain ⟨in', cat', q', tr', hin', exOut, hcat', ho', hstk', hret', hEx', hr2, hB'⟩ :=
            ihR remR' (Nat.lt_succ_self _) (r + 1) (by omega) stN exN hin1
              (by simpa [stN, st1] using hpR) (by simpa [stN, st1] using hoffR) rfl rfl rfl hcat1
              (by simpa [stN, st1, KMPSState.atMode] using hB1.with_head_mode (by omega)) hExN
              rfl rfl rfl rfl rfl
          exact ⟨in', cat', q', tr', hin', exOut, hcat',
            (ho'.trans (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BCPOuterEq exN ex1)).trans ho1, hstk',
            hret', hEx', (hr1.trans hrAdv).trans (by simpa [stN, st1, KMPSState.atMode] using hr2),
            by simpa [stN, st1, KMPSState.atMode] using hB'⟩
    obtain ⟨in', cat', q', tr', hin', exOut, hcat', ho', hstk', hret', hEx', hrLoop, hB'⟩ :=
      hRLoop bitP 0 (Nat.zero_add _) st exPush hin hp hoff hm hi hc hcp hB hExPush rfl rfl rfl rfl
        rfl
    exact ⟨in', cat', q', tr', hin', exOut, hcat',
      ho'.trans (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : BCPOuterEq exPush ex), hstk',
      hret'.trans (bitAt_bcpCol_eq hrow d i j bitP), hEx',
      (bcp_step ctx st exPush (hin := hin) (by simp [isKMPSExtSolverMode, hi, hc, hm])
        (by simp [bcpSolveStep, hm, hcd, hci, hcj, hcpE, exPush, fr0]) hB hEx hcp).trans hrLoop,
      hB'⟩

/-! ### Outer carry-propagating loops (`mode 26`) and KMPS Theorem 6 -/

/-- One outer-loop summand for vertex `j` at column `r`. -/
private def bcpOuterTerm {K : ℕ} (C : Matrix (Fin K) (Fin K) ℕ) (e : Fin K → ℕ)
    (outerPhase : Bool) (d : ℕ) (iStart j : Fin K) (r : ℕ) : ℕ :=
  if outerPhase then (decide (e j % 2 = 1) && ((C ^ (2 ^ d)) iStart j).testBit r).toNat
  else (((C ^ (2 ^ d)) iStart j).testBit r).toNat

/-- Shared outer-loop step launcher (used by both `outerPhase = false` and `outerPhase = true`
in `reaches_bcpOuterJ`): transitions to `mode 28`, evaluates bit `r` of `(C ^ (2 ^ d)) iStart j`,
and accumulates into `outColSum` back at `mode 26`. -/
private theorem bcpOuterJ_launch {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (outerPhase : Bool) (r : ℕ) (hr : r ≤ p.lPow)
    {j : ℕ} (hj : j < p.kThr) (st : KMPSState) (hp : st.params = p) (hoff : st.comp.actOff = actOff)
    {inP catP mP : ℕ} {qP : KMPSQuery} {trP : KMPSTour} (hinP : inP < w.length + 2)
    (exP : BCPExtra) (hcatP : catP ≤ cTot) (hBP : (st.atMode mP inP catP qP trP).Bounded B)
    (hExP : exP.Bounded B Dmax)
    (hphP : exP.outerPhase = outerPhase) (hRP : exP.outR = r) (hJP : exP.outJ = j)
    (hCSP : exP.outColSum = ∑ u : Fin p.kThr, if u.val < j then
      bcpOuterTerm (ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr)
        (ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr)
        outerPhase p.dPow iStart u r else 0)
    (hsolP : isKMPSExtSolverMode (st.atMode mP inP catP qP trP) = true)
    (hstepP : bcpSolveStep ⟨(st.atMode mP inP catP qP trP, exP), inputSymAt w ⟨inP, hinP⟩,
      catalyticTape cat (catP : ℤ)⟩ = .cont (st.atMode 28 inP catP qP trP,
        { exP with
          stack := [], curD := p.dPow, curI := iStart.val, curJ := j, curP := r,
          ret := false }) .stay false .stay)
    (heOdd : outerPhase = true →
      ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr ⟨j, hj⟩ % 2 = 1) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
      (ex' : BCPExtra),
      cat' ≤ cTot ∧ ex'.outerPhase = outerPhase ∧ ex'.outR = r ∧ ex'.outCarry = exP.outCarry ∧
      ex'.outColSum = (∑ u : Fin p.kThr, if u.val < j + 1 then
        bcpOuterTerm C e outerPhase p.dPow iStart u r else 0) ∧
      ex'.outJ = j + 1 ∧ ex'.seenLo = exP.seenLo ∧ ex'.bitHi = exP.bitHi ∧
      ex'.Bounded B Dmax ∧
      KMPSExtReaches eBCPExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
        w L cTot (extCfg w (st.atMode mP inP catP qP trP) exP hinP cat)
        (extCfg w (st.atMode 26 in' cat' q' tr') ex' hin' cat) ∧
      (st.atMode 26 in' cat' q' tr').Bounded B := by
  intro C e
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have hdB : p.dPow ≤ B :=
    (Nat.lt_two_pow_self (n := p.dPow)).le.trans (ctx.hlPow_eq ▸ ctx.hlPow_le_B)
  let st28 := st.atMode 28 inP catP qP trP
  let ex28 : BCPExtra :=
    { exP with
      stack := [], curD := p.dPow, curI := iStart.val, curJ := j, curP := r, ret := false }
  obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, ho2, hstk2, hret2, hEx2, hrE, hB2⟩ :=
    reaches_bcpEval ctx p.dPow iStart ⟨j, hj⟩ r st28 ex28 hinP (by simpa [ex28] using ctx.hDmax) hr
      hp hoff rfl rfl rfl hcatP (hBP.with_head_mode (by omega))
      { hExP with
        len := Nat.zero_le _, mem := fun _ h => by simp [ex28] at h,
        curD := hdB, curI := iStart.isLt.le.trans hKB, curJ := hj.le.trans hKB,
        curP := hr.trans ctx.hlPow_le_B } rfl rfl rfl rfl
  let st2 := st28.atMode 29 in2 cat2 q2 tr2
  let exN : BCPExtra := { ex2 with outColSum := ex2.outColSum + ex2.ret.toNat, outJ := j + 1 }
  have hcsN : exN.outColSum = ∑ u : Fin p.kThr, if u.val < j + 1 then
      bcpOuterTerm C e outerPhase p.dPow iStart u r else 0 := by
    dsimp only [exN]
    rw [ho2.outColSum, hCSP, hret2, ← sum_fin_ite_lt_succ _ hj]
    cases outerPhase with
    | false => simp [bcpOuterTerm, C]
    | true => simp [bcpOuterTerm, heOdd rfl, C, e]
  have hcsLe : (∑ u : Fin p.kThr, if u.val < j + 1 then
      bcpOuterTerm C e outerPhase p.dPow iStart u r else 0) ≤ B := by
    have htot : (∑ u : Fin p.kThr, bcpOuterTerm C e outerPhase p.dPow iStart u r) ≤ p.kThr := by
      simpa [bcpOuterCol, bcpOuterTerm] using bcpOuterCol_le C e outerPhase p.dPow iStart r
    refine (Finset.sum_le_sum fun u _ => ?_).trans (htot.trans hKB)
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  exact ⟨in2, cat2, q2, tr2, hin2, exN, hcat2, ho2.outerPhase.trans hphP, ho2.outR.trans hRP,
    ho2.outCarry, hcsN, rfl, ho2.seenLo, ho2.bitHi,
    { hEx2 with outColSum := hcsN.symm ▸ hcsLe, outJ := (Nat.succ_le_of_lt hj).trans hKB },
    ((bcp_step ctx (st := st.atMode mP inP catP qP trP) st28 (ex := exP) ex28 (hin := hinP)
      hsolP hstepP hBP hExP hcatP).trans hrE).trans
      (bcp_step ctx (st := st2) (st.atMode 26 in2 cat2 q2 tr2) (ex := ex2) exN (hin := hin2)
        (by simp [isKMPSExtSolverMode, st2])
        (by simp [bcpSolveStep, st2, st28, ex28, exN, hstk2, ho2.outJ, hJP, KMPSState.atMode])
        hB2 hEx2 hcat2),
    by simpa [st2, st28, KMPSState.atMode] using hB2.with_head_mode (by omega)⟩

/-- Inner `outJ = 0..K` loop at aligned `mode 26` for fixed `(outerPhase, r)`, accumulating
`outColSum = bcpOuterCol C e outerPhase p.dPow iStart r`. -/
private theorem reaches_bcpOuterJ {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (outerPhase : Bool) (r : ℕ) (hr : r ≤ p.lPow)
    (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff) (his : st.stream.iStart = iStart.val)
    (hm26 : st.head.mode = 26) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B)
    (hEx : ex.Bounded B Dmax) (hph : ex.outerPhase = outerPhase) (hR : ex.outR = r)
    (hCS0 : ex.outColSum = 0) (hJ0 : ex.outJ = 0) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
      (ex' : BCPExtra),
      cat' ≤ cTot ∧
      ex'.outerPhase = outerPhase ∧ ex'.outR = r ∧ ex'.outCarry = ex.outCarry ∧
      ex'.outColSum = bcpOuterCol C e outerPhase p.dPow iStart r ∧ ex'.outJ = p.kThr ∧
      ex'.seenLo = ex.seenLo ∧ ex'.bitHi = ex.bitHi ∧ ex'.Bounded B Dmax ∧
      KMPSExtReaches eBCPExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
        w L cTot (extCfg w st ex hin cat)
        (extCfg w (st.atMode 26 in' cat' q' tr') ex' hin' cat) ∧
      (st.atMode 26 in' cat' q' tr').Bounded B := by
  intro C e
  let m := kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep
  have h64 := ctx.hp.sixtyfour_le_B
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have hpref : ∀ j ≤ p.kThr,
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
        (ex' : BCPExtra),
        cat' ≤ cTot ∧ ex'.outerPhase = outerPhase ∧ ex'.outR = r ∧ ex'.outCarry = ex.outCarry ∧
        ex'.outColSum = (∑ u : Fin p.kThr, if u.val < j then
          bcpOuterTerm C e outerPhase p.dPow iStart u r else 0) ∧
        ex'.outJ = j ∧ ex'.seenLo = ex.seenLo ∧ ex'.bitHi = ex.bitHi ∧ ex'.Bounded B Dmax ∧
        KMPSExtReaches eBCPExtra m w L cTot (extCfg w st ex hin cat)
          (extCfg w (st.atMode 26 in' cat' q' tr') ex' hin' cat) ∧
        (st.atMode 26 in' cat' q' tr').Bounded B := by
    intro j
    induction j with
    | zero =>
      intro _
      have hstEq := st.with_head_eq_self hm26 hi hc
      refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, hin, ex, hcp, hph, hR, rfl,
        by simp [hCS0], hJ0, rfl, rfl, hEx, ?_, hstEq.symm ▸ hB⟩
      rw [extCfg_congr_state hstEq ex hin hin cat]
      exact KMPSExtReaches.refl (Nat.cast_nonneg _) (Int.ofNat_le.mpr hcp)
    | succ j ih =>
      intro hj
      have hjLt : j < p.kThr := hj
      obtain ⟨in1, cat1, q1, tr1, hin1, ex1, hcat1, hph1, hR1, hCar1, hCS1, hJ1, hSL1, hBH1,
        hEx1, hr1, hB1⟩ := ih (by omega)
      let st1 := st.atMode 26 in1 cat1 q1 tr1
      cases outerPhase with
      | false =>
        obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hph2, hR2, hCar2, hCS2, hJ2, hSL2, hBH2,
          hEx2, hr2, hB2⟩ := bcpOuterJ_launch ctx iStart false r hr hjLt st hp hoff hin1 ex1 hcat1
            hB1 hEx1 hph1 hR1 hJ1 hCS1 (by simp [isKMPSExtSolverMode])
            (by simp [bcpSolveStep, hp, hJ1, hjLt, hph1, hR1, his, KMPSState.atMode])
            (fun h => by cases h)
        exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hph2, hR2, hCar2.trans hCar1, hCS2, hJ2,
          hSL2.trans hSL1, hBH2.trans hBH1, hEx2, hr1.trans hr2, hB2⟩
      | true =>
        let st18 : KMPSState :=
          { st1 with
            head := { st1.head with mode := 18 },
            query := { st1.query with u := j, v := p.kThr } }
        let ex18 : BCPExtra := { ex1 with qryTag := 1 }
        have hEx18 : ex18.Bounded B Dmax := { hEx1 with qryTag := (by decide : 1 ≤ 64).trans h64 }
        obtain ⟨_, _, hq3, hq4, hq5, hq6⟩ := hB1.query_le
        have hrTo18 := bcp_step ctx (st := st1) st18 (ex := ex1) ex18 (hin := hin1)
          (by simp [isKMPSExtSolverMode, st1])
          (by simp [bcpSolveStep, st1, st18, ex18, hp, hJ1, hjLt, hph1]) hB1 hEx1 hcat1
        obtain ⟨in27, cat27, q27, tr27, hin27, hcat27, hval27, hrQ, hB27⟩ :=
          reaches_ext_queryAccept (D_c := kmpsGenCatFactor k (Fintype.card State))
            (initEx := bcpInitExtra) (encEx := eBCPExtra) (solveStep := bcpSolveStep)
            st18 ex18 ⟨j, hjLt⟩ ctx.hlenCat ctx.hp hp hoff rfl rfl rfl ctx.hsmall ctx.hoffB
            ctx.hoffC
            ((hB1.with_head_mode (by omega)).with_query (hjLt.le.trans hKB) hKB hq3 hq4 hq5 hq6)
            (fun _ hB' => ctx.enc_le hB' hEx18) hin1 hin1 hcat1 hcat1
        by_cases hodd : e ⟨j, hjLt⟩ % 2 = 1
        · obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hph2, hR2, hCar2, hCS2, hJ2, hSL2, hBH2,
            hEx2, hr2, hB2⟩ := bcpOuterJ_launch ctx iStart true r hr hjLt st hp hoff hin27 ex18
              hcat27 hB27 hEx18 hph1 hR1 hJ1 hCS1 (by simp [isKMPSExtSolverMode, KMPSState.atMode])
              (by simp [bcpSolveStep, ex18, hp, hval27, hodd, hJ1, hR1, his, e, KMPSState.atMode])
              (fun _ => hodd)
          exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hph2, hR2, hCar2.trans hCar1, hCS2, hJ2,
            hSL2.trans hSL1, hBH2.trans hBH1, hEx2, ((hr1.trans hrTo18).trans hrQ).trans hr2, hB2⟩
        · have hsumStep := sum_fin_ite_lt_succ (bcpOuterTerm C e true p.dPow iStart · r) hjLt
          exact ⟨in27, cat27, q27, tr27, hin27, { ex18 with outJ := j + 1 }, hcat27, hph1, hR1,
            hCar1, by simpa [ex18, bcpOuterTerm, hodd, hCS1] using hsumStep, rfl, hSL1, hBH1,
            { hEx18 with outJ := hj.trans hKB }, ((hr1.trans hrTo18).trans hrQ).trans
              (bcp_step ctx (st := st.atMode 27 in27 cat27 q27 tr27)
                (st.atMode 26 in27 cat27 q27 tr27) (ex := ex18) { ex18 with outJ := j + 1 }
                (hin := hin27) (by simp [isKMPSExtSolverMode, KMPSState.atMode])
                (by simp [bcpSolveStep, ex18, hval27, hodd, hJ1, e, KMPSState.atMode])
                hB27 hEx18 hcat27),
            hB27.with_head_mode (by omega)⟩
  obtain ⟨in', cat', q', tr', hin', ex', hcat', hph', hR', hCar', hCS', hJ', hSL', hBH', hEx',
    hr', hB'⟩ := hpref p.kThr le_rfl
  exact ⟨in', cat', q', tr', hin', ex', hcat', hph', hR', hCar',
    by rw [hCS']; simp [bcpOuterCol, bcpOuterTerm], hJ', hSL', hBH', hEx', hr', hB'⟩

/-- Complete outer carry-propagating phase (`outR = 0..lPow`, including the final column sum at
`outR = p.lPow`) at aligned `mode 26` for fixed `outerPhase`. -/
private theorem reaches_bcpOuterR {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (outerPhase : Bool)
    (st : KMPSState) (ex : BCPExtra) (hin : st.head.inPos < w.length + 2)
    (hp : st.params = p) (hoff : st.comp.actOff = actOff) (his : st.stream.iStart = iStart.val)
    (hm26 : st.head.mode = 26) (hi : st.head.inPos = st.head.tgtIn)
    (hc : st.head.catPos = st.head.tgtCat) (hcp : st.head.catPos ≤ cTot) (hB : st.Bounded B)
    (hEx : ex.Bounded B Dmax) (hph : ex.outerPhase = outerPhase)
    (hR0 : ex.outR = 0) (hCar0 : ex.outCarry = 0) (hCS0 : ex.outColSum = 0) (hJ0 : ex.outJ = 0)
    (hSL0 : ex.seenLo = false) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    let col := bcpOuterCol C e outerPhase p.dPow iStart
    ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
      (ex' : BCPExtra),
      cat' ≤ cTot ∧
      ex'.outerPhase = outerPhase ∧ ex'.outR = p.lPow ∧ ex'.outCarry = carryAt col p.lPow ∧
      ex'.outColSum = col p.lPow ∧ ex'.outJ = p.kThr ∧
      (ex'.seenLo = true ↔ ∃ r < p.lPow - 1, bitAt col r = true) ∧
      ex'.bitHi = bitAt col (p.lPow - 1) ∧
      ex'.Bounded B Dmax ∧
      KMPSExtReaches eBCPExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
        w L cTot (extCfg w st ex hin cat)
        (extCfg w (st.atMode 26 in' cat' q' tr') ex' hin' cat) ∧
      (st.atMode 26 in' cat' q' tr').Bounded B := by
  let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
  let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
  let col := bcpOuterCol C e outerPhase p.dPow iStart
  have hKB : p.kThr ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by decide)) ctx.hp.two_kThr_le_B
  have hlPos : 1 ≤ p.lPow := ctx.hlPow_eq ▸ Nat.two_pow_pos _
  have hiter : ∀ (r : ℕ), r ≤ p.lPow →
      ∃ (in' cat' : ℕ) (q' : KMPSQuery) (tr' : KMPSTour) (hin' : in' < w.length + 2)
        (ex' : BCPExtra),
        cat' ≤ cTot ∧
        ex'.outerPhase = outerPhase ∧ ex'.outR = r ∧ ex'.outCarry = carryAt col r ∧
        ex'.outColSum = 0 ∧ ex'.outJ = 0 ∧
        (ex'.seenLo = true ↔ ∃ r' < r, r' + 1 < p.lPow ∧ bitAt col r' = true) ∧
        (r = p.lPow → ex'.bitHi = bitAt col (p.lPow - 1)) ∧
        ex'.Bounded B Dmax ∧
        KMPSExtReaches eBCPExtra
          (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
          w L cTot (extCfg w st ex hin cat)
          (extCfg w (st.atMode 26 in' cat' q' tr') ex' hin' cat) ∧
        (st.atMode 26 in' cat' q' tr').Bounded B := by
    intro r
    induction r with
    | zero =>
      intro _
      have hstEq := st.with_head_eq_self hm26 hi hc
      refine ⟨st.head.inPos, st.head.catPos, st.query, st.tour, hin, ex, hcp, hph, hR0, hCar0,
        hCS0, hJ0, by simp [hSL0], fun h => by omega, hEx, ?_, hstEq.symm ▸ hB⟩
      rw [extCfg_congr_state hstEq ex hin hin cat]
      exact KMPSExtReaches.refl (Nat.cast_nonneg _) (Int.ofNat_le.mpr hcp)
    | succ r ih =>
      intro hr
      obtain ⟨in1, cat1, q1, tr1, hin1, ex1, hcat1, hph1, hR1, hCar1, hCS1, hJ1, hSL1, _,
        hEx1, hr1, hB1⟩ := ih (by omega)
      let st1 := st.atMode 26 in1 cat1 q1 tr1
      obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hph2, hR2, hCar2, hCS2, hJ2, hSL2, hBH2,
        hEx2, hrJ, hB2⟩ :=
        reaches_bcpOuterJ ctx iStart outerPhase r (by omega) st1 ex1 hin1 (by simpa [st1] using hp)
          (by simpa [st1] using hoff) (by simpa [st1, KMPSState.atMode] using his) rfl rfl rfl
          hcat1 hB1 hEx1 hph1 hR1 hCS1 hJ1
      let st2 := st1.atMode 26 in2 cat2 q2 tr2
      let bBit := bitAt col r
      let exN : BCPExtra :=
        { ex2 with
          outR := r + 1, outCarry := carryAt col (r + 1), outColSum := 0, outJ := 0,
          seenLo := ex2.seenLo || (decide (r + 1 < p.lPow) && bBit),
          bitHi := if r + 1 = p.lPow then bBit else ex2.bitHi }
      have hcarLe : carryAt col (r + 1) ≤ B :=
        (carryAt_le fun r' _ => bcpOuterCol_le C e outerPhase p.dPow iStart r').trans hKB
      have hExN : exN.Bounded B Dmax :=
        { hEx2 with
          outR := hr.trans ctx.hlPow_le_B, outCarry := hcarLe,
          outColSum := Nat.zero_le _, outJ := Nat.zero_le _ }
      have hrStep := bcp_step ctx (st := st2) st2 (ex := ex2) exN (hin := hin2)
        (by simp [isKMPSExtSolverMode, st2])
        (by
          simp [bcpSolveStep, st2, st1, hp, hJ2, hR2, show r < p.lPow by omega, hCar2, hCar1, hCS2,
            exN, bBit, bitAt, carryAt, col, C, e]) hB2 hEx2 hcat2
      have hSLN : exN.seenLo = true ↔ ∃ r' < r + 1, r' + 1 < p.lPow ∧ bitAt col r' = true := by
        simp only [exN, hSL2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hSL1, bBit]
        constructor
        · rintro (⟨r', hr', h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨r', by omega, h1, h2⟩
          · exact ⟨r, Nat.lt_succ_self r, h1, h2⟩
        · rintro ⟨r', hr', h1, h2⟩
          by_cases hlt : r' < r
          · exact .inl ⟨r', hlt, h1, h2⟩
          · obtain rfl : r' = r := by omega
            exact .inr ⟨h1, h2⟩
      exact ⟨in2, cat2, q2, tr2, hin2, exN, hcat2, hph2, rfl, rfl, rfl, rfl, hSLN,
        fun hEq => by simp [exN, hEq, bBit, show p.lPow - 1 = r by omega], hExN,
        (hr1.trans (by simpa [st1, KMPSState.atMode] using hrJ)).trans
          (by simpa [st2, st1, KMPSState.atMode] using hrStep),
        by simpa [st2, st1, KMPSState.atMode] using hB2⟩
  obtain ⟨in1, cat1, q1, tr1, hin1, ex1, hcat1, hph1, hR1, hCar1, hCS1, hJ1, hSL1, hBH1, hEx1,
    hr1, hB1⟩ := hiter p.lPow le_rfl
  obtain ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hph2, hR2, hCar2, hCS2, hJ2, hSL2, hBH2, hEx2,
    hrJ, hB2⟩ :=
    reaches_bcpOuterJ ctx iStart outerPhase p.lPow le_rfl (st.atMode 26 in1 cat1 q1 tr1) ex1 hin1
      hp hoff his rfl rfl rfl hcat1 hB1 hEx1 hph1 hR1 hCS1 hJ1
  exact ⟨in2, cat2, q2, tr2, hin2, ex2, hcat2, hph2, hR2, hCar2.trans hCar1, hCS2, hJ2,
    (hSL2 ▸ hSL1).trans ⟨fun ⟨r, _, h1, h2⟩ => ⟨r, by omega, h2⟩,
      fun ⟨r, hr, h2⟩ => ⟨r, by omega, by omega, h2⟩⟩,
    hBH2.trans (hBH1 rfl), hEx2, hr1.trans hrJ, hB2⟩

/-- Complete small-tree BCP solver (`mode 36 → 51`): checks `Y = 2 ^ lPow` in Phase 0 (exiting with
`tBit = false` if not) and otherwise decides `2 ^ (lPow - 1) < X` in Phase 1 (exiting with
`tBit = true`). -/
private theorem reaches_bcpSolve {k : ℕ} {State : Type} [Fintype State]
    {M : MultiTapePTM (k + 1) Bool State} {eS : State ≃ Fin (Fintype.card State)}
    {w cat : List Bool} {s' c B L Dmax cTot : ℕ} {p : KMPSParams} {actOff : ℕ}
    (ctx : BCPCtx M eS w cat s' c B L Dmax cTot p actOff)
    (iStart : Fin p.kThr) (st36 : KMPSState) (hin36 : st36.head.inPos < w.length + 2)
    (hp : st36.params = p) (hoff : st36.comp.actOff = actOff)
    (his : st36.stream.iStart = iStart.val)
    (hm36 : st36.head.mode = 36) (hi36 : st36.head.inPos = st36.head.tgtIn)
    (hc36 : st36.head.catPos = st36.head.tgtCat) (hcp36 : st36.head.catPos ≤ cTot)
    (hB36 : st36.Bounded B) :
    let C := ptmTreeSub M eS w s' c (catSlice cat actOff c) p.kThr
    let e := ptmTreeAcceptVec M eS w s' c (catSlice cat actOff c) p.kThr
    let Y := ((C ^ p.lPow) *ᵥ fun _ => 1) iStart
    let X := ((C ^ p.lPow) *ᵥ e) iStart
    ∃ (in51 cat51 : ℕ) (q51 : KMPSQuery) (tr51 : KMPSTour) (hin51 : in51 < w.length + 2),
      cat51 ≤ cTot ∧
      let tBit := decide (Y = 2 ^ p.lPow)
      let ans := decide (Y = 2 ^ p.lPow) && decide (2 ^ (p.lPow - 1) < X)
      let st51 : KMPSState :=
        { st36.atMode 51 in51 cat51 q51 tr51 with
          comp := { st36.comp with ans := ans },
          stream := { st36.stream with tBit := tBit } }
      KMPSExtReaches eBCPExtra
        (kmpsExtMachine M eS (kmpsGenCatFactor k (Fintype.card State)) bcpInitExtra bcpSolveStep)
        w L cTot (extCfg w st36 bcpInitExtra hin36 cat) (extCfg w st51 bcpInitExtra hin51 cat) ∧
      st51.Bounded B := by
  intro C e Y X
  have h64 := ctx.hp.sixtyfour_le_B
  have hrow := ptmTreeSub_rowSum_le_two M eS w s' c (catSlice cat actOff c) p.kThr
  have he01 := ptmTreeAcceptVec_le_one M eS w s' c (catSlice cat actOff c) p.kThr
  have hlPos : 1 ≤ p.lPow := ctx.hlPow_eq ▸ Nat.two_pow_pos _
  have hYle : Y ≤ 2 ^ p.lPow := matPow_rowSum_le hrow p.lPow iStart
  have hXle : X ≤ 2 ^ p.lPow := by
    refine le_trans ?_ hYle
    simp only [X, Y, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun u _ => Nat.mul_le_mul_left _ (he01 u)
  let st26 := { st36 with head := { st36.head with mode := 26 } }
  have hr36 := bcp_step ctx (st := st36) st26 (ex := bcpInitExtra) bcpInitExtra (hin := hin36)
    (by simp [isKMPSExtSolverMode, hi36, hc36, hm36])
    (by simp [bcpSolveStep, hm36, st26]) hB36 (bcpInitExtra_bounded B Dmax) hcp36
  obtain ⟨in0, cat0, q0, tr0, hin0, ex0, hcat0, hph0, hR0, hCar0, hCS0, hJ0, _, _, hEx0, hrR0,
    hB0⟩ := reaches_bcpOuterR ctx iStart false st26 bcpInitExtra hin36 hp hoff his rfl hi36 hc36
      hcp36 (hB36.with_head_mode (by omega)) (bcpInitExtra_bounded B Dmax) rfl rfl rfl rfl rfl rfl
  let st0 := st26.atMode 26 in0 cat0 q0 tr0
  have hbitY : bitAt (bcpOuterCol C e false p.dPow iStart) p.lPow = Y.testBit p.lPow := by
    simpa [Y, ctx.hlPow_eq] using bitAt_bcpOuterCol_eq hrow he01 false p.dPow iStart p.lPow
  by_cases hfull : Y = 2 ^ p.lPow
  · have hYtrue : bitAt (bcpOuterCol C e false p.dPow iStart) p.lPow = true :=
      hbitY.trans ((eq_two_pow_iff_testBit hYle).mp hfull)
    let exP1 : BCPExtra :=
      { ex0 with
        outerPhase := true, outR := 0, outCarry := 0, outColSum := 0, outJ := 0,
        seenLo := false, bitHi := false }
    have hExP1 : exP1.Bounded B Dmax :=
      { hEx0 with
        outR := Nat.zero_le _, outCarry := Nat.zero_le _,
        outColSum := Nat.zero_le _, outJ := Nat.zero_le _ }
    have hrSw := bcp_step ctx (st := st0) st0 (ex := ex0) exP1 (hin := hin0)
      (by simp [isKMPSExtSolverMode, st0])
      (by
        have hbt : decide ((ex0.outCarry + ex0.outColSum) % 2 = 1) = true := by
          rw [hCar0, hCS0]
          exact hYtrue
        simp [bcpSolveStep, st0, st26, hp, hJ0, hR0, hph0, hbt, exP1]) hB0 hEx0 hcat0
    obtain ⟨in1, cat1, q1, tr1, hin1, ex1, hcat1, hph1, hR1, hCar1, hCS1, hJ1, hSL1, hBH1, hEx1,
      hrR1, hB1⟩ := reaches_bcpOuterR ctx iStart true st0 exP1 hin0 hp hoff his rfl rfl rfl
        hcat0 hB0 hExP1 rfl rfl rfl rfl rfl rfl
    let st1 := st0.atMode 26 in1 cat1 q1 tr1
    have hbitX (r : ℕ) : bitAt (bcpOuterCol C e true p.dPow iStart) r = X.testBit r := by
      simpa [X, ctx.hlPow_eq] using bitAt_bcpOuterCol_eq hrow he01 true p.dPow iStart r
    have hansEq :
        (decide ((ex1.outCarry + ex1.outColSum) % 2 = 1) || (ex1.bitHi && ex1.seenLo)) =
          decide (2 ^ (p.lPow - 1) < X) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, two_pow_pred_lt_iff_testBit hlPos hXle]
      have hbTop : decide ((ex1.outCarry + ex1.outColSum) % 2 = 1) = X.testBit p.lPow := by
        rw [hCar1, hCS1]
        exact hbitX p.lPow
      rw [hbTop, hBH1, hbitX (p.lPow - 1)]
      have hbitX' := hbitX
      dsimp only [C, e] at hbitX'
      simp only [Bool.or_eq_true, Bool.and_eq_true, hSL1, hbitX']
    let st51 : KMPSState :=
      { st36.atMode 51 in1 cat1 q1 tr1 with
        comp := { st36.comp with ans := decide (2 ^ (p.lPow - 1) < X) },
        stream := { st36.stream with tBit := true } }
    have hrEnd := bcp_step ctx (st := st1) st51 (ex := ex1) bcpInitExtra (hin := hin1)
      (by simp [isKMPSExtSolverMode, st1])
      (by simp [bcpSolveStep, st1, st0, st26, hp, hJ1, hR1, hph1, hansEq, st51, KMPSState.atMode])
      hB1 hEx1 hcat1
    refine ⟨in1, cat1, q1, tr1, hin1, hcat1, ?_, ?_⟩
    · simpa only [decide_eq_true hfull, Bool.true_and, st51] using
        (((hr36.trans hrR0).trans hrSw).trans hrR1).trans hrEnd
    · simpa only [decide_eq_true hfull, Bool.true_and, st51] using
        (show st51.Bounded B from hB1.with_head_mode (m := 51) (by omega))
  · have hYfalse : bitAt (bcpOuterCol C e false p.dPow iStart) p.lPow = false :=
      Bool.eq_false_iff.mpr fun ht => hfull ((eq_two_pow_iff_testBit hYle).mpr (hbitY ▸ ht))
    let st51 : KMPSState :=
      { st36.atMode 51 in0 cat0 q0 tr0 with
        comp := { st36.comp with ans := false },
        stream := { st36.stream with tBit := false } }
    have hrEnd := bcp_step ctx (st := st0) st51 (ex := ex0) bcpInitExtra (hin := hin0)
      (by simp [isKMPSExtSolverMode, st0])
      (by
        have hbf : decide ((ex0.outCarry + ex0.outColSum) % 2 = 1) = false := by
          rw [hCar0, hCS0]
          exact hYfalse
        simp [bcpSolveStep, st0, st26, hp, hJ0, hR0, hph0, hbf, st51, KMPSState.atMode])
      hB0 hEx0 hcat0
    refine ⟨in0, cat0, q0, tr0, hin0, hcat0, ?_, ?_⟩
    · simpa only [decide_eq_false hfull, Bool.false_and, st51] using (hr36.trans hrR0).trans hrEnd
    · simpa only [decide_eq_false hfull, Bool.false_and, st51] using
        (show st51.Bounded B from hB0.with_head_mode (m := 51) (by omega))

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open CatalyticStep Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-- **KMPS Theorem 6 (Catalytic Borodin–Cook–Pippenger Theorem)**
([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §1.3 & §3.1, Theorem 6):
for all `s, c : ℕ → ℕ` with `log n ≤ s(n) ≤ c(n)` (with `c(n) ≤ 2 ^ s(n)` supplied by `CPrSPACE`
and no space-constructibility assumption on `s` or `c`),
`CPrSPACE(s, c) ⊆ CSPACE(O(s^2), O(c))`. -/
theorem CPrSPACE_subset_CSPACE_sq {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ}
    (hlog : ∀ n, Nat.log2 n ≤ s n) (hsc : ∀ n, s n ≤ c n)
    {A : Set α} (hA : A ∈ CPrSPACE enc s c) :
    ∃ D D_c : ℕ, A ∈ CSPACE enc (fun n => D * (s n + 1) ^ 2) (fun n => D_c * (c n + 1)) := by
  classical
  rcases hA with ⟨haddr, k, State, hFin, M, hdec⟩
  let _ : Fintype State := Fintype.ofFinite State
  let eS := Fintype.equivFin State
  let cardS := Fintype.card State
  let D_c := kmpsGenCatFactor k cardS
  let mach := kmpsExtMachine M eS D_c bcpInitExtra bcpSolveStep
  obtain ⟨C_B, hB_enc⟩ := kmpsGen_encNat_regBound_le k cardS hlog hsc haddr
  let DmaxFn (n : ℕ) : ℕ := 2 * (kmpsGenBConst k cardS * (s n + 1)) + 4
  let BFn (n : ℕ) : ℕ := D_c * (c n + 1) + kmpsGenRegBound k cardS n (s n) (c n)
  let LFn (n : ℕ) : ℕ := 2048 * (DmaxFn n + 1) * (C_B * (s n + 1) + 2) + 1024
  have hL_bound (n : ℕ) : 2048 * (DmaxFn n + 1) * ((encNat (BFn n)).length + 1) + 1024 ≤ LFn n := by
    have := hB_enc n
    dsimp only [BFn, LFn, D_c]
    nlinarith
  let A_L := 2048 * (2 * kmpsGenBConst k cardS + 5) * (C_B + 2) + 1025
  have hLFn_le (n : ℕ) : LFn n + 1 ≤ A_L * (s n + 1) ^ 2 := by
    have hm := Nat.mul_le_mul
      (show DmaxFn n + 1 ≤ (2 * kmpsGenBConst k cardS + 5) * (s n + 1) by
        dsimp only [DmaxFn]
        nlinarith)
      (show C_B * (s n + 1) + 2 ≤ (C_B + 2) * (s n + 1) by nlinarith)
    have hsq : 1 ≤ (s n + 1) ^ 2 := by nlinarith
    dsimp only [LFn, A_L]
    nlinarith
  obtain ⟨D, hD⟩ := kmpsExtMachine_mem_CSPACE_sq (enc := enc) (A := A) (s := s) (c := c) (L := LFn)
    (D_c := D_c) (A_L := A_L) eBCPExtra mach haddr hLFn_le
    (kmpsExtMachine_inSpace M eS D_c bcpInitExtra eBCPExtra bcpSolveStep_inSpace)
    (fun a τ hlen => by
      let n := (enc a).length
      exact reaches_ext_genSLoop (M := M) (eS := eS) (initEx := bcpInitExtra)
        (encEx := eBCPExtra) (solveStep := bcpSolveStep) (outBit := decide (a ∈ A))
        hlen (hlog n) (hsc n) (haddr n) le_rfl
        (fun st hBst => (length_bcpState_le hBst (bcpInitExtra_bounded _ _)).trans (hL_bound n))
        (fun τAct hτ => let ⟨T, hV, _, _⟩ := hdec a τAct hτ; ⟨T, hV⟩)
        (fun s' hs' st36 hin36 catMid T hvalMid iStart tStart hlenM hm36 hi36 hc36 hcp36 hp36
            hex36 his36 _ hB36 hsmM htStart heqStart hcntStart => by
          have hpComp := kmpsGenParams_compOk M eS (hlog n) hs' (hsc n) (haddr n)
            (kmpsGenRegBound_le_uniform (hlog n) hs' (hsc n) (haddr n)) le_rfl
          have hlPowB : st36.params.lPow ≤ BFn n := by
            have h1 : kmpsGenRegBound k cardS n s' (c n) ≤ BFn n :=
              kmpsGenRegBound_le_uniform (k := k) (cardS := cardS) (hlog n) hs' (hsc n) (haddr n)
            have h2 : (kmpsGenParams k cardS n s' (c n) 0).lPow ≤
                kmpsGenRegBound k cardS n s' (c n) := by
              unfold kmpsGenRegBound
              dsimp only
              omega
            rw [hp36]
            exact h2.trans h1
          have hctx : BCPCtx M eS (enc a) catMid s' (c n) (BFn n) (LFn n) (DmaxFn n)
              (D_c * (c n + 1)) st36.params st36.comp.actOff :=
            { hlenCat := hlenM, hp := hp36.symm ▸ hpComp.toKMPSCoreParamsOk,
              hsmall := hsmM, hoffB := hex36.trans (hp36.symm ▸ hpComp.extraBase_le_B),
              hoffC := hex36.trans (hp36.symm ▸ hpComp.extraBase_le_cTot),
              hDmax := hp36.symm ▸ kmpsGenParams_dPow_le (hlog n) hs' (haddr n),
              hlPow_eq := hp36 ▸ rfl, hlPow_le_B := hlPowB, hL := hL_bound n }
          obtain ⟨in51, cat51, q51, tr51, hin51, hcat51, hrSol, hB51⟩ :=
            reaches_bcpSolve hctx iStart st36 hin36 rfl rfl his36 hm36 hi36 hc36 hcp36 hB36
          let τAct := List.ofFn (catSlice catMid st36.comp.actOff (c n))
          have hτEnc : encodeCatTape (c n) (catalyticTape τAct) =
              catSlice catMid st36.comp.actOff (c n) :=
            funext fun i => by simp [encodeCatTape, catalyticTape, τAct]
          have hKm : st36.params.kThr ≤ st36.params.lPow := hctx.hlPow_eq ▸ hp36.symm ▸
            kmpsGenParams_kThr_le_two_pow_dPow k cardS n s' (c n) _
          refine ⟨in51, cat51, _, tr51, q51, _, st36.pow, st36.rip, hin51, hcat51, ?_, ?_,
            hrSol, hB51⟩
          · intro ht
            dsimp only [n] at hτEnc ht ⊢
            have hfull : ((ptmTreeSub M eS (enc a) s' (c (enc a).length)
                (encodeCatTape (c (enc a).length) (catalyticTape τAct)) st36.params.kThr ^
                  st36.params.lPow) *ᵥ fun _ => 1) iStart = 2 ^ st36.params.lPow :=
              hτEnc.symm ▸ of_decide_eq_true ht
            have hiff := ptmTreeMatrix_cprspace_iff M eS hdec a τAct
              (by simp [τAct, n]) (by rwa [hτEnc]) hKm (by rwa [hτEnc])
              (by rwa [hτEnc]) (by rwa [hτEnc]) hfull
            dsimp only at hiff
            rw [hτEnc] at hiff
            simp [of_decide_eq_true ht, hiff]
          · intro hsEq
            subst hsEq
            have hfull := stayCount_full_of_valid M eS hvalMid (hτEnc.symm ▸ hsmM)
              (hτEnc.symm ▸ htStart) (hτEnc.symm ▸ heqStart) (hτEnc.symm ▸ hcntStart)
              (m := st36.params.lPow)
            rw [hτEnc] at hfull
            exact decide_eq_true hfull))
  exact ⟨D, D_c, hD⟩

-- Concrete non-vacuity check: KMPS Theorem 6 applies to `s(n) = n + 1`, `c(n) = 2 ^ n`.
private example {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ CPrSPACE enc (fun n => n + 1) (fun n => 2 ^ n)) :
    ∃ D D_c : ℕ, A ∈ CSPACE enc (fun n => D * (n + 2) ^ 2) (fun n => D_c * (2 ^ n + 1)) :=
  CPrSPACE_subset_CSPACE_sq (s := fun n => n + 1) (c := fun n => 2 ^ n)
    (fun n => (Nat.log2_le_self n).trans (Nat.le_succ n))
    (fun _ => Nat.lt_two_pow_self) hA

end Cslib.Complexity
