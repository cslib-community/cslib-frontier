/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-prime symmetric-truncation Hofmeister bundle and `O(d)` precision schedule

Formalizes the arithmetic core of the single-prime DAG-shared Hofmeister weight-reduction
compiler (`THR^d → MAJ^{d+1}`):

* **Symmetric dyadic truncation & single-prime atomic bundle (`hofAtomicBundle`):**
  For a `k`-input integer-weight threshold gate `op` with bit-width bound `B`, every integer
  coefficient is truncated symmetrically (`trunc2`), paired across consecutive scales into
  mixed-radix coefficients `hofMixedCoeff`, and checked modulo each prime `p` in an explicit
  Chebyshev-bounded prime pool `hofPrimePool k t` using `2 * (k + 1)` wrap-safe shifted small-weight
  threshold gates (`hofBlockGates`). The raw hit count satisfies the sandwich bound
  `offset + t * op(x) ≤ sum ≤ offset + t * op(x) + hofCollisionBound k B`
  (`hitCount_hofAtomicBundle_bounds`).
* **Adversarial signed-perturbation invariance (`signed_perturbation_threshold_iff`):**
  For any integer linear form with bounded `ℓ₁`-weight `W` on perturbed coordinates whose values
  lie in `[t * y_i, t * y_i + E]`, taking `t ≥ 2 * W * E + 1` and shifting the scaled threshold
  down by `W * E` recovers the exact sign-independent integer threshold predicate.
* **Linear-degree `O(d)` precision schedule (`hofLayerPrecision`, `hofDagSizeBound`,
  `hofDagWireBound`):**
  Iterating the perturbation precision top-down over `d` layers gives
  `O((n + s + K + B + 2)^{O(d)})` gate-count and wire-count upper bounds
  (`hofDagSizeBound_le_linear_deg`, `hofDagWireBound_le_linear_deg`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.hofAtomicBundle`: executable single-prime
  symmetric-truncation bundle for an `IntThreshold.Op`.
* `Cslib.Circuits.Boolean.WeightedThreshold.hofLayerPrecision`: top-down layer precision schedule.
* `Cslib.Circuits.Boolean.WeightedThreshold.hofDagSizeBound`,
  `Cslib.Circuits.Boolean.WeightedThreshold.hofDagWireBound`: explicit `O(d)`-degree gate-count
  and wire-count upper bounds for the depth-`d` DAG compiler.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.hitCount_hofAtomicBundle_bounds`: exact lower bound
  and prime-collision upper bound on the active gate count of `hofAtomicBundle`.
* `Cslib.Circuits.Boolean.WeightedThreshold.signed_perturbation_threshold_iff`: sign-independent
  adversarial perturbation invariance for integer linear thresholds.
* `Cslib.Circuits.Boolean.WeightedThreshold.hofDagSizeBound_le_linear_deg`,
  `Cslib.Circuits.Boolean.WeightedThreshold.hofDagWireBound_le_linear_deg`: `O(d)`-degree
  polynomial upper bounds on `hofDagSizeBound` and `hofDagWireBound`.

## References

* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*, COCOON 1996,
  LNCS 1090, pp. 136–141][Hofmeister1996]
* [M. Goldmann, J. Håstad, A. Razborov, *Majority Gates vs. General Weighted Threshold Gates*,
  Computational Complexity 2(4), 1992, pp. 277–300][GoldmannHastadRazborov1992]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

/-! ### 1. Symmetric truncation, prime pool, and atomic bundle definitions -/

/-- Symmetric dyadic truncation `sgn(z) * (z.natAbs / 2 ^ j)`, satisfying
`|trunc2 z j - 2 * trunc2 z (j + 1)| ≤ 1` and `trunc2 z J = 0` whenever `z.natAbs < 2 ^ J`. -/
@[expose] def trunc2 (z : ℤ) (j : ℕ) : ℤ :=
  if 0 ≤ z then ((z.natAbs / 2 ^ j : ℕ) : ℤ) else -((z.natAbs / 2 ^ j : ℕ) : ℤ)

/-- Number of dyadic shifts `J(k, B) = B + ⌊log₂(3 k + 6)⌋ + 1`. -/
@[expose] def hofShiftCount (k B : ℕ) : ℕ :=
  B + Nat.log 2 (3 * k + 6) + 1

/-- Bit-length bound `L(k, B)` on nonzero packed differences `|M_j(x) - ((2 k + 3) v + d)|`. -/
@[expose] def hofLogBound (k B : ℕ) : ℕ :=
  hofShiftCount k B + Nat.log 2 ((k + 3) ^ 2) + 1

/-- Minimum prime floor `(2 k + 5) * (k + 1)` ensuring all targets lie strictly inside `(0, p)`. -/
@[expose] def hofPrimeFloor (k : ℕ) : ℕ :=
  (2 * k + 5) * (k + 1)

/-- False-positive prime collision bound across all `J * (k + 1) * (k + 2)` candidate triples. -/
@[expose] def hofCollisionBound (k B : ℕ) : ℕ :=
  hofShiftCount k B * ((k + 1) * (k + 2)) *
    (hofLogBound k B / max 1 (Nat.log 2 (hofPrimeFloor k + 1)))

/-- Explicit polynomial upper bound on `hofCollisionBound k B` for all `k ≤ K`. -/
@[expose] def hofCollisionCap (K B : ℕ) : ℕ :=
  (B + 3 * K + 7) * ((K + 1) * (K + 2)) * (B + 5 * K + 14)

/-- Chebyshev upper bound guaranteeing at least `m` primes `≤ hofChebyshevBound m`. -/
@[expose] def hofChebyshevBound (m : ℕ) : ℕ :=
  (m + 1) * (2 * Nat.log 2 (m + 1) + 4)

/-- `hofChebyshevBound` is monotone. -/
theorem hofChebyshevBound_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    hofChebyshevBound m₁ ≤ hofChebyshevBound m₂ := by
  unfold hofChebyshevBound
  have hlog := Nat.log_mono_right (b := 2) (Nat.add_le_add_right h 1)
  gcongr

/-- Executable deterministic prime pool of `t` distinct primes strictly above `hofPrimeFloor k`
and at most `hofChebyshevBound (hofPrimeFloor k + t)`. -/
@[expose] def hofPrimePool (k t : ℕ) : List ℕ :=
  ((List.range (hofChebyshevBound (hofPrimeFloor k + t) + 1)).filter fun p =>
    decide (hofPrimeFloor k < p) && decide p.Prime).take t

/-- `hofPrimePool k t` has no duplicates. -/
private theorem nodup_hofPrimePool (k t : ℕ) : (hofPrimePool k t).Nodup :=
  (List.nodup_range.filter _).take

/-- `hofPrimePool k t` has exact length `t`. -/
theorem length_hofPrimePool (k t : ℕ) : (hofPrimePool k t).length = t := by
  unfold hofPrimePool
  set F := hofPrimeFloor k
  set U := hofChebyshevBound (F + t)
  set L := (List.range (U + 1)).filter fun p => decide (F < p) && decide p.Prime
  rw [List.length_take]
  refine Nat.min_eq_left ?_
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hfin : L.toFinset = Nat.primesLE U \ Nat.primesLE F := by
    ext p
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨by omega, h3⟩, fun h => by omega⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by omega, by by_contra hle; exact h3 ⟨by omega, h2⟩, h2⟩⟩
  have hFU : F ≤ U := by
    have h2 : F + t + 1 ≤ (F + t + 1) * (2 * Nat.log 2 (F + t + 1) + 4) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [U, hofChebyshevBound]
    omega
  have hsub : Nat.primesLE F ⊆ Nat.primesLE U := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hFU, hp.2⟩
  rw [hfin, Finset.card_sdiff_of_subset hsub]
  have hge : F + t ≤ #(Nat.primesLE U) := Nat.le_card_primesLE_mul_log (F + t)
  have hle : #(Nat.primesLE F) ≤ F := Nat.card_primesLE_le F
  omega

/-- Every `p ∈ hofPrimePool k t` is a prime in
`(hofPrimeFloor k, hofChebyshevBound (hofPrimeFloor k + t)]`. -/
theorem mem_hofPrimePool_spec {k t p : ℕ} (hp : p ∈ hofPrimePool k t) :
    p.Prime ∧ hofPrimeFloor k < p ∧ p ≤ hofChebyshevBound (hofPrimeFloor k + t) := by
  have hmem := List.mem_of_mem_take hp
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hmem
  exact ⟨hmem.2.2, hmem.2.1, by omega⟩

/-- `hofCollisionBound k B ≤ hofCollisionCap K B` whenever `k ≤ K`. -/
theorem hofCollisionBound_le_cap {k K B : ℕ} (hk : k ≤ K) :
    hofCollisionBound k B ≤ hofCollisionCap K B := by
  dsimp only [hofCollisionBound, hofCollisionCap, hofLogBound, hofShiftCount]
  have hlog1 : Nat.log 2 (3 * k + 6) ≤ 3 * K + 6 := (Nat.log_le_self 2 _).trans (by omega)
  have hlog2 : Nat.log 2 ((k + 3) ^ 2) ≤ 2 * (K + 3) := by
    have h1 : k + 3 < 2 ^ (K + 3) := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := K + 3))
    have hpow : (k + 3) ^ 2 < 2 ^ (2 * (K + 3)) :=
      (Nat.pow_lt_pow_left h1 (by decide)).trans_eq (by rw [← pow_mul, mul_comm])
    have := Nat.log_lt_of_lt_pow (by positivity) hpow
    omega
  have hsh : B + Nat.log 2 (3 * k + 6) + 1 ≤ B + 3 * K + 7 := by omega
  have hdiv : (B + Nat.log 2 (3 * k + 6) + 1 + Nat.log 2 ((k + 3) ^ 2) + 1) /
      max 1 (Nat.log 2 (hofPrimeFloor k + 1)) ≤ B + 5 * K + 14 :=
    (Nat.div_le_self _ _).trans (by omega)
  gcongr

/-- Scaled constant term `c_0 = -(k + 2) * (2 * bias + 1)`. -/
@[expose] def hofCoeff0 (k : ℕ) (bias : ℤ) : ℤ :=
  -((k + 2 : ℕ) : ℤ) * (2 * bias + 1)

/-- Scaled weight `c_i = 2 * (k + 2) * w`. -/
@[expose] def hofCoeffW (k : ℕ) (w : ℤ) : ℤ :=
  2 * ((k + 2 : ℕ) : ℤ) * w

/-- Mixed-radix truncated coefficient `trunc2 c j + (2 k + 1) * trunc2 c (j + 1)`. -/
@[expose] def hofMixedCoeff (k : ℕ) (c : ℤ) (j : ℕ) : ℤ :=
  trunc2 c j + (2 * (k : ℤ) + 1) * trunc2 c (j + 1)

/-- Lower endpoint `(2 k + 1) * v + k + 2` of the target interval for `v ∈ [1, k + 1]`. -/
@[expose] def hofIntervalLo (k v : ℕ) : ℕ :=
  (2 * k + 1) * v + k + 2

/-- Upper endpoint `(2 k + 3) * v + k + 1` of the target interval for `v ∈ [1, k + 1]`. -/
@[expose] def hofIntervalHi (k v : ℕ) : ℕ :=
  (2 * k + 3) * v + k + 1

/-- A single signed small-weight integer threshold gate on `k` Boolean inputs. -/
structure HofAtomicGate (k : ℕ) where
  /-- Integer weight vector. -/
  weight : Fin k → ℤ
  /-- Integer threshold (`threshold ≤ ∑ i, weight i * (x i).toNat`). -/
  threshold : ℤ

/-- Inclusive integer-weight linear threshold evaluation (`θ ≤ ∑ i, w i * (x i).toNat`). -/
@[expose] def intLtfEval {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) : Bool :=
  decide (θ ≤ ∑ i : Fin k, w i * ((x i).toNat : ℤ))

/-- Evaluate a `HofAtomicGate` on `x : BitString k`. -/
@[expose] def HofAtomicGate.eval {k : ℕ} (g : HofAtomicGate k) (x : BitString k) : Bool :=
  intLtfEval g.weight g.threshold x

/-- An executable single-prime Hofmeister bundle for a `k`-input integer threshold gate. -/
structure HofAtomicBundle (k : ℕ) where
  /-- Small-weight shifted threshold gates (`G^+` and `G^-` pairs). -/
  gates : List (HofAtomicGate k)
  /-- Constant shift `offset = t * J * (k + 1) ^ 2` subtracted from the raw gate sum. -/
  offset : ℕ
  /-- Prime pool size `t`. -/
  precision : ℕ

/-- Build the `2 (k + 1)` wrap-safe shifted threshold gates for a single `(p, j, v)` block. -/
@[expose] def hofBlockGates (op : IntThreshold.Op) (p j v : ℕ) : List (HofAtomicGate op.arity) :=
  let k := op.arity
  let r0 : ℕ := (hofMixedCoeff k (hofCoeff0 k op.bias) j % (p : ℤ)).toNat
  let rw : Fin k → ℕ := fun i => (hofMixedCoeff k (hofCoeffW k (op.weight i)) j % (p : ℤ)).toNat
  let lo := hofIntervalLo k v
  let hi := hofIntervalHi k v
  (List.range (k + 1)).flatMap fun q =>
    [⟨fun i => (rw i : ℤ), Int.ofNat (q * p + lo) - Int.ofNat r0⟩,
     ⟨fun i => -((rw i : ℤ)), Int.ofNat r0 - Int.ofNat (q * p + hi)⟩]

/-- Executable single-prime symmetric-truncation Hofmeister bundle for `op : IntThreshold.Op`
with bit-width bound `B` and precision `t`. -/
@[expose] def hofAtomicBundle (op : IntThreshold.Op) (B t : ℕ) : HofAtomicBundle op.arity :=
  let k := op.arity
  let J := hofShiftCount k B
  let P := hofPrimePool k t
  let gates :=
    P.flatMap fun p =>
      (List.range J).flatMap fun j =>
        (List.range (k + 1)).flatMap fun idx =>
          hofBlockGates op p j (idx + 1)
  ⟨gates, t * J * (k + 1) ^ 2, t⟩

/-! ### 2. Single-prime symmetric-truncation arithmetic and bundle sandwich -/

private theorem sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  simpa [List.toFinset_range] using (List.sum_toFinset f List.nodup_range).symm

private theorem trunc2_zero (z : ℤ) : trunc2 z 0 = z := by
  unfold trunc2
  simp only [pow_zero, Nat.div_one]
  split_ifs with h
  · exact Int.natAbs_of_nonneg h
  · have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h); omega

private theorem trunc2_eq_zero_of_lt {z : ℤ} {j : ℕ} (h : z.natAbs < 2 ^ j) :
    trunc2 z j = 0 := by
  unfold trunc2; rw [Nat.div_eq_of_lt h]; simp only [Nat.cast_zero, neg_zero, ite_self]

private theorem trunc2_natAbs (z : ℤ) (j : ℕ) : (trunc2 z j).natAbs = z.natAbs / 2 ^ j := by
  unfold trunc2; split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

private theorem trunc2_step_natAbs_le (z : ℤ) (j : ℕ) :
    (trunc2 z j - 2 * trunc2 z (j + 1)).natAbs ≤ 1 := by
  unfold trunc2
  have hdiv : z.natAbs / 2 ^ (j + 1) = (z.natAbs / 2 ^ j) / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  split_ifs <;> (rw [hdiv]; omega)

private def hofA (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  trunc2 (hofCoeff0 op.arity op.bias) j +
    ∑ i : Fin op.arity, trunc2 (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ)

private def hofDelta (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  hofA op j x - 2 * hofA op (j + 1) x

private def hofM (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) : ℤ :=
  hofA op j x + (2 * (op.arity : ℤ) + 1) * hofA op (j + 1) x

private theorem hofA_zero_eq (op : IntThreshold.Op) (x : BitString op.arity) :
    hofA op 0 x = ((op.arity + 2 : ℕ) : ℤ) *
      (2 * (∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ)) - (2 * op.bias + 1)) := by
  unfold hofA hofCoeff0 hofCoeffW
  simp only [trunc2_zero]
  rw [show (∑ i : Fin op.arity, 2 * ((op.arity + 2 : ℕ) : ℤ) * op.weight i * ((x i).toNat : ℤ)) =
      2 * ((op.arity + 2 : ℕ) : ℤ) * (∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ)) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  ring

private theorem hofA_zero_ge_of_true (op : IntThreshold.Op) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = true) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op 0 x := by
  rw [hofA_zero_eq]
  have hlt : op.bias < ∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ) :=
    of_decide_eq_true (by simpa only [IntThreshold.interpretation] using hx)
  nlinarith only [hlt]

private theorem hofA_zero_le_of_false (op : IntThreshold.Op) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = false) :
    hofA op 0 x ≤ -((op.arity + 2 : ℕ) : ℤ) := by
  rw [hofA_zero_eq]
  have hnot : ¬ op.bias < ∑ i : Fin op.arity, op.weight i * ((x i).toNat : ℤ) :=
    of_decide_eq_false (by simpa only [IntThreshold.interpretation] using hx)
  nlinarith only [hnot]

private theorem hofCoeff_mul_lt {arity B c : ℕ} (hc : c < 2 * 2 ^ B) :
    (arity + 2) * c < 2 ^ hofShiftCount arity B := by
  have hlog := Nat.lt_pow_succ_log_self one_lt_two (3 * arity + 6)
  rw [hofShiftCount, Nat.add_assoc, pow_add]
  calc (arity + 2) * c
      < (arity + 2) * (2 * 2 ^ B) := Nat.mul_lt_mul_of_pos_left hc (by omega)
    _ = 2 ^ B * (2 * arity + 4) := by ring
    _ < 2 ^ B * 2 ^ (Nat.log 2 (3 * arity + 6) + 1) :=
        Nat.mul_lt_mul_of_pos_left (lt_trans (by omega) hlog) (by positivity)

private theorem hofCoeff0_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) :
    (hofCoeff0 op.arity op.bias).natAbs < 2 ^ hofShiftCount op.arity B := by
  have hb : op.bias.natAbs < 2 ^ B :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) ((le_max_left _ _).trans hB))
  rw [hofCoeff0, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  exact hofCoeff_mul_lt (by omega)

private theorem hofCoeffW_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (i : Fin op.arity) :
    (hofCoeffW op.arity (op.weight i)).natAbs < 2 ^ hofShiftCount op.arity B := by
  have hw1 : (op.weight i).natAbs.size ≤ B :=
    (List.mem_le_foldl_max (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans ((le_max_right _ _).trans hB)
  have hw : (op.weight i).natAbs < 2 ^ B :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) hw1)
  rw [hofCoeffW, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
    show (2 : ℤ).natAbs = 2 from rfl,
    show 2 * (op.arity + 2) * (op.weight i).natAbs = (op.arity + 2) * (2 * (op.weight i).natAbs) by
      ring]
  exact hofCoeff_mul_lt (by omega)

private theorem hofA_shiftCount_eq_zero (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (x : BitString op.arity) :
    hofA op (hofShiftCount op.arity B) x = 0 := by
  unfold hofA
  rw [trunc2_eq_zero_of_lt (hofCoeff0_natAbs_lt op hB), zero_add]
  exact Finset.sum_eq_zero fun i _ => by
    rw [trunc2_eq_zero_of_lt (hofCoeffW_natAbs_lt op hB i), zero_mul]

private theorem hofDelta_natAbs_le (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) :
    (hofDelta op j x).natAbs ≤ op.arity + 1 := by
  have hrew : hofDelta op j x =
      (trunc2 (hofCoeff0 op.arity op.bias) j - 2 * trunc2 (hofCoeff0 op.arity op.bias) (j + 1)) +
        ∑ i : Fin op.arity,
          (trunc2 (hofCoeffW op.arity (op.weight i)) j -
            2 * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) * ((x i).toNat : ℤ) := by
    unfold hofDelta hofA
    rw [mul_add, Finset.mul_sum,
      show (∑ i : Fin op.arity,
          (trunc2 (hofCoeffW op.arity (op.weight i)) j -
            2 * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) * ((x i).toNat : ℤ)) =
        (∑ i : Fin op.arity, trunc2 (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ)) -
          ∑ i : Fin op.arity,
            2 * (trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1) * ((x i).toNat : ℤ)) by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    ring
  rw [hrew]
  have h0 := trunc2_step_natAbs_le (hofCoeff0 op.arity op.bias) j
  have hsum : (∑ i : Fin op.arity,
      (trunc2 (hofCoeffW op.arity (op.weight i)) j -
        2 * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) * ((x i).toNat : ℤ)).natAbs ≤
      op.arity := by
    refine (Int.natAbs_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ => 1) fun i _ => ?_).trans (by simp))
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hi := trunc2_step_natAbs_le (hofCoeffW op.arity (op.weight i)) j
    cases x i
    · simp
    · simpa using hi
  exact (Int.natAbs_add_le _ _).trans
    ((Nat.add_le_add h0 hsum).trans_eq (Nat.add_comm _ _))

private theorem hofA_downward (op : IntThreshold.Op) {r j : ℕ} (hrj : r ≤ j)
    (x : BitString op.arity) (h : ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op r x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hrj
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hd := hofDelta_natAbs_le op (r + m) x
    have hdef : hofA op (r + m) x = 2 * hofA op (r + m + 1) x + hofDelta op (r + m) x := by
      unfold hofDelta; ring
    exact ih (Nat.le_add_right r m) (by rw [show r + (m + 1) = r + m + 1 by omega] at h; omega)

private theorem hofM_eq_linear (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) :
    hofM op j x =
      hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j +
        ∑ i : Fin op.arity,
          hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ) := by
  unfold hofM hofA hofMixedCoeff
  rw [mul_add, Finset.mul_sum,
    show (∑ i : Fin op.arity,
        (trunc2 (hofCoeffW op.arity (op.weight i)) j +
          (2 * (op.arity : ℤ) + 1) * trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1)) *
          ((x i).toNat : ℤ)) =
      (∑ i : Fin op.arity, trunc2 (hofCoeffW op.arity (op.weight i)) j * ((x i).toNat : ℤ)) +
        ∑ i : Fin op.arity, (2 * (op.arity : ℤ) + 1) *
          (trunc2 (hofCoeffW op.arity (op.weight i)) (j + 1) * ((x i).toNat : ℤ)) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
  ring

private theorem hofM_eq_packed (op : IntThreshold.Op) (j : ℕ) (x : BitString op.arity) :
    hofM op j x = (2 * (op.arity : ℤ) + 3) * hofA op (j + 1) x + hofDelta op j x := by
  unfold hofM hofDelta; ring

private theorem hofInterval_param_iff (k v t : ℕ) :
    (hofIntervalLo k v ≤ t ∧ t ≤ hofIntervalHi k v) ↔
      ∃ d : ℤ, ((k + 2 : ℤ) - 2 * (v : ℤ) ≤ d ∧ d ≤ (k + 1 : ℤ)) ∧
        (t : ℤ) = (2 * (k : ℤ) + 3) * (v : ℤ) + d := by
  unfold hofIntervalLo hofIntervalHi
  constructor
  · rintro ⟨hlo, hhi⟩
    have hloZ : ((2 * k + 1) * v + k + 2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast hlo
    have hhiZ : (t : ℤ) ≤ ((2 * k + 3) * v + k + 1 : ℤ) := by exact_mod_cast hhi
    exact ⟨(t : ℤ) - (2 * (k : ℤ) + 3) * (v : ℤ),
      ⟨by nlinarith only [hloZ], by nlinarith only [hhiZ]⟩, by ring⟩
  · rintro ⟨d, ⟨hd1, hd2⟩, ht⟩
    exact ⟨by exact_mod_cast
        (by nlinarith only [hd1, ht] : ((2 * k + 1) * v + k + 2 : ℤ) ≤ (t : ℤ)),
      by exact_mod_cast
        (by nlinarith only [hd2, ht] : (t : ℤ) ≤ ((2 * k + 3) * v + k + 1 : ℤ))⟩

private theorem hofM_eq_interval_target_iff (op : IntThreshold.Op) (j : ℕ)
    (x : BitString op.arity) {v t : ℕ} (hv2 : v ≤ op.arity + 1)
    (ht1 : hofIntervalLo op.arity v ≤ t) (ht2 : t ≤ hofIntervalHi op.arity v) :
    hofM op j x = (t : ℤ) ↔
      hofA op (j + 1) x = (v : ℤ) ∧
        hofDelta op j x = (t : ℤ) - (2 * (op.arity : ℤ) + 3) * (v : ℤ) := by
  have hd_abs := hofDelta_natAbs_le op j x
  obtain ⟨d, ⟨hd1, hd2⟩, ht_eq⟩ := (hofInterval_param_iff op.arity v t).mp ⟨ht1, ht2⟩
  rw [hofM_eq_packed, ht_eq]
  constructor
  · intro heq
    have hmul : (2 * (op.arity : ℤ) + 3) * (hofA op (j + 1) x - (v : ℤ)) =
        d - hofDelta op j x := by linarith
    have hzero : hofA op (j + 1) x - (v : ℤ) = 0 := by
      by_contra hne
      have h2 : 2 * op.arity + 3 ≤
          ((2 * (op.arity : ℤ) + 3) * (hofA op (j + 1) x - (v : ℤ))).natAbs := by
        rw [Int.natAbs_mul, show (2 * (op.arity : ℤ) + 3).natAbs = 2 * op.arity + 3 by omega]
        exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hne)
      rw [hmul] at h2
      omega
    exact ⟨by omega, by nlinarith only [hmul, hzero]⟩
  · rintro ⟨hA, hD⟩
    nlinarith only [hA, hD]

private theorem hofM_eq_interval_implies_transition (op : IntThreshold.Op) (j : ℕ)
    (x : BitString op.arity) {v t : ℕ} (hv2 : v ≤ op.arity + 1)
    (ht1 : hofIntervalLo op.arity v ≤ t) (ht2 : t ≤ hofIntervalHi op.arity v)
    (hM : hofM op j x = (t : ℤ)) :
    ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x ∧ hofA op (j + 1) x ≤ ((op.arity + 1 : ℕ) : ℤ) := by
  obtain ⟨hA, hD⟩ := (hofM_eq_interval_target_iff op j x hv2 ht1 ht2).mp hM
  have ht1Z : ((2 * (op.arity : ℤ) + 1) * (v : ℤ) + (op.arity : ℤ) + 2) ≤ (t : ℤ) := by
    exact_mod_cast ht1
  have hdef : hofA op j x = 2 * hofA op (j + 1) x + hofDelta op j x := by
    unfold hofDelta
    ring
  exact ⟨by push_cast; nlinarith only [hA, hD, ht1Z, hdef], by omega⟩

private theorem hofTransition_exists_of_true (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (x : BitString op.arity)
    (hx : IntThreshold.interpretation op x = true) :
    ∃ j < hofShiftCount op.arity B,
      ∃ v, 1 ≤ v ∧ v ≤ op.arity + 1 ∧
        ∃ t, hofIntervalLo op.arity v ≤ t ∧ t ≤ hofIntervalHi op.arity v ∧
          hofM op j x = (t : ℤ) := by
  set J := hofShiftCount op.arity B
  have hJ : ¬ ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op J x := by
    rw [hofA_shiftCount_eq_zero op hB x]; omega
  have hex : ∃ j < J, ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x ∧
      hofA op (j + 1) x ≤ ((op.arity + 1 : ℕ) : ℤ) := by
    suffices ∀ m ≤ J, ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op (J - m) x →
        ∃ j < J, ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op j x ∧
          hofA op (j + 1) x ≤ ((op.arity + 1 : ℕ) : ℤ) from
      this J le_rfl (by simpa using hofA_zero_ge_of_true op x hx)
    intro m; induction m with
    | zero => intro _ hm; exact absurd (by simpa using hm) hJ
    | succ m ih =>
      intro hm hcur
      by_cases hnext : ((op.arity + 2 : ℕ) : ℤ) ≤ hofA op (J - m) x
      · exact ih (by omega) hnext
      · exact ⟨J - (m + 1), by omega, hcur, by rw [show J - (m + 1) + 1 = J - m by omega]; omega⟩
  obtain ⟨j, hj, hAj, hAj1⟩ := hex
  have hd_abs := hofDelta_natAbs_le op j x
  have hdef : hofA op j x = 2 * hofA op (j + 1) x + hofDelta op j x := by unfold hofDelta; ring
  set v : ℕ := (hofA op (j + 1) x).toNat
  have hv_eq : (v : ℤ) = hofA op (j + 1) x := Int.toNat_of_nonneg (by omega)
  have hM_nn : 0 ≤ hofM op j x := by
    rw [hofM_eq_packed]
    have hd_rng : -((op.arity : ℤ) + 1) ≤ hofDelta op j x := by omega
    have hv1 : (1 : ℤ) ≤ hofA op (j + 1) x := by omega
    have hk0 : (0 : ℤ) ≤ (op.arity : ℤ) := Nat.cast_nonneg _
    nlinarith only [hv1, hd_rng, hk0]
  set t : ℕ := (hofM op j x).toNat
  have ht_eq : (t : ℤ) = hofM op j x := Int.toNat_of_nonneg hM_nn
  refine ⟨j, hj, v, by omega, by omega, t, ?_, ?_, ht_eq.symm⟩
  · rw [hofM_eq_packed] at ht_eq
    have hAj' : (op.arity : ℤ) + 2 ≤ hofA op j x := by exact_mod_cast hAj
    exact_mod_cast (by
      unfold hofIntervalLo
      push_cast
      nlinarith only [ht_eq, hv_eq, hdef, hAj'] :
      ((hofIntervalLo op.arity v : ℕ) : ℤ) ≤ (t : ℤ))
  · rw [hofM_eq_packed] at ht_eq
    have hd_rng : hofDelta op j x ≤ (op.arity : ℤ) + 1 := by omega
    exact_mod_cast (by
      unfold hofIntervalHi
      push_cast
      nlinarith only [ht_eq, hv_eq, hd_rng] :
      (t : ℤ) ≤ ((hofIntervalHi op.arity v : ℕ) : ℤ))

private theorem hofTransition_unique (op : IntThreshold.Op) (x : BitString op.arity)
    {j₁ j₂ v₁ v₂ t₁ t₂ : ℕ}
    (hv₁ : 1 ≤ v₁ ∧ v₁ ≤ op.arity + 1) (hv₂ : 1 ≤ v₂ ∧ v₂ ≤ op.arity + 1)
    (ht₁ : hofIntervalLo op.arity v₁ ≤ t₁ ∧ t₁ ≤ hofIntervalHi op.arity v₁)
    (ht₂ : hofIntervalLo op.arity v₂ ≤ t₂ ∧ t₂ ≤ hofIntervalHi op.arity v₂)
    (hM₁ : hofM op j₁ x = (t₁ : ℤ)) (hM₂ : hofM op j₂ x = (t₂ : ℤ)) :
    j₁ = j₂ ∧ v₁ = v₂ ∧ t₁ = t₂ := by
  obtain ⟨h1a, h1b⟩ := hofM_eq_interval_implies_transition op j₁ x hv₁.2 ht₁.1 ht₁.2 hM₁
  obtain ⟨h2a, h2b⟩ := hofM_eq_interval_implies_transition op j₂ x hv₂.2 ht₂.1 ht₂.2 hM₂
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · have := hofA_downward op (show j₁ + 1 ≤ j₂ by omega) x h2a; omega
    · exact heq
    · have := hofA_downward op (show j₂ + 1 ≤ j₁ by omega) x h1a; omega
  subst hj
  obtain ⟨hAv1, _⟩ := (hofM_eq_interval_target_iff op j₁ x hv₁.2 ht₁.1 ht₁.2).mp hM₁
  obtain ⟨hAv2, _⟩ := (hofM_eq_interval_target_iff op j₁ x hv₂.2 ht₂.1 ht₂.2).mp hM₂
  exact ⟨rfl, by omega, by omega⟩

private theorem hofDiff_natAbs_lt (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (j : ℕ) (x : BitString op.arity)
    {v t : ℕ} (hv2 : v ≤ op.arity + 1) (ht2 : t ≤ hofIntervalHi op.arity v) :
    (hofM op j x - (t : ℤ)).natAbs < 2 ^ hofLogBound op.arity B := by
  let J := hofShiftCount op.arity B
  have hA_le (r : ℕ) : (hofA op r x).natAbs ≤ (op.arity + 1) * (2 ^ J / 2 ^ r) := by
    have h0 : (trunc2 (hofCoeff0 op.arity op.bias) r).natAbs ≤ 2 ^ J / 2 ^ r := by
      rw [trunc2_natAbs]; exact Nat.div_le_div_right (hofCoeff0_natAbs_lt op hB).le
    have hs : (∑ i : Fin op.arity,
        trunc2 (hofCoeffW op.arity (op.weight i)) r * ((x i).toNat : ℤ)).natAbs ≤
        op.arity * (2 ^ J / 2 ^ r) := by
      refine (Int.natAbs_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ => 2 ^ J / 2 ^ r) fun i _ => ?_).trans (by simp))
      rw [Int.natAbs_mul, trunc2_natAbs, Int.natAbs_natCast]
      cases x i
      · simp
      · simpa using Nat.div_le_div_right (hofCoeffW_natAbs_lt op hB i).le
    have htri := Int.natAbs_add_le (trunc2 (hofCoeff0 op.arity op.bias) r)
      (∑ i : Fin op.arity, trunc2 (hofCoeffW op.arity (op.weight i)) r * ((x i).toNat : ℤ))
    unfold hofA
    linarith
  have hAj : (hofA op j x).natAbs ≤ (op.arity + 1) * 2 ^ J :=
    (hA_le j).trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  have hAj1_mul2 : 2 * (hofA op (j + 1) x).natAbs ≤ (op.arity + 1) * 2 ^ J := by
    have hdiv : 2 * (2 ^ J / 2 ^ (j + 1)) ≤ 2 ^ J := by
      have : 2 ^ J / 2 ^ (j + 1) ≤ 2 ^ J / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right (Nat.div_le_self _ _)
      omega
    calc 2 * (hofA op (j + 1) x).natAbs
        ≤ (op.arity + 1) * (2 * (2 ^ J / 2 ^ (j + 1))) := by
          have := hA_le (j + 1)
          linarith
      _ ≤ (op.arity + 1) * 2 ^ J := Nat.mul_le_mul_left _ hdiv
  have hM2 : 2 * (hofM op j x).natAbs ≤ (2 * op.arity + 3) * (op.arity + 1) * 2 ^ J := by
    have h1 := Int.natAbs_add_le (hofA op j x) ((2 * (op.arity : ℤ) + 1) * hofA op (j + 1) x)
    rw [Int.natAbs_mul, show (2 * (op.arity : ℤ) + 1).natAbs = 2 * op.arity + 1 by omega] at h1
    unfold hofM
    nlinarith only [hAj, hAj1_mul2, h1]
  have hJ_gt : 3 * op.arity + 6 < 2 ^ J :=
    (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by dsimp only [J, hofShiftCount]; omega))
  have ht2_lt : 2 * t < 2 * (op.arity + 1) * 2 ^ J := by
    have ht_le : t ≤ (2 * op.arity + 4) * (op.arity + 1) := by
      unfold hofIntervalHi at ht2
      nlinarith only [hv2, ht2]
    nlinarith only [ht_le, hJ_gt]
  have hsub : (hofM op j x - (t : ℤ)).natAbs ≤ (hofM op j x).natAbs + t := by
    simpa using Int.natAbs_sub_le (hofM op j x) (t : ℤ)
  have hdiff_lt : (hofM op j x - (t : ℤ)).natAbs < (op.arity + 3) ^ 2 * 2 ^ J := by
    nlinarith only [hM2, ht2_lt, hsub]
  calc (hofM op j x - (t : ℤ)).natAbs
      < (op.arity + 3) ^ 2 * 2 ^ J := hdiff_lt
    _ < 2 ^ (Nat.log 2 ((op.arity + 3) ^ 2) + 1) * 2 ^ J :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self one_lt_two _) (by positivity)
    _ = 2 ^ hofLogBound op.arity B := by
        dsimp only [hofLogBound, J]; rw [mul_comm, ← pow_add, Nat.add_assoc]

private theorem hofBlockGates_sum_eq (op : IntThreshold.Op) {p j v : ℕ}
    (hp : hofPrimeFloor op.arity < p) (hv1 : 1 ≤ v) (hv2 : v ≤ op.arity + 1)
    (x : BitString op.arity) :
    ((hofBlockGates op p j v).map fun g => (g.eval x).toNat).sum =
      (op.arity + 1) +
        (decide (hofIntervalLo op.arity v ≤ (hofM op j x % (p : ℤ)).toNat ∧
          (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi op.arity v)).toNat := by
  have hp_pos : 0 < p := by unfold hofPrimeFloor at hp; omega
  have hpZ_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  have hmod_lt (z : ℤ) : (z % (p : ℤ)).toNat < p :=
    (Int.toNat_lt (Int.emod_nonneg z hpZ_pos.ne')).mpr (Int.emod_lt_of_pos z hpZ_pos)
  have hmod_eq (z : ℤ) : ((z % (p : ℤ)).toNat : ℤ) ≡ z [ZMOD (p : ℤ)] :=
    (Int.toNat_of_nonneg (Int.emod_nonneg z hpZ_pos.ne')).symm ▸ Int.mod_modEq z (p : ℤ)
  let r0 : ℕ := (hofMixedCoeff op.arity (hofCoeff0 op.arity op.bias) j % (p : ℤ)).toNat
  let rw : Fin op.arity → ℕ := fun i =>
    (hofMixedCoeff op.arity (hofCoeffW op.arity (op.weight i)) j % (p : ℤ)).toNat
  let R : ℕ := r0 + ∑ i : Fin op.arity, rw i * (x i).toNat
  have hR_lt : R < (op.arity + 1) * p :=
    calc R < p + ∑ _i : Fin op.arity, p :=
          Nat.add_lt_add_of_lt_of_le (hmod_lt _) (Finset.sum_le_sum fun i _ => by
            cases x i <;> simp [rw, (hmod_lt _).le])
      _ = (op.arity + 1) * p := by simp [add_mul, add_comm]
  have hR_mod : R % p = (hofM op j x % (p : ℤ)).toNat := by
    have hcong : (R : ℤ) ≡ hofM op j x [ZMOD (p : ℤ)] := by
      dsimp only [R]; rw [Nat.cast_add, hofM_eq_linear, Nat.cast_sum]
      exact (hmod_eq _).add (Int.ModEq.sum fun i _ => by
        simpa only [Nat.cast_mul] using (hmod_eq _).mul_right _)
    rw [← show (R : ℤ) % (p : ℤ) = hofM op j x % (p : ℤ) from hcong,
      ← Int.natCast_emod, Int.toNat_natCast]
  let lo := hofIntervalLo op.arity v
  let hi := hofIntervalHi op.arity v
  have hlo_le_hi : lo ≤ hi := by
    dsimp only [lo, hi, hofIntervalLo, hofIntervalHi]
    nlinarith only [hv1]
  have hhi_lt_p : hi < p := by
    dsimp only [hi, hofIntervalHi]
    unfold hofPrimeFloor at hp
    nlinarith only [hp, hv2]
  have hterm (q : ℕ) :
      (intLtfEval (fun i => (rw i : ℤ)) (Int.ofNat (q * p + lo) - Int.ofNat r0) x).toNat +
      (intLtfEval (fun i => -((rw i : ℤ))) (Int.ofNat r0 - Int.ofNat (q * p + hi)) x).toNat =
        1 + (decide (q * p + lo ≤ R ∧ R ≤ q * p + hi)).toNat := by
    unfold intLtfEval
    simp only [neg_mul, Finset.sum_neg_distrib, ← Nat.cast_mul, ← Nat.cast_sum]
    rw [show decide (Int.ofNat (q * p + lo) - Int.ofNat r0 ≤
          ((∑ i : Fin op.arity, rw i * (x i).toNat : ℕ) : ℤ)) = decide (q * p + lo ≤ R) from
        decide_eq_decide.mpr (by simp only [Int.ofNat_eq_natCast, R]; omega),
      show decide (Int.ofNat r0 - Int.ofNat (q * p + hi) ≤
          -((∑ i : Fin op.arity, rw i * (x i).toNat : ℕ) : ℤ)) = decide (R ≤ q * p + hi) from
        decide_eq_decide.mpr (by simp only [Int.ofNat_eq_natCast, R]; omega)]
    by_cases ha : q * p + lo ≤ R <;> by_cases hb : R ≤ q * p + hi <;> simp [ha, hb]
    omega
  unfold hofBlockGates
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, sum_map_range,
    Finset.sum_congr rfl fun q _ => by
      simp only [Function.comp_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, HofAtomicGate.eval]
      exact hterm q,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, ← hR_mod]
  congr 1
  have hiff (q : ℕ) :
      (q * p + lo ≤ R ∧ R ≤ q * p + hi) ↔ (q = R / p ∧ lo ≤ R % p ∧ R % p ≤ hi) := by
    have hdm : R / p * p + R % p = R := by rw [mul_comm]; exact Nat.div_add_mod R p
    have hml := Nat.mod_lt R hp_pos
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨hq, h1, h2⟩ =>
      ⟨by nlinarith only [hq, h1, hdm], by nlinarith only [hq, h2, hdm]⟩⟩
    have hq : q = R / p := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : q * p + p ≤ R / p * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p h
        omega
      · have : R / p * p + p ≤ q * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p h
        omega
    subst hq
    exact ⟨rfl, by nlinarith only [h1, hdm], by nlinarith only [h2, hdm]⟩
  rw [Finset.sum_eq_single_of_mem (R / p)
    (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp_pos).mpr hR_lt))]
  · simp only [hiff, true_and]
    rfl
  · exact fun q _ hne => by
      rw [decide_eq_false (by rw [hiff]; rintro ⟨rfl, _⟩; exact hne rfl)]
      rfl

private theorem hofModInterval_iff_exists_dvd {k v p : ℕ} {M : ℤ}
    (hp : hofPrimeFloor k < p) (hv2 : v ≤ k + 1) :
    (hofIntervalLo k v ≤ (M % (p : ℤ)).toNat ∧ (M % (p : ℤ)).toNat ≤ hofIntervalHi k v) ↔
      ∃ t ∈ Finset.Icc (hofIntervalLo k v) (hofIntervalHi k v), (p : ℤ) ∣ M - (t : ℤ) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := by unfold hofPrimeFloor at hp; omega
  have hhi_lt : hofIntervalHi k v < p := by
    unfold hofIntervalHi hofPrimeFloor at *
    nlinarith only [hp, hv2]
  have hmod_nn := Int.emod_nonneg M hp_pos.ne'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(M % (p : ℤ)).toNat, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
    rw [Int.toNat_of_nonneg hmod_nn]
    exact ⟨M / (p : ℤ), by have := Int.emod_add_mul_ediv M (p : ℤ); linarith⟩
  · rintro ⟨t, ht, hdvd⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
    have hcong : M % (p : ℤ) = (t : ℤ) % (p : ℤ) :=
      (Int.modEq_iff_dvd.mpr (by simpa [dvd_sub_comm] using hdvd)).symm
    rw [hcong, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    exact ⟨h1, h2⟩

private theorem card_hofPrimePool_dvd_le {k t L : ℕ} {z : ℤ} (hz : z ≠ 0) (hlt : z.natAbs < 2 ^ L) :
    ((hofPrimePool k t).toFinset.filter fun p : ℕ => (p : ℤ) ∣ z).card ≤
      L / max 1 (Nat.log 2 (hofPrimeFloor k + 1)) := by
  set S := (hofPrimePool k t).toFinset.filter fun p : ℕ => (p : ℤ) ∣ z
  have hlogPos : 1 ≤ Nat.log 2 (hofPrimeFloor k + 1) :=
    Nat.log_pos one_lt_two (by unfold hofPrimeFloor; nlinarith only)
  have hprod : (2 ^ Nat.log 2 (hofPrimeFloor k + 1)) ^ S.card ≤ z.natAbs :=
    (by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p hp =>
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)).trans
          (mem_hofPrimePool_spec (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).2.1
      : (2 ^ Nat.log 2 (hofPrimeFloor k + 1)) ^ S.card ≤ ∏ p ∈ S, p).trans
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
        (Finset.prod_primes_dvd _ (fun p hp =>
          (mem_hofPrimePool_spec (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).1.prime)
          fun p hp => Int.natCast_dvd.mp (Finset.mem_filter.mp hp).2))
  have hpow : 2 ^ (Nat.log 2 (hofPrimeFloor k + 1) * S.card) < 2 ^ L := by
    rw [pow_mul]
    exact lt_of_le_of_lt hprod hlt
  have hmul := (Nat.pow_lt_pow_iff_right one_lt_two).mp hpow
  rw [max_eq_right hlogPos]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)

/-- Single-prime Hofmeister bundle sandwich: when `intThresholdBitWidth op ≤ B`, the raw sum of
active bundle gates satisfies
`offset + t * op(x) ≤ sum ≤ offset + t * op(x) + hofCollisionBound`. -/
theorem hitCount_hofAtomicBundle_bounds (op : IntThreshold.Op) {B : ℕ}
    (hB : intThresholdBitWidth op ≤ B) (t : ℕ) (x : BitString op.arity) :
    let b := hofAtomicBundle op B t
    let rawSum := (b.gates.map fun g => (g.eval x).toNat).sum
    b.offset + t * (IntThreshold.interpretation op x).toNat ≤ rawSum ∧
      rawSum ≤ b.offset + t * (IntThreshold.interpretation op x).toNat +
        hofCollisionBound op.arity B := by
  let k := op.arity
  let J := hofShiftCount k B
  let Pfin := (hofPrimePool k t).toFinset
  let I (idx : ℕ) : Finset ℕ := Finset.Icc (hofIntervalLo k (idx + 1)) (hofIntervalHi k (idx + 1))
  let hit (p j idx : ℕ) : ℕ :=
    (decide (hofIntervalLo k (idx + 1) ≤ (hofM op j x % (p : ℤ)).toNat ∧
      (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi k (idx + 1))).toNat
  have hP_card : Pfin.card = t :=
    (List.toFinset_card_of_nodup (nodup_hofPrimePool k t)).trans (length_hofPrimePool k t)
  have hraw : ((hofAtomicBundle op B t).gates.map fun g => (g.eval x).toNat).sum =
      (hofAtomicBundle op B t).offset +
        ∑ p ∈ Pfin, ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), hit p j idx := by
    dsimp only [hofAtomicBundle]
    rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
      ← List.sum_toFinset _ (nodup_hofPrimePool k t)]
    trans ∑ p ∈ Pfin, (J * (k + 1) ^ 2 +
        ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), hit p j idx)
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp_gt := (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1
      have hinner (j : ℕ) : (((List.range (op.arity + 1)).flatMap fun idx =>
            hofBlockGates op p j (idx + 1)).map fun g => (g.eval x).toNat).sum =
          (op.arity + 1) ^ 2 + ∑ idx ∈ Finset.range (op.arity + 1), hit p j idx := by
        rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, sum_map_range]
        dsimp only [Function.comp_apply]
        rw [Finset.sum_congr rfl fun idx hidx =>
          hofBlockGates_sum_eq op hp_gt (Nat.succ_pos _)
            (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx))) x]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← sq]
      rw [Function.comp_apply, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
        sum_map_range]
      dsimp only [Function.comp_apply]
      rw [Finset.sum_congr rfl fun j _ => hinner j]
      simp [Finset.sum_add_distrib, J, k]
    · simp [Finset.sum_add_distrib, hP_card, mul_assoc, J, k]
  dsimp only
  rw [hraw]
  constructor
  · refine Nat.add_le_add_left ?_ _
    cases hx : IntThreshold.interpretation op x with
    | false => exact Nat.zero_le _
    | true =>
      obtain ⟨j0, hj0, v0, hv01, hv02, t0, ht01, ht02, hM0⟩ :=
        hofTransition_exists_of_true op hB x hx
      rw [Bool.toNat_true, mul_one, ← hP_card, show Pfin.card = ∑ _p ∈ Pfin, 1 by simp]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_gt := (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1
      have ht0_lt : t0 < p := by
        unfold hofIntervalHi hofPrimeFloor at *
        nlinarith only [hp_gt, hv02, ht02]
      have h1 : 1 = hit p j0 (v0 - 1) := by
        dsimp only [hit]
        rw [Nat.sub_add_cancel hv01, hM0, Int.emod_eq_of_lt (by omega) (by omega),
          Int.toNat_natCast, decide_eq_true ⟨ht01, ht02⟩]
        rfl
      exact h1.le.trans ((Finset.single_le_sum (f := fun idx => hit p j0 idx)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by dsimp only [k]; omega))).trans
        (Finset.single_le_sum (f := fun j => ∑ idx ∈ Finset.range (k + 1), hit p j idx)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj0)))
  · rw [Nat.add_assoc]
    refine Nat.add_le_add_left ?_ _
    set perWrong := hofLogBound k B / max 1 (Nat.log 2 (hofPrimeFloor k + 1))
    have hH_swap : (∑ p ∈ Pfin, ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), hit p j idx) ≤
        ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
          (if hofM op j x = (tv : ℤ) then t else perWrong) := by
      calc _ ≤ ∑ p ∈ Pfin, ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
              (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun idx hidx => by
                have hp_gt := (mem_hofPrimePool_spec (List.mem_toFinset.mp hp)).2.1
                have hidx_lt := Finset.mem_range.mp hidx
                dsimp only [hit]
                by_cases hh : hofIntervalLo k (idx + 1) ≤ (hofM op j x % (p : ℤ)).toNat ∧
                    (hofM op j x % (p : ℤ)).toNat ≤ hofIntervalHi k (idx + 1)
                · obtain ⟨tv, htv, hdvd⟩ := (hofModInterval_iff_exists_dvd hp_gt (by omega)).mp hh
                  simpa [hh, hdvd] using Finset.single_le_sum
                    (f := fun tv : ℕ => (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat)
                    (fun _ _ => Nat.zero_le _) htv
                · rw [decide_eq_false hh]
                  exact Nat.zero_le _
        _ = ∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
              ∑ p ∈ Pfin, (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun idx hidx =>
            Finset.sum_le_sum fun tv htv => by
              rw [show (∑ p ∈ Pfin, (decide ((p : ℤ) ∣ hofM op j x - (tv : ℤ))).toNat) =
                  (Pfin.filter fun p : ℕ => (p : ℤ) ∣ hofM op j x - (tv : ℤ)).card by
                rw [Finset.card_filter]
                exact Finset.sum_congr rfl fun p _ => by
                  by_cases h : (p : ℤ) ∣ hofM op j x - (tv : ℤ) <;> simp [h]]
              split_ifs with heq
              · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hP_card
              · exact card_hofPrimePool_dvd_le (sub_ne_zero.mpr heq)
                  (hofDiff_natAbs_lt op hB j x (v := idx + 1)
                    (by have := Finset.mem_range.mp hidx; dsimp only [k] at this; omega)
                    (Finset.mem_Icc.mp htv).2)
    have hcard_inner : (∑ idx ∈ Finset.range (k + 1), (I idx).card) = (k + 1) * (k + 2) := by
      have htwo (N : ℕ) : (∑ idx ∈ Finset.range N, 2 * (idx + 1)) = N * (N + 1) := by
        induction N with | zero => rfl | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      have hlen (idx : ℕ) : (I idx).card = 2 * (idx + 1) := by
        rw [Nat.card_Icc]
        have : hofIntervalHi k (idx + 1) + 1 = hofIntervalLo k (idx + 1) + 2 * (idx + 1) := by
          unfold hofIntervalLo hofIntervalHi
          ring
        omega
      simpa only [hlen] using htwo (k + 1)
    have hsplit : (∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
          (if hofM op j x = (tv : ℤ) then t else perWrong)) ≤
        (∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
          (if hofM op j x = (tv : ℤ) then t else 0)) + J * ((k + 1) * (k + 2)) * perWrong := by
      rw [show J * ((k + 1) * (k + 2)) * perWrong =
        ∑ _j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ _tv ∈ I idx, perWrong by
        simp [← Finset.sum_mul, hcard_inner, mul_assoc]]
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
    have hfirst : (∑ j ∈ Finset.range J, ∑ idx ∈ Finset.range (k + 1), ∑ tv ∈ I idx,
        (if hofM op j x = (tv : ℤ) then t else 0)) ≤
        t * (IntThreshold.interpretation op x).toNat := by
      cases hx : IntThreshold.interpretation op x with
      | false =>
        refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun idx hidx =>
          Finset.sum_eq_zero fun tv htv => ite_eq_right fun hEq => ?_).le
        have := hofA_downward op (Nat.zero_le j) x (hofM_eq_interval_implies_transition op j x
          (by have := Finset.mem_range.mp hidx; omega)
          (Finset.mem_Icc.mp htv).1 (Finset.mem_Icc.mp htv).2 hEq).1
        have := hofA_zero_le_of_false op x hx
        omega
      | true =>
        obtain ⟨j0, hj0, v0, hv01, hv02, t0, ht01, ht02, hM0⟩ :=
          hofTransition_exists_of_true op hB x hx
        have huniq (j idx : ℕ) (hidx : idx ∈ Finset.range (k + 1)) (tv : ℕ) (htv : tv ∈ I idx)
            (hEq : hofM op j x = (tv : ℤ)) : j = j0 ∧ idx = v0 - 1 ∧ tv = t0 := by
          obtain ⟨rj, rv, rt⟩ := hofTransition_unique op x
            ⟨by omega, by have := Finset.mem_range.mp hidx; omega⟩ ⟨hv01, hv02⟩
            (Finset.mem_Icc.mp htv) ⟨ht01, ht02⟩ hEq hM0
          exact ⟨rj, by omega, rt⟩
        rw [Finset.sum_eq_single_of_mem j0 (Finset.mem_range.mpr hj0),
          Finset.sum_eq_single_of_mem (v0 - 1) (Finset.mem_range.mpr (by omega)),
          Finset.sum_eq_single_of_mem t0 (by
            simpa only [I, Nat.sub_add_cancel hv01] using Finset.mem_Icc.mpr ⟨ht01, ht02⟩)]
        · simp [hM0]
        · exact fun tv htv hne => ite_eq_right fun hEq =>
            hne (huniq j0 (v0 - 1) (Finset.mem_range.mpr (by omega)) tv htv hEq).2.2
        · exact fun idx hidx hne => Finset.sum_eq_zero fun tv htv =>
            ite_eq_right fun hEq => hne (huniq j0 idx hidx tv htv hEq).2.1
        · exact fun j _ hne => Finset.sum_eq_zero fun idx hidx => Finset.sum_eq_zero fun tv htv =>
            ite_eq_right fun hEq => hne (huniq j idx hidx tv htv hEq).1
    exact (hH_swap.trans hsplit).trans (Nat.add_le_add_right hfirst _)

/-! ### 3. Adversarial signed-perturbation invariance and `O(d)`-degree precision schedule -/

/-- **Adversarial signed-perturbation invariance over `ℤ`:** if `t ≥ 2 * W * E + 1` and each
perturbed coordinate `i` satisfies `t * y_i ≤ z_i ≤ t * y_i + E` while exact coordinates satisfy
`z_i = t * y_i`, and the total `ℓ₁`-weight on perturbed coordinates is at most `W`, then shifting
the scaled threshold `t * θ` down by `W * E` preserves the exact integer threshold predicate
regardless of the signs of `α i`. -/
theorem signed_perturbation_threshold_iff {k t W E : ℕ} {α : Fin k → ℤ} {θ : ℤ}
    {y : BitString k} {z : Fin k → ℤ} {perturbed : Fin k → Bool}
    (ht : 2 * W * E + 1 ≤ t)
    (hW : (∑ i : Fin k, if perturbed i then (α i).natAbs else 0) ≤ W)
    (hz : ∀ i : Fin k,
      if perturbed i then
        (t : ℤ) * ((y i).toNat : ℤ) ≤ z i ∧ z i ≤ (t : ℤ) * ((y i).toNat : ℤ) + (E : ℤ)
      else z i = (t : ℤ) * ((y i).toNat : ℤ)) :
    ((t : ℤ) * θ - (W : ℤ) * (E : ℤ) ≤ ∑ i : Fin k, α i * z i) ↔
      (θ ≤ ∑ i : Fin k, α i * ((y i).toNat : ℤ)) := by
  let e : Fin k → ℤ := fun i => z i - (t : ℤ) * ((y i).toNat : ℤ)
  have hsum : (∑ i : Fin k, α i * z i) =
      (t : ℤ) * (∑ i : Fin k, α i * ((y i).toNat : ℤ)) + ∑ i : Fin k, α i * e i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only [e]; ring
  have hitem (i : Fin k) :
      -(((if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ)) ≤ α i * e i ∧
        α i * e i ≤ (((if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ)) := by
    have hzi := hz i
    by_cases hp : perturbed i = true
    · simp only [hp, ↓reduceIte] at hzi ⊢
      have : -((α i).natAbs : ℤ) ≤ α i ∧ α i ≤ ((α i).natAbs : ℤ) := by omega
      constructor <;> dsimp only [e] <;> nlinarith only [this, hzi]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, neg_zero] at hzi ⊢
      have he0 : e i = 0 := by dsimp only [e]; omega
      rw [he0, mul_zero]
      exact ⟨le_rfl, le_rfl⟩
  have hWZ : ((∑ i : Fin k, if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) ≤ (W : ℤ) := by
    exact_mod_cast hW
  have hEnn : (0 : ℤ) ≤ (E : ℤ) := Nat.cast_nonneg E
  have herr1 : -((W : ℤ) * (E : ℤ)) ≤ ∑ i : Fin k, α i * e i :=
    (show -((W : ℤ) * (E : ℤ)) ≤
        ∑ i : Fin k, -(((if perturbed i then (α i).natAbs else 0 : ℕ) : ℤ) * (E : ℤ)) by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Nat.cast_sum]
      nlinarith only [hWZ, hEnn]).trans
      (Finset.sum_le_sum fun i _ => (hitem i).1)
  have herr2 : (∑ i : Fin k, α i * e i) ≤ (W : ℤ) * (E : ℤ) :=
    (Finset.sum_le_sum fun i _ => (hitem i).2).trans
      (by rw [← Finset.sum_mul, ← Nat.cast_sum]; nlinarith only [hWZ, hEnn])
  have htZ : 2 * (W : ℤ) * (E : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast ht
  rw [hsum]
  constructor <;> intro h <;> nlinarith only [h, herr1, herr2, htZ]

/-- Top-down layer precision schedule `t_{d - r}` indexed by distance `r` from the top layer `d`:
each step multiplies by a single quasilinear factor `O(K * E * log(...))`, giving linear `O(d)`
degree in `(K, B)` rather than `Θ(2 ^ d)`. -/
@[expose] def hofLayerPrecision (K E : ℕ) : ℕ → ℕ
  | 0 => E + 1
  | r + 1 =>
    let t := hofLayerPrecision K E r
    let W := K * hofChebyshevBound (hofPrimeFloor K + t)
    max (E + 1) (2 * W * E + 1)

/-- Maximum per-gate bottom `ℓ₁`-weight cap at distance `r` from the top layer `d`. -/
@[expose] def hofLayerWeightCap (K E r : ℕ) : ℕ :=
  K * hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K E r)

/-- `hofLayerPrecision K E r` is monotone in the collision bound `E`. -/
theorem hofLayerPrecision_mono_E {K E₁ E₂ : ℕ} (hE : E₁ ≤ E₂) :
    ∀ r, hofLayerPrecision K E₁ r ≤ hofLayerPrecision K E₂ r
  | 0 => by dsimp only [hofLayerPrecision]; omega
  | r + 1 => by
    dsimp only [hofLayerPrecision]
    have hcheb := hofChebyshevBound_mono
      (Nat.add_le_add_left (hofLayerPrecision_mono_E (K := K) hE r) (hofPrimeFloor K))
    exact max_le_max (by omega) (by gcongr)

/-- Explicit `O(d)`-degree DAG gate-count upper bound for `compileIntThrDepth d` in terms of
the five circuit parameters `(d, n, s, K, B)`. -/
@[expose] def hofDagSizeBound (d n s K B : ℕ) : ℕ :=
  let J := hofShiftCount K B
  let tMax := hofLayerPrecision K (hofCollisionCap K B) d
  n + 1 + s * (2 + 4 * tMax * J * (K + 1) ^ 2)

/-- Explicit `O(d)`-degree DAG total wire-count (`Circuit.totalFanIn`) upper bound for
`compileIntThrDepth d` in terms of `(d, n, s, K, B)`. -/
@[expose] def hofDagWireBound (d n s K B : ℕ) : ℕ :=
  let J := hofShiftCount K B
  let tMax := hofLayerPrecision K (hofCollisionCap K B) d
  let pMax := hofChebyshevBound (hofPrimeFloor K + tMax)
  let gateFanIn := max 1 (2 * K * pMax * tMax * J * (K + 1) ^ 2)
  n + (2 * tMax * J * (K + 1) ^ 2) +
    s * (4 * tMax * J * (K + 1) ^ 2 * (1 + gateFanIn))

private theorem hofChebyshevBound_step_le {K M C e t : ℕ} (hKM : K + 2 ≤ M)
    (ht : t ≤ C * M ^ e) (he : 2 ≤ e) :
    hofChebyshevBound (hofPrimeFloor K + t) ≤ (C + 4) * (2 * C + 2 * e + 14) * M ^ (e + 1) := by
  have hM_pos : 0 < M := by omega
  have hMpow_ge : M ^ 2 ≤ M ^ e := Nat.pow_le_pow_right hM_pos he
  have hF : hofPrimeFloor K ≤ 3 * M ^ 2 := by
    dsimp only [hofPrimeFloor]
    nlinarith only [hKM]
  have hm_le : hofPrimeFloor K + t + 1 ≤ (C + 4) * M ^ e := by
    have h1le : 1 ≤ M ^ e := Nat.one_le_pow _ _ hM_pos
    nlinarith only [hF, ht, hMpow_ge, h1le]
  have hlog_le : 2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4 ≤ (2 * C + 2 * e + 14) * M := by
    have hlog_mul : Nat.log 2 ((C + 4) * M ^ e) ≤ Nat.log 2 (C + 4) + Nat.log 2 (M ^ e) + 1 := by
      have h1 := Nat.lt_pow_succ_log_self one_lt_two (C + 4)
      have h2 := Nat.lt_pow_succ_log_self one_lt_two (M ^ e)
      have hlt : (C + 4) * M ^ e < 2 ^ (Nat.log 2 (C + 4) + Nat.log 2 (M ^ e) + 2) :=
        (Nat.mul_lt_mul'' h1 h2).trans_eq (by rw [← pow_add]; congr 1; omega)
      have := Nat.log_lt_of_lt_pow (by positivity) hlt
      omega
    have hlog_pow : Nat.log 2 (M ^ e) ≤ e * (Nat.log 2 M + 1) := by
      have hlt : M ^ e < 2 ^ (e * (Nat.log 2 M + 1) + 1) :=
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two M).le e).trans_lt <|
          (by rw [← pow_mul, mul_comm] :
              (2 ^ (Nat.log 2 M + 1)) ^ e = 2 ^ (e * (Nat.log 2 M + 1))) ▸
            Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
      have := Nat.log_lt_of_lt_pow (by positivity) hlt
      omega
    have hlm := Nat.log_mono_right (b := 2) hm_le
    have hlC : Nat.log 2 (C + 4) ≤ C + 4 := Nat.log_le_self 2 _
    have hlM : Nat.log 2 M + 1 ≤ M := by
      have := Nat.log_lt_self 2 (by omega : M ≠ 0)
      omega
    have hterm : e * (Nat.log 2 M + 1) ≤ e * M := Nat.mul_le_mul_left _ hlM
    have hconst : 2 * (C + 4) + 6 ≤ (2 * C + 14) * M := by nlinarith only [hKM]
    calc 2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4
        ≤ 2 * (C + 4 + e * M + 1) + 4 := by omega
      _ = (2 * (C + 4) + 6) + (2 * e) * M := by ring
      _ ≤ (2 * C + 14) * M + (2 * e) * M := by omega
      _ = (2 * C + 2 * e + 14) * M := by ring
  dsimp only [hofChebyshevBound]
  calc (hofPrimeFloor K + t + 1) * (2 * Nat.log 2 (hofPrimeFloor K + t + 1) + 4)
      ≤ ((C + 4) * M ^ e) * ((2 * C + 2 * e + 14) * M) := Nat.mul_le_mul hm_le hlog_le
    _ = (C + 4) * (2 * C + 2 * e + 14) * M ^ (e + 1) := by rw [pow_succ]; ring

private theorem hofLayerPrecision_le_linear_deg (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ K E : ℕ, hofLayerPrecision K E r ≤ C * (K + E + 2) ^ (3 * r + 2) := by
  induction r with
  | zero =>
    refine ⟨1, le_rfl, fun K E => ?_⟩
    dsimp only [hofLayerPrecision]
    have : E + 1 ≤ (K + E + 2) ^ 2 := by
      rw [sq]
      nlinarith only
    simpa using this
  | succ r ih =>
    obtain ⟨C, _, hC⟩ := ih
    refine ⟨2 * (C + 4) * (2 * C + 6 * r + 18) + 1, by omega, fun K E => ?_⟩
    set M := K + E + 2
    have hcheb : hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K E r) ≤
        (C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * r + 3) := by
      have h := hofChebyshevBound_step_le (K := K) (M := M) (C := C) (e := 3 * r + 2)
        (t := hofLayerPrecision K E r) (by omega) (hC K E) (by omega)
      simpa only [show 2 * C + 2 * (3 * r + 2) + 14 = 2 * C + 6 * r + 18 by omega,
        show (3 * r + 2) + 1 = 3 * r + 3 by omega] using h
    have h1pow : 1 ≤ M ^ (3 * (r + 1) + 2) := Nat.one_le_pow _ _ (by omega)
    have hMle : E + 1 ≤ M ^ (3 * (r + 1) + 2) :=
      (by omega : E + 1 ≤ M).trans (Nat.le_self_pow (by omega) M)
    have hKE : 2 * (K * hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K E r)) * E ≤
        2 * (C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * (r + 1) + 2) := by
      have hK : K ≤ M := by omega
      have hE : E ≤ M := by omega
      calc 2 * (K * hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K E r)) * E
          ≤ 2 * (M * ((C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * r + 3))) * M := by gcongr
        _ = 2 * (C + 4) * (2 * C + 6 * r + 18) * (M ^ (3 * r + 3) * M ^ 2) := by ring
        _ = 2 * (C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * (r + 1) + 2) := by
            rw [← pow_add, show 3 * r + 3 + 2 = 3 * (r + 1) + 2 by omega]
    dsimp only [hofLayerPrecision]
    refine max_le (hMle.trans (Nat.le_mul_of_pos_left _ (by omega))) ?_
    calc 2 * (K * hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K E r)) * E + 1
        ≤ 2 * (C + 4) * (2 * C + 6 * r + 18) * M ^ (3 * (r + 1) + 2) + M ^ (3 * (r + 1) + 2) :=
          Nat.add_le_add hKE h1pow
      _ = (2 * (C + 4) * (2 * C + 6 * r + 18) + 1) * M ^ (3 * (r + 1) + 2) := by ring

private theorem hofCollisionCap_le_pow {n s K B : ℕ} :
    K + hofCollisionCap K B + 2 ≤ 29 * (n + s + K + B + 2) ^ 4 := by
  let M := n + s + K + B + 2
  have h1 : B + 3 * K + 7 ≤ 4 * M := by omega
  have h2 : K + 1 ≤ M := by omega
  have h3 : K + 2 ≤ M := by omega
  have h4 : B + 5 * K + 14 ≤ 7 * M := by omega
  have hcap : hofCollisionCap K B ≤ 28 * M ^ 4 :=
    calc (B + 3 * K + 7) * ((K + 1) * (K + 2)) * (B + 5 * K + 14)
        ≤ (4 * M) * (M * M) * (7 * M) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)) h4
      _ = 28 * M ^ 4 := by ring
  have hM4 : K + 2 ≤ M ^ 4 := h3.trans (Nat.le_self_pow (by decide) M)
  calc K + hofCollisionCap K B + 2
      = (K + 2) + hofCollisionCap K B := by omega
    _ ≤ M ^ 4 + 28 * M ^ 4 := Nat.add_le_add hM4 hcap
    _ = 29 * M ^ 4 := by ring

/-- Explicit `O(d)`-degree polynomial upper bound on `hofDagSizeBound d n s K B`. -/
theorem hofDagSizeBound_le_linear_deg (d : ℕ) :
    ∃ C : ℕ, ∀ n s K B : ℕ,
      hofDagSizeBound d n s K B ≤ C * (n + s + K + B + 2) ^ (12 * d + 12) := by
  obtain ⟨Ct, _, hCt⟩ := hofLayerPrecision_le_linear_deg d
  let A := Ct * 29 ^ (3 * d + 2)
  refine ⟨16 * A + 4, fun n s K B => ?_⟩
  let M := n + s + K + B + 2
  have ht : hofLayerPrecision K (hofCollisionCap K B) d ≤ A * M ^ (12 * d + 8) :=
    (hCt K _).trans <| (Nat.mul_le_mul_left Ct
      (Nat.pow_le_pow_left (hofCollisionCap_le_pow (n := n) (s := s)) _)).trans_eq <| by
        rw [mul_pow, ← pow_mul, ← mul_assoc, show 4 * (3 * d + 2) = 12 * d + 8 by omega]
  have hJ : hofShiftCount K B ≤ 4 * M := by
    dsimp only [hofShiftCount]
    have := Nat.log_le_self 2 (3 * K + 6)
    omega
  have hterm : s * (4 * hofLayerPrecision K (hofCollisionCap K B) d *
      hofShiftCount K B * (K + 1) ^ 2) ≤ 16 * A * M ^ (12 * d + 12) := by
    have hs : s ≤ M := by omega
    have hK1sq : (K + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc _ ≤ M * (4 * (A * M ^ (12 * d + 8)) * (4 * M) * M ^ 2) :=
          Nat.mul_le_mul hs (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) hJ) hK1sq)
      _ = 16 * A * (M ^ (12 * d + 8) * M ^ 4) := by generalize M ^ (12 * d + 8) = X; ring
      _ = 16 * A * M ^ (12 * d + 12) := by rw [← pow_add]
  have hlin : n + 1 + 2 * s ≤ 4 * M ^ (12 * d + 12) :=
    (by omega : n + 1 + 2 * s ≤ 4 * M).trans
      (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by omega) M))
  dsimp only [hofDagSizeBound]
  calc n + 1 + s * (2 + 4 * hofLayerPrecision K (hofCollisionCap K B) d *
        hofShiftCount K B * (K + 1) ^ 2)
      = (n + 1 + 2 * s) + s * (4 * hofLayerPrecision K (hofCollisionCap K B) d *
          hofShiftCount K B * (K + 1) ^ 2) := by ring
    _ ≤ 4 * M ^ (12 * d + 12) + 16 * A * M ^ (12 * d + 12) := Nat.add_le_add hlin hterm
    _ = (16 * A + 4) * M ^ (12 * d + 12) := by rw [← add_mul, add_comm]

private theorem hofDagWireBound_step {n s K M t p J A P d : ℕ} (hM_pos : 0 < M)
    (ht : t ≤ A * M ^ (12 * d + 8)) (hp : p ≤ P * M ^ (12 * d + 12))
    (hJ : J ≤ 4 * M) (hK : K ≤ M) (hK1 : K + 1 ≤ M) (hs : s ≤ M) (hn : n ≤ M) :
    n + 2 * t * J * (K + 1) ^ 2 +
      s * (4 * t * J * (K + 1) ^ 2 * (1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2))) ≤
      (1 + 8 * A + 16 * A * (2 + 8 * P * A)) * M ^ (36 * d + 36) := by
  have hK1sq : (K + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hK1 2
  have hgate : max 1 (2 * K * p * t * J * (K + 1) ^ 2) ≤ (1 + 8 * P * A) * M ^ (24 * d + 24) := by
    refine max_le (Nat.mul_le_mul (Nat.le_add_right 1 _) (Nat.one_le_pow _ _ hM_pos)) ?_
    calc 2 * K * p * t * J * (K + 1) ^ 2
        ≤ 2 * M * (P * M ^ (12 * d + 12)) * (A * M ^ (12 * d + 8)) * (4 * M) * M ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) hp) ht) hJ) hK1sq
      _ = 8 * P * A * (M ^ (12 * d + 12) * M ^ (12 * d + 8) * M ^ 4) := by
          generalize M ^ (12 * d + 12) = X
          generalize M ^ (12 * d + 8) = Y
          ring
      _ = 8 * P * A * M ^ (24 * d + 24) := by
          rw [← pow_add, ← pow_add, show 12 * d + 12 + (12 * d + 8) + 4 = 24 * d + 24 by omega]
      _ ≤ (1 + 8 * P * A) * M ^ (24 * d + 24) := Nat.mul_le_mul_right _ (Nat.le_add_left _ 1)
  have h1g : 1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2) ≤
      (2 + 8 * P * A) * M ^ (24 * d + 24) :=
    calc 1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2)
        ≤ M ^ (24 * d + 24) + (1 + 8 * P * A) * M ^ (24 * d + 24) :=
          Nat.add_le_add (Nat.one_le_pow _ _ hM_pos) hgate
      _ = (2 + 8 * P * A) * M ^ (24 * d + 24) := by
          generalize M ^ (24 * d + 24) = Z
          ring
  have hmid : 2 * t * J * (K + 1) ^ 2 ≤ 8 * A * M ^ (36 * d + 36) :=
    calc 2 * t * J * (K + 1) ^ 2
        ≤ 2 * (A * M ^ (12 * d + 8)) * (4 * M) * M ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht) hJ) hK1sq
      _ = 8 * A * (M ^ (12 * d + 8) * M ^ 3) := by generalize M ^ (12 * d + 8) = X; ring
      _ ≤ 8 * A * M ^ (36 * d + 36) := by
          rw [← pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM_pos (by omega))
  have hbig : s * (4 * t * J * (K + 1) ^ 2 * (1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2))) ≤
      16 * A * (2 + 8 * P * A) * M ^ (36 * d + 36) :=
    calc _ ≤ M * (4 * (A * M ^ (12 * d + 8)) * (4 * M) * M ^ 2 *
          ((2 + 8 * P * A) * M ^ (24 * d + 24))) :=
          Nat.mul_le_mul hs (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) hJ) hK1sq) h1g)
      _ = 16 * A * (2 + 8 * P * A) * (M ^ (12 * d + 8) * M ^ (24 * d + 24) * M ^ 4) := by
          generalize M ^ (12 * d + 8) = X
          generalize M ^ (24 * d + 24) = Y
          ring
      _ = 16 * A * (2 + 8 * P * A) * M ^ (36 * d + 36) := by
          rw [← pow_add, ← pow_add, show 12 * d + 8 + (24 * d + 24) + 4 = 36 * d + 36 by omega]
  have hn' : n ≤ 1 * M ^ (36 * d + 36) := by
    rw [one_mul]
    exact hn.trans (Nat.le_self_pow (by omega) M)
  calc n + 2 * t * J * (K + 1) ^ 2 +
        s * (4 * t * J * (K + 1) ^ 2 * (1 + max 1 (2 * K * p * t * J * (K + 1) ^ 2)))
      ≤ 1 * M ^ (36 * d + 36) + 8 * A * M ^ (36 * d + 36) +
          16 * A * (2 + 8 * P * A) * M ^ (36 * d + 36) :=
        Nat.add_le_add (Nat.add_le_add hn' hmid) hbig
    _ = (1 + 8 * A + 16 * A * (2 + 8 * P * A)) * M ^ (36 * d + 36) := by
        rw [← add_mul, ← add_mul]

/-- Explicit `O(d)`-degree polynomial upper bound on `hofDagWireBound d n s K B`. -/
theorem hofDagWireBound_le_linear_deg (d : ℕ) :
    ∃ C : ℕ, ∀ n s K B : ℕ,
      hofDagWireBound d n s K B ≤ C * (n + s + K + B + 2) ^ (36 * d + 36) := by
  obtain ⟨Ct, _, hCt⟩ := hofLayerPrecision_le_linear_deg d
  let Cp := (Ct + 4) * (2 * Ct + 2 * (3 * d + 2) + 14)
  let A := Ct * 29 ^ (3 * d + 2)
  let P := Cp * 29 ^ (3 * d + 3)
  refine ⟨1 + 8 * A + 16 * A * (2 + 8 * P * A), fun n s K B => ?_⟩
  have hcap := hofCollisionCap_le_pow (n := n) (s := s) (K := K) (B := B)
  have ht : hofLayerPrecision K (hofCollisionCap K B) d ≤ A * (n + s + K + B + 2) ^ (12 * d + 8) :=
    (hCt K _).trans <| (Nat.mul_le_mul_left Ct (Nat.pow_le_pow_left hcap _)).trans_eq <| by
      rw [mul_pow, ← pow_mul, ← mul_assoc, show 4 * (3 * d + 2) = 12 * d + 8 by omega]
  have hp : hofChebyshevBound (hofPrimeFloor K + hofLayerPrecision K (hofCollisionCap K B) d) ≤
      P * (n + s + K + B + 2) ^ (12 * d + 12) :=
    (hofChebyshevBound_step_le (K := K) (M := K + hofCollisionCap K B + 2) (C := Ct)
      (e := 3 * d + 2) (t := hofLayerPrecision K (hofCollisionCap K B) d)
      (by omega) (hCt K _) (by omega)).trans <|
      (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left hcap _)).trans_eq <| by
        rw [mul_pow, ← pow_mul, ← mul_assoc, show 4 * (3 * d + 2 + 1) = 12 * d + 12 by omega]
  have hJ : hofShiftCount K B ≤ 4 * (n + s + K + B + 2) := by
    dsimp only [hofShiftCount]
    have := Nat.log_le_self 2 (3 * K + 6)
    omega
  exact hofDagWireBound_step (by omega) ht hp hJ (by omega) (by omega) (by omega) (by omega)

end Cslib.Circuits.Boolean.WeightedThreshold
