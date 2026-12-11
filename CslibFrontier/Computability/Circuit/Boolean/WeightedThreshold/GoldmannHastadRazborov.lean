/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.MajorityInnerProduct
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.SimulationDepth
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goldmann–Håstad–Razborov / Hofmeister weight elimination (`THR ⊆ MAJ ∘ MAJ`, `THR^d ⊆ MAJ^{d+1}`)

This module formalizes the weight-elimination theorems of Goldmann–Håstad–Razborov
[GoldmannHastadRazborov1992] and Hofmeister [Hofmeister1996] using an original deterministic
scaled-shift prime-pair Bézout-CRT construction (following the prime-modulus approach of
[Hofmeister1996], rather than the randomized rounding of [GoldmannHastadRazborov1992]):

1. **Single-gate weight elimination (`THR ⊆ MAJ ∘ MAJ`):** Every arbitrary real-weight linear
   threshold gate `ltfEval w θ` on `k` Boolean inputs is computed identically by a polynomial-size
   depth-2 unweighted threshold / majority circuit (`MajOfMajGate k` with unit top weights and
   polynomial bottom `ℓ₁`-weights, and canonical `Circuit Threshold.signature k 1` of threshold
   depth at most `2` with polynomial gate count and total wire count `Circuit.totalFanIn`).
2. **Depth-2 collapse (`MAJ ∘ THR = MAJ ∘ MAJ`):** Every `MajOfThrGate k` of top `ℓ₁`-weight `W`
   (with arbitrary real-weight bottom gates and arbitrary bottom gate count) is computed by a
   `MajOfMajGate k` with nonnegative top weights and polynomial gate count, top `ℓ₁`-weight, and
   bottom `ℓ₁`-weight in `(k, W)`. Consequently, `MajOfThrClass = MajOfMajClass`.
3. **Depth-`d` inductive simulation (`THR^d ⊆ MAJ^{d+1}`):** Inducting on depth over
   `MAJ ∘ THR^d`, every depth-`d` arbitrary real-weight `WeightedThreshold` circuit of size `s` on
   `n` inputs is computed identically by a canonical `Circuit Threshold.signature n 1` of threshold
   depth at most `d + 1` (raw depth at most `d + 2`) and polynomial gate count and total wire count
   `Circuit.totalFanIn`, and likewise by a `Circuit Unbounded.extSignature n 1` over
   `Unbounded.extInterpretation majority` of majority-gate depth at most `d + 1`.
4. **Class inclusions and `TC⁰` equalities (`THR^d ⊆ MAJ^{d+1}`, `TC⁰ = THR⁰`):**
   * `RealThrDepth d ⊆ MajDepth (d + 1)` for every `d : ℕ` (in particular at `d = 2`,
     `THR ∘ THR ⊆ MAJ ∘ MAJ ∘ MAJ`).
   * `ConstDepth WeightedThreshold.interpretation = TC0`, `(⋃ d, RealThrDepth d) = TC0`, and
     `(⋃ d, MajDepth d) = TC0` — showing that constant-depth arbitrary real-weight threshold
     circuits and polynomial-wire unweighted threshold circuits coincide with `TC⁰`.

## Proof outline

Given `w_real : Fin k → ℝ` and `θ_real : ℝ`, Muroga's theorem
(`exists_intLtfEval_eq_ltfEval_bitWidth`) produces integer weights `(w, θ)` of magnitude at most
`2 ^ murogaBitWidth k`. Doubling and offsetting gives an odd integer margin
`S(x) = (1 - 2 θ) + ∑ i, (2 w i) x_i` with `S(x) ≠ 0`, `ltfEval w_real θ_real x = decide (0 < S x)`,
and `|S(x)| < 2 ^ K'(k)` (`K'(k) = murogaBitWidth k + ⌊log₂(2 k + 4)⌋ + 1`).

Scaling by `R = 4 (k + 1)` and taking floor-shifted quotients `Q_j(x)` by `2^j` satisfies
`R S(x) - (k + 1) 2^j < 2^j Q_j(x) ≤ R S(x)`, which makes the predicate `Q_j(x) < R` upward-closed
in `j`. Hence:
* if `S(x) < 0`, no `j` satisfies `Q_j(x) ∈ [R, 10 (k + 1))`;
* if `S(x) > 0`, there is a unique transition scale `j*(x) < K'(k)` with
  `Q_{j*}(x) ∈ [R, 10 (k + 1))` and `Q_{j* + 1}(x) ∈ [1, R)`.

Testing each candidate `(j, u, v)` modulo `t` disjoint prime pairs `(p_r, p'_r)` via Bézout's
identity (`M_r = p_r p'_r`, bounded polynomially via `Nat.le_card_primesLE_mul_log`) yields an
exact integer hit counter `hitCount(x)` satisfying
`t · 1[g(x)] ≤ hitCount(x) ≤ t · 1[g(x)] + ghrCollisionBound k`.
Each congruence modulo `M_r` decomposes into `2 (k + 1)` polynomial-weight integer threshold gates
with `+1` top weights. Choosing `t = ghrCollisionBound k + 1` gives `THR ⊆ MAJ ∘ MAJ`; choosing
`t = W · ghrCollisionBound k + 1` gives `MAJ ∘ THR ⊆ MAJ ∘ MAJ`; inducting on depth over
`MAJ ∘ THR^d` yields `THR^d ⊆ MAJ^{d+1}` with polynomial gate count and total wire count.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.ghrCollisionBound`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ghrAtomicGateCount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ghrAtomicBottomL1`: explicit polynomial parameter bounds
  for single-gate weight elimination.
* `Cslib.Circuits.Boolean.WeightedThreshold.ghrMajThrGateCount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ghrMajThrBotL1`: explicit polynomial size and weight
  bounds for `MAJ ∘ THR ⊆ MAJ ∘ MAJ`.
* `Cslib.Circuits.Boolean.WeightedThreshold.ghrDepthSize`,
  `Cslib.Circuits.Boolean.WeightedThreshold.ghrDepthWire`: explicit depth-`d` polynomial gate-count
  and wire-count bounds for `THR^d ⊆ MAJ^{d+1}`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majorityCost`: majority-gate depth cost over
  `Unbounded.extSignature` (negations and nullary constants free).
* `Cslib.Circuits.Boolean.WeightedThreshold.RealThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.MajDepth`: constant-depth real-weight threshold and
  polynomial-wire unweighted threshold/majority language classes.
* `Cslib.Circuits.Boolean.WeightedThreshold.weightWireList`,
  `Cslib.Circuits.Boolean.WeightedThreshold.nonnegIntLtfGate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.signedInputLayer`,
  `Cslib.Circuits.Boolean.WeightedThreshold.signedIntLtfCircuit`: reusable integer-weight LTF
  lowering kit to canonical `Circuit Threshold.signature`.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.eval_nonnegIntLtfGate`,
  `Cslib.Circuits.Boolean.WeightedThreshold.eval_signedIntLtfCircuit`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_signedIntLtfCircuit_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_signedIntLtfCircuit_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depthWith_signedIntLtfCircuit_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.totalFanIn_signedIntLtfCircuit_le`: evaluation, size,
  depth, threshold-depth, and total-fan-in bounds for `nonnegIntLtfGate` and `signedIntLtfCircuit`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majOfMajGate_eq_ltfEval`: single real-weight
  LTF in `MAJ ∘ MAJ` (`MajOfMajGate`) with unit top weights and polynomial gate/weight bounds.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_thresholdCircuit_eq_ltfEval`: single
  real-weight LTF as a canonical `Circuit Threshold.signature k 1` of threshold depth at most `2`
  with polynomial size and total wire count.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majOfMajGate_eq_majOfThrGate`:
  `MAJ ∘ THR ⊆ MAJ ∘ MAJ` with polynomial bounds in `(k, topWeightL1)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.majOfThrClass_eq_majOfMajClass`:
  `MajOfThrClass = MajOfMajClass`.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_thresholdCircuit_of_weightedThreshold`:
  depth-`d` real-weight `WeightedThreshold` circuits compile to depth-`(d + 1)` polynomial-size,
  polynomial-wire `Threshold.signature` circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.depthWith_majorityCircuit_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.exists_majorityCircuit_of_thresholdCircuit`:
  majority-depth bound for `Threshold.majorityCircuit` and general lowering of unweighted
  `Threshold` circuits to canonical `Unbounded.extSignature` majority circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majorityCircuit_of_weightedThreshold`:
  depth-`d` real-weight `WeightedThreshold` circuits compile to majority-depth-`(d + 1)`
  polynomial-size, polynomial-wire `Unbounded.extSignature` majority circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.realThrDepth_subset_majDepth_succ`:
  `RealThrDepth d ⊆ MajDepth (d + 1)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.constDepth_weightedThreshold_eq_TC0`,
  `Cslib.Circuits.Boolean.WeightedThreshold.iUnion_realThrDepth_eq_TC0`,
  `Cslib.Circuits.Boolean.WeightedThreshold.iUnion_majDepth_eq_TC0`: exact non-uniform `TC⁰`
  class equalities across real weights and polynomial-wire unweighted threshold circuits.

## References

* [M. Goldmann, J. Håstad, A. Razborov, *Majority Gates vs. General Weighted Threshold Gates*]
  [GoldmannHastadRazborov1992]
* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*][Hofmeister1996]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset

/-! ### 1. Explicit parameter bounds -/

/-- Resolution scale `R(k) = 4 (k + 1)` ensuring monotonicity of `Q_j(x) < R(k)`. -/
private def ghrScaleR (k : ℕ) : ℕ :=
  4 * (k + 1)

/-- Number of dyadic shifts `K'(k) = murogaBitWidth k + ⌊log₂(2 k + 4)⌋ + 1`. -/
private def ghrShiftCount (k : ℕ) : ℕ :=
  murogaBitWidth k + Nat.log 2 (2 * k + 4) + 1

/-- Bit-length bound `L(k) = K'(k) + ⌊log₂(15 (k + 1))⌋ + 1` on nonzero candidate differences. -/
private def ghrLogBound (k : ℕ) : ℕ :=
  ghrShiftCount k + Nat.log 2 (15 * (k + 1)) + 1

/-- Upper bound `E(k)` on total prime-pair false positives across all `(j, u, v)` candidates. -/
def ghrCollisionBound (k : ℕ) : ℕ :=
  ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * ghrLogBound k

/-- Chebyshev upper bound on the `2 t`-th prime (`Nat.le_card_primesLE_mul_log (2 * t)`). -/
private def ghrPrimeBound (t : ℕ) : ℕ :=
  (2 * t + 1) * (2 * Nat.log 2 (2 * t + 1) + 4)

/-- Number of bottom polynomial-weight gates per real-weight LTF at precision parameter `t`. -/
def ghrAtomicGateCount (k t : ℕ) : ℕ :=
  t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1) * 2

/-- Maximum bottom `ℓ₁`-weight per gate in the precision-`t` simulation on `k` inputs. -/
def ghrAtomicBottomL1 (k t : ℕ) : ℕ :=
  k * ghrPrimeBound t ^ 2

/-- Gate-count and top `ℓ₁`-weight bound for `MAJ ∘ THR ⊆ MAJ ∘ MAJ` on `k` inputs with top
`ℓ₁`-weight `W`. -/
def ghrMajThrGateCount (k W : ℕ) : ℕ :=
  W * ghrAtomicGateCount k (W * ghrCollisionBound k + 1)

/-- Maximum bottom `ℓ₁`-weight bound for `MAJ ∘ THR ⊆ MAJ ∘ MAJ` on `k` inputs with top
`ℓ₁`-weight `W`. -/
def ghrMajThrBotL1 (k W : ℕ) : ℕ :=
  ghrAtomicBottomL1 k (W * ghrCollisionBound k + 1)

/-- Monotonicity of `murogaBitWidth` in the fan-in parameter `k`. -/
private theorem murogaBitWidth_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    murogaBitWidth k₁ ≤ murogaBitWidth k₂ := by
  unfold murogaBitWidth
  exact Nat.mul_le_mul h (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

/-- Monotonicity of `ghrShiftCount` in the input arity `k`. -/
private theorem ghrShiftCount_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrShiftCount k₁ ≤ ghrShiftCount k₂ := by
  unfold ghrShiftCount
  have h1 := murogaBitWidth_mono h
  have h2 := Nat.log_mono_right (b := 2) (show 2 * k₁ + 4 ≤ 2 * k₂ + 4 by omega)
  omega

private theorem ghrLogBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrLogBound k₁ ≤ ghrLogBound k₂ := by
  unfold ghrLogBound
  have h1 := ghrShiftCount_mono h
  have h2 := Nat.log_mono_right (b := 2) (show 15 * (k₁ + 1) ≤ 15 * (k₂ + 1) by omega)
  omega

private theorem ghrCollisionBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrCollisionBound k₁ ≤ ghrCollisionBound k₂ := by
  unfold ghrCollisionBound
  exact Nat.mul_le_mul
    (Nat.mul_le_mul
      (Nat.mul_le_mul (ghrShiftCount_mono h) (by omega))
      (by omega))
    (ghrLogBound_mono h)

private theorem ghrPrimeBound_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ghrPrimeBound t₁ ≤ ghrPrimeBound t₂ := by
  unfold ghrPrimeBound
  exact Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega))) 4)

private theorem ghrAtomicGateCount_mono {k₁ k₂ t₁ t₂ : ℕ} (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    ghrAtomicGateCount k₁ t₁ ≤ ghrAtomicGateCount k₂ t₂ := by
  unfold ghrAtomicGateCount
  exact Nat.mul_le_mul_right 2
    (Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul ht (ghrShiftCount_mono hk))
          (by omega))
        (by omega))
      (by omega))

private theorem ghrAtomicBottomL1_mono {k₁ k₂ t₁ t₂ : ℕ} (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    ghrAtomicBottomL1 k₁ t₁ ≤ ghrAtomicBottomL1 k₂ t₂ := by
  unfold ghrAtomicBottomL1
  exact Nat.mul_le_mul hk (Nat.pow_le_pow_left (ghrPrimeBound_mono ht) 2)

private theorem ghrMajThrGateCount_mono {k₁ k₂ W₁ W₂ : ℕ} (hk : k₁ ≤ k₂) (hW : W₁ ≤ W₂) :
    ghrMajThrGateCount k₁ W₁ ≤ ghrMajThrGateCount k₂ W₂ := by
  unfold ghrMajThrGateCount
  exact Nat.mul_le_mul hW
    (ghrAtomicGateCount_mono hk
      (Nat.add_le_add_right (Nat.mul_le_mul hW (ghrCollisionBound_mono hk)) 1))

private theorem ghrMajThrBotL1_mono {k₁ k₂ W₁ W₂ : ℕ} (hk : k₁ ≤ k₂) (hW : W₁ ≤ W₂) :
    ghrMajThrBotL1 k₁ W₁ ≤ ghrMajThrBotL1 k₂ W₂ := by
  unfold ghrMajThrBotL1
  exact ghrAtomicBottomL1_mono hk
    (Nat.add_le_add_right (Nat.mul_le_mul hW (ghrCollisionBound_mono hk)) 1)

/-- `ghrCollisionBound` is polynomially bounded in `k`. -/
@[fun_prop]
theorem polynomiallyBounded_ghrCollisionBound :
    PolynomiallyBounded ghrCollisionBound := by
  unfold ghrCollisionBound ghrLogBound ghrShiftCount murogaBitWidth
  fun_prop

/-- `ghrAtomicGateCount (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrAtomicGateCount {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrAtomicGateCount (f n) (g n)) := by
  unfold ghrAtomicGateCount ghrShiftCount murogaBitWidth
  fun_prop

/-- `ghrAtomicBottomL1 (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrAtomicBottomL1 {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrAtomicBottomL1 (f n) (g n)) := by
  unfold ghrAtomicBottomL1 ghrPrimeBound
  fun_prop

/-- `ghrMajThrGateCount (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrMajThrGateCount {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrMajThrGateCount (f n) (g n)) := by
  unfold ghrMajThrGateCount
  have hc : PolynomiallyBounded (fun n => g n * ghrCollisionBound (f n) + 1) := by fun_prop
  have ha := polynomiallyBounded_ghrAtomicGateCount hf hc
  fun_prop

/-- `ghrMajThrBotL1 (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrMajThrBotL1 {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrMajThrBotL1 (f n) (g n)) := by
  unfold ghrMajThrBotL1
  have hc : PolynomiallyBounded (fun n => g n * ghrCollisionBound (f n) + 1) := by fun_prop
  exact polynomiallyBounded_ghrAtomicBottomL1 hf hc

/-! ### 2. Scaled shifted quotients and unique transition scale -/

/-- Odd integer margin `S(x) = (1 - 2 θ) + ∑ i, (2 w i) x_i` with `S(x) > 0 ↔ intLtfEval w θ x`. -/
private def oddMargin {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) : ℤ :=
  (1 - 2 * θ) + ∑ i : Fin k, (2 * w i) * ((x i).toNat : ℤ)

private theorem oddMargin_eq {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    oddMargin w θ x = 2 * ((∑ i : Fin k, w i * ((x i).toNat : ℤ)) - θ) + 1 := by
  unfold oddMargin
  have hsum :
      (∑ i : Fin k, (2 * w i) * ((x i).toNat : ℤ)) =
        2 * ∑ i : Fin k, w i * ((x i).toNat : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Integer linear threshold evaluation agrees with positivity of `oddMargin`. -/
private theorem intLtfEval_eq_decide_oddMargin_pos {k : ℕ} (w : Fin k → ℤ) (θ : ℤ)
    (x : BitString k) :
    intLtfEval w θ x = decide (0 < oddMargin w θ x) := by
  rw [intLtfEval, oddMargin_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

/-- The odd integer margin `oddMargin w θ x` is never zero. -/
private theorem oddMargin_ne_zero {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    oddMargin w θ x ≠ 0 := by
  rw [oddMargin_eq]
  omega

private theorem oddMargin_natAbs_lt {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k) :
    (oddMargin w θ x).natAbs < 2 ^ ghrShiftCount k := by
  set B := murogaBitWidth k
  have hsum_abs : (∑ i : Fin k, w i * ((x i).toNat : ℤ)).natAbs ≤ k * 2 ^ B := by
    calc (∑ i : Fin k, w i * ((x i).toNat : ℤ)).natAbs
        ≤ ∑ i : Fin k, (w i * ((x i).toNat : ℤ)).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _i : Fin k, 2 ^ B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          cases x i
          · simp only [Bool.toNat_false, mul_zero, zero_le]
          · simp only [Bool.toNat_true, mul_one]; exact hw i
      _ = k * 2 ^ B := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsub_abs : ((∑ i : Fin k, w i * ((x i).toNat : ℤ)) - θ).natAbs ≤ (k + 1) * 2 ^ B := by
    have htri : ((∑ i : Fin k, w i * ((x i).toNat : ℤ)) - θ).natAbs ≤
        (∑ i : Fin k, w i * ((x i).toNat : ℤ)).natAbs + θ.natAbs := by omega
    calc ((∑ i : Fin k, w i * ((x i).toNat : ℤ)) - θ).natAbs
        ≤ (∑ i : Fin k, w i * ((x i).toNat : ℤ)).natAbs + θ.natAbs := htri
      _ ≤ k * 2 ^ B + 2 ^ B := Nat.add_le_add hsum_abs hθ
      _ = (k + 1) * 2 ^ B := by ring
  have hmargin : (oddMargin w θ x).natAbs ≤ 2 * ((k + 1) * 2 ^ B) + 1 := by
    rw [oddMargin_eq]
    omega
  have h2k4 : 2 * k + 4 < 2 ^ (Nat.log 2 (2 * k + 4) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two (2 * k + 4)
  have h2B : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  calc (oddMargin w θ x).natAbs
      ≤ 2 * ((k + 1) * 2 ^ B) + 1 := hmargin
    _ < (2 * k + 4) * 2 ^ B := by nlinarith
    _ ≤ 2 ^ (Nat.log 2 (2 * k + 4) + 1) * 2 ^ B := Nat.mul_le_mul_right _ h2k4.le
    _ = 2 ^ ghrShiftCount k := by
        rw [← pow_add, ghrShiftCount]
        congr 1
        omega

/-- Scaled quotient weight `q_{i, j} = ⌊(R · 2 w_i) / 2^j⌋`. -/
private def quotWeight {k : ℕ} (w : Fin k → ℤ) (j : ℕ) (i : Fin k) : ℤ :=
  ((ghrScaleR k : ℤ) * (2 * w i)) / (2 ^ j : ℤ)

/-- Scaled quotient constant `q_{0, j} = ⌊(R · (1 - 2 θ)) / 2^j⌋`. -/
private def quotConst (k : ℕ) (θ : ℤ) (j : ℕ) : ℤ :=
  ((ghrScaleR k : ℤ) * (1 - 2 * θ)) / (2 ^ j : ℤ)

/-- Scaled shifted quotient `Q_j(x) = q_{0, j} + ∑ i, q_{i, j} x_i`. -/
private def quotSum {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k) : ℤ :=
  quotConst k θ j + ∑ i : Fin k, quotWeight w j i * ((x i).toNat : ℤ)

private theorem quotSum_zero {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    quotSum w θ 0 x = (ghrScaleR k : ℤ) * oddMargin w θ x := by
  unfold quotSum quotConst quotWeight oddMargin
  simp only [pow_zero, Int.ediv_one, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact floor-shift sandwich `R S(x) - (k + 1) 2^j < 2^j Q_j(x) ≤ R S(x)`. -/
private theorem quotSum_bounds {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k) :
    (ghrScaleR k : ℤ) * oddMargin w θ x - ((k + 1 : ℕ) : ℤ) * (2 ^ j : ℤ) <
        (2 ^ j : ℤ) * quotSum w θ j x ∧
      (2 ^ j : ℤ) * quotSum w θ j x ≤ (ghrScaleR k : ℤ) * oddMargin w θ x := by
  set d : ℤ := (2 ^ j : ℤ)
  have hd_pos : (0 : ℤ) < d := by positivity
  have hrem (z : ℤ) : z - d * (z / d) = z % d := by
    have h := Int.mul_ediv_add_emod z d
    linarith
  have hdiff :
      (ghrScaleR k : ℤ) * oddMargin w θ x - d * quotSum w θ j x =
        (((ghrScaleR k : ℤ) * (1 - 2 * θ)) % d) +
          ∑ i : Fin k, ((((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ)) := by
    unfold oddMargin quotSum quotConst quotWeight
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hconst :
        (ghrScaleR k : ℤ) * (1 - 2 * θ) - d * (((ghrScaleR k : ℤ) * (1 - 2 * θ)) / d) =
          ((ghrScaleR k : ℤ) * (1 - 2 * θ)) % d := hrem _
    have hsum :
        (∑ i : Fin k, (ghrScaleR k : ℤ) * ((2 * w i) * ((x i).toNat : ℤ))) -
            (∑ i : Fin k, d * ((((ghrScaleR k : ℤ) * (2 * w i)) / d) * ((x i).toNat : ℤ))) =
          ∑ i : Fin k, ((((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hr := hrem ((ghrScaleR k : ℤ) * (2 * w i))
      calc (ghrScaleR k : ℤ) * ((2 * w i) * ((x i).toNat : ℤ)) -
              d * ((((ghrScaleR k : ℤ) * (2 * w i)) / d) * ((x i).toNat : ℤ))
          = ((ghrScaleR k : ℤ) * (2 * w i) -
              d * (((ghrScaleR k : ℤ) * (2 * w i)) / d)) * ((x i).toNat : ℤ) := by ring
        _ = (((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ) := by rw [hr]
    linarith
  have hc_nn : 0 ≤ ((ghrScaleR k : ℤ) * (1 - 2 * θ)) % d := Int.emod_nonneg _ hd_pos.ne'
  have hc_lt : ((ghrScaleR k : ℤ) * (1 - 2 * θ)) % d < d := Int.emod_lt_of_pos _ hd_pos
  have hs_nn : 0 ≤ ∑ i : Fin k, ((((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Int.emod_nonneg _ hd_pos.ne') (by positivity)
  have hs_le :
      (∑ i : Fin k, ((((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ))) ≤
        (k : ℤ) * d := by
    calc ∑ i : Fin k, ((((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ))
        ≤ ∑ _i : Fin k, d := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hlt := Int.emod_lt_of_pos ((ghrScaleR k : ℤ) * (2 * w i)) hd_pos
          cases x i
          · simp only [Bool.toNat_false, Nat.cast_zero, mul_zero]; exact hd_pos.le
          · simp only [Bool.toNat_true, Nat.cast_one, mul_one]; exact hlt.le
      _ = (k : ℤ) * d := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · have : ((k + 1 : ℕ) : ℤ) * d = (k : ℤ) * d + d := by push_cast; ring
    linarith
  · linarith

private theorem quotSum_succ_rel {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k) :
    2 * quotSum w θ (j + 1) x < quotSum w θ j x + ((k + 1 : ℕ) : ℤ) ∧
      quotSum w θ j x < 2 * quotSum w θ (j + 1) x + 2 * ((k + 1 : ℕ) : ℤ) := by
  have h1 := quotSum_bounds w θ j x
  have h2 := quotSum_bounds w θ (j + 1) x
  have hd : (0 : ℤ) < (2 ^ j : ℤ) := by positivity
  have hpow : (2 ^ (j + 1) : ℤ) = 2 * (2 ^ j : ℤ) := by rw [pow_succ']
  rw [hpow] at h2
  constructor <;> nlinarith

private theorem quotSum_lt_R_step {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k)
    (h : quotSum w θ j x < (ghrScaleR k : ℤ)) :
    quotSum w θ (j + 1) x < (ghrScaleR k : ℤ) := by
  have hrel := (quotSum_succ_rel w θ j x).1
  have hR : (ghrScaleR k : ℤ) = 4 * ((k + 1 : ℕ) : ℤ) := by unfold ghrScaleR; push_cast; ring
  omega

private theorem quotSum_lt_R_of_le {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) {j₁ j₂ : ℕ} (x : BitString k)
    (h12 : j₁ ≤ j₂) (h : quotSum w θ j₁ x < (ghrScaleR k : ℤ)) :
    quotSum w θ j₂ x < (ghrScaleR k : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact quotSum_lt_R_step w θ (j₁ + d) x ih

private theorem quotSum_top_lt_R {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k) :
    quotSum w θ (ghrShiftCount k) x < (ghrScaleR k : ℤ) := by
  have hup := (quotSum_bounds w θ (ghrShiftCount k) x).2
  have hlt : oddMargin w θ x < (2 ^ ghrShiftCount k : ℤ) := by
    have hnat := oddMargin_natAbs_lt hw hθ x
    have h1 : oddMargin w θ x ≤ ((oddMargin w θ x).natAbs : ℤ) := Int.le_natAbs
    have h2 : ((oddMargin w θ x).natAbs : ℤ) < (2 ^ ghrShiftCount k : ℤ) := by exact_mod_cast hnat
    linarith
  have hRpos : (0 : ℤ) < (ghrScaleR k : ℤ) := by unfold ghrScaleR; positivity
  have hdpos : (0 : ℤ) < (2 ^ ghrShiftCount k : ℤ) := by positivity
  nlinarith

/-- When `oddMargin w θ x < 0`, every scaled shifted quotient `quotSum w θ j x` is negative. -/
private theorem quotSum_neg_of_oddMargin_neg {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ)
    (x : BitString k) (hneg : oddMargin w θ x < 0) :
    quotSum w θ j x < 0 := by
  have hup := (quotSum_bounds w θ j x).2
  have hRpos : (0 : ℤ) < (ghrScaleR k : ℤ) := by
    unfold ghrScaleR
    positivity
  have hdpos : (0 : ℤ) < (2 ^ j : ℤ) := by positivity
  nlinarith

/-- Candidate value `u ∈ [R, 10 (k + 1))` indexed by `Fin (6 * k + 6)`. -/
private def candU (k : ℕ) (u : Fin (6 * k + 6)) : ℤ :=
  (ghrScaleR k : ℤ) + (u.val : ℤ)

/-- Candidate value `v ∈ [1, R)` indexed by `Fin (4 * k + 3)`. -/
private def candV (k : ℕ) (v : Fin (4 * k + 3)) : ℤ :=
  1 + (v.val : ℤ)

/-- When `oddMargin w θ x > 0`, there exists a unique `(j, u, v)` hitting `(Q_j x, Q_{j+1} x)`. -/
private theorem existsUnique_transition_of_pos {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k)
    (hpos : 0 < oddMargin w θ x) :
    ∃! t : Fin (ghrShiftCount k) × Fin (6 * k + 6) × Fin (4 * k + 3),
      let (j, u, v) := t
      quotSum w θ j.val x = candU k u ∧ quotSum w θ (j.val + 1) x = candV k v := by
  have hKpos : 0 < ghrShiftCount k := by
    unfold ghrShiftCount
    omega
  have hQ0 : (ghrScaleR k : ℤ) ≤ quotSum w θ 0 x := by
    rw [quotSum_zero]
    have hRnn : (0 : ℤ) ≤ (ghrScaleR k : ℤ) := by positivity
    nlinarith
  set S : Finset ℕ := (Finset.range (ghrShiftCount k)).filter
    fun j => (ghrScaleR k : ℤ) ≤ quotSum w θ j x
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hKpos, hQ0⟩⟩
  obtain ⟨jstar, hjstar_mem, hjstar_eq⟩ := Finset.exists_mem_eq_sup S hSne id
  have hjstar_lt : jstar < ghrShiftCount k :=
    Finset.mem_range.mp (Finset.mem_filter.mp hjstar_mem).1
  have hjstar_ge : (ghrScaleR k : ℤ) ≤ quotSum w θ jstar x := (Finset.mem_filter.mp hjstar_mem).2
  have hjstar_next_lt : quotSum w θ (jstar + 1) x < (ghrScaleR k : ℤ) := by
    by_cases htop : jstar + 1 = ghrShiftCount k
    · rw [htop]
      exact quotSum_top_lt_R hw hθ x
    · by_contra hge
      have hmem : jstar + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩
      have hle : jstar + 1 ≤ S.sup id := Finset.le_sup (f := id) hmem
      rw [hjstar_eq] at hle
      dsimp only [id] at hle
      omega
  have hrel := quotSum_succ_rel w θ jstar x
  have hR : (ghrScaleR k : ℤ) = 4 * ((k + 1 : ℕ) : ℤ) := by
    unfold ghrScaleR
    push_cast
    ring
  let ustar : Fin (6 * k + 6) := ⟨(quotSum w θ jstar x - (ghrScaleR k : ℤ)).toNat, by omega⟩
  let vstar : Fin (4 * k + 3) := ⟨(quotSum w θ (jstar + 1) x - 1).toNat, by omega⟩
  refine ⟨(⟨jstar, hjstar_lt⟩, ustar, vstar), ⟨?_, ?_⟩, ?_⟩
  · unfold candU
    dsimp only [ustar]
    omega
  · unfold candV
    dsimp only [vstar]
    omega
  · rintro ⟨j, u, v⟩ ⟨hu, hv⟩
    unfold candU at hu
    unfold candV at hv
    have hj_eq : j.val = jstar := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := quotSum_lt_R_of_le w θ x (show j.val + 1 ≤ jstar by omega) (by omega)
        omega
      · have := quotSum_lt_R_of_le w θ x (show jstar + 1 ≤ j.val by omega) hjstar_next_lt
        omega
    obtain rfl : j = ⟨jstar, hjstar_lt⟩ := Fin.ext hj_eq
    have hu_fin : u = ustar := Fin.ext (by dsimp only [ustar] at hu ⊢; omega)
    have hv_fin : v = vstar := Fin.ext (by dsimp only [vstar] at hv ⊢; omega)
    simp only [hu_fin, hv_fin]

/-- Bit-length bound on `|Q_j(x) - c|` for any `j ≤ K'(k)` and `0 ≤ c < 10 (k + 1)`. -/
private theorem natAbs_quotSum_sub_lt {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (j : ℕ) (x : BitString k)
    {c : ℤ} (hc0 : 0 ≤ c) (hc_hi : c < 10 * ((k + 1 : ℕ) : ℤ)) :
    (quotSum w θ j x - c).natAbs < 2 ^ ghrLogBound k := by
  have hbd := quotSum_bounds w θ j x
  have hMlt : ((oddMargin w θ x).natAbs : ℤ) < (2 ^ ghrShiftCount k : ℤ) := by
    exact_mod_cast oddMargin_natAbs_lt hw hθ x
  have hM_lo : -(2 ^ ghrShiftCount k : ℤ) < oddMargin w θ x := by
    have := Int.natAbs_eq (oddMargin w θ x); rcases this with h | h <;> omega
  have hM_hi : oddMargin w θ x < (2 ^ ghrShiftCount k : ℤ) := by
    have := Int.natAbs_eq (oddMargin w θ x); rcases this with h | h <;> omega
  have hdj : (1 : ℤ) ≤ (2 ^ j : ℤ) := by exact_mod_cast Nat.one_le_two_pow (n := j)
  have hRnn : (0 : ℤ) ≤ (ghrScaleR k : ℤ) := by positivity
  have hQ_hi : quotSum w θ j x ≤ (ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by
    have h1 : (2 ^ j : ℤ) * quotSum w θ j x ≤ (ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by
      nlinarith
    have h2 : (0 : ℤ) ≤ (ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by positivity
    nlinarith
  have hQ_lo :
      -((ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ)) - ((k + 1 : ℕ) : ℤ) ≤
        quotSum w θ j x := by
    have h1 :
        -((ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ)) - ((k + 1 : ℕ) : ℤ) * (2 ^ j : ℤ) <
          (2 ^ j : ℤ) * quotSum w θ j x := by nlinarith
    have h2 : (0 : ℤ) ≤ (ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by positivity
    nlinarith
  have hR : (ghrScaleR k : ℤ) = 4 * ((k + 1 : ℕ) : ℤ) := by unfold ghrScaleR; push_cast; ring
  have h2K : (1 : ℤ) ≤ (2 ^ ghrShiftCount k : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have habs_le :
      ((quotSum w θ j x - c).natAbs : ℤ) ≤
        15 * ((k + 1 : ℕ) : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by
    have htri : ((quotSum w θ j x - c).natAbs : ℤ) ≤
        ((quotSum w θ j x).natAbs : ℤ) + c := by omega
    have hQabs : ((quotSum w θ j x).natAbs : ℤ) ≤
        4 * ((k + 1 : ℕ) : ℤ) * (2 ^ ghrShiftCount k : ℤ) + ((k + 1 : ℕ) : ℤ) := by
      rw [hR] at hQ_hi hQ_lo
      omega
    nlinarith
  have h15 : 15 * (k + 1) < 2 ^ (Nat.log 2 (15 * (k + 1)) + 1) :=
    Nat.lt_pow_succ_log_self one_lt_two (15 * (k + 1))
  have h15Z : (15 * ((k + 1 : ℕ) : ℤ)) < (2 ^ (Nat.log 2 (15 * (k + 1)) + 1) : ℤ) := by
    exact_mod_cast h15
  have hprod :
      15 * ((k + 1 : ℕ) : ℤ) * (2 ^ ghrShiftCount k : ℤ) < (2 ^ ghrLogBound k : ℤ) := by
    have heq : (2 ^ ghrLogBound k : ℤ) =
        (2 ^ (Nat.log 2 (15 * (k + 1)) + 1) : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by
      rw [← pow_add, ghrLogBound]
      congr 1
      omega
    rw [heq]
    nlinarith
  have hfinal : ((quotSum w θ j x - c).natAbs : ℤ) < (2 ^ ghrLogBound k : ℤ) := by linarith
  exact_mod_cast hfinal

/-! ### 3. Disjoint prime pairs and Bézout CRT reduction -/

/-- `t` disjoint pairs of distinct primes, all bounded by `ghrPrimeBound t`. -/
private theorem exists_prime_pairs (t : ℕ) :
    ∃ p₁ p₂ : Fin t → ℕ,
      Function.Injective p₁ ∧
      Function.Injective p₂ ∧
      (∀ r : Fin t, (p₁ r).Prime ∧ (p₂ r).Prime ∧ p₁ r ≠ p₂ r ∧
        p₁ r ≤ ghrPrimeBound t ∧ p₂ r ≤ ghrPrimeBound t) := by
  have hcard : 2 * t ≤ #(Nat.primesLE (ghrPrimeBound t)) :=
    Nat.le_card_primesLE_mul_log (2 * t)
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin (2 * t) ≃ P := (P.equivFinOfCardEq hPcard).symm
  let p₁ : Fin t → ℕ := fun r => (e ⟨2 * r.val, by omega⟩).val
  let p₂ : Fin t → ℕ := fun r => (e ⟨2 * r.val + 1, by omega⟩).val
  have hinj1 : Function.Injective p₁ := by
    intro r₁ r₂ h
    have he : e ⟨2 * r₁.val, by omega⟩ = e ⟨2 * r₂.val, by omega⟩ := Subtype.ext h
    have hf := e.injective he
    exact Fin.ext (by have hval := congrArg Fin.val hf; dsimp only at hval; omega)
  have hinj2 : Function.Injective p₂ := by
    intro r₁ r₂ h
    have he : e ⟨2 * r₁.val + 1, by omega⟩ = e ⟨2 * r₂.val + 1, by omega⟩ := Subtype.ext h
    have hf := e.injective he
    exact Fin.ext (by have hval := congrArg Fin.val hf; dsimp only at hval; omega)
  refine ⟨p₁, p₂, hinj1, hinj2, fun r => ?_⟩
  have h1 := Nat.mem_primesLE.mp (hPsub (e ⟨2 * r.val, by omega⟩).property)
  have h2 := Nat.mem_primesLE.mp (hPsub (e ⟨2 * r.val + 1, by omega⟩).property)
  have hne : p₁ r ≠ p₂ r := by
    intro heq
    have hf := e.injective (Subtype.ext heq)
    have hval := congrArg Fin.val hf
    dsimp only at hval
    omega
  exact ⟨h1.2, h2.2, hne, h1.1, h2.1⟩

/-- Bézout CRT characterization for a pair of distinct primes. -/
private theorem bezout_crt_dvd_iff {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (X Y : ℤ) :
    let α : ℤ := (p₂ : ℤ) * Nat.gcdB p₁ p₂
    let β : ℤ := (p₁ : ℤ) * Nat.gcdA p₁ p₂
    ((p₁ * p₂ : ℕ) : ℤ) ∣ α * X + β * Y ↔ (p₁ : ℤ) ∣ X ∧ (p₂ : ℤ) ∣ Y := by
  intro α β
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hab : α + β = 1 := by
    have hg := Nat.gcd_eq_gcd_ab p₁ p₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg
    dsimp only [α, β]
    linarith
  have hα_dvd : (p₂ : ℤ) ∣ α := dvd_mul_right _ _
  have hβ_dvd : (p₁ : ℤ) ∣ β := dvd_mul_right _ _
  constructor
  · intro hM
    have h1M : (p₁ : ℤ) ∣ ((p₁ * p₂ : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; exact dvd_mul_right _ _
    have h2M : (p₂ : ℤ) ∣ ((p₁ * p₂ : ℕ) : ℤ) := by
      rw [Nat.cast_mul]; exact dvd_mul_left _ _
    have h1 : (p₁ : ℤ) ∣ α * X + β * Y := h1M.trans hM
    have h2 : (p₂ : ℤ) ∣ α * X + β * Y := h2M.trans hM
    constructor
    · have hdecomp : X = (α * X + β * Y) - β * (Y - X) := by
        have hα : α = 1 - β := by linarith
        rw [hα]; ring
      rw [hdecomp]
      exact dvd_sub h1 (hβ_dvd.mul_right _)
    · have hdecomp : Y = (α * X + β * Y) - α * (X - Y) := by
        have hβ : β = 1 - α := by linarith
        rw [hβ]; ring
      rw [hdecomp]
      exact dvd_sub h2 (hα_dvd.mul_right _)
  · rintro ⟨hX, hY⟩
    have h1 : (p₁ : ℤ) ∣ α * X + β * Y := dvd_add (hX.mul_left _) (hβ_dvd.mul_right _)
    have h2 : (p₂ : ℤ) ∣ α * X + β * Y := dvd_add (hα_dvd.mul_right _) (hY.mul_left _)
    rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd h1 h2

/-- Indicator of a linear congruence modulo `M` as a shifted sum of `2 (k + 1)` integer threshold
gates with weights bounded in `ℓ₁` by `k * M`. -/
private theorem exists_congruence_threshold_sum {k M : ℕ} (hM : 0 < M)
    (c : Fin k → ℤ) (c₀ : ℤ) :
    ∃ (w : Fin (k + 1) → Bool → Fin k → ℤ) (θ : Fin (k + 1) → Bool → ℤ),
      (∀ m b, (∑ i : Fin k, (w m b i).natAbs) ≤ k * M) ∧
      ∀ x : BitString k,
        (∑ m : Fin (k + 1), ∑ b : Bool, (intLtfEval (w m b) (θ m b) x).toNat) =
          (if (M : ℤ) ∣ (c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ)) then 1 else 0) + (k + 1) := by
  have hMZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  let wMod : Fin k → ℤ := fun i => c i % (M : ℤ)
  let target : ℤ := (-c₀) % (M : ℤ)
  let Z (x : BitString k) : ℤ := ∑ i : Fin k, wMod i * ((x i).toNat : ℤ)
  let U (m : Fin (k + 1)) : ℤ := target + (m.val : ℤ) * (M : ℤ)
  let w : Fin (k + 1) → Bool → Fin k → ℤ := fun _ b i => if b then wMod i else -wMod i
  let θ : Fin (k + 1) → Bool → ℤ := fun m b => if b then U m else -U m
  have hwMod_nn (i : Fin k) : 0 ≤ wMod i := Int.emod_nonneg _ hMZ.ne'
  have hwMod_lt (i : Fin k) : wMod i < (M : ℤ) := Int.emod_lt_of_pos _ hMZ
  have hL1 (m : Fin (k + 1)) (b : Bool) : (∑ i : Fin k, (w m b i).natAbs) ≤ k * M := by
    calc ∑ i : Fin k, (w m b i).natAbs
        ≤ ∑ _i : Fin k, M := Finset.sum_le_sum fun i _ => by
          have habs : (wMod i).natAbs ≤ M := by
            have := hwMod_nn i
            have := hwMod_lt i
            omega
          cases b <;> simpa only [w, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg] using habs
      _ = k * M := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨w, θ, hL1, fun x => ?_⟩
  have hpair (m : Fin (k + 1)) :
      (∑ b : Bool, (intLtfEval (w m b) (θ m b) x).toNat) = (if Z x = U m then 1 else 0) + 1 := by
    rw [Fintype.sum_bool]
    have hneg_sum : (∑ i : Fin k, (-wMod i) * ((x i).toNat : ℤ)) = -Z x := by
      dsimp only [Z]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [intLtfEval, w, θ, ↓reduceIte, Bool.false_eq_true, hneg_sum]
    change (decide (U m ≤ Z x)).toNat + (decide (-U m ≤ -Z x)).toNat = _
    rcases lt_trichotomy (Z x) (U m) with hlt | heq | hgt
    · simp only [not_le.mpr hlt, decide_false, Bool.toNat_false, neg_le_neg hlt.le, decide_true,
        Bool.toNat_true, hlt.ne, ↓reduceIte]
    · simp only [heq, le_refl, decide_true, Bool.toNat_true, ↓reduceIte]
    · simp only [hgt.le, decide_true, Bool.toNat_true, not_le.mpr (neg_lt_neg hgt), decide_false,
        Bool.toNat_false, hgt.ne', ↓reduceIte]
  have hsum_eq :
      (∑ m : Fin (k + 1), ∑ b : Bool, (intLtfEval (w m b) (θ m b) x).toNat) =
        (∑ m : Fin (k + 1), if Z x = U m then 1 else 0) + (k + 1) := by
    simp only [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rw [hsum_eq]
  congr 1
  have hZ_nn : 0 ≤ Z x := Finset.sum_nonneg fun i _ => mul_nonneg (hwMod_nn i) (by positivity)
  have hZ_lt : Z x < ((k + 1 : ℕ) : ℤ) * (M : ℤ) := by
    have hle : Z x ≤ (k : ℤ) * (M : ℤ) := by
      calc Z x ≤ ∑ _i : Fin k, (M : ℤ) := Finset.sum_le_sum fun i _ => by
            cases x i
            · simp only [Bool.toNat_false, Nat.cast_zero, mul_zero]
              exact hMZ.le
            · simp only [Bool.toNat_true, Nat.cast_one, mul_one]
              exact (hwMod_lt i).le
        _ = (k : ℤ) * (M : ℤ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  have hdvd_iff :
      (M : ℤ) ∣ (c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ)) ↔ Z x % (M : ℤ) = target := by
    have hsub : (M : ℤ) ∣ (∑ i : Fin k, c i * ((x i).toNat : ℤ)) - Z x := by
      dsimp only [Z, wMod]
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← sub_mul]
      have hdiv : (M : ℤ) ∣ c i - c i % (M : ℤ) :=
        ⟨c i / (M : ℤ), by linarith [Int.mul_ediv_add_emod (c i) (M : ℤ)]⟩
      exact hdiv.mul_right _
    have hiff1 :
        (M : ℤ) ∣ (c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ)) ↔ (M : ℤ) ∣ c₀ + Z x := by
      have heq : (c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ)) =
          (c₀ + Z x) + ((∑ i : Fin k, c i * ((x i).toNat : ℤ)) - Z x) := by ring
      rw [heq, dvd_add_left hsub]
    rw [hiff1]
    change (M : ℤ) ∣ c₀ + Z x ↔ Int.ModEq (M : ℤ) (Z x) (-c₀)
    rw [Int.modEq_iff_dvd, show (-c₀ : ℤ) - Z x = -(c₀ + Z x) by ring, dvd_neg]
  have htarget_nn : 0 ≤ target := Int.emod_nonneg _ hMZ.ne'
  have htarget_lt : target < (M : ℤ) := Int.emod_lt_of_pos _ hMZ
  have hU_inj : Function.Injective U := fun m₁ m₂ h => by
    dsimp only [U] at h
    have hval : (m₁.val : ℤ) = (m₂.val : ℤ) := mul_right_cancel₀ hMZ.ne' (by linarith)
    exact Fin.ext (by exact_mod_cast hval)
  by_cases hdvd : (M : ℤ) ∣ (c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ))
  · rw [ite_eq_left hdvd]
    have hZmod : Z x % (M : ℤ) = target := hdvd_iff.mp hdvd
    have hq_nn : 0 ≤ Z x / (M : ℤ) := Int.ediv_nonneg hZ_nn hMZ.le
    have hdiv_eq : (M : ℤ) * (Z x / (M : ℤ)) + target = Z x := by
      rw [← hZmod]
      exact Int.mul_ediv_add_emod (Z x) (M : ℤ)
    have hq_lt : Z x / (M : ℤ) < ((k + 1 : ℕ) : ℤ) := by nlinarith
    let m₀ : Fin (k + 1) := ⟨(Z x / (M : ℤ)).toNat, by omega⟩
    have hm₀ : Z x = U m₀ := by
      dsimp only [U, m₀]
      rw [Int.toNat_of_nonneg hq_nn]
      linarith
    rw [Finset.sum_eq_single m₀]
    · rw [ite_eq_left hm₀]
    · exact fun m _ hne => ite_eq_right fun h => hne (hU_inj (h.symm.trans hm₀))
    · exact fun hmem => (hmem (Finset.mem_univ m₀)).elim
  · rw [ite_eq_right hdvd]
    refine Finset.sum_eq_zero fun m _ => ite_eq_right fun hEq => hdvd ?_
    rw [hdvd_iff, hEq]
    dsimp only [U]
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt htarget_nn htarget_lt]

/-! ### 4. Core pointwise `t`-approximation of any real-weight LTF -/

/-- **Core GHR/Hofmeister atomic sandwich**: for every real-weight LTF `ltfEval w_real θ_real` on
`k` bits and every precision parameter `t ≥ 1`, there exist `G = ghrAtomicGateCount k t`
integer-weight threshold gates `(bw, bθ)` of bottom `ℓ₁`-weight at most `ghrAtomicBottomL1 k t`
and an explicit offset `C₀` such that for every `x : BitString k`,
`C₀ + t · 1[ltfEval w_real θ_real x] ≤ ∑ ι, 1[intLtfEval (bw ι) (bθ ι) x]
  ≤ C₀ + t · 1[ltfEval w_real θ_real x] + ghrCollisionBound k`. -/
private theorem exists_atomic_ltf_sandwich {k t : ℕ} (w_real : Fin k → ℝ) (θ_real : ℝ) :
    ∃ (bw : Fin (ghrAtomicGateCount k t) → Fin k → ℤ)
      (bθ : Fin (ghrAtomicGateCount k t) → ℤ),
      (∀ ι, (∑ i : Fin k, (bw ι i).natAbs) ≤ ghrAtomicBottomL1 k t) ∧
      ∀ x : BitString k,
        let C₀ := t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1)
        let bit := (ltfEval w_real θ_real x).toNat
        C₀ + t * bit ≤ (∑ ι : Fin (ghrAtomicGateCount k t), (intLtfEval (bw ι) (bθ ι) x).toNat) ∧
        (∑ ι : Fin (ghrAtomicGateCount k t), (intLtfEval (bw ι) (bθ ι) x).toNat) ≤
          C₀ + t * bit + ghrCollisionBound k := by
  classical
  obtain ⟨w, θ, heq, _, hw, hθ⟩ := exists_intLtfEval_eq_ltfEval_bitWidth w_real θ_real
  obtain ⟨p₁, p₂, hinj1, hinj2, hp⟩ := exists_prime_pairs t
  let α (r : Fin t) : ℤ := (p₂ r : ℤ) * Nat.gcdB (p₁ r) (p₂ r)
  let β (r : Fin t) : ℤ := (p₁ r : ℤ) * Nat.gcdA (p₁ r) (p₂ r)
  let M (r : Fin t) : ℕ := p₁ r * p₂ r
  have hM_pos (r : Fin t) : 0 < M r := Nat.mul_pos (hp r).1.pos (hp r).2.1.pos
  have hM_le (r : Fin t) : M r ≤ ghrPrimeBound t ^ 2 := by
    dsimp only [M]
    rw [sq]
    exact Nat.mul_le_mul (hp r).2.2.2.1 (hp r).2.2.2.2
  -- For each candidate `(r, j, u, v)` obtain the `2 (k + 1)` congruence threshold gates.
  let cVec (r : Fin t) (j : Fin (ghrShiftCount k)) (i : Fin k) : ℤ :=
    α r * quotWeight w j.val i + β r * quotWeight w (j.val + 1) i
  let cZero (r : Fin t) (j : Fin (ghrShiftCount k))
      (u : Fin (6 * k + 6)) (v : Fin (4 * k + 3)) : ℤ :=
    α r * (quotConst k θ j.val - candU k u) + β r * (quotConst k θ (j.val + 1) - candV k v)
  have hcong_exists (r : Fin t) (j : Fin (ghrShiftCount k))
      (u : Fin (6 * k + 6)) (v : Fin (4 * k + 3)) :=
    exists_congruence_threshold_sum (hM_pos r) (cVec r j) (cZero r j u v)
  choose gw gθ hgL1 hgSum using hcong_exists
  -- Flatten the 6-tuple index into `Fin (ghrAtomicGateCount k t)`.
  let Idx := Fin t × Fin (ghrShiftCount k) × Fin (6 * k + 6) × Fin (4 * k + 3) × Fin (k + 1) × Bool
  have hcard : Fintype.card Idx = ghrAtomicGateCount k t := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ghrAtomicGateCount]
    ring
  let e : Fin (ghrAtomicGateCount k t) ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let bw : Fin (ghrAtomicGateCount k t) → Fin k → ℤ := fun ι =>
    let idx := e ι
    gw idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2
  let bθ : Fin (ghrAtomicGateCount k t) → ℤ := fun ι =>
    let idx := e ι
    gθ idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2
  refine ⟨bw, bθ, fun ι => ?_, fun x => ?_⟩
  · have h1 := hgL1 (e ι).1 (e ι).2.1 (e ι).2.2.1 (e ι).2.2.2.1 (e ι).2.2.2.2.1 (e ι).2.2.2.2.2
    exact h1.trans (Nat.mul_le_mul_left k (hM_le (e ι).1))
  · dsimp only
    rw [← heq x]
    -- Rewrite sum over `Fin (ghrAtomicGateCount k t)` into nested sum over `Idx`.
    have hsum_flat :
        (∑ ι : Fin (ghrAtomicGateCount k t), (intLtfEval (bw ι) (bθ ι) x).toNat) =
          ∑ r : Fin t, ∑ j : Fin (ghrShiftCount k), ∑ u : Fin (6 * k + 6), ∑ v : Fin (4 * k + 3),
            ∑ m : Fin (k + 1), ∑ b : Bool,
              (intLtfEval (gw r j u v m b) (gθ r j u v m b) x).toNat := by
      rw [e.sum_comp (fun idx : Idx =>
        (intLtfEval (gw idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2)
          (gθ idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2.1 idx.2.2.2.2.2) x).toNat)]
      simp only [Idx, Fintype.sum_prod_type]
    -- Identify the linear combination inside each `(r, j, u, v)` block.
    have hlin (r : Fin t) (j : Fin (ghrShiftCount k))
        (u : Fin (6 * k + 6)) (v : Fin (4 * k + 3)) :
        cZero r j u v + ∑ i : Fin k, cVec r j i * ((x i).toNat : ℤ) =
          α r * (quotSum w θ j.val x - candU k u) + β r * (quotSum w θ (j.val + 1) x - candV k v) :=
              by
      dsimp only [cZero, cVec, quotSum]
      have hsplit :
          (∑ i : Fin k, (α r * quotWeight w j.val i + β r * quotWeight w (j.val + 1) i) *
              ((x i).toNat : ℤ)) =
            α r * (∑ i : Fin k, quotWeight w j.val i * ((x i).toNat : ℤ)) +
              β r * (∑ i : Fin k, quotWeight w (j.val + 1) i * ((x i).toNat : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsplit]
      ring
    -- Define the exact hit predicate via CRT.
    let hit (r : Fin t) (j : Fin (ghrShiftCount k))
        (u : Fin (6 * k + 6)) (v : Fin (4 * k + 3)) : Prop :=
      (p₁ r : ℤ) ∣ (quotSum w θ j.val x - candU k u) ∧
        (p₂ r : ℤ) ∣ (quotSum w θ (j.val + 1) x - candV k v)
    have hblock (r : Fin t) (j : Fin (ghrShiftCount k))
        (u : Fin (6 * k + 6)) (v : Fin (4 * k + 3)) :
        (∑ m : Fin (k + 1), ∑ b : Bool,
            (intLtfEval (gw r j u v m b) (gθ r j u v m b) x).toNat) =
          (if hit r j u v then 1 else 0) + (k + 1) := by
      rw [hgSum r j u v x, hlin r j u v]
      have hcrt := bezout_crt_dvd_iff (hp r).1 (hp r).2.1 (hp r).2.2.1
        (quotSum w θ j.val x - candU k u) (quotSum w θ (j.val + 1) x - candV k v)
      congr 1
      by_cases h : hit r j u v
      · rw [ite_eq_left (hcrt.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hm => h (hcrt.mp hm)), ite_eq_right h]
    let Cand := Fin (ghrShiftCount k) × Fin (6 * k + 6) × Fin (4 * k + 3)
    let hitCount : ℕ := ∑ c : Cand, ∑ r : Fin t, if hit r c.1 c.2.1 c.2.2 then 1 else 0
    have htotal :
        (∑ ι : Fin (ghrAtomicGateCount k t), (intLtfEval (bw ι) (bθ ι) x).toNat) =
          t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1) + hitCount := by
      rw [hsum_flat]
      have hrewrite :
          (∑ r : Fin t, ∑ j : Fin (ghrShiftCount k), ∑ u : Fin (6 * k + 6), ∑ v : Fin (4 * k + 3),
              ∑ m : Fin (k + 1), ∑ b : Bool,
                (intLtfEval (gw r j u v m b) (gθ r j u v m b) x).toNat) =
            ∑ r : Fin t, ∑ c : Cand, ((if hit r c.1 c.2.1 c.2.2 then 1 else 0) + (k + 1)) :=
        Finset.sum_congr rfl fun r _ => by
          simp only [Cand, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hblock r j u v
      rw [hrewrite]
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm, Nat.add_comm]
      congr 1
      simp only [Cand, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]
      ring
    -- Prime-collision bound via a single nonzero difference against either `p₁` or `p₂`.
    have hcoll_one (p : Fin t → ℕ) (hinj : Function.Injective p) (hpr : ∀ r, (p r).Prime)
        (j : ℕ) (val : ℤ) (h0 : 0 ≤ val) (hhi : val < 10 * ((k + 1 : ℕ) : ℤ))
        (hne : quotSum w θ j x ≠ val) (c : Cand)
        (himp : ∀ r : Fin t, hit r c.1 c.2.1 c.2.2 → (p r : ℤ) ∣ quotSum w θ j x - val) :
        (∑ r : Fin t, if hit r c.1 c.2.1 c.2.2 then 1 else 0) ≤ ghrLogBound k := by
      rw [← Finset.card_filter]
      have hd : quotSum w θ j x - val ≠ 0 := sub_ne_zero.mpr hne
      have hQ : ∀ q ∈ Finset.univ.image p, q.Prime := fun q hq => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hq
        exact hpr r
      have hle_img :
          (Finset.univ.filter fun r : Fin t => hit r c.1 c.2.1 c.2.2).card ≤
            ((Finset.univ.image p).filter fun q : ℕ => (q : ℤ) ∣ quotSum w θ j x - val).card :=
        Finset.card_le_card_of_injOn p (fun r hr => by
          rw [Finset.mem_coe, Finset.mem_filter] at hr ⊢
          exact ⟨Finset.mem_image_of_mem p (Finset.mem_univ r), himp r hr.2⟩) hinj.injOn
      have hlog : Nat.log 2 (quotSum w θ j x - val).natAbs ≤ ghrLogBound k :=
        (Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr hd)
          (natAbs_quotSum_sub_lt hw hθ j x h0 hhi)).le
      exact hle_img.trans ((Nat.card_filter_prime_dvd_le_log hQ hd).trans hlog)
    have hcoll (c : Cand)
        (hne : ¬ (quotSum w θ c.1.val x = candU k c.2.1 ∧
          quotSum w θ (c.1.val + 1) x = candV k c.2.2)) :
        (∑ r : Fin t, if hit r c.1 c.2.1 c.2.2 then 1 else 0) ≤ ghrLogBound k := by
      by_cases hu : quotSum w θ c.1.val x ≠ candU k c.2.1
      · exact hcoll_one p₁ hinj1 (fun r => (hp r).1) c.1.val (candU k c.2.1)
          (by unfold candU ghrScaleR; omega) (by unfold candU ghrScaleR; omega) hu c
          fun _ h => h.1
      · exact hcoll_one p₂ hinj2 (fun r => (hp r).2.1) (c.1.val + 1) (candV k c.2.2)
          (by unfold candV; omega) (by unfold candV; omega) (fun hv => hne ⟨not_not.mp hu, hv⟩) c
          fun _ h => h.2
    have hCand_card : Fintype.card Cand * ghrLogBound k = ghrCollisionBound k := by
      simp only [Cand, Fintype.card_prod, Fintype.card_fin, ghrCollisionBound]
      ring
    rw [htotal, intLtfEval_eq_decide_oddMargin_pos]
    by_cases hpos : 0 < oddMargin w θ x
    · simp only [hpos, decide_true, Bool.toNat_true, mul_one]
      obtain ⟨⟨jstar, ustar, vstar⟩, hcstar_eq, hcstar_uniq⟩ :=
        existsUnique_transition_of_pos hw hθ x hpos
      let cstar : Cand := (jstar, ustar, vstar)
      have hcstar_hit : (∑ r : Fin t, if hit r cstar.1 cstar.2.1 cstar.2.2 then 1 else 0) = t := by
        have hall (r : Fin t) : hit r cstar.1 cstar.2.1 cstar.2.2 := by
          dsimp only [hit, cstar]
          rw [hcstar_eq.1, hcstar_eq.2, sub_self, sub_self]
          exact ⟨dvd_zero _, dvd_zero _⟩
        simp only [hall, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      have hsplit_hit :
          hitCount = t + ∑ c ∈ Finset.univ.erase cstar,
            ∑ r : Fin t, if hit r c.1 c.2.1 c.2.2 then (1 : ℕ) else 0 := by
        dsimp only [hitCount]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cstar), hcstar_hit]
      have hrest_le :
          (∑ c ∈ Finset.univ.erase cstar,
              ∑ r : Fin t, if hit r c.1 c.2.1 c.2.2 then (1 : ℕ) else 0) ≤ ghrCollisionBound k := by
        calc _ ≤ ∑ _c ∈ Finset.univ.erase cstar, ghrLogBound k :=
              Finset.sum_le_sum fun ⟨jc, uc, vc⟩ hc =>
                hcoll (jc, uc, vc) fun hmatch =>
                  (Finset.mem_erase.mp hc).1 (hcstar_uniq (jc, uc, vc) hmatch)
          _ ≤ Fintype.card Cand * ghrLogBound k := by
              rw [Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (Finset.card_erase_le.trans_eq Finset.card_univ)
          _ = ghrCollisionBound k := hCand_card
      omega
    · have hneg : oddMargin w θ x < 0 := lt_of_le_of_ne (not_lt.mp hpos) (oddMargin_ne_zero w θ x)
      simp only [hpos, decide_false, Bool.toNat_false, mul_zero, add_zero]
      have hhit_le : hitCount ≤ ghrCollisionBound k := by
        calc hitCount ≤ ∑ _c : Cand, ghrLogBound k :=
              Finset.sum_le_sum fun c _ => hcoll c fun hmatch => by
                have hQn := quotSum_neg_of_oddMargin_neg w θ c.1.val x hneg
                have hUpos : 0 < candU k c.2.1 := by unfold candU ghrScaleR; omega
                omega
          _ = ghrCollisionBound k := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hCand_card]
      omega

/-! ### 5. Single-gate `THR ⊆ MAJ ∘ MAJ` and depth-2 `MAJ ∘ THR = MAJ ∘ MAJ` -/

/-- **Goldmann–Håstad–Razborov / Hofmeister weight elimination (single-gate `MajOfMajGate` form)**
([GoldmannHastadRazborov1992], [Hofmeister1996]): every arbitrary real-weight linear threshold
function `ltfEval w_real θ_real` on `k` bits is computed identically by a `MajOfMajGate k` with
all top weights equal to `+1`, gate count `ghrAtomicGateCount k (ghrCollisionBound k + 1)` (which
equals `topWeightL1`), and maximum bottom `ℓ₁`-weight at most
`ghrAtomicBottomL1 k (ghrCollisionBound k + 1)` — all polynomial in `k`. -/
theorem exists_majOfMajGate_eq_ltfEval {k : ℕ} (w_real : Fin k → ℝ) (θ_real : ℝ) :
    ∃ C : MajOfMajGate k,
      (∀ x : BitString k, C.eval x = ltfEval w_real θ_real x) ∧
      (∀ j : Fin C.gateCount, C.topWeight j = 1) ∧
      C.gateCount = ghrAtomicGateCount k (ghrCollisionBound k + 1) ∧
      C.topWeightL1 = ghrAtomicGateCount k (ghrCollisionBound k + 1) ∧
      C.maxBottomWeightL1 ≤ ghrAtomicBottomL1 k (ghrCollisionBound k + 1) := by
  set t := ghrCollisionBound k + 1
  obtain ⟨bw, bθ, hL1, hsand⟩ := exists_atomic_ltf_sandwich (t := t) w_real θ_real
  let C₀ : ℕ := t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1)
  let C : MajOfMajGate k := {
    gateCount := ghrAtomicGateCount k t
    topWeight := fun _ => 1
    topThreshold := (C₀ + t : ℕ)
    bottomWeight := bw
    bottomThreshold := bθ
  }
  refine ⟨C, fun x => ?_, fun _ => rfl, rfl, ?_, ?_⟩
  · have hx := hsand x
    dsimp only at hx
    dsimp only [MajOfMajGate.eval]
    rw [intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff]
    have hsum :
        (∑ j : Fin C.gateCount,
            C.topWeight j * ((intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x).toNat : ℤ)) =
          ((∑ j : Fin (ghrAtomicGateCount k t), (intLtfEval (bw j) (bθ j) x).toNat : ℕ) : ℤ) := by
      simp only [C, one_mul, Nat.cast_sum]
    rw [hsum]
    change ((C₀ + t : ℕ) : ℤ) ≤ _ ↔ _
    rw [Nat.cast_le]
    cases hb : ltfEval w_real θ_real x
    · simp only [hb, Bool.toNat_false, mul_zero, add_zero] at hx
      simp only [Bool.false_eq_true, iff_false]
      omega
    · simp only [hb, Bool.toNat_true, mul_one] at hx
      simp only [iff_true]
      exact hx.1
  · unfold MajOfMajGate.topWeightL1
    simp only [C, Int.natAbs_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  · unfold MajOfMajGate.maxBottomWeightL1
    exact Finset.sup_le fun j _ => hL1 j

/-- Negation of a real-weight linear threshold function is again a real-weight linear threshold
function (via Muroga integer representation). -/
private theorem exists_ltfEval_eq_not {k : ℕ} (w : Fin k → ℝ) (θ : ℝ) :
    ∃ (w' : Fin k → ℝ) (θ' : ℝ), ∀ x : BitString k, ltfEval w' θ' x = !ltfEval w θ x := by
  obtain ⟨w_int, θ_int, heq, -, -⟩ := exists_intLtfEval_eq_ltfEval_bitWidth w θ
  refine ⟨fun i => ((-w_int i : ℤ) : ℝ), ((1 - θ_int : ℤ) : ℝ), fun x => ?_⟩
  rw [ltfEval_intCast, ← heq x, intLtfEval, intLtfEval]
  have hsum : (∑ i : Fin k, (-w_int i) * ((x i).toNat : ℤ)) =
      -(∑ i : Fin k, w_int i * ((x i).toNat : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- **Goldmann–Håstad–Razborov depth-2 weight collapse (`MAJ ∘ THR ⊆ MAJ ∘ MAJ`)**
([GoldmannHastadRazborov1992], via the deterministic prime-pair construction following
[Hofmeister1996]): every `MajOfThrGate k` `C` of top `ℓ₁`-weight `W = C.topWeightL1` (with
arbitrary real bottom weights and unrestricted bottom gate count) is computed identically by a
`MajOfMajGate k` `D` with nonnegative top weights, `D.gateCount ≤ ghrMajThrGateCount k W`,
`D.topWeightL1 = ghrMajThrGateCount k W`, and `D.maxBottomWeightL1 ≤ ghrMajThrBotL1 k W`. -/
theorem exists_majOfMajGate_eq_majOfThrGate {k : ℕ} (C : MajOfThrGate k) :
    ∃ D : MajOfMajGate k,
      (∀ x : BitString k, D.eval x = C.eval x) ∧
      (∀ j : Fin D.gateCount, 0 ≤ D.topWeight j) ∧
      D.gateCount ≤ ghrMajThrGateCount k C.topWeightL1 ∧
      D.topWeightL1 = ghrMajThrGateCount k C.topWeightL1 ∧
      D.maxBottomWeightL1 ≤ ghrMajThrBotL1 k C.topWeightL1 := by
  classical
  set W := C.topWeightL1
  rcases Nat.eq_zero_or_pos W with hW0 | hWpos
  · -- Top weights are all zero, so `C` is constant.
    have hall0 : ∀ a : Fin C.gateCount, C.topWeight a = 0 := by
      intro a
      have hle : (C.topWeight a).natAbs ≤ ∑ b : Fin C.gateCount, (C.topWeight b).natAbs :=
        Finset.single_le_sum (f := fun b => (C.topWeight b).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)
      have : (C.topWeight a).natAbs = 0 := by
        change (C.topWeight a).natAbs ≤ W at hle; omega
      exact Int.natAbs_eq_zero.mp this
    refine ⟨{
      gateCount := 0
      topWeight := Fin.elim0
      topThreshold := C.topThreshold
      bottomWeight := Fin.elim0
      bottomThreshold := Fin.elim0
    }, fun x => ?_, fun j => j.elim0, Nat.zero_le _, ?_, Nat.zero_le _⟩
    · simp only [MajOfMajGate.eval, MajOfThrGate.eval, intLtfEval, Finset.univ_eq_empty,
        Finset.sum_empty, hall0, zero_mul, Finset.sum_const_zero]
    · change 0 = ghrMajThrGateCount k W
      rw [hW0, ghrMajThrGateCount, zero_mul]
  · -- Restrict to active top gates `S = {a | C.topWeight a ≠ 0}`, of cardinality `≤ W`.
    set S : Finset (Fin C.gateCount) := Finset.univ.filter fun a => C.topWeight a ≠ 0
    have hS_sum : (∑ a ∈ S, (C.topWeight a).natAbs) = W := by
      change (∑ a ∈ S, (C.topWeight a).natAbs) = ∑ a : Fin C.gateCount, (C.topWeight a).natAbs
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => C.topWeight a ≠ 0)
        (fun a => (C.topWeight a).natAbs)]
      have hzero :
          (∑ a ∈ Finset.univ.filter (fun a : Fin C.gateCount => ¬ C.topWeight a ≠ 0),
              (C.topWeight a).natAbs) = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have := not_not.mp (Finset.mem_filter.mp ha).2
          rw [this, Int.natAbs_zero]
      rw [hzero, add_zero]
    have hS_card : S.card ≤ W := by
      rw [← hS_sum]
      calc S.card = ∑ _a ∈ S, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ a ∈ S, (C.topWeight a).natAbs := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hne := (Finset.mem_filter.mp ha).2
            omega
    let eS : Fin S.card ≃ S := (S.equivFinOfCardEq rfl).symm
    let dCoeff (a : Fin S.card) : ℕ := (C.topWeight (eS a).val).natAbs
    have hd_sum : (∑ a : Fin S.card, dCoeff a) = W := by
      rw [← hS_sum, ← Finset.sum_coe_sort S]
      exact eS.sum_comp (fun s : S => (C.topWeight s.val).natAbs)
    -- Flip negative-weight bottom LTFs so every active top coefficient is nonnegative.
    have hflip_exists (a : Fin S.card) :
        ∃ (w' : Fin k → ℝ) (θ' : ℝ),
          ∀ x : BitString k,
            ltfEval w' θ' x =
              if C.topWeight (eS a).val < 0 then
                !(ltfEval (C.bottomWeight (eS a).val) (C.bottomThreshold (eS a).val) x)
              else ltfEval (C.bottomWeight (eS a).val) (C.bottomThreshold (eS a).val) x := by
      by_cases hneg : C.topWeight (eS a).val < 0
      · obtain ⟨w', θ', hw'⟩ :=
          exists_ltfEval_eq_not (C.bottomWeight (eS a).val) (C.bottomThreshold (eS a).val)
        exact ⟨w', θ', fun x => by rw [ite_eq_left hneg, hw']⟩
      · exact ⟨C.bottomWeight (eS a).val, C.bottomThreshold (eS a).val,
          fun x => by rw [ite_eq_right hneg]⟩
    choose wFlip θFlip hFlip using hflip_exists
    -- Apply the atomic sandwich at precision `t = W * E + 1` to each flipped bottom gate.
    set t := W * ghrCollisionBound k + 1
    set G := ghrAtomicGateCount k t
    set C₀ := t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1)
    have hsand_exists (a : Fin S.card) :=
      exists_atomic_ltf_sandwich (t := t) (wFlip a) (θFlip a)
    choose bw bθ hbL1 hbsand using hsand_exists
    -- Build the combined `MajOfMajGate k` over `Fin S.card × Fin G`.
    let ePair : Fin (S.card * G) ≃ Fin S.card × Fin G := finProdFinEquiv.symm
    let θShift : ℤ :=
      C.topThreshold + ∑ a : Fin C.gateCount, if C.topWeight a < 0 then ((C.topWeight a).natAbs : ℤ)
        else 0
    let D : MajOfMajGate k := {
      gateCount := S.card * G
      topWeight := fun idx => (dCoeff (ePair idx).1 : ℤ)
      topThreshold := (t : ℤ) * θShift + (W : ℤ) * (C₀ : ℤ)
      bottomWeight := fun idx => bw (ePair idx).1 (ePair idx).2
      bottomThreshold := fun idx => bθ (ePair idx).1 (ePair idx).2
    }
    refine ⟨D, fun x => ?_, fun idx => Int.natCast_nonneg _, ?_, ?_, ?_⟩
    · let targetSum : ℕ := ∑ a : Fin S.card, dCoeff a * (ltfEval (wFlip a) (θFlip a) x).toNat
      let actualSum : ℕ :=
        ∑ a : Fin S.card, ∑ ι : Fin G, dCoeff a * (intLtfEval (bw a ι) (bθ a ι) x).toNat
      have hC_rewrite :
          (∑ a : Fin C.gateCount, C.topWeight a *
              ((ltfEval (C.bottomWeight a) (C.bottomThreshold a) x).toNat : ℤ)) +
            (∑ a : Fin C.gateCount, if C.topWeight a < 0 then ((C.topWeight a).natAbs : ℤ) else 0) =
            (targetSum : ℤ) := by
        rw [Cslib.sum_int_mul_toNat_add_negWeightShift C.topWeight
          (fun a => ltfEval (C.bottomWeight a) (C.bottomThreshold a) x)]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => C.topWeight a ≠ 0)]
        have hz :
            (∑ a ∈ Finset.univ.filter (fun a : Fin C.gateCount => ¬ C.topWeight a ≠ 0),
                (C.topWeight a).natAbs *
                  (if C.topWeight a < 0 then
                      !ltfEval (C.bottomWeight a) (C.bottomThreshold a) x
                    else ltfEval (C.bottomWeight a) (C.bottomThreshold a) x).toNat) = 0 :=
          Finset.sum_eq_zero fun a ha => by
            rw [not_not.mp (Finset.mem_filter.mp ha).2, Int.natAbs_zero, zero_mul]
        rw [hz, add_zero, ← Finset.sum_coe_sort S, ← eS.sum_comp]
        exact Finset.sum_congr rfl fun a _ => by rw [hFlip a x]
      have hD_sum :
          (∑ idx : Fin D.gateCount, D.topWeight idx *
              ((intLtfEval (D.bottomWeight idx) (D.bottomThreshold idx) x).toNat : ℤ)) =
            (actualSum : ℤ) := by
        dsimp only [D]
        rw [ePair.sum_comp (fun p : Fin S.card × Fin G =>
          (dCoeff p.1 : ℤ) * ((intLtfEval (bw p.1 p.2) (bθ p.1 p.2) x).toNat : ℤ)),
          Fintype.sum_prod_type]
        simp only [actualSum, Nat.cast_sum, Nat.cast_mul]
      have hact : actualSum =
          ∑ a : Fin S.card, dCoeff a * ∑ ι : Fin G, (intLtfEval (bw a ι) (bθ a ι) x).toNat := by
        simp only [actualSum, Finset.mul_sum]
      have hbase :
          (∑ a : Fin S.card, dCoeff a * (C₀ + t * (ltfEval (wFlip a) (θFlip a) x).toNat)) =
            W * C₀ + t * targetSum := by
        have hstep (a : Fin S.card) :
            dCoeff a * (C₀ + t * (ltfEval (wFlip a) (θFlip a) x).toNat) =
              dCoeff a * C₀ + t * (dCoeff a * (ltfEval (wFlip a) (θFlip a) x).toNat) := by ring
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hd_sum]
      have hlo : W * C₀ + t * targetSum ≤ actualSum := by
        rw [hact, ← hbase]
        exact Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hbsand a x).1
      have hhi : actualSum ≤ W * C₀ + t * targetSum + W * ghrCollisionBound k := by
        rw [hact]
        calc _ ≤ ∑ a : Fin S.card, dCoeff a *
              (C₀ + t * (ltfEval (wFlip a) (θFlip a) x).toNat + ghrCollisionBound k) :=
              Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hbsand a x).2
          _ = W * C₀ + t * targetSum + W * ghrCollisionBound k := by
              have hsplit (a : Fin S.card) :
                  dCoeff a * (C₀ + t * (ltfEval (wFlip a) (θFlip a) x).toNat +
                      ghrCollisionBound k) =
                    dCoeff a * (C₀ + t * (ltfEval (wFlip a) (θFlip a) x).toNat) +
                      dCoeff a * ghrCollisionBound k := mul_add _ _ _
              simp_rw [hsplit]
              rw [Finset.sum_add_distrib, hbase, ← Finset.sum_mul, hd_sum]
      dsimp only [MajOfMajGate.eval, MajOfThrGate.eval]
      rw [intLtfEval, intLtfEval, hD_sum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      have hC_iff :
          C.topThreshold ≤ ∑ a : Fin C.gateCount, C.topWeight a *
              ((ltfEval (C.bottomWeight a) (C.bottomThreshold a) x).toNat : ℤ) ↔
            θShift ≤ (targetSum : ℤ) := by
        dsimp only [θShift]
        omega
      rw [hC_iff]
      change (t : ℤ) * θShift + (W : ℤ) * (C₀ : ℤ) ≤ (actualSum : ℤ) ↔ θShift ≤ (targetSum : ℤ)
      have hloZ : (W : ℤ) * (C₀ : ℤ) + (t : ℤ) * (targetSum : ℤ) ≤ (actualSum : ℤ) := by
        exact_mod_cast hlo
      have hhiZ : (actualSum : ℤ) ≤ (W : ℤ) * (C₀ : ℤ) + (t : ℤ) * (targetSum : ℤ) +
          (W : ℤ) * (ghrCollisionBound k : ℤ) := by exact_mod_cast hhi
      have ht_gt : (W : ℤ) * (ghrCollisionBound k : ℤ) < (t : ℤ) := by
        dsimp only [t]
        push_cast
        omega
      have ht_pos : (0 : ℤ) < (t : ℤ) := by
        dsimp only [t]
        positivity
      refine ⟨fun hD => ?_, fun hC => ?_⟩
      · by_contra hlt
        have hmul : (t : ℤ) * ((targetSum : ℤ) + 1) ≤ (t : ℤ) * θShift :=
          mul_le_mul_of_nonneg_left (by omega) ht_pos.le
        nlinarith
      · have hmul : (t : ℤ) * θShift ≤ (t : ℤ) * (targetSum : ℤ) :=
          mul_le_mul_of_nonneg_left hC ht_pos.le
        linarith
    · exact Nat.mul_le_mul_right G hS_card
    · unfold MajOfMajGate.topWeightL1 ghrMajThrGateCount
      dsimp only [D]
      rw [ePair.sum_comp (fun p : Fin S.card × Fin G => ((dCoeff p.1 : ℤ)).natAbs),
        Fintype.sum_prod_type]
      simp only [Int.natAbs_natCast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.sum_mul, hd_sum, mul_comm G]
      rfl
    · exact Finset.sup_le fun idx _ => hbL1 (ePair idx).1 (ePair idx).2

/-- **Depth-2 threshold class collapse**: `MajOfThrClass = MajOfMajClass`
([GoldmannHastadRazborov1992]). Every language computed by polynomial-top-weight `MAJ ∘ THR`
circuits (with arbitrary real bottom weights and unrestricted bottom fan-in) is computed by
polynomial-weight `MAJ ∘ MAJ` circuits. -/
theorem majOfThrClass_eq_majOfMajClass : MajOfThrClass = MajOfMajClass := by
  refine Set.Subset.antisymm ?_ majOfMajClass_subset_majOfThrClass
  rintro L ⟨s, hs, hL⟩
  let s' (n : ℕ) : ℕ :=
    max (ghrMajThrGateCount n (s n)) (ghrMajThrBotL1 n (s n))
  have hs' : PolynomiallyBounded s' := by
    dsimp only [s']
    have h1 : PolynomiallyBounded (fun n => ghrMajThrGateCount n (s n)) :=
      polynomiallyBounded_ghrMajThrGateCount PolynomiallyBounded.id hs
    have h2 : PolynomiallyBounded (fun n => ghrMajThrBotL1 n (s n)) :=
      polynomiallyBounded_ghrMajThrBotL1 PolynomiallyBounded.id hs
    exact h1.max h2
  refine ⟨s', hs', fun n => ?_⟩
  obtain ⟨C, htop, heval⟩ := hL n
  obtain ⟨D, hDeval, -, -, hDtop, hDbot⟩ := exists_majOfMajGate_eq_majOfThrGate C
  refine ⟨D, ?_, ?_, fun x => (heval x).trans (by rw [hDeval x])⟩
  · exact (hDtop.le.trans (ghrMajThrGateCount_mono le_rfl htop)).trans (le_max_left _ _)
  · exact (hDbot.trans (ghrMajThrBotL1_mono le_rfl htop)).trans (le_max_right _ _)

/-! ### 6. Lowering integer-weight gates to canonical `Circuit Threshold.signature` -/

/-- Wire-multiplicity list replicating each index `i : Fin m` exactly `w i` times. -/
def weightWireList {m : ℕ} (w : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun i => List.replicate (w i) i

/-- The length of `weightWireList w` is the sum of the integer weights `∑ i, w i`. -/
theorem length_weightWireList {m : ℕ} (w : Fin m → ℕ) :
    (weightWireList w).length = ∑ i : Fin m, w i := by
  unfold weightWireList
  rw [List.length_flatMap]
  simp only [List.length_replicate, ← Fin.sum_univ_def]

/-- The Hamming weight of `x` sampled along `weightWireList w` equals `∑ i, w i * (x i).toNat`. -/
theorem weight_get_weightWireList {m : ℕ} (w : Fin m → ℕ) (x : BitString m) :
    BitString.weight (fun a : Fin (weightWireList w).length => x ((weightWireList w).get a)) =
      ∑ i : Fin m, w i * (x i).toNat := by
  rw [BitString.weight_eq_sum_toNat]
  have hfin :
      (∑ a : Fin (weightWireList w).length, (x ((weightWireList w).get a)).toNat) =
        ((weightWireList w).map fun i => (x i).toNat).sum := by
    rw [Fin.sum_univ_def]
    change (List.map ((fun i => (x i).toNat) ∘ (weightWireList w).get)
      (List.finRange (weightWireList w).length)).sum = _
    rw [← List.map_map, List.map_get_finRange]
  rw [hfin]
  unfold weightWireList
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  have hinner :
      (List.finRange m).map (fun i => ((List.replicate (w i) i).map fun j => (x j).toNat).sum) =
        (List.finRange m).map (fun i => w i * (x i).toNat) := by
    refine List.map_congr_left fun i _ => ?_
    rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [← Fin.sum_univ_def]
  exact congrArg List.sum hinner

/-- A single unweighted `Threshold.signature` gate implementing a nonnegative integer-weight
threshold function `intLtfEval (fun i => (w i : ℤ)) θ` via wire multiplicity. -/
def nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    Circuit Threshold.signature m 1 :=
  let L := weightWireList w
  let cutoff : ℕ := if θ ≤ 0 then 0 else if (L.length : ℤ) < θ then L.length + 1 else θ.toNat
  Circuit.oneGate (σ := Threshold.signature) (.threshold L.length cutoff) (fun a => L.get a)

/-- `nonnegIntLtfGate w θ` computes `intLtfEval (fun i => (w i : ℤ)) θ`. -/
theorem eval_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) (x : BitString m) :
    (nonnegIntLtfGate w θ).eval Threshold.interpretation x 0 =
      intLtfEval (fun i => (w i : ℤ)) θ x := by
  unfold nonnegIntLtfGate intLtfEval
  simp only [Circuit.eval_oneGate, Threshold.interpretation_threshold, threshold_apply]
  rw [weight_get_weightWireList]
  have hsum_cast :
      (∑ i : Fin m, (w i : ℤ) * ((x i).toNat : ℤ)) =
        ((∑ i : Fin m, w i * (x i).toNat : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Nat.cast_mul]
  rw [hsum_cast, length_weightWireList]
  have hle_W : (∑ i : Fin m, w i * (x i).toNat) ≤ ∑ i : Fin m, w i :=
    Finset.sum_le_sum fun i _ => by cases x i <;> simp
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  split_ifs with h1 h2
  · simp only [Nat.zero_le, true_iff]; omega
  · constructor <;> intro h <;> omega
  · have : (θ.toNat : ℤ) = θ := Int.toNat_of_nonneg (by omega)
    omega

/-- `nonnegIntLtfGate w θ` consists of a single gate. -/
theorem size_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).size = 1 := by
  rfl

/-- `nonnegIntLtfGate w θ` has raw depth `1`. -/
theorem depth_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).depth = 1 := by
  exact Circuit.depth_oneGate _ _

/-- `nonnegIntLtfGate w θ` has threshold depth `1`. -/
theorem depthWith_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).depthWith Threshold.thresholdCost = 1 := by
  exact Circuit.depthWith_oneGate _ _ _

/-- The total wire fan-in of `nonnegIntLtfGate w θ` equals `∑ i, w i`. -/
theorem totalFanIn_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).totalFanIn = ∑ i : Fin m, w i := by
  unfold nonnegIntLtfGate Circuit.totalFanIn
  simpa only [circuit_simps] using length_weightWireList w

/-- Parallel input-negation layer flipping coordinates where `w i < 0` (threshold cost `0`). -/
def signedInputLayer {m : ℕ} (w : Fin m → ℤ) : Circuit Threshold.signature m m :=
  Circuit.pi fun i =>
    if w i < 0 then Circuit.oneGate (σ := Threshold.signature) .not (fun _ => i)
    else Circuit.wiring Threshold.signature (fun _ => i)

/-- `signedInputLayer w` negates precisely the inputs with negative weight `w i < 0`. -/
theorem eval_signedInputLayer {m : ℕ} (w : Fin m → ℤ) (x : BitString m) (i : Fin m) :
    (signedInputLayer w).eval Threshold.interpretation x i =
      if w i < 0 then !x i else x i := by
  unfold signedInputLayer
  rw [Circuit.eval_pi]
  dsimp only
  split_ifs <;> rfl

/-- `signedInputLayer w` has size at most `m`. -/
theorem size_signedInputLayer_le {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).size ≤ m := by
  unfold signedInputLayer
  rw [Circuit.size_pi]
  calc ∑ i : Fin m,
          (if w i < 0 then Circuit.oneGate (σ := Threshold.signature) .not (fun _ => i)
            else Circuit.wiring Threshold.signature (fun _ => i)).size
      ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = m := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]

/-- `signedInputLayer w` has raw depth at most `1`. -/
theorem depth_signedInputLayer_le {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).depth ≤ 1 := by
  unfold signedInputLayer
  refine Circuit.depth_pi_le _ fun i => ?_
  split_ifs <;> simp

/-- `signedInputLayer w` has threshold depth `0`. -/
theorem depthWith_signedInputLayer {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).depthWith Threshold.thresholdCost ≤ 0 := by
  unfold signedInputLayer
  refine Circuit.depthWith_pi_le _ _ fun i => ?_
  split_ifs <;> simp

/-- `signedInputLayer w` has total wire fan-in at most `m`. -/
theorem totalFanIn_signedInputLayer_le {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).totalFanIn ≤ m := by
  unfold signedInputLayer Circuit.totalFanIn
  rw [Circuit.cost_program_pi]
  calc ∑ i : Fin m,
          (if w i < 0 then Circuit.oneGate (σ := Threshold.signature) .not (fun _ => i)
            else Circuit.wiring Threshold.signature (fun _ => i)).program.cost
              Threshold.signature.Arity
      ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => by
          by_cases h : w i < 0
          · rw [ite_eq_left h]
            simp only [circuit_simps, Threshold.Op.arity, le_refl]
          · rw [ite_eq_right h]
            simp only [circuit_simps, zero_le]
    _ = m := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]

/-- A canonical `Circuit Threshold.signature m 1` computing any signed integer-weight threshold
function `intLtfEval w θ`, with threshold depth `1`, raw depth at most `2`, size at most `m + 1`,
and total wire count at most `m + ∑ i, (w i).natAbs`. -/
def signedIntLtfCircuit {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    Circuit Threshold.signature m 1 :=
  (nonnegIntLtfGate (fun i => (w i).natAbs)
      (θ + ∑ i : Fin m, if w i < 0 then ((w i).natAbs : ℤ) else 0)).comp (signedInputLayer w)

/-- `signedIntLtfCircuit w θ` computes `intLtfEval w θ`. -/
theorem eval_signedIntLtfCircuit {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) (x : BitString m) :
    (signedIntLtfCircuit w θ).eval Threshold.interpretation x 0 = intLtfEval w θ x := by
  unfold signedIntLtfCircuit
  rw [Circuit.eval_comp, eval_nonnegIntLtfGate]
  simp only [intLtfEval, eval_signedInputLayer]
  have hsum := Cslib.sum_int_mul_toNat_add_negWeightShift w x
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  simp only [Nat.cast_sum, Nat.cast_mul] at hsum
  omega

/-- `signedIntLtfCircuit w θ` has size at most `m + 1`. -/
theorem size_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).size ≤ m + 1 := by
  unfold signedIntLtfCircuit
  rw [Circuit.size_comp, size_nonnegIntLtfGate]
  have := size_signedInputLayer_le w
  omega

/-- `signedIntLtfCircuit w θ` has raw depth at most `2`. -/
theorem depth_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).depth ≤ 2 := by
  have h1 := depth_nonnegIntLtfGate (fun i => (w i).natAbs)
    (θ + ∑ i : Fin m, if w i < 0 then ((w i).natAbs : ℤ) else 0)
  have h2 := depth_signedInputLayer_le w
  circuit_bound [signedIntLtfCircuit]

/-- `signedIntLtfCircuit w θ` has threshold depth at most `1`. -/
theorem depthWith_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).depthWith Threshold.thresholdCost ≤ 1 := by
  have h1 := depthWith_nonnegIntLtfGate (fun i => (w i).natAbs)
    (θ + ∑ i : Fin m, if w i < 0 then ((w i).natAbs : ℤ) else 0)
  have h2 := depthWith_signedInputLayer w
  circuit_bound [signedIntLtfCircuit]

/-- `signedIntLtfCircuit w θ` has total wire fan-in at most `m + ∑ i, (w i).natAbs`. -/
theorem totalFanIn_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).totalFanIn ≤ m + ∑ i : Fin m, (w i).natAbs := by
  unfold signedIntLtfCircuit Circuit.totalFanIn
  rw [Circuit.cost_program_comp]
  have h1 : (nonnegIntLtfGate (fun i => (w i).natAbs)
      (θ + ∑ i : Fin m, if w i < 0 then ((w i).natAbs : ℤ) else 0)).totalFanIn =
      ∑ i : Fin m, (w i).natAbs := totalFanIn_nonnegIntLtfGate _ _
  have h2 := totalFanIn_signedInputLayer_le w
  change _ + _ ≤ _
  unfold Circuit.totalFanIn at h1 h2
  omega

/-- **Single real-weight threshold gate in canonical depth-2 unweighted `Threshold` circuits**
([GoldmannHastadRazborov1992], [Hofmeister1996]): every arbitrary real-weight
`ltfEval w_real θ_real` on `k` inputs is computed by a canonical `Circuit Threshold.signature k 1`
of threshold depth at most `2` (raw depth at most `3`) with polynomial gate count and total wire
count. -/
theorem exists_thresholdCircuit_eq_ltfEval {k : ℕ} (w_real : Fin k → ℝ) (θ_real : ℝ) :
    ∃ D : Circuit Threshold.signature k 1,
      D.Computes Threshold.interpretation (single (ltfEval w_real θ_real)) ∧
      D.depthWith Threshold.thresholdCost ≤ 2 ∧
      D.depth ≤ 3 ∧
      D.size ≤ 1 + ghrAtomicGateCount k (ghrCollisionBound k + 1) * (k + 1) ∧
      D.totalFanIn ≤
        ghrAtomicGateCount k (ghrCollisionBound k + 1) *
          (1 + k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) := by
  obtain ⟨C, hCeval, hCtop1, hCcnt, hCtopL1, hCbotL1⟩ :=
    exists_majOfMajGate_eq_ltfEval w_real θ_real
  let bot : Circuit Threshold.signature k C.gateCount :=
    Circuit.pi fun j => signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)
  let top : Circuit Threshold.signature C.gateCount 1 :=
    nonnegIntLtfGate (fun _ => 1) C.topThreshold
  let D : Circuit Threshold.signature k 1 := top.comp bot
  refine ⟨D, fun x => funext fun o => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, single_apply]
    dsimp only [D, top, bot]
    rw [Circuit.eval_comp, eval_nonnegIntLtfGate, Circuit.eval_pi]
    have hbot (j : Fin C.gateCount) :
        (signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)).eval
            Threshold.interpretation x 0 =
          intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x :=
      eval_signedIntLtfCircuit _ _ x
    simp only [hbot]
    rw [← hCeval x]
    unfold MajOfMajGate.eval
    have hw : (fun j : Fin C.gateCount => ((1 : ℕ) : ℤ)) = C.topWeight :=
      funext fun j => (hCtop1 j).symm
    rw [hw]
  · have htop := depthWith_nonnegIntLtfGate (fun _ : Fin C.gateCount => 1) C.topThreshold
    have hbot := fun j => depthWith_signedIntLtfCircuit_le (C.bottomWeight j) (C.bottomThreshold j)
    circuit_bound [D, top, bot]
  · have htop := depth_nonnegIntLtfGate (fun _ : Fin C.gateCount => 1) C.topThreshold
    have hbot := fun j => depth_signedIntLtfCircuit_le (C.bottomWeight j) (C.bottomThreshold j)
    circuit_bound [D, top, bot]
  · dsimp only [D, top, bot]
    rw [Circuit.size_comp, size_nonnegIntLtfGate, Circuit.size_pi]
    have hsum :
        (∑ j : Fin C.gateCount,
            (signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)).size) ≤
          C.gateCount * (k + 1) := by
      calc _ ≤ ∑ _j : Fin C.gateCount, (k + 1) :=
            Finset.sum_le_sum fun j _ => size_signedIntLtfCircuit_le _ _
        _ = C.gateCount * (k + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc (∑ j : Fin C.gateCount,
            (signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)).size) + 1
        ≤ C.gateCount * (k + 1) + 1 := Nat.add_le_add_right hsum 1
      _ = 1 + ghrAtomicGateCount k (ghrCollisionBound k + 1) * (k + 1) := by
          rw [hCcnt, Nat.add_comm]
  · dsimp only [D, top, bot]
    unfold Circuit.totalFanIn
    rw [Circuit.cost_program_comp, Circuit.cost_program_pi]
    have htopW :
        (nonnegIntLtfGate (fun _ : Fin C.gateCount => 1) C.topThreshold).totalFanIn =
          C.gateCount := by
      rw [totalFanIn_nonnegIntLtfGate]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hbotW :
        (∑ j : Fin C.gateCount,
            (signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)).totalFanIn) ≤
          C.gateCount * (k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) := by
      calc _ ≤ ∑ _j : Fin C.gateCount, (k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) := by
            refine Finset.sum_le_sum fun j _ => (totalFanIn_signedIntLtfCircuit_le _ _).trans ?_
            have hle : (∑ i : Fin k, (C.bottomWeight j i).natAbs) ≤ C.maxBottomWeightL1 :=
              Finset.le_sup (f := fun j => ∑ i : Fin k, (C.bottomWeight j i).natAbs)
                (Finset.mem_univ j)
            omega
        _ = C.gateCount * (k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    unfold Circuit.totalFanIn at htopW hbotW
    rw [htopW]
    have : C.gateCount + C.gateCount * (k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) =
        ghrAtomicGateCount k (ghrCollisionBound k + 1) *
          (1 + k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) := by
      rw [hCcnt]; ring
    omega

/-! ### 7. Depth-`d` inductive simulation (`MAJ ∘ THR^d ⊆ MAJ^{d+1}` and `THR^d ⊆ MAJ^{d+1}`) -/

/-- Gate-count upper bound for compiling a `MAJ ∘ THR^d` circuit on `N = n + g` wires with top
`ℓ₁`-weight `W` into a depth-`(d + 1)` unweighted `Threshold` circuit. -/
def ghrDepthSize : ℕ → ℕ → ℕ → ℕ
  | 0, N, _ => N + 1
  | d + 1, N, W => 1 + ghrMajThrGateCount N W * ghrDepthSize d N (ghrMajThrBotL1 N W)

/-- Total wire-count (`Circuit.totalFanIn`) upper bound for compiling a `MAJ ∘ THR^d` circuit on
`N = n + g` wires with top `ℓ₁`-weight `W` into a depth-`(d + 1)` unweighted `Threshold`
circuit. -/
def ghrDepthWire : ℕ → ℕ → ℕ → ℕ
  | 0, N, W => N + W
  | d + 1, N, W =>
    ghrMajThrGateCount N W + ghrMajThrGateCount N W * ghrDepthWire d N (ghrMajThrBotL1 N W)

private theorem ghrDepthSize_mono : ∀ (d : ℕ) {N₁ N₂ W₁ W₂ : ℕ},
    N₁ ≤ N₂ → W₁ ≤ W₂ → ghrDepthSize d N₁ W₁ ≤ ghrDepthSize d N₂ W₂
  | 0, _, _, _, _, hN, _ => by unfold ghrDepthSize; omega
  | d + 1, _, _, _, _, hN, hW => by
    unfold ghrDepthSize
    exact Nat.add_le_add_left
      (Nat.mul_le_mul (ghrMajThrGateCount_mono hN hW)
        (ghrDepthSize_mono d hN (ghrMajThrBotL1_mono hN hW))) 1

private theorem ghrDepthWire_mono : ∀ (d : ℕ) {N₁ N₂ W₁ W₂ : ℕ},
    N₁ ≤ N₂ → W₁ ≤ W₂ → ghrDepthWire d N₁ W₁ ≤ ghrDepthWire d N₂ W₂
  | 0, _, _, _, _, hN, hW => by unfold ghrDepthWire; omega
  | d + 1, _, _, _, _, hN, hW => by
    unfold ghrDepthWire
    exact Nat.add_le_add (ghrMajThrGateCount_mono hN hW)
      (Nat.mul_le_mul (ghrMajThrGateCount_mono hN hW)
        (ghrDepthWire_mono d hN (ghrMajThrBotL1_mono hN hW)))

/-- For every fixed depth `d`, `ghrDepthSize d (f n) (g n)` is polynomially bounded whenever `f`
and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrDepthSize : ∀ (d : ℕ) {f g : ℕ → ℕ},
    PolynomiallyBounded f → PolynomiallyBounded g →
    PolynomiallyBounded (fun n => ghrDepthSize d (f n) (g n))
  | 0, _, _, hf, _ => by unfold ghrDepthSize; fun_prop
  | d + 1, f, g, hf, hg => by
    unfold ghrDepthSize
    have hbot : PolynomiallyBounded (fun n => ghrMajThrBotL1 (f n) (g n)) :=
      polynomiallyBounded_ghrMajThrBotL1 hf hg
    have hih := polynomiallyBounded_ghrDepthSize d hf hbot
    have hcnt := polynomiallyBounded_ghrMajThrGateCount hf hg
    exact (PolynomiallyBounded.const 1).add (hcnt.mul hih)

/-- For every fixed depth `d`, `ghrDepthWire d (f n) (g n)` is polynomially bounded whenever `f`
and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrDepthWire : ∀ (d : ℕ) {f g : ℕ → ℕ},
    PolynomiallyBounded f → PolynomiallyBounded g →
    PolynomiallyBounded (fun n => ghrDepthWire d (f n) (g n))
  | 0, _, _, hf, hg => by unfold ghrDepthWire; fun_prop
  | d + 1, f, g, hf, hg => by
    unfold ghrDepthWire
    have hbot : PolynomiallyBounded (fun n => ghrMajThrBotL1 (f n) (g n)) :=
      polynomiallyBounded_ghrMajThrBotL1 hf hg
    have hih := polynomiallyBounded_ghrDepthWire d hf hbot
    have hcnt := polynomiallyBounded_ghrMajThrGateCount hf hg
    exact hcnt.add (hcnt.mul hih)

/-- Core depth-`d` inductive collapse (`MAJ ∘ THR^d ⊆ MAJ^{d+1}`): any integer-weight threshold
gate reading wires of depth at most `d` in a real-weight `WeightedThreshold` program `p` is
computed by a canonical `Circuit Threshold.signature n 1` of threshold depth at most `d + 1`,
raw depth at most `d + 2`, size at most `ghrDepthSize d (n + g) W`, and wire count at most
`ghrDepthWire d (n + g) W`. -/
private theorem exists_thresholdCircuit_of_maj_over_program {n g : ℕ}
    (p : Program WeightedThreshold.signature n g) :
    ∀ (d : ℕ) {m : ℕ} (c : Fin m → ℤ) (θ : ℤ) (ws : Fin m → Wire n g),
      (∀ a : Fin m, p.wireDepths (ws a) ≤ d) →
      ∃ D : Circuit Threshold.signature n 1,
        (∀ x : BitString n,
          D.eval Threshold.interpretation x 0 =
            intLtfEval c θ fun a => p.trace WeightedThreshold.interpretation x (ws a)) ∧
        D.depthWith Threshold.thresholdCost ≤ d + 1 ∧
        D.depth ≤ d + 2 ∧
        D.size ≤ ghrDepthSize d (n + g) (∑ a : Fin m, (c a).natAbs) ∧
        D.totalFanIn ≤ ghrDepthWire d (n + g) (∑ a : Fin m, (c a).natAbs) := by
  classical
  intro d
  induction d with
  | zero =>
    intro m c θ ws hws
    have hisInput (a : Fin m) : ∃ i : Fin n, ws a = .input i := by
      cases hw : ws a with
      | input i => exact ⟨i, rfl⟩
      | gate k =>
        have hpos : 0 < p.depths k := p.depths_pos k
        have hle := hws a
        rw [hw] at hle
        change p.depths k ≤ 0 at hle
        omega
    choose inIdx hinIdx using hisInput
    let wIn : Fin n → ℤ := fun i => ∑ a : Fin m with inIdx a = i, c a
    have hL1 : (∑ i : Fin n, (wIn i).natAbs) ≤ ∑ a : Fin m, (c a).natAbs :=
      (Finset.sum_le_sum fun i _ => Int.natAbs_sum_le _ _).trans_eq
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _)
    refine ⟨signedIntLtfCircuit wIn θ, fun x => ?_,
      depthWith_signedIntLtfCircuit_le wIn θ, depth_signedIntLtfCircuit_le wIn θ,
      (size_signedIntLtfCircuit_le wIn θ).trans (by unfold ghrDepthSize; omega),
      (totalFanIn_signedIntLtfCircuit_le wIn θ).trans (by unfold ghrDepthWire; omega)⟩
    rw [eval_signedIntLtfCircuit]
    unfold intLtfEval
    congr 2
    calc ∑ i : Fin n, wIn i * ((x i).toNat : ℤ)
        = ∑ i : Fin n, ∑ a : Fin m with inIdx a = i, c a * ((x (inIdx a)).toNat : ℤ) :=
          Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).trans <|
            Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      _ = ∑ a : Fin m, c a * ((x (inIdx a)).toNat : ℤ) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      _ = ∑ a : Fin m, c a * ((p.trace WeightedThreshold.interpretation x (ws a)).toNat : ℤ) :=
          Finset.sum_congr rfl fun a _ => by rw [hinIdx a]; rfl
  | succ d ih =>
    intro m c θ ws hws
    set W := ∑ a : Fin m, (c a).natAbs
    let Good : Finset (Wire n g) := Finset.univ.filter fun w => p.wireDepths w ≤ d
    have hGood_le : Good.card ≤ n + g :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans Wire.card)
    let eG : Fin Good.card ≃ Good := (Good.equivFinOfCardEq rfl).symm
    let goodWires : Fin Good.card → Wire n g := fun idx => (eG idx).val
    have hgood_depth (idx : Fin Good.card) : p.wireDepths (goodWires idx) ≤ d :=
      (Finset.mem_filter.mp (eG idx).property).2
    have hltf_exists (a : Fin m) :
        ∃ (bw : Fin Good.card → ℝ) (bθ : ℝ),
          ∀ x : BitString n,
            ltfEval bw bθ (fun idx => p.trace WeightedThreshold.interpretation x (goodWires idx)) =
              p.trace WeightedThreshold.interpretation x (ws a) := by
      by_cases hle : p.wireDepths (ws a) ≤ d
      · let idx₀ : Fin Good.card := eG.symm ⟨ws a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
        refine ⟨fun idx => if idx = idx₀ then (1 : ℝ) else 0, 1, fun x => ?_⟩
        unfold ltfEval
        have hsum :
            (∑ idx : Fin Good.card, (if idx = idx₀ then (1 : ℝ) else 0) *
                ((p.trace WeightedThreshold.interpretation x (goodWires idx)).toNat : ℝ)) =
              ((p.trace WeightedThreshold.interpretation x (ws a)).toNat : ℝ) := by
          rw [Finset.sum_eq_single idx₀]
          · simp only [↓reduceIte, one_mul, goodWires, idx₀, Equiv.apply_symm_apply]
          · exact fun _ _ hne => by simp only [hne, ↓reduceIte, zero_mul]
          · exact fun hm => (hm (Finset.mem_univ idx₀)).elim
        rw [hsum]
        cases p.trace WeightedThreshold.interpretation x (ws a) <;>
          simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one,
            decide_eq_false_iff_not, decide_eq_true_eq, le_refl, not_le, zero_lt_one]
      · cases hw : ws a with
        | input i => exact (hle (hw ▸ Nat.zero_le d)).elim
        | gate k =>
          refine ⟨fun idx => lineWeight (p.lines k) (goodWires idx),
            (p.lines k).op.threshold, fun x => ?_⟩
          change ltfEval _ _ _ = p.eval WeightedThreshold.interpretation x k
          rw [eval_gate_eq p x k]
          have hzero_outside (w : Wire n g) (hw_not : ¬ p.wireDepths w ≤ d) :
              lineWeight (p.lines k) w = 0 :=
            Finset.sum_eq_zero fun s hs => by
              have hlt : p.wireDepths w < p.depths k :=
                (Finset.mem_filter.mp hs).2 ▸ p.wireDepths_lines_lt k s
              have hk_le := hws a
              rw [hw] at hk_le
              change p.depths k ≤ d + 1 at hk_le
              omega
          unfold ltfEval
          congr 2
          calc (∑ idx : Fin Good.card, lineWeight (p.lines k) (goodWires idx) *
                  ((p.trace WeightedThreshold.interpretation x (goodWires idx)).toNat : ℝ))
              = ∑ w ∈ Good, lineWeight (p.lines k) w *
                  ((p.trace WeightedThreshold.interpretation x w).toNat : ℝ) := by
                rw [← Finset.sum_coe_sort Good]
                exact eG.sum_comp fun w : Good => lineWeight (p.lines k) w.val *
                  ((p.trace WeightedThreshold.interpretation x w.val).toNat : ℝ)
            _ = ∑ w : Wire n g, lineWeight (p.lines k) w *
                  ((p.trace WeightedThreshold.interpretation x w).toNat : ℝ) := by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                  (fun w => p.wireDepths w ≤ d)]
                have hrest0 :
                    (∑ w ∈ Finset.univ.filter (fun w : Wire n g => ¬ p.wireDepths w ≤ d),
                        lineWeight (p.lines k) w *
                          ((p.trace WeightedThreshold.interpretation x w).toNat : ℝ)) = 0 :=
                  Finset.sum_eq_zero fun w hw' => by
                    rw [hzero_outside w (Finset.mem_filter.mp hw').2, zero_mul]
                rw [hrest0, add_zero]
            _ = _ := by
                rw [← (Wire.equiv n g).symm.sum_comp (fun w => lineWeight (p.lines k) w *
                  ((p.trace WeightedThreshold.interpretation x w).toNat : ℝ)), Fintype.sum_sum_type]
                rfl
    choose botW botθ hbotEval using hltf_exists
    let M : MajOfThrGate Good.card := ⟨m, c, θ, botW, botθ⟩
    obtain ⟨M', hM'eval, hM'nn, hM'cnt, hM'topL1, hM'botL1⟩ :=
      exists_majOfMajGate_eq_majOfThrGate M
    have hM'cnt_N : M'.gateCount ≤ ghrMajThrGateCount (n + g) W :=
      hM'cnt.trans (ghrMajThrGateCount_mono hGood_le le_rfl)
    have hM'topL1_N : M'.topWeightL1 ≤ ghrMajThrGateCount (n + g) W :=
      hM'topL1.le.trans (ghrMajThrGateCount_mono hGood_le le_rfl)
    have hM'botL1_N : M'.maxBottomWeightL1 ≤ ghrMajThrBotL1 (n + g) W :=
      hM'botL1.trans (ghrMajThrBotL1_mono hGood_le le_rfl)
    have hsub (j : Fin M'.gateCount) :=
      ih (M'.bottomWeight j) (M'.bottomThreshold j) goodWires hgood_depth
    choose Dbot hDbot_eval hDbot_tdepth hDbot_depth hDbot_size hDbot_wire using hsub
    let topW : Fin M'.gateCount → ℕ := fun j => (M'.topWeight j).natAbs
    let topGate : Circuit Threshold.signature M'.gateCount 1 :=
      nonnegIntLtfGate topW M'.topThreshold
    let D : Circuit Threshold.signature n 1 := topGate.comp (Circuit.pi Dbot)
    have hsum_bound (meas : Circuit Threshold.signature n 1 → ℕ) (bnd : ℕ → ℕ → ℕ → ℕ)
        (hmono : ∀ {W₁ W₂}, W₁ ≤ W₂ → bnd d (n + g) W₁ ≤ bnd d (n + g) W₂)
        (hDbot : ∀ j : Fin M'.gateCount,
          meas (Dbot j) ≤ bnd d (n + g) (∑ idx : Fin Good.card, (M'.bottomWeight j idx).natAbs)) :
        (∑ j : Fin M'.gateCount, meas (Dbot j)) ≤
          ghrMajThrGateCount (n + g) W * bnd d (n + g) (ghrMajThrBotL1 (n + g) W) := by
      calc ∑ j : Fin M'.gateCount, meas (Dbot j)
          ≤ ∑ _j : Fin M'.gateCount, bnd d (n + g) (ghrMajThrBotL1 (n + g) W) :=
            Finset.sum_le_sum fun j _ => (hDbot j).trans <| hmono <|
              (Finset.le_sup (f := fun j => ∑ idx : Fin Good.card, (M'.bottomWeight j idx).natAbs)
                (Finset.mem_univ j)).trans hM'botL1_N
        _ = M'.gateCount * bnd d (n + g) (ghrMajThrBotL1 (n + g) W) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ghrMajThrGateCount (n + g) W * bnd d (n + g) (ghrMajThrBotL1 (n + g) W) :=
            Nat.mul_le_mul_right _ hM'cnt_N
    refine ⟨D, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [D, topGate]
      rw [Circuit.eval_comp, eval_nonnegIntLtfGate, Circuit.eval_pi]
      have hbot_eq :
          (fun j : Fin M'.gateCount => (Dbot j).eval Threshold.interpretation x 0) =
            fun j => intLtfEval (M'.bottomWeight j) (M'.bottomThreshold j)
              (fun idx => p.trace WeightedThreshold.interpretation x (goodWires idx)) :=
        funext fun j => hDbot_eval j x
      rw [hbot_eq, show (fun j : Fin M'.gateCount => (topW j : ℤ)) = M'.topWeight from
        funext fun j => Int.natAbs_of_nonneg (hM'nn j)]
      change M'.eval (fun idx => p.trace WeightedThreshold.interpretation x (goodWires idx)) = _
      rw [hM'eval]
      unfold MajOfThrGate.eval
      congr 1
      exact funext fun a => hbotEval a x
    · have htop := depthWith_nonnegIntLtfGate topW M'.topThreshold
      circuit_bound [D, topGate]
    · have htop := depth_nonnegIntLtfGate topW M'.topThreshold
      circuit_bound [D, topGate]
    · dsimp only [D, topGate]
      rw [Circuit.size_comp, size_nonnegIntLtfGate, Circuit.size_pi]
      unfold ghrDepthSize
      have hsum := hsum_bound Circuit.size ghrDepthSize (ghrDepthSize_mono d le_rfl) hDbot_size
      omega
    · dsimp only [D, topGate]
      unfold Circuit.totalFanIn ghrDepthWire
      rw [Circuit.cost_program_comp, Circuit.cost_program_pi]
      have htop_wire : (nonnegIntLtfGate topW M'.topThreshold).totalFanIn = M'.topWeightL1 :=
        totalFanIn_nonnegIntLtfGate topW M'.topThreshold
      have hsum := hsum_bound Circuit.totalFanIn ghrDepthWire
        (ghrDepthWire_mono d le_rfl) hDbot_wire
      unfold Circuit.totalFanIn at htop_wire hsum
      omega

/-- **Goldmann–Håstad–Razborov depth-`d` weight-elimination theorem (`THR^d ⊆ MAJ^{d+1}`)**
([GoldmannHastadRazborov1992], via the deterministic prime-pair construction following
[Hofmeister1996]): every depth-`d` arbitrary real-weight `WeightedThreshold` circuit `C` on `n`
inputs of size `C.size` is computed identically by a canonical unweighted
`Circuit Threshold.signature n 1` of threshold depth at most `d + 1`, raw depth at most `d + 2`,
size at most `ghrDepthSize d (n + C.size) 1`, and total wire count at most
`ghrDepthWire d (n + C.size) 1` (both polynomial in `n + C.size` for every fixed `d`). -/
theorem exists_thresholdCircuit_of_weightedThreshold {n d : ℕ}
    (C : Circuit WeightedThreshold.signature n 1) (hd : C.depth ≤ d) :
    ∃ D : Circuit Threshold.signature n 1,
      D.eval Threshold.interpretation = C.eval WeightedThreshold.interpretation ∧
      D.depthWith Threshold.thresholdCost ≤ d + 1 ∧
      D.depth ≤ d + 2 ∧
      D.size ≤ ghrDepthSize d (n + C.size) 1 ∧
      D.totalFanIn ≤ ghrDepthWire d (n + C.size) 1 := by
  have hout : C.program.wireDepths (C.outputs 0) ≤ d :=
    (C.outputDepths_le_depth 0).trans hd
  obtain ⟨D, hDeval, hDtdepth, hDdepth, hDsize, hDwire⟩ :=
    exists_thresholdCircuit_of_maj_over_program C.program d
      (fun _ : Fin 1 => (1 : ℤ)) 1 (fun _ : Fin 1 => C.outputs 0) (fun _ => hout)
  have hW1 : (∑ _a : Fin 1, ((1 : ℤ)).natAbs) = 1 := by simp only [Fin.sum_univ_one, Int.natAbs_one]
  rw [hW1] at hDsize hDwire
  refine ⟨D, funext fun x => funext fun o => ?_, hDtdepth, hDdepth, hDsize, hDwire⟩
  rw [Subsingleton.elim o 0, hDeval x]
  unfold intLtfEval Circuit.eval
  simp only [Fin.sum_univ_one, one_mul, Function.comp_apply]
  cases C.program.trace WeightedThreshold.interpretation x (C.outputs 0) <;> decide

/-! ### 8. Lowering to unweighted majority circuits (`Unbounded.extInterpretation majority`) -/

/-- Majority-gate depth cost over `Unbounded.extSignature`: negations and nullary constants
(`true = .ac (.and 0)`, `false = .ac (.or 0)`) are free (`0`), while majority gates and
non-nullary conjunctions/disjunctions cost `1`. -/
@[expose]
def majorityCost : Unbounded.ExtOp → ℕ
  | .ac .not => 0
  | .ac (.and 0) => 0
  | .ac (.or 0) => 0
  | .ac (.and (_ + 1)) => 1
  | .ac (.or (_ + 1)) => 1
  | .gate _ => 1

private theorem depthWith_constCircuit_zero (m : ℕ) (b : Bool) :
    (Unbounded.constCircuit (n := m) Unbounded.toExt b).depthWith majorityCost ≤ 0 := by
  cases b <;>
  · unfold Unbounded.constCircuit
    refine (Circuit.depthWith_le_mul_depth (b := 0) _ fun k => ?_).trans_eq (Nat.zero_mul _)
    rcases k with ⟨k, hk⟩
    have hk0 : k = 0 := by change k < 1 at hk; omega
    subst hk0
    rfl

/-- Lowering an unweighted `Threshold.Op` via `Threshold.majorityCircuit` preserves
`majorityCost`-depth `≤ Threshold.thresholdCost`. -/
theorem depthWith_majorityCircuit_le (op : Threshold.Op) :
    (Threshold.majorityCircuit op).depthWith majorityCost ≤ Threshold.thresholdCost op := by
  cases op with
  | not =>
    simp only [Threshold.majorityCircuit, Circuit.depthWith_oneGate, majorityCost,
      Threshold.thresholdCost_not, le_refl]
  | threshold m j =>
    have htrue := depthWith_constCircuit_zero m true
    have hfalse := depthWith_constCircuit_zero m false
    circuit_bound [Threshold.majorityCircuit, thresholdCircuitOfMajority, padCircuit, Circuit.id,
      majorityCost, Threshold.thresholdCost_threshold]

/-- `Threshold.majorityCircuit op` has total fan-in at most `2 * op.arity + 2`. -/
private theorem totalFanIn_majorityCircuit_le (op : Threshold.Op) :
    (Threshold.majorityCircuit op).totalFanIn ≤ 2 * op.arity + 2 := by
  have hconst (m : ℕ) (b : Bool) :
      (Unbounded.constCircuit (n := m) Unbounded.toExt b).totalFanIn = 0 := by
    cases b <;>
      rw [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn,
        Circuit.cost_program_oneGate]
  cases op with
  | not =>
    change (Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) id).totalFanIn ≤ 4
    rw [Circuit.totalFanIn, Circuit.cost_program_oneGate]
    decide
  | threshold m j =>
    dsimp only [Threshold.majorityCircuit, thresholdCircuitOfMajority, padCircuit,
      Circuit.totalFanIn]
    rw [Circuit.cost_program_comp, Circuit.cost_program_append, Circuit.cost_program_comp,
      Circuit.cost_program_append, Circuit.cost_program_wiring, Circuit.cost_program_oneGate]
    change 0 + ((Unbounded.constCircuit (n := m) Unbounded.toExt true).totalFanIn +
      (Unbounded.constCircuit (n := m) Unbounded.toExt false).totalFanIn + 0) + (m + (m + 2)) ≤
      2 * m + 2
    rw [hconst, hconst]
    omega

/-- Lowering an unweighted `Circuit Threshold.signature n m` to an equivalent
`Circuit Unbounded.extSignature n m` over `Unbounded.extInterpretation majority` via
`Threshold.majorityCircuit`, preserving evaluation and bounding majority-gate depth, raw depth,
gate count, and total wire count (`Circuit.totalFanIn`). -/
theorem exists_majorityCircuit_of_thresholdCircuit {n m : ℕ}
    (T : Circuit Threshold.signature n m) :
    ∃ D : Circuit Unbounded.extSignature n m,
      D.eval (Unbounded.extInterpretation majority) = T.eval Threshold.interpretation ∧
      D.depthWith majorityCost ≤ T.depthWith Threshold.thresholdCost ∧
      D.depth ≤ 2 * T.depth ∧
      D.size ≤ 3 * T.size ∧
      D.totalFanIn ≤ 2 * T.totalFanIn + 2 * T.size := by
  let D : Circuit Unbounded.extSignature n m := T.simulate Threshold.majorityCircuit
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · exact T.eval_simulate Threshold.majorityCircuit Threshold.computes_majorityCircuit
  · exact (Circuit.depthWith_simulate_le majorityCost T Threshold.majorityCircuit).trans
      (T.depthWith_mono depthWith_majorityCircuit_le)
  · calc D.depth ≤ T.depthWith (fun op => (Threshold.majorityCircuit op).depth) :=
          T.depth_simulate_le Threshold.majorityCircuit
      _ ≤ 2 * T.depth :=
          T.depthWith_le_mul_depth fun _ => Threshold.depth_majorityCircuit_le _
  · calc D.size = T.program.cost (fun op => (Threshold.majorityCircuit op).size) :=
          T.size_simulate Threshold.majorityCircuit
      _ ≤ T.program.cost (fun _ => 3) :=
          T.program.cost_mono fun op => Threshold.size_majorityCircuit_le op
      _ = 3 * T.size := T.program.cost_const 3
  · calc D.totalFanIn = T.program.cost (fun op => (Threshold.majorityCircuit op).totalFanIn) :=
          T.totalFanIn_simulate Threshold.majorityCircuit
      _ ≤ T.program.cost (fun op => 2 * Threshold.signature.Arity op + 2) :=
          T.program.cost_mono totalFanIn_majorityCircuit_le
      _ = 2 * T.totalFanIn + 2 * T.size := by
          unfold Circuit.totalFanIn
          rw [Program.cost_eq_sum, Program.cost_eq_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm 2]

/-- **Goldmann–Håstad–Razborov depth-`d` simulation by canonical unweighted majority circuits**
([GoldmannHastadRazborov1992], via the deterministic prime-pair construction following
[Hofmeister1996]): every depth-`d` real-weight `WeightedThreshold` circuit `C` on `n` inputs is
computed identically by a `Circuit Unbounded.extSignature n 1` over
`Unbounded.extInterpretation majority` of majority-gate depth at most `d + 1`, raw depth at most
`2 * (d + 2)`, size at most `3 * ghrDepthSize d (n + C.size) 1`, and total wire count at most
`2 * ghrDepthWire d (n + C.size) 1 + 2 * ghrDepthSize d (n + C.size) 1`. -/
theorem exists_majorityCircuit_of_weightedThreshold {n d : ℕ}
    (C : Circuit WeightedThreshold.signature n 1) (hd : C.depth ≤ d) :
    ∃ D : Circuit Unbounded.extSignature n 1,
      D.eval (Unbounded.extInterpretation majority) = C.eval WeightedThreshold.interpretation ∧
      D.depthWith majorityCost ≤ d + 1 ∧
      D.depth ≤ 2 * (d + 2) ∧
      D.size ≤ 3 * ghrDepthSize d (n + C.size) 1 ∧
      D.totalFanIn ≤
        2 * ghrDepthWire d (n + C.size) 1 + 2 * ghrDepthSize d (n + C.size) 1 := by
  obtain ⟨T, hTeval, hTtdepth, hTdepth, hTsize, hTwire⟩ :=
    exists_thresholdCircuit_of_weightedThreshold C hd
  obtain ⟨D, hDeval, hDmd, hDd, hDs, hDw⟩ := exists_majorityCircuit_of_thresholdCircuit T
  exact ⟨D, hDeval.trans hTeval, hDmd.trans hTtdepth,
    hDd.trans (Nat.mul_le_mul_left 2 hTdepth),
    hDs.trans (Nat.mul_le_mul_left 3 hTsize),
    hDw.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hTwire) (Nat.mul_le_mul_left 2 hTsize))⟩

/-! ### 9. Depth-`d` classes and `TC⁰` equalities -/

/-- Non-uniform depth-`d` real-weight threshold class (`THR^d`): languages decided by
polynomial-size `WeightedThreshold` circuits of depth at most `d`. -/
@[expose]
def RealThrDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit WeightedThreshold.signature n 1,
      C.Computes WeightedThreshold.interpretation (single (L.slice n)) ∧
      C.depth ≤ d ∧ C.size ≤ s n}

/-- Non-uniform depth-`d` polynomial-wire unweighted threshold/majority class (`MAJ^d`):
languages decided by `Threshold.signature` circuits of threshold depth at most `d`, raw depth
at most `d + 1` (at most one negation layer along any path), polynomially bounded gate count, and
polynomially bounded total wire count (`Circuit.totalFanIn`). -/
@[expose]
def MajDepth (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit Threshold.signature n 1,
      C.Computes Threshold.interpretation (single (L.slice n)) ∧
      C.depthWith Threshold.thresholdCost ≤ d ∧
      C.depth ≤ d + 1 ∧
      C.size ≤ s n ∧
      C.totalFanIn ≤ s n}

/-- **`THR^d ⊆ MAJ^{d+1}`** ([GoldmannHastadRazborov1992]): every language in `RealThrDepth d`
lies in the polynomial-wire unweighted threshold class `MajDepth (d + 1)`. -/
theorem realThrDepth_subset_majDepth_succ (d : ℕ) : RealThrDepth d ⊆ MajDepth (d + 1) := by
  rintro L ⟨s, hs, hL⟩
  let s' (n : ℕ) : ℕ :=
    max (ghrDepthSize d (n + s n) 1) (ghrDepthWire d (n + s n) 1)
  have hs' : PolynomiallyBounded s' := by
    dsimp only [s']
    have hns : PolynomiallyBounded (fun n => n + s n) := PolynomiallyBounded.id.add hs
    have h1 := polynomiallyBounded_ghrDepthSize d hns (PolynomiallyBounded.const 1)
    have h2 := polynomiallyBounded_ghrDepthWire d hns (PolynomiallyBounded.const 1)
    exact h1.max h2
  refine ⟨s', hs', fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hL n
  obtain ⟨D, hDeval, hDtdepth, hDdepth, hDsize, hDwire⟩ :=
    exists_thresholdCircuit_of_weightedThreshold C hCd
  refine ⟨D, fun x => (congrFun hDeval x).trans (hCc x), hDtdepth, hDdepth, ?_, ?_⟩
  · exact (hDsize.trans (ghrDepthSize_mono d (Nat.add_le_add_left hCs n) le_rfl)).trans
      (le_max_left _ _)
  · exact (hDwire.trans (ghrDepthWire_mono d (Nat.add_le_add_left hCs n) le_rfl)).trans
      (le_max_right _ _)

/-- **`ConstDepth WeightedThreshold.interpretation = TC0`** ([GoldmannHastadRazborov1992],
[Hofmeister1996]): constant-depth polynomial-size arbitrary real-weight threshold circuits decide
the exact same class of languages as `TC⁰`. -/
theorem constDepth_weightedThreshold_eq_TC0 :
    ConstDepth WeightedThreshold.interpretation = TC0 := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [TC0_eq_constDepth_threshold]
    intro L hL
    obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.mp hL
    have hL_real : L ∈ RealThrDepth d := ⟨s, hs, hC⟩
    obtain ⟨s', hs', hD⟩ := realThrDepth_subset_majDepth_succ d hL_real
    refine ConstDepth.mem_iff.mpr ⟨d + 2, s', hs', fun n => ?_⟩
    obtain ⟨D, hDc, -, hDd, hDs, -⟩ := hD n
    exact ⟨D, hDc, hDd, hDs⟩
  · rw [TC0_eq_constDepth_threshold]
    exact ConstDepth.mono WeightedThreshold.ofThreshold

/-- **`⋃ d, RealThrDepth d = TC0`**: the union of depth-`d` real-weight threshold classes is
exactly `TC⁰`. -/
theorem iUnion_realThrDepth_eq_TC0 : (⋃ d, RealThrDepth d) = TC0 := by
  rw [← constDepth_weightedThreshold_eq_TC0]
  ext L
  simp only [Set.mem_iUnion, RealThrDepth, Set.mem_ofPred_eq, ConstDepth.mem_iff]

/-- **`⋃ d, MajDepth d = TC0`**: the union of depth-`d` polynomial-wire unweighted threshold classes
is exactly `TC⁰`. -/
theorem iUnion_majDepth_eq_TC0 : (⋃ d, MajDepth d) = TC0 := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [TC0_eq_constDepth_threshold]
    rintro L hL
    obtain ⟨d, s, hs, hC⟩ := Set.mem_iUnion.mp hL
    refine ConstDepth.mem_iff.mpr ⟨d + 1, s, hs, fun n => ?_⟩
    obtain ⟨C, hCc, -, hCd, hCs, -⟩ := hC n
    exact ⟨C, hCc, hCd, hCs⟩
  · intro L hL
    rw [← iUnion_realThrDepth_eq_TC0] at hL
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hL
    exact Set.mem_iUnion.mpr ⟨d + 1, realThrDepth_subset_majDepth_succ d hd⟩

end Cslib.Circuits.Boolean.WeightedThreshold
