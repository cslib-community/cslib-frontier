/-
Copyright (c) 2026 Samuel Schlesinger, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.MajorityInnerProduct
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
import CslibFrontier.Foundations.Data.BitString.Discriminator
import CslibFrontier.Foundations.NumberTheory.PrimeCollision
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Tactic.SumRing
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
   `Unbounded.extInterpretation majority` of majority-gate depth at most `d + 1` (via
   `exists_majorityCircuit_of_thresholdCircuit` in `TC0`).
4. **Class inclusions and `TC⁰` equalities (`THR^d ⊆ MAJ^{d+1}`, `TC⁰ = THR⁰`):**
   * `ConstDepthAt WeightedThreshold.interpretation d ⊆ MajDepth (d + 1)` for every `d : ℕ`
     (in particular at `d = 2`, `THR ∘ THR ⊆ MAJ ∘ MAJ ∘ MAJ`).
   * `ConstDepth WeightedThreshold.interpretation = TC0` and `(⋃ d, MajDepth d) = TC0` — showing
     that constant-depth arbitrary real-weight threshold circuits and polynomial-wire unweighted
     threshold circuits coincide with `TC⁰`.

## Proof outline

Given `w_real : Fin k → ℝ` and `θ_real : ℝ`, Muroga's theorem
(`exists_intLtfEval_eq_ltfEval` combined with `factorial_succ_le_two_pow`) produces integer weights
`(w, θ)` of magnitude at most `2 ^ (k * (Nat.log 2 (k + 1) + 1))`. Doubling and offsetting gives an
odd integer margin `S(x) = (1 - 2 θ) + ∑ i, (2 w i) x_i` with `S(x) ≠ 0`,
`ltfEval w_real θ_real x = decide (0 < S x)`, and `|S(x)| < 2 ^ K'(k)`.

Scaling by `R = 4 (k + 1)` and taking floor-shifted quotients `Q_j(x)` by `2^j` satisfies
`R S(x) - (k + 1) 2^j < 2^j Q_j(x) ≤ R S(x)`, which makes `Q_j(x) < R` upward-closed in `j`.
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
* `Cslib.Circuits.Boolean.WeightedThreshold.MajDepth`: depth-`d` polynomial-wire unweighted
  threshold/majority language class.

## Main results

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
* `Cslib.Circuits.Boolean.WeightedThreshold.exists_majorityCircuit_of_weightedThreshold`:
  depth-`d` real-weight `WeightedThreshold` circuits compile to majority-depth-`(d + 1)`
  polynomial-size, polynomial-wire `Unbounded.extSignature` majority circuits.
* `Cslib.Circuits.Boolean.WeightedThreshold.constDepthAt_weightedThreshold_subset_majDepth_succ`:
  `ConstDepthAt WeightedThreshold.interpretation d ⊆ MajDepth (d + 1)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.constDepth_weightedThreshold_eq_TC0`,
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

/-- Bit-width exponent `k * (Nat.log 2 (k + 1) + 1)` from Muroga's factorial bound
(`factorial_succ_le_two_pow`). -/
private def murogaBitWidth (k : ℕ) : ℕ :=
  k * (Nat.log 2 (k + 1) + 1)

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

private theorem murogaBitWidth_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    murogaBitWidth k₁ ≤ murogaBitWidth k₂ :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)

private theorem ghrShiftCount_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrShiftCount k₁ ≤ ghrShiftCount k₂ := by
  have h1 := murogaBitWidth_mono h
  have h2 := Nat.log_mono_right (b := 2) (show 2 * k₁ + 4 ≤ 2 * k₂ + 4 by omega)
  unfold ghrShiftCount; omega

private theorem ghrLogBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrLogBound k₁ ≤ ghrLogBound k₂ := by
  have h1 := ghrShiftCount_mono h
  have h2 := Nat.log_mono_right (b := 2) (show 15 * (k₁ + 1) ≤ 15 * (k₂ + 1) by omega)
  unfold ghrLogBound; omega

/-- Monotonicity of `ghrCollisionBound` in the input arity `k`. -/
theorem ghrCollisionBound_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ghrCollisionBound k₁ ≤ ghrCollisionBound k₂ :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ghrShiftCount_mono h) (by omega)) (by omega))
    (ghrLogBound_mono h)

private theorem ghrPrimeBound_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    ghrPrimeBound t₁ ≤ ghrPrimeBound t₂ :=
  Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega))) 4)

/-- Monotonicity of `ghrAtomicGateCount` in both arity `k` and precision `t`. -/
theorem ghrAtomicGateCount_mono {k₁ k₂ t₁ t₂ : ℕ} (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    ghrAtomicGateCount k₁ t₁ ≤ ghrAtomicGateCount k₂ t₂ :=
  Nat.mul_le_mul_right 2
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht (ghrShiftCount_mono hk))
      (by omega)) (by omega)) (by omega))

/-- Monotonicity of `ghrAtomicBottomL1` in both arity `k` and precision `t`. -/
theorem ghrAtomicBottomL1_mono {k₁ k₂ t₁ t₂ : ℕ} (hk : k₁ ≤ k₂) (ht : t₁ ≤ t₂) :
    ghrAtomicBottomL1 k₁ t₁ ≤ ghrAtomicBottomL1 k₂ t₂ :=
  Nat.mul_le_mul hk (Nat.pow_le_pow_left (ghrPrimeBound_mono ht) 2)

/-- Monotonicity of `ghrMajThrGateCount` in arity `k` and top `ℓ₁`-weight `W`. -/
theorem ghrMajThrGateCount_mono {k₁ k₂ W₁ W₂ : ℕ} (hk : k₁ ≤ k₂) (hW : W₁ ≤ W₂) :
    ghrMajThrGateCount k₁ W₁ ≤ ghrMajThrGateCount k₂ W₂ :=
  Nat.mul_le_mul hW (ghrAtomicGateCount_mono hk
    (Nat.add_le_add_right (Nat.mul_le_mul hW (ghrCollisionBound_mono hk)) 1))

/-- Monotonicity of `ghrMajThrBotL1` in arity `k` and top `ℓ₁`-weight `W`. -/
theorem ghrMajThrBotL1_mono {k₁ k₂ W₁ W₂ : ℕ} (hk : k₁ ≤ k₂) (hW : W₁ ≤ W₂) :
    ghrMajThrBotL1 k₁ W₁ ≤ ghrMajThrBotL1 k₂ W₂ :=
  ghrAtomicBottomL1_mono hk
    (Nat.add_le_add_right (Nat.mul_le_mul hW (ghrCollisionBound_mono hk)) 1)

/-- `ghrCollisionBound` is polynomially bounded in `k`. -/
@[fun_prop]
theorem polynomiallyBounded_ghrCollisionBound : PolynomiallyBounded ghrCollisionBound := by
  unfold ghrCollisionBound ghrLogBound ghrShiftCount murogaBitWidth; fun_prop

/-- `ghrAtomicGateCount (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrAtomicGateCount {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrAtomicGateCount (f n) (g n)) := by
  unfold ghrAtomicGateCount ghrShiftCount murogaBitWidth; fun_prop

/-- `ghrAtomicBottomL1 (f n) (g n)` is polynomially bounded whenever `f` and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrAtomicBottomL1 {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => ghrAtomicBottomL1 (f n) (g n)) := by
  unfold ghrAtomicBottomL1 ghrPrimeBound; fun_prop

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
  sum_ring [oddMargin]

private theorem intLtfEval_eq_decide_oddMargin_pos {k : ℕ} (w : Fin k → ℤ) (θ : ℤ)
    (x : BitString k) :
    intLtfEval w θ x = decide (0 < oddMargin w θ x) := by
  rw [intLtfEval, oddMargin_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; omega

private theorem oddMargin_ne_zero {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (x : BitString k) :
    oddMargin w θ x ≠ 0 := by
  rw [oddMargin_eq]; omega

private theorem oddMargin_natAbs_lt {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k) :
    (oddMargin w θ x).natAbs < 2 ^ ghrShiftCount k := by
  set B := murogaBitWidth k
  have hsum_abs : (∑ i : Fin k, w i * ((x i).toNat : ℤ)).natAbs ≤ k * 2 ^ B :=
    (Int.natAbs_sum_le _ _).trans <|
      calc ∑ i : Fin k, (w i * ((x i).toNat : ℤ)).natAbs
          ≤ ∑ _i : Fin k, 2 ^ B := sum_le_sum fun i _ => by
            rw [Int.natAbs_mul, Int.natAbs_natCast]; cases x i <;> simp [hw i]
        _ = k * 2 ^ B := by simp
  have hmargin : (oddMargin w θ x).natAbs ≤ 2 * ((k + 1) * 2 ^ B) + 1 := by
    rw [oddMargin_eq]
    have htri : ((∑ i : Fin k, w i * ((x i).toNat : ℤ)) - θ).natAbs ≤
        (∑ i : Fin k, w i * ((x i).toNat : ℤ)).natAbs + θ.natAbs := by omega
    have hmul : (k + 1) * 2 ^ B = k * 2 ^ B + 2 ^ B := by ring
    omega
  have h2k4 := Nat.lt_pow_succ_log_self one_lt_two (2 * k + 4)
  have h2B : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  calc (oddMargin w θ x).natAbs
      < (2 * k + 4) * 2 ^ B := by nlinarith
    _ ≤ 2 ^ (Nat.log 2 (2 * k + 4) + 1) * 2 ^ B := Nat.mul_le_mul_right _ h2k4.le
    _ = 2 ^ ghrShiftCount k := by rw [← pow_add, ghrShiftCount]; congr 1; omega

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
  simp only [pow_zero, Int.ediv_one]; sum_ring

/-- Exact floor-shift sandwich `R S(x) - (k + 1) 2^j < 2^j Q_j(x) ≤ R S(x)`. -/
private theorem quotSum_bounds {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k) :
    (ghrScaleR k : ℤ) * oddMargin w θ x - ((k + 1 : ℕ) : ℤ) * (2 ^ j : ℤ) <
        (2 ^ j : ℤ) * quotSum w θ j x ∧
      (2 ^ j : ℤ) * quotSum w θ j x ≤ (ghrScaleR k : ℤ) * oddMargin w θ x := by
  set d : ℤ := (2 ^ j : ℤ)
  have hd_pos : (0 : ℤ) < d := by positivity
  have hrem (z : ℤ) : z - d * (z / d) = z % d := by linarith [Int.mul_ediv_add_emod z d]
  have hdiff : (ghrScaleR k : ℤ) * oddMargin w θ x - d * quotSum w θ j x =
      (((ghrScaleR k : ℤ) * (1 - 2 * θ)) % d) +
        ∑ i : Fin k, ((((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ)) := by
    have hsum : (∑ i : Fin k, ((ghrScaleR k : ℤ) * (2 * w i) -
        d * (((ghrScaleR k : ℤ) * (2 * w i)) / d)) * ((x i).toNat : ℤ)) =
        ∑ i : Fin k, (((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ) :=
      sum_congr rfl fun i _ => by rw [hrem]
    rw [← hsum, ← hrem]; sum_ring [oddMargin, quotSum, quotConst, quotWeight]
  have hc_nn : 0 ≤ ((ghrScaleR k : ℤ) * (1 - 2 * θ)) % d := Int.emod_nonneg _ hd_pos.ne'
  have hc_lt : ((ghrScaleR k : ℤ) * (1 - 2 * θ)) % d < d := Int.emod_lt_of_pos _ hd_pos
  have hs_nn : 0 ≤ ∑ i : Fin k, ((((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ)) :=
    sum_nonneg fun i _ => mul_nonneg (Int.emod_nonneg _ hd_pos.ne') (by positivity)
  have hs_le : (∑ i : Fin k, ((((ghrScaleR k : ℤ) * (2 * w i)) % d) * ((x i).toNat : ℤ))) ≤
      (k : ℤ) * d :=
    calc _ ≤ ∑ _i : Fin k, d := sum_le_sum fun i _ => by
          have hlt := Int.emod_lt_of_pos ((ghrScaleR k : ℤ) * (2 * w i)) hd_pos
          cases x i
          · simp only [Bool.toNat_false, Nat.cast_zero, mul_zero]; exact hd_pos.le
          · simp only [Bool.toNat_true, Nat.cast_one, mul_one]; exact hlt.le
      _ = (k : ℤ) * d := by simp
  exact ⟨by push_cast; linarith, by linarith⟩

private theorem quotSum_succ_rel {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ) (x : BitString k) :
    2 * quotSum w θ (j + 1) x < quotSum w θ j x + ((k + 1 : ℕ) : ℤ) ∧
      quotSum w θ j x < 2 * quotSum w θ (j + 1) x + 2 * ((k + 1 : ℕ) : ℤ) := by
  have h1 := quotSum_bounds w θ j x
  have h2 := quotSum_bounds w θ (j + 1) x
  have hd : (0 : ℤ) < (2 ^ j : ℤ) := by positivity
  rw [pow_succ'] at h2
  constructor <;> nlinarith

private theorem quotSum_lt_R_of_le {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) {j₁ j₂ : ℕ} (x : BitString k)
    (h12 : j₁ ≤ j₂) (h : quotSum w θ j₁ x < (ghrScaleR k : ℤ)) :
    quotSum w θ j₂ x < (ghrScaleR k : ℤ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hrel := (quotSum_succ_rel w θ (j₁ + d) x).1
    have hR : (ghrScaleR k : ℤ) = 4 * ((k + 1 : ℕ) : ℤ) := by unfold ghrScaleR; push_cast; ring
    omega

private theorem quotSum_top_lt_R {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k) :
    quotSum w θ (ghrShiftCount k) x < (ghrScaleR k : ℤ) := by
  have hup := (quotSum_bounds w θ (ghrShiftCount k) x).2
  have hlt : oddMargin w θ x < (2 ^ ghrShiftCount k : ℤ) :=
    Int.le_natAbs.trans_lt (by exact_mod_cast oddMargin_natAbs_lt hw hθ x)
  have hRpos : (0 : ℤ) < (ghrScaleR k : ℤ) := by unfold ghrScaleR; positivity
  have hdpos : (0 : ℤ) < (2 ^ ghrShiftCount k : ℤ) := by positivity
  nlinarith

private theorem quotSum_neg_of_oddMargin_neg {k : ℕ} (w : Fin k → ℤ) (θ : ℤ) (j : ℕ)
    (x : BitString k) (hneg : oddMargin w θ x < 0) :
    quotSum w θ j x < 0 := by
  have hup := (quotSum_bounds w θ j x).2
  have hRpos : (0 : ℤ) < (ghrScaleR k : ℤ) := by unfold ghrScaleR; positivity
  have hdpos : (0 : ℤ) < (2 ^ j : ℤ) := by positivity
  nlinarith

/-- Candidate value `u ∈ [R, 10 (k + 1))` indexed by `Fin (6 * k + 6)`. -/
private def candU (k : ℕ) (u : Fin (6 * k + 6)) : ℤ :=
  (ghrScaleR k : ℤ) + (u.val : ℤ)

private theorem candU_bounds (k : ℕ) (u : Fin (6 * k + 6)) :
    0 < candU k u ∧ candU k u < 10 * ((k + 1 : ℕ) : ℤ) := by
  unfold candU ghrScaleR
  omega

/-- Candidate value `v ∈ [1, R)` indexed by `Fin (4 * k + 3)`. -/
private def candV (k : ℕ) (v : Fin (4 * k + 3)) : ℤ :=
  1 + (v.val : ℤ)

private theorem candV_bounds (k : ℕ) (v : Fin (4 * k + 3)) :
    0 ≤ candV k v ∧ candV k v < 10 * ((k + 1 : ℕ) : ℤ) := by
  unfold candV
  omega

/-- Candidate triple `(shift, valU, valV)` for the transition scale and shifted quotient values. -/
private structure GhrCand (k : ℕ) where
  shift : Fin (ghrShiftCount k)
  valU : Fin (6 * k + 6)
  valV : Fin (4 * k + 3)
  deriving DecidableEq

private def ghrCandEquiv (k : ℕ) :
    GhrCand k ≃ Fin (ghrShiftCount k) × Fin (6 * k + 6) × Fin (4 * k + 3) where
  toFun c := (c.shift, c.valU, c.valV)
  invFun | (j, u, v) => ⟨j, u, v⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (k : ℕ) : Fintype (GhrCand k) := Fintype.ofEquiv _ (ghrCandEquiv k).symm

private theorem card_ghrCand (k : ℕ) :
    Fintype.card (GhrCand k) = ghrShiftCount k * (6 * k + 6) * (4 * k + 3) := by
  rw [Fintype.card_congr (ghrCandEquiv k)]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- Index of an atomic congruence gate `(pair, cand, level, sign)`. -/
private structure GhrGateIdx (k t : ℕ) where
  pair : Fin t
  cand : GhrCand k
  level : Fin (k + 1)
  sign : Bool
  deriving DecidableEq

private def ghrGateIdxEquiv (k t : ℕ) :
    GhrGateIdx k t ≃ (Fin t × GhrCand k) × (Fin (k + 1) × Bool) where
  toFun g := ((g.pair, g.cand), (g.level, g.sign))
  invFun | ((r, c), (m, b)) => ⟨r, c, m, b⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (k t : ℕ) : Fintype (GhrGateIdx k t) :=
  Fintype.ofEquiv _ (ghrGateIdxEquiv k t).symm

private theorem card_ghrGateIdx (k t : ℕ) :
    Fintype.card (GhrGateIdx k t) = ghrAtomicGateCount k t := by
  rw [Fintype.card_congr (ghrGateIdxEquiv k t)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, card_ghrCand,
    ghrAtomicGateCount]
  ring

/-- When `oddMargin w θ x > 0`, there is a unique candidate `c : GhrCand k` hitting
`(Q_{c.shift}(x), Q_{c.shift + 1}(x))`. -/
private theorem existsUnique_transition_of_pos {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (x : BitString k)
    (hpos : 0 < oddMargin w θ x) :
    ∃! c : GhrCand k,
      quotSum w θ c.shift.val x = candU k c.valU ∧
        quotSum w θ (c.shift.val + 1) x = candV k c.valV := by
  have hQ0 : (ghrScaleR k : ℤ) ≤ quotSum w θ 0 x := by
    rw [quotSum_zero]; nlinarith [show (0 : ℤ) ≤ (ghrScaleR k : ℤ) by positivity]
  set S : Finset ℕ := (range (ghrShiftCount k)).filter fun j => (ghrScaleR k : ℤ) ≤ quotSum w θ j x
  have hSne : S.Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_range.mpr (by unfold ghrShiftCount; omega), hQ0⟩⟩
  set jstar := S.max' hSne
  have hjstar_mem := mem_filter.mp (max'_mem S hSne)
  have hjstar_lt : jstar < ghrShiftCount k := mem_range.mp hjstar_mem.1
  have hjstar_ge : (ghrScaleR k : ℤ) ≤ quotSum w θ jstar x := hjstar_mem.2
  have hjstar_next_lt : quotSum w θ (jstar + 1) x < (ghrScaleR k : ℤ) := by
    by_cases htop : jstar + 1 = ghrShiftCount k
    · exact htop ▸ quotSum_top_lt_R hw hθ x
    · by_contra hge
      have hle := le_max' S (jstar + 1)
        (mem_filter.mpr ⟨mem_range.mpr (by omega), not_lt.mp hge⟩)
      omega
  have hrel := quotSum_succ_rel w θ jstar x
  have hR : (ghrScaleR k : ℤ) = 4 * (k : ℤ) + 4 := by unfold ghrScaleR; push_cast; ring
  let cstar : GhrCand k :=
    ⟨⟨jstar, hjstar_lt⟩,
      ⟨(quotSum w θ jstar x - (ghrScaleR k : ℤ)).toNat, by omega⟩,
      ⟨(quotSum w θ (jstar + 1) x - 1).toNat, by omega⟩⟩
  refine ⟨cstar, ⟨by simp only [cstar, candU]; omega, by simp only [cstar, candV]; omega⟩, ?_⟩
  rintro ⟨j, u, v⟩ ⟨hu, hv⟩
  dsimp only at hu hv
  unfold candU at hu; unfold candV at hv
  have hv_lt := v.isLt
  have hj_eq : j.val = jstar := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := quotSum_lt_R_of_le w θ x (show j.val + 1 ≤ jstar by omega) (by omega); omega
    · have := quotSum_lt_R_of_le w θ x (show jstar + 1 ≤ j.val by omega) hjstar_next_lt; omega
  have hj' : j = ⟨jstar, hjstar_lt⟩ := Fin.ext hj_eq
  subst hj'
  dsimp only [cstar] at hu hv ⊢
  congr 1 <;> exact Fin.ext (by dsimp only; omega)

/-- Bit-length bound on `|Q_j(x) - c|` for any `j ≤ K'(k)` and `0 ≤ c < 10 (k + 1)`. -/
private theorem natAbs_quotSum_sub_lt {k : ℕ} {w : Fin k → ℤ} {θ : ℤ}
    (hw : ∀ i : Fin k, (w i).natAbs ≤ 2 ^ murogaBitWidth k)
    (hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k) (j : ℕ) (x : BitString k)
    {c : ℤ} (hc0 : 0 ≤ c) (hc_hi : c < 10 * ((k + 1 : ℕ) : ℤ)) :
    (quotSum w θ j x - c).natAbs < 2 ^ ghrLogBound k := by
  have hbd := quotSum_bounds w θ j x
  have hMlt : ((oddMargin w θ x).natAbs : ℤ) < (2 ^ ghrShiftCount k : ℤ) := by
    exact_mod_cast oddMargin_natAbs_lt hw hθ x
  have hMabs : -(2 ^ ghrShiftCount k : ℤ) < oddMargin w θ x ∧
      oddMargin w θ x < (2 ^ ghrShiftCount k : ℤ) := by
    rcases Int.natAbs_eq (oddMargin w θ x) with h | h <;> constructor <;> omega
  have hdj : (1 : ℤ) ≤ (2 ^ j : ℤ) := by exact_mod_cast Nat.one_le_two_pow (n := j)
  have h2K : (1 : ℤ) ≤ (2 ^ ghrShiftCount k : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hR : (ghrScaleR k : ℤ) = 4 * ((k + 1 : ℕ) : ℤ) := by unfold ghrScaleR; push_cast; ring
  have hRnn : (0 : ℤ) ≤ (ghrScaleR k : ℤ) := by positivity
  have hQ_hi : quotSum w θ j x ≤ (ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by
    have : (2 ^ j : ℤ) * quotSum w θ j x ≤ (ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by
      nlinarith
    nlinarith [show (0 : ℤ) ≤ (ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ) by positivity]
  have hQ_lo : -((ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ)) - ((k + 1 : ℕ) : ℤ) ≤
      quotSum w θ j x := by
    have : -((ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ)) - ((k + 1 : ℕ) : ℤ) * (2 ^ j : ℤ) <
        (2 ^ j : ℤ) * quotSum w θ j x := by nlinarith
    nlinarith [show (0 : ℤ) ≤ (ghrScaleR k : ℤ) * (2 ^ ghrShiftCount k : ℤ) by positivity]
  have habs : ((quotSum w θ j x - c).natAbs : ℤ) ≤
      15 * ((k + 1 : ℕ) : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by
    have hQabs : ((quotSum w θ j x).natAbs : ℤ) ≤
        4 * ((k + 1 : ℕ) : ℤ) * (2 ^ ghrShiftCount k : ℤ) + ((k + 1 : ℕ) : ℤ) := by
      rw [hR] at hQ_hi hQ_lo; omega
    nlinarith [show ((quotSum w θ j x - c).natAbs : ℤ) ≤ ((quotSum w θ j x).natAbs : ℤ) + c by
      omega]
  have h15Z : (15 * ((k + 1 : ℕ) : ℤ)) < (2 ^ (Nat.log 2 (15 * (k + 1)) + 1) : ℤ) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two (15 * (k + 1))
  have hpow : (2 ^ ghrLogBound k : ℤ) =
      (2 ^ (Nat.log 2 (15 * (k + 1)) + 1) : ℤ) * (2 ^ ghrShiftCount k : ℤ) := by
    rw [← pow_add, ghrLogBound]; congr 1; omega
  exact_mod_cast (show ((quotSum w θ j x - c).natAbs : ℤ) < (2 ^ ghrLogBound k : ℤ) by nlinarith)

/-! ### 3. Disjoint prime pairs and Bézout CRT reduction -/

/-- `t` disjoint pairs of distinct primes, all bounded by `ghrPrimeBound t`. -/
private theorem exists_prime_pairs (t : ℕ) :
    ∃ p₁ p₂ : Fin t → ℕ,
      Function.Injective p₁ ∧ Function.Injective p₂ ∧
      (∀ r : Fin t, (p₁ r).Prime ∧ (p₂ r).Prime ∧ p₁ r ≠ p₂ r ∧
        p₁ r ≤ ghrPrimeBound t ∧ p₂ r ≤ ghrPrimeBound t) := by
  obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq (Nat.le_card_primesLE_mul_log (2 * t))
  let e : Fin (2 * t) ≃ P := (P.equivFinOfCardEq hPcard).symm
  let p₁ (r : Fin t) : ℕ := (e ⟨2 * r.val, by omega⟩).val
  let p₂ (r : Fin t) : ℕ := (e ⟨2 * r.val + 1, by omega⟩).val
  refine ⟨p₁, p₂, fun r₁ r₂ h => Fin.ext (by
      have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega),
    fun r₁ r₂ h => Fin.ext (by
      have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega), fun r => ?_⟩
  have h1 := Nat.mem_primesLE.mp (hPsub (e ⟨2 * r.val, by omega⟩).property)
  have h2 := Nat.mem_primesLE.mp (hPsub (e ⟨2 * r.val + 1, by omega⟩).property)
  refine ⟨h1.2, h2.2, fun heq => ?_, h1.1, h2.1⟩
  have := congrArg Fin.val (e.injective (Subtype.ext heq)); dsimp at this; omega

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
    rw [hcop.gcd_eq_one, Nat.cast_one] at hg; dsimp only [α, β]; linarith
  have hα : (p₂ : ℤ) ∣ α := dvd_mul_right _ _
  have hβ : (p₁ : ℤ) ∣ β := dvd_mul_right _ _
  refine ⟨fun hM => ?_, fun ⟨hX, hY⟩ => ?_⟩
  · rw [Nat.cast_mul] at hM
    have h1 : (p₁ : ℤ) ∣ α * X + β * Y := (dvd_mul_right _ _).trans hM
    have h2 : (p₂ : ℤ) ∣ α * X + β * Y := (dvd_mul_left _ _).trans hM
    refine ⟨?_, ?_⟩
    · rw [show X = (α * X + β * Y) - β * (Y - X) by rw [show α = 1 - β by linarith]; ring]
      exact dvd_sub h1 (hβ.mul_right _)
    · rw [show Y = (α * X + β * Y) - α * (X - Y) by rw [show β = 1 - α by linarith]; ring]
      exact dvd_sub h2 (hα.mul_right _)
  · rw [Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
      (dvd_add (hX.mul_left _) (hβ.mul_right _)) (dvd_add (hα.mul_right _) (hY.mul_left _))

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
  let wMod (i : Fin k) : ℤ := c i % (M : ℤ)
  let target : ℤ := (-c₀) % (M : ℤ)
  let Z (x : BitString k) : ℤ := ∑ i : Fin k, wMod i * ((x i).toNat : ℤ)
  let U (m : Fin (k + 1)) : ℤ := target + (m.val : ℤ) * (M : ℤ)
  let w : Fin (k + 1) → Bool → Fin k → ℤ := fun _ b i => if b then wMod i else -wMod i
  let θ : Fin (k + 1) → Bool → ℤ := fun m b => if b then U m else -U m
  have hwMod (i : Fin k) : 0 ≤ wMod i ∧ wMod i < (M : ℤ) :=
    ⟨Int.emod_nonneg _ hMZ.ne', Int.emod_lt_of_pos _ hMZ⟩
  have hL1 (m : Fin (k + 1)) (b : Bool) : (∑ i : Fin k, (w m b i).natAbs) ≤ k * M :=
    calc _ ≤ ∑ _i : Fin k, M := sum_le_sum fun i _ => by
          have habs : (wMod i).natAbs ≤ M := by have := hwMod i; omega
          cases b <;> simpa only [w, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg] using habs
      _ = k * M := by simp
  refine ⟨w, θ, hL1, fun x => ?_⟩
  have hpair (m : Fin (k + 1)) :
      (∑ b : Bool, (intLtfEval (w m b) (θ m b) x).toNat) = (if Z x = U m then 1 else 0) + 1 := by
    rw [Fintype.sum_bool]
    have hneg : (∑ i : Fin k, (-wMod i) * ((x i).toNat : ℤ)) = -Z x := by sum_ring [Z]
    simp only [intLtfEval, w, θ, ↓reduceIte, Bool.false_eq_true, hneg]
    change (decide (U m ≤ Z x)).toNat + (decide (-U m ≤ -Z x)).toNat = _
    rcases lt_trichotomy (Z x) (U m) with h | h | h
    · simp [not_le.mpr h, neg_le_neg h.le, h.ne]
    · simp [h]
    · simp [h.le, not_le.mpr (neg_lt_neg h), h.ne']
  rw [sum_congr rfl fun m _ => hpair m, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  congr 1
  have hZ_nn : 0 ≤ Z x := sum_nonneg fun i _ => mul_nonneg (hwMod i).1 (by positivity)
  have hZ_lt : Z x < ((k + 1 : ℕ) : ℤ) * (M : ℤ) := by
    have hle : Z x ≤ (k : ℤ) * (M : ℤ) :=
      calc Z x ≤ ∑ _i : Fin k, (M : ℤ) := sum_le_sum fun i _ => by
            cases x i
            · simp only [Bool.toNat_false, Nat.cast_zero, mul_zero]; exact hMZ.le
            · simp only [Bool.toNat_true, Nat.cast_one, mul_one]; exact (hwMod i).2.le
        _ = (k : ℤ) * (M : ℤ) := by simp
    push_cast; linarith
  have hdvd_iff :
      (M : ℤ) ∣ (c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ)) ↔ Z x % (M : ℤ) = target := by
    have hsub : (M : ℤ) ∣ (∑ i : Fin k, c i * ((x i).toNat : ℤ)) - Z x := by
      rw [← sum_sub_distrib]
      exact dvd_sum fun i _ => by
        rw [← sub_mul]
        have hdiv : (M : ℤ) ∣ c i - c i % (M : ℤ) :=
          ⟨c i / (M : ℤ), by linarith [Int.mul_ediv_add_emod (c i) (M : ℤ)]⟩
        exact hdiv.mul_right _
    rw [show c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ) =
        (c₀ + Z x) + ((∑ i : Fin k, c i * ((x i).toNat : ℤ)) - Z x) by ring, dvd_add_left hsub]
    change (M : ℤ) ∣ c₀ + Z x ↔ Int.ModEq (M : ℤ) (Z x) (-c₀)
    rw [Int.modEq_iff_dvd, show (-c₀ : ℤ) - Z x = -(c₀ + Z x) by ring, dvd_neg]
  have htarget : 0 ≤ target ∧ target < (M : ℤ) :=
    ⟨Int.emod_nonneg (-c₀) hMZ.ne', Int.emod_lt_of_pos (-c₀) hMZ⟩
  have hU_inj : Function.Injective U := fun m₁ m₂ h => by
    have hval : (m₁.val : ℤ) = (m₂.val : ℤ) :=
      mul_right_cancel₀ hMZ.ne' (by dsimp only [U] at h; linarith)
    exact Fin.ext (by exact_mod_cast hval)
  by_cases hdvd : (M : ℤ) ∣ (c₀ + ∑ i : Fin k, c i * ((x i).toNat : ℤ))
  · rw [ite_eq_left hdvd]
    have hdiv : (M : ℤ) * (Z x / (M : ℤ)) + target = Z x :=
      hdvd_iff.mp hdvd ▸ Int.mul_ediv_add_emod (Z x) (M : ℤ)
    have hq_nn : 0 ≤ Z x / (M : ℤ) := Int.ediv_nonneg hZ_nn hMZ.le
    have hq_lt : Z x / (M : ℤ) < ((k + 1 : ℕ) : ℤ) := by nlinarith
    let m₀ : Fin (k + 1) := ⟨(Z x / (M : ℤ)).toNat, by omega⟩
    have hm₀ : Z x = U m₀ := by dsimp only [U, m₀]; rw [Int.toNat_of_nonneg hq_nn]; linarith
    rw [sum_eq_single m₀ (fun m _ hne => ite_eq_right fun h => hne (hU_inj (h.symm.trans hm₀)))
      (fun h => (h (mem_univ _)).elim), ite_eq_left hm₀]
  · rw [ite_eq_right hdvd]
    refine sum_eq_zero fun m _ => ite_eq_right fun hEq => hdvd ?_
    rw [hdvd_iff, hEq]; dsimp only [U]
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt htarget.1 htarget.2]

/-! ### 4. Core pointwise `t`-approximation of any real-weight LTF -/

/-- **Core GHR/Hofmeister atomic sandwich**: for every real-weight LTF `ltfEval w_real θ_real` on
`k` bits and every precision parameter `t`, there exist `G = ghrAtomicGateCount k t` integer-weight
threshold gates `(bw, bθ)` of bottom `ℓ₁`-weight at most `ghrAtomicBottomL1 k t` and an explicit
offset `C₀` such that for every `x : BitString k`,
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
  obtain ⟨w, θ, heq, -, -, hw0, hθ0, -⟩ := exists_intLtfEval_eq_ltfEval w_real θ_real
  have hw (i : Fin k) : (w i).natAbs ≤ 2 ^ murogaBitWidth k :=
    (hw0 i).trans (factorial_succ_le_two_pow k)
  have hθ : θ.natAbs ≤ 2 ^ murogaBitWidth k := hθ0.trans (factorial_succ_le_two_pow k)
  obtain ⟨p₁, p₂, hinj1, hinj2, hp⟩ := exists_prime_pairs t
  let α (r : Fin t) : ℤ := (p₂ r : ℤ) * Nat.gcdB (p₁ r) (p₂ r)
  let β (r : Fin t) : ℤ := (p₁ r : ℤ) * Nat.gcdA (p₁ r) (p₂ r)
  let cVec (r : Fin t) (j : Fin (ghrShiftCount k)) (i : Fin k) : ℤ :=
    α r * quotWeight w j.val i + β r * quotWeight w (j.val + 1) i
  let cZero (r : Fin t) (c : GhrCand k) : ℤ :=
    α r * (quotConst k θ c.shift.val - candU k c.valU) +
      β r * (quotConst k θ (c.shift.val + 1) - candV k c.valV)
  choose gw gθ hgL1 hgSum using fun (r : Fin t) (c : GhrCand k) =>
    exists_congruence_threshold_sum (Nat.mul_pos (hp r).1.pos (hp r).2.1.pos)
      (cVec r c.shift) (cZero r c)
  let e : Fin (ghrAtomicGateCount k t) ≃ GhrGateIdx k t :=
    (Fintype.equivFinOfCardEq (card_ghrGateIdx k t)).symm
  refine ⟨fun ι => gw (e ι).pair (e ι).cand (e ι).level (e ι).sign,
    fun ι => gθ (e ι).pair (e ι).cand (e ι).level (e ι).sign,
    fun ι => (hgL1 _ _ _ _).trans
      (Nat.mul_le_mul_left k
        ((sq (ghrPrimeBound t)).symm ▸ Nat.mul_le_mul (hp _).2.2.2.1 (hp _).2.2.2.2)), fun x => ?_⟩
  dsimp only
  rw [← heq x]
  let hit (r : Fin t) (c : GhrCand k) : Prop :=
    (p₁ r : ℤ) ∣ (quotSum w θ c.shift.val x - candU k c.valU) ∧
      (p₂ r : ℤ) ∣ (quotSum w θ (c.shift.val + 1) x - candV k c.valV)
  have hblock (r : Fin t) (c : GhrCand k) :
      (∑ m : Fin (k + 1), ∑ b : Bool, (intLtfEval (gw r c m b) (gθ r c m b) x).toNat) =
        (if hit r c then 1 else 0) + (k + 1) := by
    rw [hgSum r c x, show cZero r c + ∑ i : Fin k, cVec r c.shift i * ((x i).toNat : ℤ) =
        α r * (quotSum w θ c.shift.val x - candU k c.valU) +
          β r * (quotSum w θ (c.shift.val + 1) x - candV k c.valV) by
      sum_ring [cZero, cVec, quotSum]]
    exact congrArg (· + (k + 1)) (if_congr (bezout_crt_dvd_iff (hp r).1 (hp r).2.1 (hp r).2.2.1
      (quotSum w θ c.shift.val x - candU k c.valU)
      (quotSum w θ (c.shift.val + 1) x - candV k c.valV)) rfl rfl)
  let hitCount : ℕ := ∑ c : GhrCand k, ∑ r : Fin t, if hit r c then 1 else 0
  have htotal : (∑ ι : Fin (ghrAtomicGateCount k t),
      (intLtfEval (gw (e ι).pair (e ι).cand (e ι).level (e ι).sign)
        (gθ (e ι).pair (e ι).cand (e ι).level (e ι).sign) x).toNat) =
      t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1) + hitCount := by
    rw [e.sum_comp (fun g : GhrGateIdx k t =>
        (intLtfEval (gw g.pair g.cand g.level g.sign) (gθ g.pair g.cand g.level g.sign) x).toNat),
      ← (ghrGateIdxEquiv k t).symm.sum_comp]
    simp only [ghrGateIdxEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    simp_rw [hblock, sum_add_distrib]
    rw [sum_comm, Nat.add_comm]
    congr 1
    simp only [sum_const, card_univ, Fintype.card_fin, card_ghrCand, smul_eq_mul]
    ring
  have hcoll_one (p : Fin t → ℕ) (hinj : Function.Injective p) (hpr : ∀ r, (p r).Prime)
      (j : ℕ) (val : ℤ) (h0 : 0 ≤ val) (hhi : val < 10 * ((k + 1 : ℕ) : ℤ))
      (hne : quotSum w θ j x ≠ val) (c : GhrCand k)
      (himp : ∀ r : Fin t, hit r c → (p r : ℤ) ∣ quotSum w θ j x - val) :
      (∑ r : Fin t, if hit r c then 1 else 0) ≤ ghrLogBound k := by
    rw [← card_filter]
    refine (card_le_card_of_injOn
      (t := (univ.image p).filter fun q : ℕ => (q : ℤ) ∣ quotSum w θ j x - val) p (fun r hr =>
        mem_filter.mpr ⟨mem_image_of_mem p (mem_univ r), himp r (mem_filter.mp hr).2⟩)
      hinj.injOn).trans ?_
    exact (Nat.card_filter_prime_dvd_le_log (fun q hq =>
        match mem_image.mp hq with | ⟨r, _, hr⟩ => hr ▸ hpr r) (sub_ne_zero.mpr hne)).trans
      (Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne))
        (natAbs_quotSum_sub_lt hw hθ j x h0 hhi)).le
  have hcoll (c : GhrCand k) (hne : ¬ (quotSum w θ c.shift.val x = candU k c.valU ∧
      quotSum w θ (c.shift.val + 1) x = candV k c.valV)) :
      (∑ r : Fin t, if hit r c then 1 else 0) ≤ ghrLogBound k := by
    by_cases hu : quotSum w θ c.shift.val x ≠ candU k c.valU
    · exact hcoll_one p₁ hinj1 (fun r => (hp r).1) c.shift.val (candU k c.valU)
        (candU_bounds k c.valU).1.le (candU_bounds k c.valU).2 hu c fun _ h => h.1
    · exact hcoll_one p₂ hinj2 (fun r => (hp r).2.1) (c.shift.val + 1) (candV k c.valV)
        (candV_bounds k c.valV).1 (candV_bounds k c.valV).2 (fun hv => hne ⟨not_not.mp hu, hv⟩)
        c fun _ h => h.2
  have hCbound : Fintype.card (GhrCand k) * ghrLogBound k = ghrCollisionBound k :=
    card_ghrCand k ▸ rfl
  rw [htotal, intLtfEval_eq_decide_oddMargin_pos]
  by_cases hpos : 0 < oddMargin w θ x
  · simp only [hpos, decide_true, Bool.toNat_true, mul_one]
    obtain ⟨cstar, hcstar_eq, hcstar_uniq⟩ := existsUnique_transition_of_pos hw hθ x hpos
    have hsplit : hitCount = t + ∑ c ∈ univ.erase cstar, ∑ r : Fin t, if hit r c then 1 else 0 :=
      (add_sum_erase _ _ (mem_univ cstar)).symm.trans <| congrArg (· + _) <| by
        simp [hit, hcstar_eq.1, hcstar_eq.2]
    have hrest : (∑ c ∈ univ.erase cstar, ∑ r : Fin t, if hit r c then 1 else 0) ≤
        ghrCollisionBound k :=
      (sum_le_sum fun c hc => hcoll c fun hm => (mem_erase.mp hc).1 (hcstar_uniq c hm)).trans <| by
        rw [sum_const, smul_eq_mul, ← hCbound]
        exact Nat.mul_le_mul_right _ (card_erase_le.trans_eq card_univ)
    omega
  · have hneg := lt_of_le_of_ne (not_lt.mp hpos) (oddMargin_ne_zero w θ x)
    simp only [hpos, decide_false, Bool.toNat_false, mul_zero, add_zero]
    have hhit_le : hitCount ≤ ghrCollisionBound k :=
      (sum_le_sum fun c _ => hcoll c fun hm => by
        have := quotSum_neg_of_oddMargin_neg w θ c.shift.val x hneg
        have := (candU_bounds k c.valU).1
        omega).trans_eq (by rw [sum_const, card_univ, smul_eq_mul, hCbound])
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
  let C : MajOfMajGate k := ⟨ghrAtomicGateCount k t, fun _ => 1, (C₀ + t : ℕ), bw, bθ⟩
  refine ⟨C, fun x => ?_, fun _ => rfl, rfl, ?_, Finset.sup_le fun j _ => hL1 j⟩
  · have hx := hsand x
    dsimp only at hx
    dsimp only [MajOfMajGate.eval]
    rw [intLtfEval, Bool.eq_iff_iff, decide_eq_true_iff]
    have hsum : (∑ j : Fin C.gateCount,
        C.topWeight j * ((intLtfEval (C.bottomWeight j) (C.bottomThreshold j) x).toNat : ℤ)) =
        ((∑ j : Fin (ghrAtomicGateCount k t), (intLtfEval (bw j) (bθ j) x).toNat : ℕ) : ℤ) := by
      simp only [C, one_mul, Nat.cast_sum]
    rw [hsum]; change ((C₀ + t : ℕ) : ℤ) ≤ _ ↔ _; rw [Nat.cast_le]
    cases hb : ltfEval w_real θ_real x <;> simp only [hb, Bool.toNat_false, Bool.toNat_true,
      mul_zero, add_zero, mul_one, Bool.false_eq_true, iff_false, iff_true] at hx ⊢ <;> omega
  · unfold MajOfMajGate.topWeightL1
    simp only [C, Int.natAbs_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Negation of a real-weight linear threshold function is again a real-weight linear threshold
function (via Muroga integer representation). -/
private theorem exists_ltfEval_eq_not {k : ℕ} (w : Fin k → ℝ) (θ : ℝ) :
    ∃ (w' : Fin k → ℝ) (θ' : ℝ), ∀ x : BitString k, ltfEval w' θ' x = !ltfEval w θ x := by
  obtain ⟨w_int, θ_int, heq, -⟩ := exists_intLtfEval_eq_ltfEval w θ
  refine ⟨fun i => ((-w_int i : ℤ) : ℝ), ((1 - θ_int : ℤ) : ℝ), fun x => ?_⟩
  rw [ltfEval_intCast, ← heq x, intLtfEval, intLtfEval,
    show (∑ i : Fin k, (-w_int i) * ((x i).toNat : ℤ)) =
      -(∑ i : Fin k, w_int i * ((x i).toNat : ℤ)) by sum_ring,
    Bool.eq_iff_iff, decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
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
  set S : Finset (Fin C.gateCount) := univ.filter fun a => C.topWeight a ≠ 0
  have hS_sum : (∑ a ∈ S, (C.topWeight a).natAbs) = W :=
    sum_subset (subset_univ S) fun a _ ha => by
      simp only [S, mem_filter, mem_univ, true_and, not_not] at ha
      rw [ha, Int.natAbs_zero]
  have hS_card : S.card ≤ W := by
    rw [← hS_sum]
    exact (by simp : S.card = ∑ _a ∈ S, 1).trans_le <|
      sum_le_sum fun a ha => Int.natAbs_pos.mpr (mem_filter.mp ha).2
  let eS : Fin S.card ≃ S := (S.equivFinOfCardEq rfl).symm
  let dCoeff (a : Fin S.card) : ℕ := (C.topWeight (eS a).val).natAbs
  have hd_sum : (∑ a : Fin S.card, dCoeff a) = W :=
    (eS.sum_comp fun s : S => (C.topWeight s.val).natAbs).trans ((sum_coe_sort S _).trans hS_sum)
  choose wFlip θFlip hFlip using fun a : Fin S.card =>
    show ∃ (w' : Fin k → ℝ) (θ' : ℝ), ∀ x : BitString k,
        ltfEval w' θ' x = if C.topWeight (eS a).val < 0 then
          !(ltfEval (C.bottomWeight (eS a).val) (C.bottomThreshold (eS a).val) x)
        else ltfEval (C.bottomWeight (eS a).val) (C.bottomThreshold (eS a).val) x by
      by_cases hneg : C.topWeight (eS a).val < 0
      · obtain ⟨w', θ', hw'⟩ :=
          exists_ltfEval_eq_not (C.bottomWeight (eS a).val) (C.bottomThreshold (eS a).val)
        exact ⟨w', θ', fun x => by rw [ite_eq_left hneg, hw']⟩
      · exact ⟨_, _, fun x => by rw [ite_eq_right hneg]⟩
  set t := W * ghrCollisionBound k + 1
  set G := ghrAtomicGateCount k t
  set C₀ := t * ghrShiftCount k * (6 * k + 6) * (4 * k + 3) * (k + 1)
  choose bw bθ hbL1 hbsand using fun a : Fin S.card =>
    exists_atomic_ltf_sandwich (t := t) (wFlip a) (θFlip a)
  let ePair : Fin (S.card * G) ≃ Fin S.card × Fin G := finProdFinEquiv.symm
  let θShift : ℤ := C.topThreshold +
    ∑ a : Fin C.gateCount, if C.topWeight a < 0 then ((C.topWeight a).natAbs : ℤ) else 0
  let D : MajOfMajGate k :=
    ⟨S.card * G, fun idx => (dCoeff (ePair idx).1 : ℤ), (t : ℤ) * θShift + (W : ℤ) * (C₀ : ℤ),
      fun idx => bw (ePair idx).1 (ePair idx).2, fun idx => bθ (ePair idx).1 (ePair idx).2⟩
  refine ⟨D, fun x => ?_, fun _ => Int.natCast_nonneg _, Nat.mul_le_mul_right G hS_card, ?_,
    Finset.sup_le fun idx _ => hbL1 (ePair idx).1 (ePair idx).2⟩
  · let targetSum : ℕ := ∑ a : Fin S.card, dCoeff a * (ltfEval (wFlip a) (θFlip a) x).toNat
    let actualSum : ℕ :=
      ∑ a : Fin S.card, dCoeff a * ∑ ι : Fin G, (intLtfEval (bw a ι) (bθ a ι) x).toNat
    have hC_rewrite :
        (∑ a : Fin C.gateCount, C.topWeight a *
            ((ltfEval (C.bottomWeight a) (C.bottomThreshold a) x).toNat : ℤ)) +
          (∑ a : Fin C.gateCount, if C.topWeight a < 0 then ((C.topWeight a).natAbs : ℤ) else 0) =
          (targetSum : ℤ) := by
      rw [Cslib.sum_int_mul_toNat_add_negWeightShift C.topWeight
        (fun a => ltfEval (C.bottomWeight a) (C.bottomThreshold a) x)]
      congr 1
      rw [← sum_subset (subset_univ S) fun a _ ha => by
          simp only [S, mem_filter, mem_univ, true_and, not_not] at ha
          rw [ha, Int.natAbs_zero, zero_mul],
        ← sum_coe_sort S, ← eS.sum_comp]
      exact sum_congr rfl fun a _ => by rw [hFlip a x]
    have hD_sum : (∑ idx : Fin D.gateCount, D.topWeight idx *
        ((intLtfEval (D.bottomWeight idx) (D.bottomThreshold idx) x).toNat : ℤ)) =
          (actualSum : ℤ) :=
      (ePair.sum_comp fun p : Fin S.card × Fin G =>
        (dCoeff p.1 : ℤ) * ((intLtfEval (bw p.1 p.2) (bθ p.1 p.2) x).toNat : ℤ)).trans <| by
        rw [Fintype.sum_prod_type]
        simp only [actualSum, Nat.cast_sum, Nat.cast_mul, mul_sum]
    have hbase : (∑ a : Fin S.card, dCoeff a * (C₀ + t * (ltfEval (wFlip a) (θFlip a) x).toNat)) =
        W * C₀ + t * targetSum := by
      simp_rw [show ∀ a, dCoeff a * (C₀ + t * (ltfEval (wFlip a) (θFlip a) x).toNat) =
        dCoeff a * C₀ + t * (dCoeff a * (ltfEval (wFlip a) (θFlip a) x).toNat) from
          fun _ => by ring]
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, hd_sum]
    have hlo : (W : ℤ) * (C₀ : ℤ) + (t : ℤ) * (targetSum : ℤ) ≤ (actualSum : ℤ) := by
      exact_mod_cast (hbase.symm.trans_le <|
        sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hbsand a x).1)
    have hhi : (actualSum : ℤ) ≤
        (W : ℤ) * (C₀ : ℤ) + (t : ℤ) * (targetSum : ℤ) + (W : ℤ) * (ghrCollisionBound k : ℤ) := by
      refine Nat.cast_le.mpr ?_
      refine (sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hbsand a x).2).trans_eq ?_
      rw [sum_congr rfl fun a _ =>
        mul_add (dCoeff a) (C₀ + t * (ltfEval (wFlip a) (θFlip a) x).toNat) (ghrCollisionBound k),
        sum_add_distrib, hbase, ← sum_mul, hd_sum]
    dsimp only [MajOfMajGate.eval, MajOfThrGate.eval]
    rw [intLtfEval, intLtfEval, hD_sum, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff,
      show (C.topThreshold ≤ ∑ a : Fin C.gateCount, C.topWeight a *
          ((ltfEval (C.bottomWeight a) (C.bottomThreshold a) x).toNat : ℤ)) ↔
        θShift ≤ (targetSum : ℤ) by dsimp only [θShift]; omega]
    have ht_gt : (W : ℤ) * (ghrCollisionBound k : ℤ) < (t : ℤ) := by
      dsimp only [t]
      push_cast
      omega
    have ht_pos : (0 : ℤ) < (t : ℤ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    change (t : ℤ) * θShift + (W : ℤ) * (C₀ : ℤ) ≤ (actualSum : ℤ) ↔ θShift ≤ (targetSum : ℤ)
    refine ⟨fun hD => by_contra fun hlt => ?_,
      fun hC => by linarith [mul_le_mul_of_nonneg_left hC ht_pos.le]⟩
    nlinarith [mul_le_mul_of_nonneg_left (show (targetSum : ℤ) + 1 ≤ θShift by omega) ht_pos.le]
  · exact (ePair.sum_comp fun p : Fin S.card × Fin G => ((dCoeff p.1 : ℤ)).natAbs).trans <| by
      rw [Fintype.sum_prod_type]
      simp only [Int.natAbs_natCast, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        ← sum_mul, hd_sum, mul_comm G]
      rfl

/-- **Depth-2 threshold class collapse**: `MajOfThrClass = MajOfMajClass`
([GoldmannHastadRazborov1992]). Every language computed by polynomial-top-weight `MAJ ∘ THR`
circuits (with arbitrary real bottom weights and unrestricted bottom fan-in) is computed by
polynomial-weight `MAJ ∘ MAJ` circuits. -/
theorem majOfThrClass_eq_majOfMajClass : MajOfThrClass = MajOfMajClass := by
  refine Set.Subset.antisymm ?_ majOfMajClass_subset_majOfThrClass
  rintro L ⟨s, hs, hL⟩
  let s' (n : ℕ) : ℕ := max (ghrMajThrGateCount n (s n)) (ghrMajThrBotL1 n (s n))
  have hs' : PolynomiallyBounded s' :=
    (polynomiallyBounded_ghrMajThrGateCount PolynomiallyBounded.id hs).max
      (polynomiallyBounded_ghrMajThrBotL1 PolynomiallyBounded.id hs)
  refine ⟨s', hs', fun n => ?_⟩
  obtain ⟨C, htop, heval⟩ := hL n
  obtain ⟨D, hDeval, -, -, hDtop, hDbot⟩ := exists_majOfMajGate_eq_majOfThrGate C
  exact ⟨D, (hDtop.le.trans (ghrMajThrGateCount_mono le_rfl htop)).trans (le_max_left _ _),
    (hDbot.trans (ghrMajThrBotL1_mono le_rfl htop)).trans (le_max_right _ _),
    fun x => (heval x).trans (by rw [hDeval x])⟩

/-! ### 6. Lowering integer-weight gates to canonical `Circuit Threshold.signature` -/

private def weightWireList {m : ℕ} (w : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap fun i => List.replicate (w i) i

private theorem length_weightWireList {m : ℕ} (w : Fin m → ℕ) :
    (weightWireList w).length = ∑ i : Fin m, w i := by
  unfold weightWireList; rw [List.length_flatMap]
  simp only [List.length_replicate, ← Fin.sum_univ_def]

private theorem weight_get_weightWireList {m : ℕ} (w : Fin m → ℕ) (x : BitString m) :
    BitString.weight (fun a : Fin (weightWireList w).length => x ((weightWireList w).get a)) =
      ∑ i : Fin m, w i * (x i).toNat := by
  rw [BitString.weight_eq_sum_toNat]
  have hfin : (∑ a : Fin (weightWireList w).length, (x ((weightWireList w).get a)).toNat) =
      ((weightWireList w).map fun i => (x i).toNat).sum := by
    rw [Fin.sum_univ_def]
    change (List.map ((fun i => (x i).toNat) ∘ (weightWireList w).get)
      (List.finRange (weightWireList w).length)).sum = _
    rw [← List.map_map, List.map_get_finRange]
  rw [hfin, weightWireList, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    ← Fin.sum_univ_def]
  exact congrArg List.sum (List.map_congr_left fun i _ => by
    simp only [Function.comp_apply, List.map_replicate, List.sum_replicate, smul_eq_mul])

/-- Single unweighted `Threshold` gate implementing a non-negative integer LTF by replicating
input wire `i` with multiplicity `w i`. -/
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
  rw [weight_get_weightWireList, show (∑ i : Fin m, (w i : ℤ) * ((x i).toNat : ℤ)) =
    ((∑ i : Fin m, w i * (x i).toNat : ℕ) : ℤ) by simp, length_weightWireList]
  have hle_W : (∑ i : Fin m, w i * (x i).toNat) ≤ ∑ i : Fin m, w i :=
    sum_le_sum fun i _ => by cases x i <;> simp
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  split_ifs with h1 h2
  · simp only [Nat.zero_le, true_iff]; omega
  · constructor <;> intro h <;> omega
  · have : (θ.toNat : ℤ) = θ := Int.toNat_of_nonneg (by omega); omega

/-- `nonnegIntLtfGate` has size `1`. -/
theorem size_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).size = 1 := by
  unfold nonnegIntLtfGate
  rfl

/-- `nonnegIntLtfGate` has raw depth `1`. -/
theorem depth_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).depth = 1 := by
  unfold nonnegIntLtfGate
  exact Circuit.depth_oneGate _ _

/-- `nonnegIntLtfGate` has threshold depth `1`. -/
theorem depthWith_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).depthWith Threshold.thresholdCost = 1 := by
  unfold nonnegIntLtfGate
  exact Circuit.depthWith_oneGate _ _ _

/-- Total wire count of `nonnegIntLtfGate w θ` equals `∑ i, w i`. -/
theorem totalFanIn_nonnegIntLtfGate {m : ℕ} (w : Fin m → ℕ) (θ : ℤ) :
    (nonnegIntLtfGate w θ).totalFanIn = ∑ i : Fin m, w i := by
  unfold nonnegIntLtfGate Circuit.totalFanIn
  simpa only [circuit_simps] using length_weightWireList w

private def signedInputLayer {m : ℕ} (w : Fin m → ℤ) : Circuit Threshold.signature m m :=
  Circuit.pi fun i =>
    if w i < 0 then Circuit.oneGate (σ := Threshold.signature) .not (fun _ => i)
    else Circuit.wiring Threshold.signature (fun _ => i)

private theorem eval_signedInputLayer {m : ℕ} (w : Fin m → ℤ) (x : BitString m) (i : Fin m) :
    (signedInputLayer w).eval Threshold.interpretation x i =
      if w i < 0 then !x i else x i := by
  unfold signedInputLayer; rw [Circuit.eval_pi]; dsimp only; split_ifs <;> rfl

private theorem size_signedInputLayer_le {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).size ≤ m := by
  unfold signedInputLayer; rw [Circuit.size_pi]
  calc _ ≤ ∑ _i : Fin m, 1 := sum_le_sum fun _ _ => by split_ifs <;> simp
    _ = m := by simp

private theorem depth_signedInputLayer_le {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).depth ≤ 1 := by
  unfold signedInputLayer; exact Circuit.depth_pi_le _ fun _ => by split_ifs <;> simp

private theorem depthWith_signedInputLayer {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).depthWith Threshold.thresholdCost ≤ 0 := by
  unfold signedInputLayer; exact Circuit.depthWith_pi_le _ _ fun _ => by split_ifs <;> simp

private theorem totalFanIn_signedInputLayer_le {m : ℕ} (w : Fin m → ℤ) :
    (signedInputLayer w).totalFanIn ≤ m := by
  unfold signedInputLayer Circuit.totalFanIn; rw [Circuit.cost_program_pi]
  calc _ ≤ ∑ _i : Fin m, 1 := sum_le_sum fun i _ => by
        by_cases h : w i < 0
        · rw [ite_eq_left h]; simp only [circuit_simps, Threshold.Op.arity, le_refl]
        · rw [ite_eq_right h]; simp only [circuit_simps, zero_le]
    _ = m := by simp

/-- Unweighted `Threshold` circuit implementing a signed integer LTF `intLtfEval w θ` using one
negation input layer and one unweighted threshold gate. -/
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
  simp only [Nat.cast_sum, Nat.cast_mul] at hsum; omega

/-- Size of `signedIntLtfCircuit w θ` is at most `m + 1`. -/
theorem size_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).size ≤ m + 1 := by
  unfold signedIntLtfCircuit; rw [Circuit.size_comp, size_nonnegIntLtfGate]
  have := size_signedInputLayer_le w; omega

/-- Raw depth of `signedIntLtfCircuit w θ` is at most `2`. -/
theorem depth_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).depth ≤ 2 := by
  have h1 := depth_nonnegIntLtfGate (fun i => (w i).natAbs)
    (θ + ∑ i : Fin m, if w i < 0 then ((w i).natAbs : ℤ) else 0)
  have h2 := depth_signedInputLayer_le w
  circuit_bound [signedIntLtfCircuit]

/-- Threshold depth of `signedIntLtfCircuit w θ` is at most `1`. -/
theorem depthWith_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).depthWith Threshold.thresholdCost ≤ 1 := by
  have h1 := depthWith_nonnegIntLtfGate (fun i => (w i).natAbs)
    (θ + ∑ i : Fin m, if w i < 0 then ((w i).natAbs : ℤ) else 0)
  have h2 := depthWith_signedInputLayer w
  circuit_bound [signedIntLtfCircuit]

/-- Total wire count of `signedIntLtfCircuit w θ` is at most `m + ∑ i, |w i|`. -/
theorem totalFanIn_signedIntLtfCircuit_le {m : ℕ} (w : Fin m → ℤ) (θ : ℤ) :
    (signedIntLtfCircuit w θ).totalFanIn ≤ m + ∑ i : Fin m, (w i).natAbs := by
  unfold signedIntLtfCircuit Circuit.totalFanIn; rw [Circuit.cost_program_comp]
  have h1 := totalFanIn_nonnegIntLtfGate (fun i => (w i).natAbs)
    (θ + ∑ i : Fin m, if w i < 0 then ((w i).natAbs : ℤ) else 0)
  have h2 := totalFanIn_signedInputLayer_le w
  change _ + _ ≤ _; unfold Circuit.totalFanIn at h1 h2; omega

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
  obtain ⟨C, hCeval, hCtop1, hCcnt, -, hCbotL1⟩ := exists_majOfMajGate_eq_ltfEval w_real θ_real
  let bot : Circuit Threshold.signature k C.gateCount :=
    Circuit.pi fun j => signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)
  let top : Circuit Threshold.signature C.gateCount 1 :=
    nonnegIntLtfGate (fun _ => 1) C.topThreshold
  let D : Circuit Threshold.signature k 1 := top.comp bot
  refine ⟨D, fun x => funext fun o => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, single_apply]
    dsimp only [D, top, bot]
    rw [Circuit.eval_comp, eval_nonnegIntLtfGate, Circuit.eval_pi]
    simp only [eval_signedIntLtfCircuit, ← hCeval x]
    unfold MajOfMajGate.eval
    rw [show (fun j : Fin C.gateCount => ((1 : ℕ) : ℤ)) = C.topWeight from
      funext fun j => (hCtop1 j).symm]
  · have htop := depthWith_nonnegIntLtfGate (fun _ : Fin C.gateCount => 1) C.topThreshold
    have hbot := fun j => depthWith_signedIntLtfCircuit_le (C.bottomWeight j) (C.bottomThreshold j)
    circuit_bound [D, top, bot]
  · have htop := depth_nonnegIntLtfGate (fun _ : Fin C.gateCount => 1) C.topThreshold
    have hbot := fun j => depth_signedIntLtfCircuit_le (C.bottomWeight j) (C.bottomThreshold j)
    circuit_bound [D, top, bot]
  · dsimp only [D, top, bot]
    rw [Circuit.size_comp, size_nonnegIntLtfGate, Circuit.size_pi]
    have hsum : (∑ j : Fin C.gateCount,
        (signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)).size) ≤
        C.gateCount * (k + 1) :=
      (sum_le_sum fun j _ => size_signedIntLtfCircuit_le _ _).trans_eq (by simp)
    rw [← hCcnt]; omega
  · dsimp only [D, top, bot]; unfold Circuit.totalFanIn
    rw [Circuit.cost_program_comp, Circuit.cost_program_pi]
    have htopW : (nonnegIntLtfGate (fun _ : Fin C.gateCount => 1) C.topThreshold).totalFanIn =
        C.gateCount := (totalFanIn_nonnegIntLtfGate _ _).trans (by simp)
    have hbotW : (∑ j : Fin C.gateCount,
        (signedIntLtfCircuit (C.bottomWeight j) (C.bottomThreshold j)).totalFanIn) ≤
        C.gateCount * (k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) :=
      calc _ ≤ ∑ _j : Fin C.gateCount, (k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) :=
            sum_le_sum fun j _ => (totalFanIn_signedIntLtfCircuit_le _ _).trans <| by
              have := le_sup (f := fun j => ∑ i : Fin k, (C.bottomWeight j i).natAbs) (mem_univ j)
              change _ ≤ C.maxBottomWeightL1 at this; omega
        _ = C.gateCount * (k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) := by simp
    unfold Circuit.totalFanIn at htopW hbotW
    rw [htopW]
    have : C.gateCount + C.gateCount * (k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) =
        ghrAtomicGateCount k (ghrCollisionBound k + 1) *
          (1 + k + ghrAtomicBottomL1 k (ghrCollisionBound k + 1)) := by rw [hCcnt]; ring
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

/-- Monotonicity of `ghrDepthSize` in wire count `N` and top `ℓ₁`-weight `W`. -/
theorem ghrDepthSize_mono : ∀ (d : ℕ) {N₁ N₂ W₁ W₂ : ℕ},
    N₁ ≤ N₂ → W₁ ≤ W₂ → ghrDepthSize d N₁ W₁ ≤ ghrDepthSize d N₂ W₂
  | 0, _, _, _, _, hN, _ => by unfold ghrDepthSize; omega
  | d + 1, _, _, _, _, hN, hW => by
    unfold ghrDepthSize
    exact Nat.add_le_add_left (Nat.mul_le_mul (ghrMajThrGateCount_mono hN hW)
      (ghrDepthSize_mono d hN (ghrMajThrBotL1_mono hN hW))) 1

/-- Monotonicity of `ghrDepthWire` in wire count `N` and top `ℓ₁`-weight `W`. -/
theorem ghrDepthWire_mono : ∀ (d : ℕ) {N₁ N₂ W₁ W₂ : ℕ},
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
    exact (PolynomiallyBounded.const 1).add ((polynomiallyBounded_ghrMajThrGateCount hf hg).mul
      (polynomiallyBounded_ghrDepthSize d hf (polynomiallyBounded_ghrMajThrBotL1 hf hg)))

/-- For every fixed depth `d`, `ghrDepthWire d (f n) (g n)` is polynomially bounded whenever `f`
and `g` are. -/
@[fun_prop]
theorem polynomiallyBounded_ghrDepthWire : ∀ (d : ℕ) {f g : ℕ → ℕ},
    PolynomiallyBounded f → PolynomiallyBounded g →
    PolynomiallyBounded (fun n => ghrDepthWire d (f n) (g n))
  | 0, _, _, hf, hg => by unfold ghrDepthWire; fun_prop
  | d + 1, f, g, hf, hg => by
    unfold ghrDepthWire
    have hcnt := polynomiallyBounded_ghrMajThrGateCount hf hg
    exact hcnt.add (hcnt.mul
      (polynomiallyBounded_ghrDepthWire d hf (polynomiallyBounded_ghrMajThrBotL1 hf hg)))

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
    choose inIdx hinIdx using fun a : Fin m => show ∃ i : Fin n, ws a = .input i by
      cases hw : ws a with
      | input i => exact ⟨i, rfl⟩
      | gate k =>
        have hle := hws a
        rw [hw] at hle
        exact absurd hle (not_le.mpr (p.depths_pos k))
    let wIn (i : Fin n) : ℤ := ∑ a : Fin m with inIdx a = i, c a
    have hL1 : (∑ i : Fin n, (wIn i).natAbs) ≤ ∑ a : Fin m, (c a).natAbs :=
      (sum_le_sum fun _ _ => Int.natAbs_sum_le _ _).trans_eq
        (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _)
    refine ⟨signedIntLtfCircuit wIn θ, fun x => ?_, depthWith_signedIntLtfCircuit_le wIn θ,
      depth_signedIntLtfCircuit_le wIn θ,
      (size_signedIntLtfCircuit_le wIn θ).trans (Nat.add_le_add_right (Nat.le_add_right n g) 1),
      (totalFanIn_signedIntLtfCircuit_le wIn θ).trans (Nat.add_le_add (Nat.le_add_right n g) hL1)⟩
    rw [eval_signedIntLtfCircuit, intLtfEval, intLtfEval]
    congr 2
    exact (sum_mul_comp_eq_sum_fiberwise c inIdx fun i => ((x i).toNat : ℤ)).symm.trans <|
      sum_congr rfl fun a _ => by rw [hinIdx a]; rfl
  | succ d ih =>
    intro m c θ ws hws
    set W := ∑ a : Fin m, (c a).natAbs
    let Good : Finset (Wire n g) := univ.filter fun w => p.wireDepths w ≤ d
    have hGood_le : Good.card ≤ n + g := (card_filter_le _ _).trans_eq (card_univ.trans Wire.card)
    let eG : Fin Good.card ≃ Good := (Good.equivFinOfCardEq rfl).symm
    let goodWires (idx : Fin Good.card) : Wire n g := (eG idx).val
    have hgood_depth (idx : Fin Good.card) : p.wireDepths (goodWires idx) ≤ d :=
      (mem_filter.mp (eG idx).property).2
    choose botW botθ hbotEval using fun a : Fin m =>
      exists_ltfEval_trace_of_wireDepths_le_succ p goodWires
        (fun u hu => ⟨eG.symm ⟨u, mem_filter.mpr ⟨mem_univ _, hu⟩⟩,
          by simp only [goodWires, Equiv.apply_symm_apply]⟩) (hws a)
    obtain ⟨M', hM'eval, hM'nn, hM'cnt, hM'topL1, hM'botL1⟩ :=
      exists_majOfMajGate_eq_majOfThrGate (⟨m, c, θ, botW, botθ⟩ : MajOfThrGate Good.card)
    have hM'cnt_N : M'.gateCount ≤ ghrMajThrGateCount (n + g) W :=
      hM'cnt.trans (ghrMajThrGateCount_mono hGood_le le_rfl)
    have hM'botL1_N : M'.maxBottomWeightL1 ≤ ghrMajThrBotL1 (n + g) W :=
      hM'botL1.trans (ghrMajThrBotL1_mono hGood_le le_rfl)
    choose Dbot hDbot_eval hDbot_tdepth hDbot_depth hDbot_size hDbot_wire using
      fun j : Fin M'.gateCount =>
        ih (M'.bottomWeight j) (M'.bottomThreshold j) goodWires hgood_depth
    let topW (j : Fin M'.gateCount) : ℕ := (M'.topWeight j).natAbs
    let topGate : Circuit Threshold.signature M'.gateCount 1 :=
      nonnegIntLtfGate topW M'.topThreshold
    let D : Circuit Threshold.signature n 1 := topGate.comp (Circuit.pi Dbot)
    have hsum_bound (meas : Circuit Threshold.signature n 1 → ℕ) (bnd : ℕ → ℕ → ℕ → ℕ)
        (hmono : ∀ {W₁ W₂}, W₁ ≤ W₂ → bnd d (n + g) W₁ ≤ bnd d (n + g) W₂)
        (hDbot : ∀ j : Fin M'.gateCount,
          meas (Dbot j) ≤ bnd d (n + g) (∑ idx : Fin Good.card, (M'.bottomWeight j idx).natAbs)) :
        (∑ j : Fin M'.gateCount, meas (Dbot j)) ≤
          ghrMajThrGateCount (n + g) W * bnd d (n + g) (ghrMajThrBotL1 (n + g) W) :=
      (sum_le_sum fun j _ => (hDbot j).trans <| hmono <|
        (le_sup (f := fun j => ∑ idx : Fin Good.card, (M'.bottomWeight j idx).natAbs)
          (mem_univ j)).trans hM'botL1_N).trans <|
        by simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
          Nat.mul_le_mul_right _ hM'cnt_N
    refine ⟨D, fun x => ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [D, topGate]
      rw [Circuit.eval_comp, eval_nonnegIntLtfGate, Circuit.eval_pi,
        show (fun j : Fin M'.gateCount => (Dbot j).eval Threshold.interpretation x 0) =
          fun j => intLtfEval (M'.bottomWeight j) (M'.bottomThreshold j)
            (fun idx => p.trace WeightedThreshold.interpretation x (goodWires idx)) from
          funext fun j => hDbot_eval j x,
        show (fun j : Fin M'.gateCount => (topW j : ℤ)) = M'.topWeight from
          funext fun j => Int.natAbs_of_nonneg (hM'nn j)]
      change M'.eval _ = _
      rw [hM'eval]
      exact congrArg (intLtfEval c θ) (funext fun a => hbotEval a x)
    · have htop := depthWith_nonnegIntLtfGate topW M'.topThreshold
      circuit_bound [D, topGate]
    · have htop := depth_nonnegIntLtfGate topW M'.topThreshold
      circuit_bound [D, topGate]
    · rw [Circuit.size_comp, size_nonnegIntLtfGate, Circuit.size_pi, Nat.add_comm]
      exact Nat.add_le_add_left
        (hsum_bound Circuit.size ghrDepthSize (ghrDepthSize_mono d le_rfl) hDbot_size) 1
    · rw [Circuit.totalFanIn, Circuit.cost_program_comp, Circuit.cost_program_pi, Nat.add_comm]
      have htop_w : topGate.program.cost Threshold.signature.Arity = M'.topWeightL1 :=
        totalFanIn_nonnegIntLtfGate topW M'.topThreshold
      rw [htop_w]
      exact Nat.add_le_add
        (hM'topL1.le.trans (ghrMajThrGateCount_mono hGood_le le_rfl))
        (hsum_bound Circuit.totalFanIn ghrDepthWire (ghrDepthWire_mono d le_rfl) hDbot_wire)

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
  obtain ⟨D, hDeval, hDtdepth, hDdepth, hDsize, hDwire⟩ :=
    exists_thresholdCircuit_of_maj_over_program C.program d
      (fun _ : Fin 1 => (1 : ℤ)) 1 (fun _ : Fin 1 => C.outputs 0)
      (fun _ => (C.outputDepths_le_depth 0).trans hd)
  have hW1 : (∑ _a : Fin 1, ((1 : ℤ)).natAbs) = 1 := by simp
  rw [hW1] at hDsize hDwire
  refine ⟨D, funext fun x => funext fun o => ?_, hDtdepth, hDdepth, hDsize, hDwire⟩
  rw [Subsingleton.elim o 0, hDeval x]
  unfold intLtfEval Circuit.eval
  simp only [Fin.sum_univ_one, one_mul, Function.comp_apply]
  cases C.program.trace WeightedThreshold.interpretation x (C.outputs 0) <;> decide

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

/-! ### 8. Depth-`d` classes and `TC⁰` equalities -/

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

/-- **`THR^d ⊆ MAJ^{d+1}`** ([GoldmannHastadRazborov1992]): every language in
`ConstDepthAt WeightedThreshold.interpretation d` lies in the polynomial-wire unweighted threshold
class `MajDepth (d + 1)`. -/
theorem constDepthAt_weightedThreshold_subset_majDepth_succ (d : ℕ) :
    ConstDepthAt WeightedThreshold.interpretation d ⊆ MajDepth (d + 1) := by
  rintro L ⟨s, hs, hL⟩
  let s' (n : ℕ) : ℕ := max (ghrDepthSize d (n + s n) 1) (ghrDepthWire d (n + s n) 1)
  have hns : PolynomiallyBounded (fun n => n + s n) := PolynomiallyBounded.id.add hs
  have hs' : PolynomiallyBounded s' :=
    (polynomiallyBounded_ghrDepthSize d hns (PolynomiallyBounded.const 1)).max
      (polynomiallyBounded_ghrDepthWire d hns (PolynomiallyBounded.const 1))
  refine ⟨s', hs', fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hL n
  obtain ⟨D, hDeval, hDtdepth, hDdepth, hDsize, hDwire⟩ :=
    exists_thresholdCircuit_of_weightedThreshold C hCd
  exact ⟨D, fun x => (congrFun hDeval x).trans (hCc x), hDtdepth, hDdepth,
    (hDsize.trans (ghrDepthSize_mono d (Nat.add_le_add_left hCs n) le_rfl)).trans
      (le_max_left _ _),
    (hDwire.trans (ghrDepthWire_mono d (Nat.add_le_add_left hCs n) le_rfl)).trans
      (le_max_right _ _)⟩

/-- **`ConstDepth WeightedThreshold.interpretation = TC0`** ([GoldmannHastadRazborov1992],
[Hofmeister1996]): constant-depth polynomial-size arbitrary real-weight threshold circuits decide
the exact same class of languages as `TC⁰`. -/
theorem constDepth_weightedThreshold_eq_TC0 :
    ConstDepth WeightedThreshold.interpretation = TC0 := by
  refine Set.Subset.antisymm ?_
    (TC0_eq_constDepth_threshold ▸ ConstDepth.mono WeightedThreshold.ofThreshold)
  rw [TC0_eq_constDepth_threshold]
  intro L hL
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.mp hL
  obtain ⟨s', hs', hD⟩ := constDepthAt_weightedThreshold_subset_majDepth_succ d ⟨s, hs, hC⟩
  refine ConstDepth.mem_iff.mpr ⟨d + 2, s', hs', fun n => ?_⟩
  obtain ⟨D, hDc, -, hDd, hDs, -⟩ := hD n
  exact ⟨D, hDc, hDd, hDs⟩

/-- **`⋃ d, MajDepth d = TC0`**: the union of depth-`d` polynomial-wire unweighted threshold classes
is exactly `TC⁰`. -/
theorem iUnion_majDepth_eq_TC0 : (⋃ d, MajDepth d) = TC0 := by
  refine Set.Subset.antisymm ?_ fun L hL => ?_
  · rw [TC0_eq_constDepth_threshold]
    rintro L hL
    obtain ⟨d, s, hs, hC⟩ := Set.mem_iUnion.mp hL
    refine ConstDepth.mem_iff.mpr ⟨d + 1, s, hs, fun n => ?_⟩
    obtain ⟨C, hCc, -, hCd, hCs, -⟩ := hC n
    exact ⟨C, hCc, hCd, hCs⟩
  · rw [← constDepth_weightedThreshold_eq_TC0, ← iUnion_constDepthAt] at hL
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hL
    exact Set.mem_iUnion.mpr ⟨d + 1, constDepthAt_weightedThreshold_subset_majDepth_succ d hd⟩

end Cslib.Circuits.Boolean.WeightedThreshold
