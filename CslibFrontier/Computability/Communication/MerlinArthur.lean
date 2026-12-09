/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

public import CslibFrontier.Computability.Communication.Amplification
public import CslibFrontier.Computability.Communication.Corruption
public import CslibFrontier.Computability.Communication.Disjointness
public import CslibFrontier.Computability.Communication.Nondeterministic.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.Communication.RandomizedEquality
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merlin–Arthur communication complexity: Klauck's lower bound and Aaronson–Wigderson upper bound

This module formalizes the Merlin–Arthur (`MA`) two-party communication complexity model
[Babai, Frankl and Simon][BabaiFranklSimon1986], Klauck's unconditional `m · c = Ω(n)` and
`MA(DISJ_n) = Ω(√n)` lower bounds [Klauck][Klauck2003], Aaronson and Wigderson's matching
`O(√n log n)` `MA` protocols with perfect completeness [Aaronson and Wigderson]
[AaronsonWigderson2009], and the resulting unconditional communication-class separations.

## Merlin–Arthur protocols (`MAProtocol`)

In a Merlin–Arthur communication protocol `M : MAProtocol X Y`, an untrusted prover Merlin sends
a `proofBits`-bit witness `w : BitString M.proofBits` visible to both players, and Alice and Bob
then run a public-coin protocol `M.verifier w : PublicCoin X Y Bool` of worst-case communication
cost `M.commCost = ⨆ w, (M.verifier w).depth`, for total cost
`M.totalCost = M.proofBits + M.commCost`.
The protocol solves `f : X → Y → Bool` with error `ε` (`M.Solves ε f`) when every `1`-input has
a witness accepted with probability at least `1 - ε`, and every `0`-input has every witness
accepted with probability at most `ε`; `M.SolvesOneSided ε f` strengthens completeness to `1`.

Basic bridges connect `MAProtocol` to existing canonical models:
* `MAProtocol.amplify`: majority amplification of the Arthur verifier (`PublicCoin.amplify`) reduces
  error `ε ≤ 1 / 2` to `(4 * ε * (1 - ε)) ^ r` at `2 * r` times Arthur's communication cost while
  leaving Merlin's proof length unchanged.
* `MAProtocol.ecomplexity_le_publicCoin`: `MA_ε(f) ≤ R^{pub}_ε(f)` (zero proof bits).
* `MAProtocol.ecomplexityOneSided_le_nondeterministic_add_two`: `MA₁_ε(f) ≤ N¹(f) + 2` for `0 ≤ ε`.

## Klauck's corruption lower bound (`m · c = Ω(n)` and `MA = Ω(√n)`)

1. **General corruption lower bound (`Corrupted.ma_lower_bound`,
   `Corrupted.ma_amplified_lower_bound`, [Klauck][Klauck2003]):**
   If `f` is `(α, δ)`-corrupted on `true` under `ν` (`Corrupted ν f true α δ`, `0 ≤ α`), then any
   `MAProtocol` solving `f` with error `ε ≤ 1 / 2`, proof length `m`, and communication cost `≤ c`
   satisfies, for every repetition count `r : ℕ` with `η = (4 * ε * (1 - ε)) ^ r`,
   `α * (1 - η) * ν(f⁻¹(true)) ≤ 2 ^ m * η * ν(f⁻¹(false)) + 2 ^ (m + 2 * r * c) * δ`.
   Choosing `r = Θ(m + 1)` drives `2 ^ m * η` below a small constant so the corruption slack
   forces `m + 2 * r * c = O((m + 1) * (c + 1))` to overcome `log₂(1 / δ)`.
2. **Set Disjointness (`MAProtocol.disjointness_tradeoff`,
   `MAProtocol.le_mul_sq_ecomplexity_disjointness_add`):**
   Composing `Corrupted.ma_amplified_lower_bound` with Razborov's corruption lemma
   (`Disjointness.corrupted_hardDist`) yields `n ≤ 40320 * (m + 1) * (c + 1) + 2400` and
   `n ≤ 40320 * (MA_{1/3}(DISJ_n) + 1) ^ 2 + 2400`, proving `m · c = Ω(n)` and
   `MA_{1/3}(DISJ_n) = Ω(√n)`.
3. **Inner Product modulo two (`MAProtocol.dotProduct_tradeoff`,
   `MAProtocol.le_mul_sq_ecomplexity_dotProduct_add`,
   `MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add`):**
   Deriving `(1, (1 / 2) ^ (n / 2))`-corruption of `x ⬝ᵥ y` on both `true` and `false` from
   Lindsey's lemma (`BitString.sq_sum_signVal_dotProduct_le`) yields
   `n ≤ 72 * (m + 1) * (c + 1) + 9` and `MA_{1/3}(IP_n), coMA_{1/3}(IP_n) = Ω(√n)`.

## Aaronson–Wigderson `O(√n log n)` `MA₁` upper bounds

Packing `n ≤ a * b` bits into an `a × b` grid and defining univariate polynomials
`P_j(t) = ∑_{i < a} X_{i,j} t^i` and `Q_j(t) = ∑_{i < a} Y_{i,j} t^{a - 1 - i}` over `ZMod p`
for a prime `p > max (n + 1) (6 * a)` (obtained by Bertrand's postulate), the coefficient of
`t^{a - 1}` in `H(t) = ∑_{j < b} P_j(t) Q_j(t)` equals the exact integer overlap
`#{k | x k = true ∧ y k = true} < p`. Merlin sends the `2 * a - 1` coefficients of `H`
(`(2 * a - 1) * ⌈log₂ p⌉` bits); Alice and Bob verify `H(r) = ∑_j P_j(r) Q_j(r)` at a public
random `r ∈ ZMod p` in `b * ⌈log₂ p⌉ + 1` bits, with perfect completeness `1` and soundness
`≤ (2 * a - 2) / p ≤ 1 / 3` via `Cslib.Code.card_filter_eval_eq_eval_le`
[Aaronson and Wigderson][AaronsonWigderson2009].

This single parametric construction (`awInnerCountMA`) yields:
* Parametric tradeoffs `proofBits = O(a log n)`, `commCost = O(b log n)` for any `n ≤ a * b`
  (`MAProtocol.disjointness_upper_bound_tradeoff`, `MAProtocol.dotProduct_upper_bound_tradeoff`).
* Balanced `a = b = Nat.sqrt n + 1` upper bounds
  `MA₁_{1/3}(DISJ_n), MA₁_{1/3}(IP_n) ≤ 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1`
  (`MAProtocol.ecomplexityOneSided_disjointness_le`,
  `MAProtocol.ecomplexityOneSided_dotProduct_le`).

## Unconditional communication-class separations

Combining these upper and lower bounds with
`CslibFrontier.Computability.Communication.Disjointness`,
`CslibFrontier.Computability.Communication.Nondeterministic.Functions`, and
`CslibFrontier.Computability.Communication.RandomizedEquality` proves:
* **Four-way strict separation on `disjointness`** (`exists_mul_fourWay_disjointness_separation`):
  for every `C : ℕ` and all sufficiently large `n`,
  - `C * coMA_{1/3}(DISJ_n) < MA_{1/3}(DISJ_n)` (`O(log n)` vs. `Ω(√n)`:
    `coNP^{cc}, coMA^{cc} ≪ MA^{cc}`),
  - `C * MA_{1/3}(DISJ_n) < R^{pub}_{1/3}(DISJ_n)` (`O(√n log n)` vs. `Ω(n)`: `MA^{cc} ≪ R^{pub}`),
  - `C * MA_{1/3}(DISJ_n) < N¹(DISJ_n)` (`O(√n log n)` vs. `n`: `MA^{cc} ≪ NP^{cc}`).
* **Quadratic separation on `dotProduct`** (`exists_mul_ma_lt_nondeterministic_dotProduct`):
  `MA_{1/3}(IP_n) = O(√n log n)` vs. `N¹(IP_n) ≥ n - 1` and `N⁰(IP_n) ≥ n`.
* **Exponential `MA^{cc} ≪ NP^{cc}` separation on `equality`**
  (`MAProtocol.ecomplexity_equality_le`):
  `MA_{1/3}(EQ_n) ≤ 2` vs. `N¹(EQ_n) = n`.

## Main definitions

* `Cslib.Communication.MAProtocol`, `Cslib.Communication.MAProtocol.commCost`,
  `Cslib.Communication.MAProtocol.totalCost`, `Cslib.Communication.MAProtocol.acceptProb`:
  Merlin–Arthur communication protocols, costs, and witness acceptance probabilities.
* `Cslib.Communication.MAProtocol.Solves`, `Cslib.Communication.MAProtocol.SolvesOneSided`:
  two-sided-error and perfect-completeness `MA` correctness predicates.
* `Cslib.Communication.MAProtocol.ecomplexity`,
  `Cslib.Communication.MAProtocol.ecomplexityOneSided`,
  `Cslib.Communication.MAProtocol.coEcomplexity`: `MA`, `MA₁`, and `coMA` communication
  complexities.
* `Cslib.Communication.MAProtocol.comap`, `Cslib.Communication.MAProtocol.amplify`,
  `Cslib.Communication.MAProtocol.ofPublicCoin`: input pullback, Arthur amplification, and
  public-coin embedding.

## Main results

* `Cslib.Communication.Corrupted.ma_lower_bound`,
  `Cslib.Communication.Corrupted.ma_amplified_lower_bound`: Klauck's general corruption lower bound
  for `MA` protocols.
* `Cslib.Communication.MAProtocol.disjointness_tradeoff`,
  `Cslib.Communication.MAProtocol.le_mul_sq_ecomplexity_disjointness_add`: Klauck's
  `m · c = Ω(n)` and `MA_{1/3}(DISJ_n) = Ω(√n)` lower bounds.
* `Cslib.Communication.MAProtocol.dotProduct_tradeoff`,
  `Cslib.Communication.MAProtocol.le_mul_sq_ecomplexity_dotProduct_add`,
  `Cslib.Communication.MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add`: `m · c = Ω(n)` and
  `MA_{1/3}(IP_n), coMA_{1/3}(IP_n) = Ω(√n)` lower bounds.
* `Cslib.Communication.MAProtocol.disjointness_upper_bound_tradeoff`,
  `Cslib.Communication.MAProtocol.ecomplexityOneSided_disjointness_le`,
  `Cslib.Communication.MAProtocol.dotProduct_upper_bound_tradeoff`,
  `Cslib.Communication.MAProtocol.ecomplexityOneSided_dotProduct_le`: Aaronson–Wigderson
  `O(√n log n)` `MA₁` upper bounds and tradeoffs.
* `Cslib.Communication.exists_mul_fourWay_disjointness_separation`,
  `Cslib.Communication.exists_mul_ma_lt_nondeterministic_dotProduct`: unconditional communication
  complexity separations.

## References

* [L. Babai, P. Frankl and J. Simon, *Complexity Classes in Communication Complexity Theory*]
  [BabaiFranklSimon1986]
* [H. Klauck, *Rectangle Size Bounds and Threshold Covers in Communication Complexity*][Klauck2003]
* [S. Aaronson and A. Wigderson, *Algebrization: A New Barrier in Complexity Theory*]
  [AaronsonWigderson2009]
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
-/

public section

namespace Cslib.Communication

open Finset Probability Polynomial
open scoped ENNReal

/-! ### Section 1: Merlin–Arthur communication protocols -/

/-- A two-party **Merlin–Arthur (`MA`) communication protocol** for inputs `X × Y`: Merlin sends a
`proofBits`-bit witness `w : BitString proofBits`, and Alice and Bob run the public-coin protocol
`verifier w : PublicCoin X Y Bool`. -/
structure MAProtocol (X Y : Type*) where
  /-- Number of bits in Merlin's proof string. -/
  proofBits : ℕ
  /-- Arthur's public-coin verification protocol for each candidate proof `w`. -/
  verifier : BitString proofBits → PublicCoin X Y Bool

namespace MAProtocol

variable {X Y X' Y' : Type*}

/-- Worst-case communication cost of Arthur's verifier across all candidate proofs. -/
@[expose] noncomputable def commCost (M : MAProtocol X Y) : ℕ∞ :=
  ⨆ w : BitString M.proofBits, (M.verifier w).depth

/-- Total Merlin–Arthur communication cost: Merlin's proof length plus Arthur's communication. -/
@[expose] noncomputable def totalCost (M : MAProtocol X Y) : ℕ∞ :=
  (M.proofBits : ℕ∞) + M.commCost

/-- Acceptance probability of `(x, y)` on candidate proof `w`. -/
@[expose] noncomputable def acceptProb (M : MAProtocol X Y) (w : BitString M.proofBits)
    (x : X) (y : Y) : ℝ :=
  ((M.verifier w).toOuterMeasure {p | p.run x y = true}).toReal

/-- `M` solves `f : X → Y → Bool` with two-sided Merlin–Arthur error `ε`: every `1`-input has a
proof accepted with probability at least `1 - ε`, and every `0`-input has every proof accepted with
probability at most `ε`. -/
@[expose] def Solves (M : MAProtocol X Y) (ε : ℝ) (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → ∃ w, 1 - ε ≤ M.acceptProb w x y) ∧
  (∀ x y, f x y = false → ∀ w, M.acceptProb w x y ≤ ε)

/-- `M` solves `f : X → Y → Bool` with one-sided error `ε` (perfect completeness `1` on `1`-inputs
and soundness error at most `ε` on `0`-inputs). -/
@[expose] def SolvesOneSided (M : MAProtocol X Y) (ε : ℝ) (f : X → Y → Bool) : Prop :=
  (∀ x y, f x y = true → ∃ w, M.acceptProb w x y = 1) ∧
  (∀ x y, f x y = false → ∀ w, M.acceptProb w x y ≤ ε)

/-- The bounded-error Merlin–Arthur communication complexity `MA_ε(f)`: least total cost
`proofBits + commCost` over all `MA` protocols solving `f` with error `ε`. -/
@[expose] noncomputable def ecomplexity (ε : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  ⨅ M : {M : MAProtocol X Y // M.Solves ε f}, M.val.totalCost

/-- The one-sided-error (perfect-completeness) Merlin–Arthur communication complexity `MA₁_ε(f)`. -/
@[expose] noncomputable def ecomplexityOneSided (ε : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  ⨅ M : {M : MAProtocol X Y // M.SolvesOneSided ε f}, M.val.totalCost

/-- The co-Merlin–Arthur communication complexity `coMA_ε(f) := MA_ε(!f)`. -/
@[expose] noncomputable def coEcomplexity (ε : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  ecomplexity ε (fun x y => !f x y)

theorem commCost_le_iff {M : MAProtocol X Y} {c : ℕ∞} :
    M.commCost ≤ c ↔ ∀ w, (M.verifier w).depth ≤ c :=
  iSup_le_iff

theorem depth_verifier_le_commCost (M : MAProtocol X Y) (w : BitString M.proofBits) :
    (M.verifier w).depth ≤ M.commCost :=
  le_iSup (fun w => (M.verifier w).depth) w

theorem acceptProb_nonneg (M : MAProtocol X Y) (w : BitString M.proofBits) (x : X) (y : Y) :
    0 ≤ M.acceptProb w x y :=
  ENNReal.toReal_nonneg

theorem acceptProb_le_one (M : MAProtocol X Y) (w : BitString M.proofBits) (x : X) (y : Y) :
    M.acceptProb w x y ≤ 1 := by
  rw [acceptProb, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)

private theorem acceptProb_eq_one_sub_errorProb_true (M : MAProtocol X Y)
    (w : BitString M.proofBits) (x : X) (y : Y) :
    M.acceptProb w x y =
      1 - PublicCoin.errorProb (M.verifier w) (fun _ _ z => true = z) x y := by
  have hcompl : ({p : Protocol X Y Bool | ¬true = p.run x y}) =
      ({p : Protocol X Y Bool | p.run x y = true})ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [eq_comm]
  have hsum := PMF.toOuterMeasure_toReal_add_compl (M.verifier w)
    {p : Protocol X Y Bool | p.run x y = true}
  rw [acceptProb, PublicCoin.errorProb, PMF.errorProb, hcompl]
  linarith

private theorem acceptProb_eq_errorProb_false (M : MAProtocol X Y) (w : BitString M.proofBits)
    (x : X) (y : Y) :
    M.acceptProb w x y = PublicCoin.errorProb (M.verifier w) (fun _ _ z => false = z) x y := by
  rw [acceptProb, PublicCoin.errorProb, PMF.errorProb]
  congr 2
  ext p
  cases p.run x y <;> simp

theorem SolvesOneSided.toSolves {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (hε : 0 ≤ ε) (h : M.SolvesOneSided ε f) : M.Solves ε f :=
  ⟨fun x y hxy => let ⟨w, hw⟩ := h.1 x y hxy; ⟨w, by linarith⟩, h.2⟩

theorem Solves.mono {M : MAProtocol X Y} {ε ε' : ℝ} {f : X → Y → Bool}
    (h : M.Solves ε f) (hε : ε ≤ ε') : M.Solves ε' f :=
  ⟨fun x y hxy => let ⟨w, hw⟩ := h.1 x y hxy; ⟨w, by linarith⟩,
   fun x y hxy w => (h.2 x y hxy w).trans hε⟩

theorem ecomplexity_le_totalCost {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (h : M.Solves ε f) : ecomplexity ε f ≤ M.totalCost :=
  ENat.iInf_subtype_le h

theorem ecomplexityOneSided_le_totalCost {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (h : M.SolvesOneSided ε f) : ecomplexityOneSided ε f ≤ M.totalCost :=
  ENat.iInf_subtype_le h

theorem le_ecomplexity_iff {ε : ℝ} {f : X → Y → Bool} {k : ℕ∞} :
    k ≤ ecomplexity ε f ↔ ∀ M : MAProtocol X Y, M.Solves ε f → k ≤ M.totalCost :=
  ENat.le_iInf_subtype_iff

theorem ecomplexity_le_ecomplexityOneSided {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Bool) :
    ecomplexity ε f ≤ ecomplexityOneSided ε f :=
  ENat.le_iInf_subtype_iff.mpr fun _ h => ecomplexity_le_totalCost (h.toSolves hε)

theorem ecomplexity_anti {ε ε' : ℝ} {f : X → Y → Bool} (hε : ε ≤ ε') :
    ecomplexity ε' f ≤ ecomplexity ε f :=
  le_ecomplexity_iff.mpr fun _ h => ecomplexity_le_totalCost (h.mono hε)

/-- Precompose Alice's input with `φ` and Bob's input with `ψ`. -/
@[expose] noncomputable def comap (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y) :
    MAProtocol X' Y' where
  proofBits := M.proofBits
  verifier w := (M.verifier w).map (Protocol.comap φ ψ)

@[simp] theorem proofBits_comap (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y) :
    (M.comap φ ψ).proofBits = M.proofBits := rfl

theorem commCost_comap_le (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y) :
    (M.comap φ ψ).commCost ≤ M.commCost := by
  refine commCost_le_iff.mpr fun w => ?_
  have hle : PublicCoin.depth ((M.verifier w).map (Protocol.comap φ ψ)) ≤
      PublicCoin.depth (M.verifier w) := by
    refine PublicCoin.depth_le_iff.mpr fun p hp => ?_
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨q, hq, rfl⟩
    rw [Protocol.depth_comap]
    exact PublicCoin.depth_le_depth hq
  exact hle.trans (M.depth_verifier_le_commCost w)

theorem totalCost_comap_le (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y) :
    (M.comap φ ψ).totalCost ≤ M.totalCost :=
  add_le_add le_rfl (commCost_comap_le φ ψ M)

@[simp] theorem acceptProb_comap (φ : X' → X) (ψ : Y' → Y) (M : MAProtocol X Y)
    (w : BitString M.proofBits) (x : X') (y : Y') :
    (M.comap φ ψ).acceptProb w x y = M.acceptProb w (φ x) (ψ y) := by
  dsimp only [acceptProb, comap]
  rw [PMF.toOuterMeasure_map_apply]
  congr 2
  ext p
  simp [Protocol.run_comap]

theorem Solves.comap {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (h : M.Solves ε f) (φ : X' → X) (ψ : Y' → Y) :
    (M.comap φ ψ).Solves ε (fun x y => f (φ x) (ψ y)) := by
  refine ⟨fun x y hxy => ?_, fun x y hxy w => ?_⟩
  · obtain ⟨w, hw⟩ := h.1 (φ x) (ψ y) hxy
    exact ⟨w, (acceptProb_comap φ ψ M w x y).symm ▸ hw⟩
  · exact (acceptProb_comap φ ψ M w x y).trans_le (h.2 (φ x) (ψ y) hxy w)

theorem ecomplexity_comap_le (ε : ℝ) (f : X → Y → Bool) (φ : X' → X) (ψ : Y' → Y) :
    ecomplexity ε (fun x y => f (φ x) (ψ y)) ≤ ecomplexity ε f :=
  le_ecomplexity_iff.mpr fun M hM =>
    (ecomplexity_le_totalCost (hM.comap φ ψ)).trans (M.totalCost_comap_le φ ψ)

/-- **Arthur majority amplification**: replace each verifier `M.verifier w` by the strict majority
of `2 * r` independent runs (`PublicCoin.amplify`), keeping Merlin's proof length unchanged. -/
@[expose] noncomputable def amplify (M : MAProtocol X Y) (r : ℕ) : MAProtocol X Y where
  proofBits := M.proofBits
  verifier w := PublicCoin.amplify (M.verifier w) r

@[simp] theorem proofBits_amplify (M : MAProtocol X Y) (r : ℕ) :
    (M.amplify r).proofBits = M.proofBits := rfl

theorem commCost_amplify_le {M : MAProtocol X Y} {c : ℕ} (hM : M.commCost ≤ c) (r : ℕ) :
    (M.amplify r).commCost ≤ 2 * r * c :=
  commCost_le_iff.mpr fun w =>
    PublicCoin.depth_amplify_le ((M.depth_verifier_le_commCost w).trans hM) r

/-- Amplifying Arthur's verifier with `2 * r` independent runs reduces two-sided `MA` error
`ε ≤ 1 / 2` to `(4 * ε * (1 - ε)) ^ r`. -/
theorem Solves.amplify {M : MAProtocol X Y} {ε : ℝ} {f : X → Y → Bool}
    (hM : M.Solves ε f) (hε : ε ≤ 1 / 2) (r : ℕ) :
    (M.amplify r).Solves ((4 * ε * (1 - ε)) ^ r) f := by
  constructor
  · intro x y hxy
    obtain ⟨w, hw⟩ := hM.1 x y hxy
    refine ⟨w, ?_⟩
    have hsol : PublicCoin.Solves (M.verifier w) ε (fun _ _ b => true = b) {x} {y} := by
      intro x' hx' y' hy'
      rcases hx' with rfl; rcases hy' with rfl
      rw [acceptProb_eq_one_sub_errorProb_true] at hw
      linarith
    have hamp := (PublicCoin.Solves.amplify (f := fun _ _ => true) hsol hε r) x rfl y rfl
    rw [acceptProb_eq_one_sub_errorProb_true (M.amplify r) w x y]
    dsimp only [MAProtocol.amplify]
    linarith
  · intro x y hxy w
    have hsol : PublicCoin.Solves (M.verifier w) ε (fun _ _ b => false = b) {x} {y} := by
      intro x' hx' y' hy'
      rw [Set.mem_singleton_iff] at hx' hy'
      subst x'; subst y'
      rw [← acceptProb_eq_errorProb_false M w x y]
      exact hM.2 x y hxy w
    have hamp := (PublicCoin.Solves.amplify (f := fun _ _ => false) hsol hε r) x rfl y rfl
    rw [acceptProb_eq_errorProb_false (M.amplify r) w x y]
    exact hamp

/-- Embed any public-coin protocol as a zero-proof-bit `MAProtocol`. -/
@[expose] noncomputable def ofPublicCoin (μ : PublicCoin X Y Bool) : MAProtocol X Y where
  proofBits := 0
  verifier _ := μ

theorem ecomplexity_le_publicCoin (ε : ℝ) (f : X → Y → Bool) :
    ecomplexity ε f ≤ PublicCoin.ecomplexityFun ε f := by
  refine PublicCoin.le_ecomplexity_iff.mpr fun μ hμ => ?_
  have hsol : (ofPublicCoin μ).Solves ε f := by
    constructor
    · intro x y hxy
      refine ⟨Fin.elim0, ?_⟩
      have h := hμ x trivial y trivial
      rw [acceptProb_eq_one_sub_errorProb_true (ofPublicCoin μ) Fin.elim0 x y]
      have heq : PublicCoin.errorProb μ (fun _ _ z => true = z) x y =
          PublicCoin.errorProb μ (fun x y z => f x y = z) x y := by
        simp [PublicCoin.errorProb, PMF.errorProb, hxy]
      dsimp only [ofPublicCoin]
      rw [heq]
      linarith
    · intro x y hxy _
      have h := hμ x trivial y trivial
      rw [acceptProb_eq_errorProb_false (ofPublicCoin μ) _ x y]
      have heq : PublicCoin.errorProb μ (fun _ _ z => false = z) x y =
          PublicCoin.errorProb μ (fun x y z => f x y = z) x y := by
        simp [PublicCoin.errorProb, PMF.errorProb, hxy]
      dsimp only [ofPublicCoin]
      rw [heq]
      exact h
  have hcost : (ofPublicCoin μ).totalCost ≤ μ.depth := by
    simp only [totalCost, ofPublicCoin, Nat.cast_zero, zero_add]
    exact commCost_le_iff.mpr fun _ => le_rfl
  exact (ecomplexity_le_totalCost hsol).trans hcost

/-- Any nondeterministic `1`-cover by `2 ^ k` rectangles yields a one-sided-error `MA` protocol
with `k` proof bits and `2` communication bits (`MA₁_ε(f) ≤ N¹(f) + 2`). -/
theorem ecomplexityOneSided_le_nondeterministic_add_two {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Bool) :
    ecomplexityOneSided ε f ≤ Nondeterministic.ecomplexityFun true f Set.univ Set.univ + 2 := by
  classical
  cases hN : Nondeterministic.ecomplexityFun true f Set.univ Set.univ using ENat.recTopCoe with
  | top => simp
  | coe k =>
      obtain ⟨cov, hcov_raw⟩ := Nondeterministic.ecomplexityFun_le_iff.mp hN.le
      have hcov_spec := Nondeterministic.isCover_fun_iff.mp hcov_raw
      let proto (w : BitString k) : Protocol X Y Bool :=
        .alice (fun x => decide (x ∈ (cov w).1)) (.output false)
          (.bob (fun y => decide (y ∈ (cov w).2)) (.output false) (.output true))
      let M : MAProtocol X Y := ⟨k, fun w => PMF.pure (proto w)⟩
      have hrun (w : BitString k) (x : X) (y : Y) :
          (proto w).run x y = decide (x ∈ (cov w).1 ∧ y ∈ (cov w).2) := by
        simp only [proto, Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
        by_cases hx : x ∈ (cov w).1 <;> by_cases hy : y ∈ (cov w).2 <;> simp [hx, hy]
      have hsol : M.SolvesOneSided ε f := by
        constructor
        · intro x y hxy
          obtain ⟨w, hx, hy⟩ := hcov_spec.2 x trivial y trivial hxy
          refine ⟨w, ?_⟩
          dsimp only [acceptProb, M]
          rw [PMF.toOuterMeasure_pure_apply]
          have hmem : proto w ∈ {p : Protocol X Y Bool | p.run x y = true} := by
            simp [hrun, hx, hy]
          simp [hmem]
        · intro x y hxy w
          dsimp only [M] at w
          have hnot : ¬(x ∈ (cov w).1 ∧ y ∈ (cov w).2) := by
            rintro ⟨hx, hy⟩
            exact Bool.noConfusion ((hcov_spec.1 w x trivial hx y trivial hy).symm.trans hxy)
          dsimp only [acceptProb, M]
          rw [PMF.toOuterMeasure_pure_apply]
          have hnmem : proto w ∉ {p : Protocol X Y Bool | p.run x y = true} := by
            simp [hrun, hnot]
          simp [hnmem, hε]
      have hdepth (w : BitString k) : (proto w).depth ≤ 2 := by
        simp [proto]
      have hcost : M.totalCost ≤ (k : ℕ∞) + 2 := by
        refine add_le_add le_rfl (commCost_le_iff.mpr fun w => ?_)
        simp only [M, PublicCoin.depth_pure]
        exact Nat.cast_le.mpr (hdepth w)
      exact (ecomplexityOneSided_le_totalCost hsol).trans hcost

theorem ecomplexity_le_nondeterministic_add_two {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Bool) :
    ecomplexity ε f ≤ Nondeterministic.ecomplexityFun true f Set.univ Set.univ + 2 :=
  (ecomplexity_le_ecomplexityOneSided hε f).trans
    (ecomplexityOneSided_le_nondeterministic_add_two hε f)

end MAProtocol

/-! ### Section 2: Klauck's general `Corrupted` → `MA` lower bound -/

section CorruptionMA

private theorem ennreal_tsum_finset_sum {α β : Type*}
    (s : Finset β) (f : α → β → ℝ≥0∞) :
    (∑' a : α, ∑ b ∈ s, f a b) = ∑ b ∈ s, ∑' a : α, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      rw [tsum_add, ih]

variable {X Y : Type*}

/-- Deterministic `ENNReal` corruption inequality for a single protocol `p` of depth at most `c`. -/
private theorem Corrupted.protocol_le_ennreal [Fintype X] [Fintype Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α)
    {p : Protocol X Y Bool} {c : ℕ} (hdepth : p.depth ≤ c)
    (S : Finset (X × Y)) (hS : ∀ q ∈ S, f q.fst q.snd = true) :
    ENNReal.ofReal α * (∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0) ≤
      (∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0) +
      ENNReal.ofReal ((2 : ℝ) ^ c * δ) := by
  classical
  have hδ : 0 ≤ δ := hcorr.nonneg
  set w : X → Y → ℝ := fun x y =>
    α * (if f x y = true then (ν (x, y)).toReal else 0) -
      (if f x y = true then 0 else (ν (x, y)).toReal)
  have hsum := p.sum_filter_run_le_mul true w (K := δ) fun i _ => by
    have := hcorr {x | x ∈ p.leafAlice i} {y | y ∈ p.leafBob i}
    simp only [w, sum_sub_distrib, ← mul_sum]
    linarith
  have hleaves : (#{i | p.leafOutput i = true} : ℝ) * δ ≤ (2 : ℝ) ^ c * δ := by
    have hleaf : p.leafCount ≤ 2 ^ c :=
      p.leafCount_le_two_pow_depth.trans (Nat.pow_le_pow_right two_pos hdepth)
    have hcnt : (#{i | p.leafOutput i = true} : ℝ) ≤ (2 : ℝ) ^ c := by
      have h1 : #{i | p.leafOutput i = true} ≤ 2 ^ c :=
        (card_le_univ _).trans (by simpa using hleaf)
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hcnt hδ
  have hS_le :
      ∑ q ∈ S, (if p.run q.1 q.2 = true then (ν q).toReal else 0) ≤
      ∑ q : X × Y, (if p.run q.1 q.2 = true ∧ f q.1 q.2 = true then (ν q).toReal else 0) := by
    have h1 :
        ∑ q ∈ S, (if p.run q.1 q.2 = true then (ν q).toReal else 0) =
        ∑ q ∈ S, (if p.run q.1 q.2 = true ∧ f q.1 q.2 = true then (ν q).toReal else 0) :=
      sum_congr rfl fun q hq => by simp only [hS q hq, and_true]
    rw [h1]
    refine Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) fun q _ _ => ?_
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hreal :
      α * (∑ q ∈ S, if p.run q.1 q.2 = true then (ν q).toReal else 0) ≤
        (∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then (ν q).toReal else 0) +
        (2 : ℝ) ^ c * δ := by
    have hw_eq : ∑ q : X × Y with p.run q.1 q.2 = true, w q.1 q.2 =
        α * (∑ q : X × Y, if p.run q.1 q.2 = true ∧ f q.1 q.2 = true then (ν q).toReal else 0) -
        (∑ q : X × Y,
          if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then (ν q).toReal else 0) := by
      rw [sum_filter, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      simp only [w]
      cases hfq : f q.1 q.2 <;> by_cases hpr : p.run q.1 q.2 = true <;> simp [hpr]
    have hα_mono := mul_le_mul_of_nonneg_left hS_le hα
    linarith
  have hof := ENNReal.ofReal_le_ofReal hreal
  have hnn1 : ∀ q ∈ S, 0 ≤ if p.run q.1 q.2 = true then (ν q).toReal else 0 := fun q _ => by
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  have hnn2 : ∀ q ∈ (univ : Finset (X × Y)),
      0 ≤ if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then (ν q).toReal else 0 := fun q _ => by
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  rw [ENNReal.ofReal_mul hα, ENNReal.ofReal_sum_of_nonneg hnn1,
    ENNReal.ofReal_add (sum_nonneg hnn2) (by positivity),
    ENNReal.ofReal_sum_of_nonneg hnn2] at hof
  have hconv1 : (∑ q ∈ S, ENNReal.ofReal (if p.run q.1 q.2 = true then (ν q).toReal else 0)) =
      ∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0 :=
    sum_congr rfl fun q _ => by
      by_cases h : p.run q.1 q.2 = true <;> simp [h, ENNReal.ofReal_toReal (PMF.apply_ne_top ν q)]
  have hconv2 : (∑ q : X × Y,
        ENNReal.ofReal (if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then (ν q).toReal else 0)) =
      ∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0 :=
    sum_congr rfl fun q _ => by
      by_cases h : f q.1 q.2 = false ∧ p.run q.1 q.2 = true <;>
        simp [h, ENNReal.ofReal_toReal (PMF.apply_ne_top ν q)]
  rwa [hconv1, hconv2] at hof

/-- Averaging `Corrupted` over an arbitrary (possibly infinite-support) public-coin protocol `μ`
of depth at most `c`: for every subset `S ⊆ f⁻¹(true)`,
`α * ∑_{q ∈ S} ν(q) · Pr[p(q) = 1] ≤ ∑_{f(q) = 0} ν(q) · Pr[p(q) = 1] + 2 ^ c · δ`. -/
theorem Corrupted.publicCoin_le [Fintype X] [Fintype Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α)
    {μ : PublicCoin X Y Bool} {c : ℕ} (hμ : μ.depth ≤ c)
    (S : Finset (X × Y)) (hS : ∀ q ∈ S, f q.fst q.snd = true) :
    α * (∑ q ∈ S, (ν q).toReal * (μ.toOuterMeasure {p | p.run q.fst q.snd = true}).toReal) ≤
      (∑ q : X × Y, if f q.fst q.snd = false then
        (ν q).toReal * (μ.toOuterMeasure {p | p.run q.fst q.snd = true}).toReal else 0) +
      (2 : ℝ) ^ c * δ := by
  classical
  have hδ : 0 ≤ δ := hcorr.nonneg
  have htsum :
      ∑' p : Protocol X Y Bool,
        μ p * (ENNReal.ofReal α * ∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0) ≤
      ∑' p : Protocol X Y Bool,
        μ p * ((∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0) +
          ENNReal.ofReal ((2 : ℝ) ^ c * δ)) := by
    refine tsum_le_tsum fun p => ?_
    by_cases hp : p ∈ μ.support
    · have hdepth : p.depth ≤ c := Nat.cast_le.mp ((PublicCoin.depth_le_iff.mp hμ) p hp)
      exact mul_le_mul_right (hcorr.protocol_le_ennreal hα hdepth S hS) (μ p)
    · have h0 : μ p = 0 := by simpa [PMF.mem_support_iff] using hp
      simp [h0]
  have hmeas_eq (q : X × Y) :
      (∑' p : Protocol X Y Bool, μ p * if p.run q.1 q.2 = true then ν q else 0) =
        ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    by_cases h : p.run q.1 q.2 = true <;> simp [h, mul_comm]
  have hlhs :
      (∑' p : Protocol X Y Bool,
        μ p * (ENNReal.ofReal α * ∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0)) =
      ENNReal.ofReal α * ∑ q ∈ S, ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} := by
    have hre : ∀ p : Protocol X Y Bool,
        μ p * (ENNReal.ofReal α * ∑ q ∈ S, if p.run q.1 q.2 = true then ν q else 0) =
        ENNReal.ofReal α * ∑ q ∈ S, μ p * if p.run q.1 q.2 = true then ν q else 0 := fun p => by
      rw [← mul_assoc, mul_comm (μ p), mul_assoc, mul_sum]
    simp_rw [hre, ENNReal.tsum_mul_left]
    congr 1
    rw [ennreal_tsum_finset_sum]
    exact sum_congr rfl fun q _ => hmeas_eq q
  have hrhs :
      (∑' p : Protocol X Y Bool,
        μ p * ((∑ q : X × Y, if f q.1 q.2 = false ∧ p.run q.1 q.2 = true then ν q else 0) +
          ENNReal.ofReal ((2 : ℝ) ^ c * δ))) =
      (∑ q : X × Y, if f q.1 q.2 = false then
        ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} else 0) +
      ENNReal.ofReal ((2 : ℝ) ^ c * δ) := by
    simp_rw [mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    congr 1
    simp_rw [mul_sum]
    rw [ennreal_tsum_finset_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hfq : f q.1 q.2 = false
    · simp only [hfq, true_and, ite_true]
      exact hmeas_eq q
    · simp [hfq]
  rw [hlhs, hrhs] at htsum
  have hne_term (q : X × Y) :
      (if f q.1 q.2 = false then ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} else 0) ≠ ⊤ := by
    split_ifs
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top ν q) (PMF.toOuterMeasure_ne_top μ _)
    · exact ENNReal.zero_ne_top
  have hreal_final := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun q _ => hne_term q, ENNReal.ofReal_ne_top⟩)
    htsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα,
    ENNReal.toReal_sum fun q _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top ν q) (PMF.toOuterMeasure_ne_top μ _),
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr fun q _ => hne_term q) ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum fun q _ => hne_term q,
    ENNReal.toReal_ofReal (by positivity)] at hreal_final
  have hterm1 : (∑ q ∈ S, (ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal) =
      ∑ q ∈ S, (ν q).toReal * (μ.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal :=
    sum_congr rfl fun q _ => ENNReal.toReal_mul
  have hterm2 :
      (∑ q : X × Y,
        (if f q.1 q.2 = false then
          ν q * μ.toOuterMeasure {p | p.run q.1 q.2 = true} else 0).toReal) =
      ∑ q : X × Y, if f q.1 q.2 = false then
        (ν q).toReal * (μ.toOuterMeasure {p | p.run q.1 q.2 = true}).toReal else 0 :=
    sum_congr rfl fun q _ => by split_ifs <;> simp [ENNReal.toReal_mul]
  rwa [hterm1, hterm2] at hreal_final

/-- **Klauck's corruption lower bound for `MA` protocols** [Klauck][Klauck2003]: if `f`
is `(α, δ)`-corrupted on `true` under `ν` (`0 ≤ α`), then any `MAProtocol` solving `f` with error
`η`, proof length `m = M.proofBits`, and communication cost `≤ c` satisfies
`α * (1 - η) * ν(f⁻¹(true)) ≤ 2 ^ m * η * ν(f⁻¹(false)) + 2 ^ (m + c) * δ`. -/
theorem Corrupted.ma_lower_bound [Finite X] [Finite Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ η : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α)
    {M : MAProtocol X Y} {c : ℕ} (hsol : M.Solves η f) (hM : M.commCost ≤ c) :
    α * (1 - η) * (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal ≤
      (2 : ℝ) ^ M.proofBits * η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal +
      (2 : ℝ) ^ (M.proofBits + c) * δ := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  -- Assign every `1`-input a witness accepted with probability at least `1 - η`.
  have hchoose : ∀ q : {q : X × Y // f q.1 q.2 = true},
      ∃ w : BitString M.proofBits, 1 - η ≤ M.acceptProb w q.val.1 q.val.2 :=
    fun q => hsol.1 q.val.1 q.val.2 q.property
  choose wit hwit using hchoose
  let S (w : BitString M.proofBits) : Finset (X × Y) :=
    univ.filter fun q => ∃ hq : f q.1 q.2 = true, wit ⟨q, hq⟩ = w
  -- For each witness `w`, apply `Corrupted.publicCoin_le` to `S w` and `M.verifier w`.
  have hper_w (w : BitString M.proofBits) :
      α * (1 - η) * (∑ q ∈ S w, (ν q).toReal) ≤
        η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal + (2 : ℝ) ^ c * δ := by
    have hS_true : ∀ q ∈ S w, f q.1 q.2 = true := fun q hq => (mem_filter.mp hq).2.1
    have hbase := hcorr.publicCoin_le hα ((M.depth_verifier_le_commCost w).trans hM)
      (S w) hS_true
    have hlhs_le :
        (1 - η) * (∑ q ∈ S w, (ν q).toReal) ≤
          ∑ q ∈ S w,
            (ν q).toReal * ((M.verifier w).toOuterMeasure {p | p.run q.1 q.2 = true}).toReal := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hft, hweq⟩ := (mem_filter.mp hq).2
      have hacc : 1 - η ≤ ((M.verifier w).toOuterMeasure {p | p.run q.1 q.2 = true}).toReal := by
        rw [← hweq]; exact hwit ⟨q, hft⟩
      rw [mul_comm (1 - η)]
      exact mul_le_mul_of_nonneg_left hacc ENNReal.toReal_nonneg
    have hrhs_le :
        (∑ q : X × Y, if f q.1 q.2 = false then
          (ν q).toReal * ((M.verifier w).toOuterMeasure {p | p.run q.1 q.2 = true}).toReal else 0) ≤
        η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, mul_sum]
      refine sum_le_sum fun q _ => ?_
      by_cases hfq : f q.1 q.2 = false
      · simp only [hfq, Set.mem_ofPred_eq, ite_true]
        rw [mul_comm η]
        exact mul_le_mul_of_nonneg_left (hsol.2 q.1 q.2 hfq w) ENNReal.toReal_nonneg
      · simp [hfq]
    have hmul := mul_le_mul_of_nonneg_left hlhs_le hα
    rw [mul_assoc]
    linarith
  -- Sum over all `2 ^ M.proofBits` witnesses `w : BitString M.proofBits`.
  have hsum_w := sum_le_sum (s := (univ : Finset (BitString M.proofBits))) fun w _ => hper_w w
  have hpart :
      ∑ w : BitString M.proofBits, ∑ q ∈ S w, (ν q).toReal =
        (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal]
    have hfib := sum_fiberwise_of_maps_to
      (s := univ.filter fun q : X × Y => f q.1 q.2 = true)
      (t := (univ : Finset (BitString M.proofBits)))
      (g := fun q => if hq : f q.1 q.2 = true then wit ⟨q, hq⟩ else fun _ => false)
      (f := fun q => (ν q).toReal)
      (fun _ _ => mem_univ _)
    have h1 :
        ∑ w : BitString M.proofBits, ∑ q ∈ S w, (ν q).toReal =
        ∑ q ∈ univ.filter (fun q : X × Y => f q.1 q.2 = true), (ν q).toReal := by
      rw [← hfib]
      refine sum_congr rfl fun w _ => sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [S, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hq, rfl⟩; exact ⟨hq, by simp [hq]⟩
      · rintro ⟨hq, hw⟩; exact ⟨hq, by simpa [hq] using hw⟩
    rw [h1, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : f q.1 q.2 = true <;> simp [hq]
  rw [← mul_sum, hpart, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_add, ← mul_assoc, ← mul_assoc, ← pow_add] at hsum_w
  exact hsum_w

/-- **Amplified Klauck corruption lower bound**: combining `MAProtocol.Solves.amplify` with
`Corrupted.ma_lower_bound` yields a free repetition parameter `r : ℕ` trading proof length against
verifier communication. -/
theorem Corrupted.ma_amplified_lower_bound [Finite X] [Finite Y]
    {ν : PMF (X × Y)} {f : X → Y → Bool} {α δ ε : ℝ}
    (hcorr : Corrupted ν f true α δ) (hα : 0 ≤ α) (hε : ε ≤ 1 / 2)
    {M : MAProtocol X Y} {c : ℕ} (hsol : M.Solves ε f) (hM : M.commCost ≤ c) (r : ℕ) :
    let η := (4 * ε * (1 - ε)) ^ r
    α * (1 - η) * (ν.toOuterMeasure {q | f q.1 q.2 = true}).toReal ≤
      (2 : ℝ) ^ M.proofBits * η * (ν.toOuterMeasure {q | f q.1 q.2 = false}).toReal +
      (2 : ℝ) ^ (M.proofBits + 2 * r * c) * δ := by
  have h := hcorr.ma_lower_bound hα (hsol.amplify hε r) (M.commCost_amplify_le hM r)
  simpa only [MAProtocol.proofBits_amplify] using h

end CorruptionMA

/-! ### Section 3: Klauck's `m · c = Ω(n)` and `Ω(√n)` lower bounds -/

section KlauckLowerBounds

/-- Arithmetic reduction for amplified `1 / 3`-error `MA` protocols: with `r = 6 * (m + k)`,
`(4 * (1 / 3) * (1 - 1 / 3)) ^ r = (8 / 9) ^ (6 * (m + k)) ≤ (1 / 2) ^ (m + k)`, so both the
amplified error and its `2 ^ m`-scaled union-bound product are at most `(1 / 2) ^ k`. -/
private theorem amplified_error_one_third_le (m k : ℕ) :
    (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ k ∧
    (2 : ℝ) ^ m * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ k := by
  have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k)) ≤ (1 / 2 : ℝ) ^ (m + k) := by
    rw [show (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) = 8 / 9 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2) _
  refine ⟨h89.trans ?_, ?_⟩
  · rw [pow_add]
    have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_left (by positivity) h1
  · calc (2 : ℝ) ^ m * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ (6 * (m + k))
        ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m + k) := mul_le_mul_of_nonneg_left h89 (by positivity)
      _ = (1 / 2 : ℝ) ^ k := by
          rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

/-- Convert a multiplicative `m · c` tradeoff `n ≤ A * (m + 1) * (c + 1) + B` (`A ≠ 0`) into an
`Ω(√n)` lower bound on `MAProtocol.ecomplexity ε f`. -/
private theorem le_mul_sq_ecomplexity_add_of_tradeoff {X Y : Type*} {f : X → Y → Bool}
    {ε : ℝ} {n A B : ℕ} (hA : A ≠ 0)
    (htrade : ∀ (M : MAProtocol X Y) (c : ℕ), M.Solves ε f → M.commCost ≤ c →
      n ≤ A * (M.proofBits + 1) * (c + 1) + B) :
    (n : ℕ∞) ≤ (A : ℕ∞) * (MAProtocol.ecomplexity ε f + 1) ^ 2 + (B : ℕ∞) := by
  cases h : MAProtocol.ecomplexity ε f using ENat.recTopCoe with
  | top => simp [Nat.cast_ne_zero.mpr hA]
  | coe t =>
      obtain ⟨M, hsol, hcost⟩ := ENat.iInf_subtype_le_natCast_iff.mp h.le
      have hc_le : M.commCost ≤ (t : ℕ∞) := le_add_self.trans hcost
      have hm_le : M.proofBits ≤ t := Nat.cast_le.mp (le_self_add.trans hcost)
      have htr := htrade M t hsol hc_le
      have hsq : (M.proofBits + 1) * (t + 1) ≤ (t + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right (t + 1) (by omega)
      have hfin : n ≤ A * (t + 1) ^ 2 + B := by
        calc n ≤ A * (M.proofBits + 1) * (t + 1) + B := htr
          _ = A * ((M.proofBits + 1) * (t + 1)) + B := by ring
          _ ≤ A * (t + 1) ^ 2 + B := Nat.add_le_add_right (Nat.mul_le_mul_left A hsq) B
      exact_mod_cast hfin

/-- **Klauck's `MA` tradeoff for Set Disjointness** [Klauck][Klauck2003]: every
`MAProtocol` solving `disjointness` on `n`-bit strings with error `1 / 3`, proof length
`m = M.proofBits`, and verifier communication cost `≤ c` satisfies
`n ≤ 40320 * (m + 1) * (c + 1) + 2400`. -/
theorem MAProtocol.disjointness_tradeoff {n c : ℕ}
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (disjointness : BitString n → BitString n → Bool))
    (hM : M.commCost ≤ c) :
    n ≤ 40320 * (M.proofBits + 1) * (c + 1) + 2400 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  set m₀ := (n - 1) / 2
  have hmn : 2 * m₀ + 1 ≤ n := by omega
  set U := Fin (2 * m₀ + 1)
  have hU : Fintype.card U = 2 * m₀ + 1 := Fintype.card_fin _
  set k := (m₀ + 1) / 48
  have hk : 48 * k ≤ m₀ + 1 := Nat.mul_div_le (m₀ + 1) 48
  -- Pull `M` back to `Finset U × Finset U` via the indicator embedding.
  let emb (s : Finset U) : BitString n := fun i => decide (i ∈ s.map (Fin.castLEEmb hmn))
  let M' : MAProtocol (Finset U) (Finset U) := M.comap emb emb
  have hsol' : M'.Solves (1 / 3) (fun x y : Finset U => decide (Disjoint x y)) := by
    have h := hsol.comap emb emb
    have hfun : (fun x y : Finset U => disjointness (emb x) (emb y)) =
        (fun x y : Finset U => decide (Disjoint x y)) :=
      funext₂ fun x y => disjointness_indicator (Fin.castLEEmb hmn) x y
    rwa [hfun] at h
  have hM' : M'.commCost ≤ c := (M.commCost_comap_le emb emb).trans hM
  -- Amplify Arthur's verifier by `r = 6 * (M.proofBits + 7)` so `2 ^ m * η ≤ 1 / 128`.
  set r := 6 * (M.proofBits + 7)
  have hbound :=
    (Disjointness.corrupted_hardDist hU hk).ma_amplified_lower_bound (by norm_num) (by norm_num)
      hsol' hM' r
  have hν_true : ((Disjointness.hardDist m₀ hU).toOuterMeasure
      {q | decide (Disjoint q.1 q.2) = true}).toReal = 1 / 2 :=
    Disjointness.hardDist_toOuterMeasure_disjoint hU
  have hν_false : ((Disjointness.hardDist m₀ hU).toOuterMeasure
      {q | decide (Disjoint q.1 q.2) = false}).toReal = 1 / 2 := by
    have hcompl : ({q : Finset U × Finset U | decide (Disjoint q.1 q.2) = false}) =
        ({q : Finset U × Finset U | decide (Disjoint q.1 q.2) = true})ᶜ := by
      ext q; simp
    have hsum := PMF.toOuterMeasure_toReal_add_compl (Disjointness.hardDist m₀ hU)
      {q | decide (Disjoint q.1 q.2) = true}
    rw [hcompl]; linarith
  dsimp only [M', proofBits_comap] at hbound
  rw [hν_true, hν_false] at hbound
  obtain ⟨hη_le, h2m_η⟩ := amplified_error_one_third_le M.proofBits 7
  have h128 : (1 / 2 : ℝ) ^ 7 = 1 / 128 := by norm_num
  rw [h128] at hη_le h2m_η
  set B := M.proofBits + 2 * r * c
  have h109 : (109 : ℝ) / 2304 ≤ (2 : ℝ) ^ B * (27 / 32 : ℝ) ^ k := by linarith
  have hnat : 109 * 32 ^ k ≤ 2304 * 2 ^ B * 27 ^ k := by
    have hreal : (109 : ℝ) * 32 ^ k ≤ 2304 * 2 ^ B * 27 ^ k := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h109
      linarith
    exact_mod_cast hreal
  have hk_le : k ≤ 5 * B + 24 :=
    (Disjointness.le_of_mul_pow_le (a := 109) (b := 2304) (d := 5) (by decide) hnat).trans
      (by omega)
  have hB_le : B ≤ 84 * (M.proofBits + 1) * (c + 1) := by
    have hr_eq : 2 * r = 12 * M.proofBits + 84 := by omega
    have hB_eq : B = M.proofBits + (12 * M.proofBits + 84) * c := by
      dsimp only [B]; rw [hr_eq]
    nlinarith
  have hn_le : n ≤ 96 * k + 94 := by omega
  nlinarith

/-- **Klauck's `MA_{1/3}(DISJ_n) = Ω(√n)` lower bound** [Klauck][Klauck2003]. -/
theorem MAProtocol.le_mul_sq_ecomplexity_disjointness_add (n : ℕ) :
    (n : ℕ∞) ≤
      40320 * (MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) + 1) ^ 2 + 2400 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc =>
    M.disjointness_tradeoff hsol hc

/-- **Uniform corruption of Inner Product mod 2** via Lindsey's lemma
(`BitString.sq_sum_signVal_dotProduct_le`): under the uniform distribution on
`BitString n × BitString n`, `x ⬝ᵥ y` is `(1, (1 / 2) ^ (n / 2))`-corrupted on both `true` and
`false`. -/
theorem corrupted_uniform_dotProduct (n : ℕ) (z : Bool) :
    Corrupted (PMF.uniformOfFintype (BitString n × BitString n))
      (fun x y : BitString n => x ⬝ᵥ y) z 1 ((1 / 2 : ℝ) ^ (n / 2)) := by
  intro A B
  have hcard_prod : (Fintype.card (BitString n × BitString n) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    rw [Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
      two_mul]
  have hmass (x y : BitString n) :
      ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal =
        1 / (2 : ℝ) ^ (2 * n) := by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_prod, one_div]
  have hdiff :
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then (1 : ℝ) else 0) -
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then (0 : ℝ) else 1) =
        BitString.signVal z * ∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y) := by
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    cases z <;> cases hxy : x ⬝ᵥ y <;> simp [BitString.signVal]
  have hlind := BitString.sq_sum_signVal_dotProduct_le A B
  have hA : (#A : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (card_le_univ A).trans_eq (by simp)
  have hB : (#B : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (card_le_univ B).trans_eq (by simp)
  have hsq : (∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y)) ^ 2 ≤ (2 : ℝ) ^ (3 * n) := by
    calc (∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y)) ^ 2
        ≤ (#A : ℝ) * #B * 2 ^ Fintype.card (Fin n) := hlind
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
          rw [Fintype.card_fin]
          gcongr
      _ = (2 : ℝ) ^ (3 * n) := by rw [← pow_add, ← pow_add]; ring_nf
  have hsum_eq1 :
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then
        ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal else 0) =
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then (1 : ℝ) else 0) / (2 : ℝ) ^ (2 * n) := by
    simp_rw [hmass, sum_div, one_div, div_eq_mul_inv]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> ring
  have hsum_eq0 :
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then 0 else
        ((PMF.uniformOfFintype (BitString n × BitString n)) (x, y)).toReal) =
      (∑ x ∈ A, ∑ y ∈ B, if x ⬝ᵥ y = z then (0 : ℝ) else 1) / (2 : ℝ) ^ (2 * n) := by
    simp_rw [hmass, sum_div, one_div, div_eq_mul_inv]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split_ifs <;> ring
  rw [one_mul, hsum_eq1, hsum_eq0, ← sub_le_iff_le_add', ← sub_div, hdiff]
  have hsign_sq : (BitString.signVal z) ^ 2 = 1 := by
    cases z <;> norm_num [BitString.signVal]
  have hdiv_sq :
      ((BitString.signVal z * ∑ x ∈ A, ∑ y ∈ B, BitString.signVal (x ⬝ᵥ y)) /
        (2 : ℝ) ^ (2 * n)) ^ 2 ≤ ((1 / 2 : ℝ) ^ (n / 2)) ^ 2 := by
    rw [div_pow, mul_pow, hsign_sq, one_mul, div_pow, one_pow,
      ← pow_mul (2 : ℝ) (2 * n) 2, div_pow, one_pow, ← pow_mul (2 : ℝ) (n / 2) 2]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow_le : (2 : ℝ) ^ (3 * n) * (2 : ℝ) ^ (n / 2 * 2) ≤ (2 : ℝ) ^ (2 * n * 2) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans hpow_le
  exact le_of_sq_le_sq hdiv_sq (by positivity)

/-- Helper: under the uniform distribution on `BitString n × BitString n` (`1 ≤ n`), both `true`
and `false` values of `x ⬝ᵥ y` have probability at least `1 / 4`. -/
private theorem quarter_le_uniform_dotProduct {n : ℕ} (hn : 1 ≤ n) (z : Bool) :
    (1 / 4 : ℝ) ≤
      ((PMF.uniformOfFintype (BitString n × BitString n)).toOuterMeasure
        {q | q.1 ⬝ᵥ q.2 = z}).toReal := by
  have hcard_prod : (Fintype.card (BitString n × BitString n) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    rw [Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
      two_mul]
  rw [PMF.toOuterMeasure_apply_toReal]
  have hpt : ∀ q : BitString n × BitString n,
      ((PMF.uniformOfFintype (BitString n × BitString n)) q).toReal = 1 / (2 : ℝ) ^ (2 * n) :=
    fun _ => by rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      hcard_prod, one_div]
  refine le_trans ?_ (le_of_eq (by
    have hconst :
        (#{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = z} : ℝ) / (2 : ℝ) ^ (2 * n) =
        ∑ q ∈ univ.filter (fun q : BitString n × BitString n => q.1 ⬝ᵥ q.2 = z),
          (1 / (2 : ℝ) ^ (2 * n)) := by
      rw [sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv]
    refine hconst.trans ?_
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rw [hpt q]
    by_cases h : q.1 ⬝ᵥ q.2 = z <;> simp [h]))
  rw [div_le_div_iff₀ (by norm_num) (by positivity), one_mul]
  have htrue : 2 * #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = true} + 2 ^ n =
      2 ^ n * 2 ^ n := by
    simpa using BitString.two_mul_card_dotProduct_eq_true_add_two_pow (ι := Fin n)
  have hall : #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = true} +
      #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = false} = 2 ^ n * 2 ^ n := by
    simpa [Fintype.card_fun, BitString] using card_filter_add_card_filter_not (s := univ)
      fun q : BitString n × BitString n => q.1 ⬝ᵥ q.2 = true
  have h2n : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have hnat : 2 ^ n * 2 ^ n ≤ #{q : BitString n × BitString n | q.1 ⬝ᵥ q.2 = z} * 4 := by
    cases z
    · nlinarith
    · nlinarith
  have hpow : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [two_mul, pow_add]
  rw [hpow]
  exact_mod_cast hnat

/-- Shared `MA` tradeoff for `x ⬝ᵥ y` and `!(x ⬝ᵥ y)` (`z = true` or `z = false`). -/
private theorem dotProduct_tradeoff_aux {n c : ℕ} (z : Bool)
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (fun x y => decide (x ⬝ᵥ y = z)))
    (hM : M.commCost ≤ c) :
    n ≤ 72 * (M.proofBits + 1) * (c + 1) + 9 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  set ν := PMF.uniformOfFintype (BitString n × BitString n)
  have hcorr : Corrupted ν (fun x y => decide (x ⬝ᵥ y = z)) true 1 ((1 / 2 : ℝ) ^ (n / 2)) := by
    intro A B
    have h := corrupted_uniform_dotProduct n z A B
    simpa only [decide_eq_true_eq] using h
  set r := 6 * (M.proofBits + 3)
  have hbound := hcorr.ma_amplified_lower_bound (by norm_num) (by norm_num) hsol hM r
  have hν_true : (1 / 4 : ℝ) ≤ (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = true}).toReal := by
    simpa [decide_eq_true_eq] using quarter_le_uniform_dotProduct hn z
  have hν_false : (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = false}).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)
  obtain ⟨hη_le, h2m_η⟩ := amplified_error_one_third_le M.proofBits 3
  have h8 : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  rw [h8] at hη_le h2m_η
  have hη_nn : (0 : ℝ) ≤ (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r := by positivity
  set B := M.proofBits + 2 * r * c
  have hterm1 : (7 / 32 : ℝ) ≤
      1 * (1 - (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r) *
        (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = true}).toReal := by
    nlinarith
  have hterm2 : (2 : ℝ) ^ M.proofBits * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r *
      (ν.toOuterMeasure {q | decide (q.1 ⬝ᵥ q.2 = z) = false}).toReal ≤ 1 / 8 := by
    calc _ ≤ (2 : ℝ) ^ M.proofBits * (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r * 1 :=
            mul_le_mul_of_nonneg_left hν_false (by positivity)
      _ ≤ 1 / 8 := by linarith
  have h16 : (1 / 16 : ℝ) ≤ (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ (n / 2) := by linarith
  have hpow : (2 : ℕ) ^ (n / 2) ≤ 2 ^ (B + 4) := by
    have hreal : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ (B + 4) := by
      rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at h16
      rw [pow_add]
      linarith
    exact_mod_cast hreal
  have hdiv_le : n / 2 ≤ B + 4 := (Nat.pow_le_pow_iff_right one_lt_two).mp hpow
  have hB_le : B ≤ 36 * (M.proofBits + 1) * (c + 1) := by
    have hr_eq : 2 * r = 12 * M.proofBits + 36 := by omega
    have hB_eq : B = M.proofBits + (12 * M.proofBits + 36) * c := by
      dsimp only [B]; rw [hr_eq]
    nlinarith
  have h2div : n ≤ 2 * (n / 2) + 1 := by omega
  nlinarith

/-- **Klauck's `MA` tradeoff for Inner Product mod 2**: every `MAProtocol` solving `x ⬝ᵥ y` on
`n`-bit strings with error `1 / 3`, proof length `m`, and communication cost `≤ c` satisfies
`n ≤ 72 * (m + 1) * (c + 1) + 9`. -/
theorem MAProtocol.dotProduct_tradeoff {n c : ℕ}
    (M : MAProtocol (BitString n) (BitString n))
    (hsol : M.Solves (1 / 3) (fun x y : BitString n => x ⬝ᵥ y))
    (hM : M.commCost ≤ c) :
    n ≤ 72 * (M.proofBits + 1) * (c + 1) + 9 := by
  have hfun : (fun x y : BitString n => decide (x ⬝ᵥ y = true)) = (fun x y => x ⬝ᵥ y) :=
    funext₂ fun x y => by cases x ⬝ᵥ y <;> rfl
  exact dotProduct_tradeoff_aux true M (hfun.symm ▸ hsol) hM

/-- **`MA_{1/3}(IP_n) = Ω(√n)` lower bound**. -/
theorem MAProtocol.le_mul_sq_ecomplexity_dotProduct_add (n : ℕ) :
    (n : ℕ∞) ≤
      72 * (MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) + 1) ^ 2 + 9 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc =>
    M.dotProduct_tradeoff hsol hc

/-- **`coMA_{1/3}(IP_n) = Ω(√n)` lower bound**. -/
theorem MAProtocol.le_mul_sq_coEcomplexity_dotProduct_add (n : ℕ) :
    (n : ℕ∞) ≤
      72 * (MAProtocol.coEcomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) + 1) ^ 2 + 9 :=
  le_mul_sq_ecomplexity_add_of_tradeoff (by norm_num) fun M _ hsol hc => by
    have hfun : (fun x y : BitString n => decide (x ⬝ᵥ y = false)) =
        (fun x y => !(x ⬝ᵥ y)) := funext₂ fun x y => by cases x ⬝ᵥ y <;> rfl
    exact dotProduct_tradeoff_aux false M (hfun.symm ▸ hsol) hc

end KlauckLowerBounds

/-! ### Section 4: Aaronson–Wigderson `O(√n log n)` `MA₁` upper bounds -/

section AaronsonWigdersonUpper

/-- Exact integer overlap count `#{k : Fin n | x k = true ∧ y k = true}`. -/
private def innerCount {n : ℕ} (x y : BitString n) : ℕ :=
  #{k : Fin n | x k = true ∧ y k = true}

private theorem disjointness_eq_decide_innerCount {n : ℕ} (x y : BitString n) :
    disjointness x y = decide (innerCount x y = 0) := by
  unfold disjointness innerCount
  refine decide_eq_decide.mpr ?_
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h k _
    cases hx : x k <;> cases hy : y k <;> simp_all
  · intro h k
    have hk := h (mem_univ k)
    cases hx : x k <;> cases hy : y k <;> simp_all

private theorem dotProduct_eq_decide_innerCount :
    ∀ {n : ℕ} (x y : BitString n), x ⬝ᵥ y = decide (innerCount x y % 2 = 1)
  | 0, _, _ => rfl
  | n + 1, x, y => by
      have ih := dotProduct_eq_decide_innerCount (Fin.tail x) (Fin.tail y)
      have hdot : x ⬝ᵥ y = ((x 0 && y 0) ^^ (Fin.tail x ⬝ᵥ Fin.tail y)) := by
        change ∑ i : Fin (n + 1), x i * y i = _
        rw [Fin.sum_univ_succ]
        rfl
      have hcnt : innerCount x y =
          (if x 0 = true ∧ y 0 = true then 1 else 0) + innerCount (Fin.tail x) (Fin.tail y) := by
        dsimp only [innerCount]
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        rfl
      rw [hdot, hcnt, ih]
      cases x 0 <;> cases y 0 <;>
        rcases Nat.mod_two_eq_zero_or_one (innerCount (Fin.tail x) (Fin.tail y)) with h | h <;>
        simp [h, Nat.add_mod]

/-- Grid entry `(i, j)` of `x : BitString n` mapped into `ZMod p` (zero-padded beyond `n`). -/
private def gridEntry {n a b p : ℕ} (x : BitString n) (i : Fin a) (j : Fin b) : ZMod p :=
  if h : i.val * b + j.val < n then
    if x ⟨i.val * b + j.val, h⟩ then 1 else 0
  else 0

/-- Alice's column polynomial `P_j(t) = ∑_{i < a} X_{i,j} t^i` over `ZMod p`. -/
private noncomputable def aliceColPoly {n a b p : ℕ} (x : BitString n) (j : Fin b) :
    (ZMod p)[X] :=
  ∑ i : Fin a, monomial i.val (gridEntry x i j)

/-- Bob's reversed column polynomial `Q_j(t) = ∑_{i < a} Y_{i,j} t^{a - 1 - i}` over `ZMod p`. -/
private noncomputable def bobColPoly {n a b p : ℕ} (y : BitString n) (j : Fin b) :
    (ZMod p)[X] :=
  ∑ i : Fin a, monomial (a - 1 - i.val) (gridEntry y i j)

/-- Combined Aaronson–Wigderson polynomial `H(t) = ∑_{j < b} P_j(t) Q_j(t)`. -/
private noncomputable def jointPoly {n a b p : ℕ} (x y : BitString n) : (ZMod p)[X] :=
  ∑ j : Fin b, aliceColPoly (a := a) x j * bobColPoly (a := a) y j

private theorem natDegree_aliceColPoly_le {n a b p : ℕ} (x : BitString n) (j : Fin b) :
    (aliceColPoly (a := a) (p := p) x j).natDegree ≤ a - 1 := by
  refine natDegree_sum_le_of_forall_le univ _ fun i _ => ?_
  exact (natDegree_monomial_le _).trans (by omega)

private theorem natDegree_bobColPoly_le {n a b p : ℕ} (y : BitString n) (j : Fin b) :
    (bobColPoly (a := a) (p := p) y j).natDegree ≤ a - 1 := by
  refine natDegree_sum_le_of_forall_le univ _ fun i _ => ?_
  exact (natDegree_monomial_le _).trans (by omega)

private theorem natDegree_jointPoly_le {n a b p : ℕ} (x y : BitString n) :
    (jointPoly (a := a) (b := b) (p := p) x y).natDegree ≤ 2 * a - 2 := by
  refine natDegree_sum_le_of_forall_le univ _ fun j _ => ?_
  exact natDegree_mul_le.trans (by
    have h1 := natDegree_aliceColPoly_le (a := a) (p := p) x j
    have h2 := natDegree_bobColPoly_le (a := a) (p := p) y j
    omega)

/-- The middle coefficient `(a - 1)` of `jointPoly x y` equals `innerCount x y` in `ZMod p`. -/
private theorem coeff_jointPoly_mid {n a b p : ℕ} (ha : 1 ≤ a) (hnab : n ≤ a * b)
    (x y : BitString n) :
    (jointPoly (a := a) (b := b) (p := p) x y).coeff (a - 1) = (innerCount x y : ZMod p) := by
  have hcol (j : Fin b) :
      (aliceColPoly (a := a) (p := p) x j * bobColPoly (a := a) (p := p) y j).coeff (a - 1) =
        ∑ i : Fin a, gridEntry (p := p) x i j * gridEntry y i j := by
    dsimp only [aliceColPoly, bobColPoly]
    rw [sum_mul]
    simp_rw [mul_sum, finsetSum_coeff, monomial_mul_monomial, coeff_monomial]
    refine sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single i₁]
    · have heq : i₁.val + (a - 1 - i₁.val) = a - 1 := by omega
      simp [heq]
    · intro i₂ _ hne
      have hne' : a - 1 ≠ i₁.val + (a - 1 - i₂.val) := fun h => hne (Fin.ext (by omega))
      simp [hne']
    · intro hnot; exact absurd (mem_univ i₁) hnot
  rw [jointPoly, finsetSum_coeff]
  simp_rw [hcol]
  rw [sum_comm]
  -- Match the `Fin a × Fin b` sum with `Fin n` via `finProdFinEquiv : Fin a × Fin b ≃ Fin (a * b)`.
  rw [← Fintype.sum_prod_type']
  have hbij :
      ∑ ij : Fin a × Fin b, gridEntry (p := p) x ij.1 ij.2 * gridEntry y ij.1 ij.2 =
        ∑ k : Fin (a * b),
          if h : k.val < n then
            (if x ⟨k.val, h⟩ then (1 : ZMod p) else 0) *
              (if y ⟨k.val, h⟩ then (1 : ZMod p) else 0)
          else 0 := by
    refine Fintype.sum_equiv finProdFinEquiv _ _ fun ij => ?_
    have hval : (finProdFinEquiv ij).val = ij.1.val * b + ij.2.val := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
      ring
    simp only [gridEntry, hval]
    split_ifs <;> simp
  rw [hbij]
  have hsub :
      (∑ k : Fin (a * b),
        if h : k.val < n then
          (if x ⟨k.val, h⟩ then (1 : ZMod p) else 0) *
            (if y ⟨k.val, h⟩ then (1 : ZMod p) else 0)
        else 0) =
      ∑ k : Fin n,
        (if x k then (1 : ZMod p) else 0) * (if y k then (1 : ZMod p) else 0) := by
    rw [← sum_subset (subset_univ (univ.map (Fin.castLEEmb hnab)))]
    · rw [sum_map]
      refine sum_congr rfl fun k _ => ?_
      simp [k.isLt]
    · intro k _ hnot
      have hge : ¬k.val < n := fun hlt =>
        hnot (mem_map.mpr ⟨⟨k.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
      simp [hge]
  rw [hsub]
  unfold innerCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  cases x k <;> cases y k <;> simp

private theorem eval_jointPoly {n a b p : ℕ} (x y : BitString n) (r : ZMod p) :
    (jointPoly (a := a) (b := b) (p := p) x y).eval r =
      ∑ j : Fin b, (aliceColPoly (a := a) (p := p) x j).eval r *
        (bobColPoly (a := a) (p := p) y j).eval r := by
  simp only [jointPoly, eval_finsetSum, eval_mul]

/-- Encode an element of `ZMod p` (`NeZero p`) into `Nat.clog 2 p` bits via `BitString.equivFin`. -/
private def encodeZMod {p : ℕ} [NeZero p] (z : ZMod p) : BitString (Nat.clog 2 p) :=
  (BitString.equivFin (Nat.clog 2 p)).symm
    ⟨z.val, lt_of_lt_of_le z.val_lt (Nat.le_pow_clog one_lt_two p)⟩

/-- Decode a `Nat.clog 2 p`-bit string back to `ZMod p`. -/
private def decodeZMod {p : ℕ} (bs : BitString (Nat.clog 2 p)) : ZMod p :=
  ((BitString.equivFin (Nat.clog 2 p) bs).val : ZMod p)

private theorem decodeZMod_encodeZMod {p : ℕ} [NeZero p] (z : ZMod p) :
    decodeZMod (encodeZMod z) = z := by
  simp [decodeZMod, encodeZMod]

/-- Pack a tuple `v : Fin m → BitString w` into `BitString (m * w)`. -/
private def packBits {m w : ℕ} (v : Fin m → BitString w) : BitString (m * w) :=
  fun idx => v (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Unpack `bs : BitString (m * w)` into `Fin m → BitString w`. -/
private def unpackBits {m w : ℕ} (bs : BitString (m * w)) (i : Fin m) : BitString w :=
  fun j => bs (finProdFinEquiv (i, j))

private theorem unpackBits_packBits {m w : ℕ} (v : Fin m → BitString w) (i : Fin m) :
    unpackBits (packBits v) i = v i := by
  funext j
  simp [unpackBits, packBits]

/-- Decode Merlin's `((2 * a - 1) * Nat.clog 2 p)`-bit proof into a polynomial of degree
`≤ 2 * a - 2` over `ZMod p`. -/
private noncomputable def proofPoly {a p : ℕ}
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) : (ZMod p)[X] :=
  ∑ k : Fin (2 * a - 1), monomial k.val (decodeZMod (p := p) (unpackBits proof k))

private theorem natDegree_proofPoly_le {a p : ℕ}
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) :
    (proofPoly proof).natDegree ≤ 2 * a - 2 := by
  refine natDegree_sum_le_of_forall_le univ _ fun k _ => ?_
  exact (natDegree_monomial_le _).trans (by omega)

/-- Honest Merlin proof encoding the `2 * a - 1` coefficients of `jointPoly x y`. -/
private noncomputable def honestProof {n a b p : ℕ} [NeZero p] (x y : BitString n) :
    BitString ((2 * a - 1) * Nat.clog 2 p) :=
  packBits fun k : Fin (2 * a - 1) =>
    encodeZMod ((jointPoly (a := a) (b := b) (p := p) x y).coeff k.val)

private theorem proofPoly_honestProof {n a b p : ℕ} [NeZero p] (ha : 1 ≤ a)
    (x y : BitString n) :
    proofPoly (honestProof (a := a) (b := b) (p := p) x y) =
      jointPoly (a := a) (b := b) (p := p) x y := by
  ext d
  dsimp only [proofPoly, honestProof]
  rw [finsetSum_coeff]
  simp_rw [coeff_monomial, unpackBits_packBits, decodeZMod_encodeZMod]
  by_cases hd : d < 2 * a - 1
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro k _ hk
      have hne : d ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hnot; exact absurd (mem_univ _) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_jointPoly_le x y) (by omega))]
    exact sum_eq_zero fun k _ => by
      have hne : d ≠ k.val := by omega
      simp [hne]

/-- Deterministic verifier for a fixed Merlin proof and Arthur evaluation point `r : ZMod p`:
Alice sends `(P_0(r), ..., P_{b-1}(r))` in `b * Nat.clog 2 p` bits and Bob sends `1` bit checking
both `pred (H̃.coeff (a - 1)).val = true` and `H̃.eval r = ∑_j P_j(r) * Q_j(r)`. -/
private noncomputable def awDetVerifier {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool)
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) (r : ZMod p) :
    Protocol (BitString n) (BitString n) Bool :=
  Protocol.aliceSend (b * Nat.clog 2 p)
    (fun x => packBits fun j : Fin b =>
      encodeZMod ((aliceColPoly (a := a) (p := p) x j).eval r))
    fun msg =>
      Protocol.bob
        (fun y =>
          let Htilde := proofPoly (a := a) (p := p) proof
          let evalSum := ∑ j : Fin b,
            decodeZMod (p := p) (unpackBits msg j) *
              (bobColPoly (a := a) (p := p) y j).eval r
          decide (pred (Htilde.coeff (a - 1)).val = true ∧ Htilde.eval r = evalSum))
        (.output false) (.output true)

private theorem run_awDetVerifier {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool)
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) (r : ZMod p) (x y : BitString n) :
    (awDetVerifier (a := a) (b := b) (p := p) pred proof r).run x y =
      decide (pred ((proofPoly (a := a) (p := p) proof).coeff (a - 1)).val = true ∧
        (proofPoly (a := a) (p := p) proof).eval r =
          (jointPoly (a := a) (b := b) (p := p) x y).eval r) := by
  simp only [awDetVerifier, Protocol.run_aliceSend, Protocol.run_bob, unpackBits_packBits,
    decodeZMod_encodeZMod, ← eval_jointPoly]
  cases decide (pred ((proofPoly (a := a) (p := p) proof).coeff (a - 1)).val = true ∧
      (proofPoly (a := a) (p := p) proof).eval r =
        (jointPoly (a := a) (b := b) (p := p) x y).eval r) <;> rfl

private theorem depth_awDetVerifier_le {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool)
    (proof : BitString ((2 * a - 1) * Nat.clog 2 p)) (r : ZMod p) :
    (awDetVerifier (n := n) (a := a) (b := b) (p := p) pred proof r).depth ≤
      b * Nat.clog 2 p + 1 :=
  Protocol.depth_aliceSend_le fun _ => by simp

/-- **Parametric Aaronson–Wigderson `MA₁` protocol** [Aaronson and Wigderson]
[AaronsonWigderson2009] deciding `fun x y => pred (innerCount x y)` for any `n ≤ a * b` over a
prime field `ZMod p` with `n < p` and `6 * a ≤ p`. -/
private noncomputable def awInnerCountMA {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool) :
    MAProtocol (BitString n) (BitString n) where
  proofBits := (2 * a - 1) * Nat.clog 2 p
  verifier proof :=
    (PMF.uniformOfFintype (ZMod p)).map (awDetVerifier (a := a) (b := b) (p := p) pred proof)

private theorem commCost_awInnerCountMA_le {n a b p : ℕ} [NeZero p] (pred : ℕ → Bool) :
    (awInnerCountMA (n := n) (a := a) (b := b) (p := p) pred).commCost ≤
      ((b * Nat.clog 2 p + 1 : ℕ) : ℕ∞) := by
  refine MAProtocol.commCost_le_iff.mpr fun proof => ?_
  exact PMF.maxCost_map_le_of_le Protocol.depth _ _ fun r _ =>
    Nat.cast_le.mpr (depth_awDetVerifier_le pred proof r)

private theorem solvesOneSided_awInnerCountMA {n a b p : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a)
    (hnab : n ≤ a * b) (hnp : n < p) (hap : 6 * a ≤ p) (pred : ℕ → Bool) :
    (awInnerCountMA (n := n) (a := a) (b := b) (p := p) pred).SolvesOneSided (1 / 3)
      (fun x y => pred (innerCount x y)) := by
  have hcount_lt (x y : BitString n) : innerCount x y < p :=
    lt_of_le_of_lt ((card_le_univ _).trans_eq (Fintype.card_fin n)) hnp
  have hmid_val (x y : BitString n) :
      ((jointPoly (a := a) (b := b) (p := p) x y).coeff (a - 1)).val = innerCount x y := by
    rw [coeff_jointPoly_mid ha hnab, ZMod.val_natCast_of_lt (hcount_lt x y)]
  constructor
  · -- Perfect completeness: honest Merlin proof is accepted for every `r : ZMod p`.
    intro x y hxy
    dsimp only at hxy
    refine ⟨honestProof (a := a) (b := b) (p := p) x y, ?_⟩
    dsimp only [MAProtocol.acceptProb, awInnerCountMA]
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (awDetVerifier (a := a) (b := b) (p := p) pred
          (honestProof (a := a) (b := b) (p := p) x y)) ⁻¹'
        {P : Protocol (BitString n) (BitString n) Bool | P.run x y = true} = Set.univ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, run_awDetVerifier,
        proofPoly_honestProof ha, hmid_val, hxy, and_self, decide_true]
    rw [hpre, PMF.toOuterMeasure_apply_toReal]
    trans ∑ r : ZMod p, ((PMF.uniformOfFintype (ZMod p)) r).toReal
    · exact sum_congr rfl fun r _ => by simp
    · exact PMF.sum_toReal _
  · -- Soundness: if `pred (innerCount x y) = false`, either the middle coefficient fails `pred`
    -- or `proofPoly ≠ jointPoly`, agreeing on at most `2 * a - 2` points in `ZMod p`.
    intro x y hxy proof
    dsimp only at hxy
    dsimp only [awInnerCountMA] at proof
    dsimp only [MAProtocol.acceptProb, awInnerCountMA]
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal]
    have hpre : (awDetVerifier (a := a) (b := b) (p := p) pred proof) ⁻¹'
        {P : Protocol (BitString n) (BitString n) Bool | P.run x y = true} =
        {r : ZMod p | pred ((proofPoly (a := a) (p := p) proof).coeff (a - 1)).val = true ∧
          (proofPoly (a := a) (p := p) proof).eval r =
            (jointPoly (a := a) (b := b) (p := p) x y).eval r} := by
      ext r
      change (awDetVerifier (a := a) (b := b) (p := p) pred proof r).run x y = true ↔ _
      rw [run_awDetVerifier, decide_eq_true_eq]
      rfl
    rw [hpre]
    set Htilde := proofPoly (a := a) (p := p) proof
    set H := jointPoly (a := a) (b := b) (p := p) x y
    by_cases hpred : pred (Htilde.coeff (a - 1)).val = true
    · have hne : Htilde ≠ H := fun heq => by
        have hv : (Htilde.coeff (a - 1)).val = innerCount x y := by
          rw [heq]; exact hmid_val x y
        rw [hv, hxy] at hpred
        cases hpred
      have hagree : #{r : ZMod p | Htilde.eval r = H.eval r} ≤ 2 * a - 2 :=
        Cslib.Code.card_filter_eval_eq_eval_le Function.injective_id
          (natDegree_proofPoly_le proof) (natDegree_jointPoly_le x y) hne
      have hsum_eq :
          (∑ r : ZMod p,
            if r ∈ {r : ZMod p | pred (Htilde.coeff (a - 1)).val = true ∧ Htilde.eval r = H.eval r}
            then ((PMF.uniformOfFintype (ZMod p)) r).toReal else 0) =
          (#{r : ZMod p | Htilde.eval r = H.eval r} : ℝ) / (p : ℝ) := by
        have hpt : ∀ r : ZMod p, ((PMF.uniformOfFintype (ZMod p)) r).toReal = 1 / (p : ℝ) :=
          fun _ => by
            rw [PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              one_div]
        have hcongr :
            (∑ r : ZMod p,
              if r ∈ {r : ZMod p | pred (Htilde.coeff (a - 1)).val = true ∧
                Htilde.eval r = H.eval r}
              then ((PMF.uniformOfFintype (ZMod p)) r).toReal else 0) =
            ∑ r ∈ univ.filter (fun r : ZMod p => Htilde.eval r = H.eval r), (1 / (p : ℝ)) := by
          rw [sum_filter]
          refine sum_congr rfl fun r _ => ?_
          rw [hpt r]
          by_cases hev : Htilde.eval r = H.eval r <;> simp [hpred, hev]
        rw [hcongr, sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv]
      refine (le_of_eq (by
        refine (sum_congr rfl fun r _ => ?_).trans hsum_eq
        by_cases h : pred (Htilde.coeff (a - 1)).val = true ∧ Htilde.eval r = H.eval r <;>
          simp [h])).trans ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
      rw [div_le_div_iff₀ hp_pos (by norm_num)]
      have hnat : #{r : ZMod p | Htilde.eval r = H.eval r} * 3 ≤ 1 * p := by omega
      exact_mod_cast hnat
    · refine (le_of_eq (sum_eq_zero fun r _ => ?_)).trans (by norm_num)
      simp [hpred]

/-- Choose a prime `p` via Bertrand's postulate and construct the parametric `MA₁` protocol
for any `pred (innerCount x y)` with `n ≤ a * b` and `1 ≤ a`. -/
private theorem exists_awInnerCountMA_tradeoff {n a b : ℕ} (ha : 1 ≤ a)
    (hnab : n ≤ a * b) (pred : ℕ → Bool) :
    ∃ M : MAProtocol (BitString n) (BitString n),
      M.SolvesOneSided (1 / 3) (fun x y => pred (innerCount x y)) ∧
      M.proofBits ≤ 2 * a * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) ∧
      M.commCost ≤ ((b * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) + 1 : ℕ) : ℕ∞) := by
  set N := max (n + 1) (6 * a)
  have hN_ne : N ≠ 0 := by omega
  obtain ⟨p, hp, hNp, hp2N⟩ := Nat.exists_prime_lt_and_le_two_mul N hN_ne
  have : Fact p.Prime := ⟨hp⟩
  have hnp : n < p := by omega
  have hap : 6 * a ≤ p := by omega
  have hclog : Nat.clog 2 p ≤ Nat.clog 2 N + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    rw [pow_succ']
    exact hp2N.trans (Nat.mul_le_mul_left 2 (Nat.le_pow_clog one_lt_two N))
  refine ⟨awInnerCountMA (n := n) (a := a) (b := b) (p := p) pred,
    solvesOneSided_awInnerCountMA ha hnab hnp hap pred, ?_, ?_⟩
  · change (2 * a - 1) * Nat.clog 2 p ≤ 2 * a * (Nat.clog 2 N + 1)
    exact Nat.mul_le_mul (by omega) hclog
  · refine (commCost_awInnerCountMA_le (n := n) (a := a) (b := b) (p := p) pred).trans ?_
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left b hclog) 1

/-- Balanced `a = b = Nat.sqrt n + 1` instantiation of `awInnerCountMA`, yielding total cost
`≤ 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1` for any `pred (innerCount x y)`. -/
private theorem ecomplexityOneSided_innerCount_le (n : ℕ) (pred : ℕ → Bool) :
    MAProtocol.ecomplexityOneSided (1 / 3) (fun x y : BitString n => pred (innerCount x y)) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) := by
  set a := Nat.sqrt n + 1
  have ha : 1 ≤ a := by omega
  have hnab : n ≤ a * a := le_of_lt (Nat.lt_succ_sqrt n)
  obtain ⟨M, hsol, hm, hc⟩ := exists_awInnerCountMA_tradeoff ha hnab pred
  have hmax_le : max (n + 1) (6 * a) ≤ 8 * (n + 1) := by
    have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  have hclog_le : Nat.clog 2 (max (n + 1) (6 * a)) + 1 ≤ Nat.clog 2 (n + 1) + 4 := by
    have h1 : Nat.clog 2 (max (n + 1) (6 * a)) ≤ Nat.clog 2 (n + 1) + 3 := by
      refine Nat.clog_le_of_le_pow ?_
      calc max (n + 1) (6 * a) ≤ 8 * (n + 1) := hmax_le
        _ ≤ 2 ^ 3 * 2 ^ Nat.clog 2 (n + 1) :=
            Nat.mul_le_mul (by norm_num) (Nat.le_pow_clog one_lt_two (n + 1))
        _ = 2 ^ (Nat.clog 2 (n + 1) + 3) := by rw [← pow_add, add_comm]
    omega
  have hm' : M.proofBits ≤ 2 * a * (Nat.clog 2 (n + 1) + 4) :=
    hm.trans (Nat.mul_le_mul_left (2 * a) hclog_le)
  have hc' : M.commCost ≤ ((a * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) :=
    hc.trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left a hclog_le) 1))
  refine (MAProtocol.ecomplexityOneSided_le_totalCost hsol).trans ?_
  calc M.totalCost
      ≤ ((2 * a * (Nat.clog 2 (n + 1) + 4) : ℕ) : ℕ∞) +
          ((a * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) :=
        add_le_add (Nat.cast_le.mpr hm') hc'
    _ = ((3 * a * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) := by
        norm_cast; ring

/-- **Aaronson–Wigderson parametric `MA₁` tradeoff for Set Disjointness**
[Aaronson and Wigderson][AaronsonWigderson2009]: for any `1 ≤ a` with
`n ≤ a * b`, there is a perfect-completeness `MA` protocol for `disjointness` with soundness error
`≤ 1 / 3`, proof length `≤ 2 * a * (⌈log₂ (max (n + 1) (6 * a))⌉ + 1)`, and communication cost
`≤ b * (⌈log₂ (max (n + 1) (6 * a))⌉ + 1) + 1`. -/
theorem MAProtocol.disjointness_upper_bound_tradeoff {n a b : ℕ} (ha : 1 ≤ a) (hnab : n ≤ a * b) :
    ∃ M : MAProtocol (BitString n) (BitString n),
      M.SolvesOneSided (1 / 3) (disjointness : BitString n → BitString n → Bool) ∧
      M.proofBits ≤ 2 * a * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) ∧
      M.commCost ≤ ((b * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) + 1 : ℕ) : ℕ∞) := by
  have hfun : (fun x y : BitString n => decide (innerCount x y = 0)) = disjointness :=
    funext₂ fun x y => (disjointness_eq_decide_innerCount x y).symm
  simpa only [hfun] using exists_awInnerCountMA_tradeoff ha hnab (fun k => decide (k = 0))

/-- **Aaronson–Wigderson `O(√n log n)` `MA₁` upper bound for Set Disjointness**
[Aaronson and Wigderson][AaronsonWigderson2009]. -/
theorem MAProtocol.ecomplexityOneSided_disjointness_le (n : ℕ) :
    MAProtocol.ecomplexityOneSided (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) := by
  have hfun : (fun x y : BitString n => decide (innerCount x y = 0)) = disjointness :=
    funext₂ fun x y => (disjointness_eq_decide_innerCount x y).symm
  simpa only [hfun] using ecomplexityOneSided_innerCount_le n (fun k => decide (k = 0))

/-- **`MA_{1/3}(DISJ_n) = O(√n log n)` upper bound**. -/
theorem MAProtocol.ecomplexity_disjointness_le (n : ℕ) :
    MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) :=
  (MAProtocol.ecomplexity_le_ecomplexityOneSided (by norm_num) _).trans
    (MAProtocol.ecomplexityOneSided_disjointness_le n)

/-- **Aaronson–Wigderson parametric `MA₁` tradeoff for Inner Product mod 2**
[Aaronson and Wigderson][AaronsonWigderson2009]. -/
theorem MAProtocol.dotProduct_upper_bound_tradeoff {n a b : ℕ} (ha : 1 ≤ a) (hnab : n ≤ a * b) :
    ∃ M : MAProtocol (BitString n) (BitString n),
      M.SolvesOneSided (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) ∧
      M.proofBits ≤ 2 * a * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) ∧
      M.commCost ≤ ((b * (Nat.clog 2 (max (n + 1) (6 * a)) + 1) + 1 : ℕ) : ℕ∞) := by
  have hfun : (fun x y : BitString n => decide (innerCount x y % 2 = 1)) =
      (fun x y => x ⬝ᵥ y) :=
    funext₂ fun x y => (dotProduct_eq_decide_innerCount x y).symm
  simpa only [hfun] using exists_awInnerCountMA_tradeoff ha hnab (fun k => decide (k % 2 = 1))

/-- **Aaronson–Wigderson `O(√n log n)` `MA₁` upper bound for Inner Product mod 2**. -/
theorem MAProtocol.ecomplexityOneSided_dotProduct_le (n : ℕ) :
    MAProtocol.ecomplexityOneSided (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) := by
  have hfun : (fun x y : BitString n => decide (innerCount x y % 2 = 1)) =
      (fun x y => x ⬝ᵥ y) :=
    funext₂ fun x y => (dotProduct_eq_decide_innerCount x y).symm
  simpa only [hfun] using ecomplexityOneSided_innerCount_le n (fun k => decide (k % 2 = 1))

/-- **`MA_{1/3}(IP_n) = O(√n log n)` upper bound**. -/
theorem MAProtocol.ecomplexity_dotProduct_le (n : ℕ) :
    MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) ≤
      ((3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1 : ℕ) : ℕ∞) :=
  (MAProtocol.ecomplexity_le_ecomplexityOneSided (by norm_num) _).trans
    (MAProtocol.ecomplexityOneSided_dotProduct_le n)

end AaronsonWigdersonUpper

/-! ### Section 5: Unconditional communication-class separations -/

section Separations

/-- `N⁰(DISJ_n) ≤ ⌈log₂ n⌉`: any intersecting pair `(x, y)` is witnessed by a common coordinate
`i : Fin n` encoded in `Nat.clog 2 n` bits. -/
theorem Nondeterministic.ecomplexityFun_false_disjointness_le (n : ℕ) :
    Nondeterministic.ecomplexityFun false (disjointness : BitString n → BitString n → Bool)
      Set.univ Set.univ ≤ Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Nondeterministic.ecomplexityFun_le_iff.mpr ⟨fun _ => (∅, ∅),
      Nondeterministic.isCover_fun_iff.mpr ⟨fun _ _ _ hx => False.elim hx, fun x _ y _ h => ?_⟩⟩
    have ht : disjointness x y = true := by simp [disjointness]
    rw [ht] at h; cases h
  · refine Nondeterministic.ecomplexityFun_le_iff.mpr ?_
    let C (w : BitString (Nat.clog 2 n)) : Set (BitString n) × Set (BitString n) :=
      let idx := (BitString.equivFin (Nat.clog 2 n) w).val
      if h : idx < n then
        ({x | x ⟨idx, h⟩ = true}, {y | y ⟨idx, h⟩ = true})
      else (∅, ∅)
    refine ⟨C, Nondeterministic.isCover_fun_iff.mpr ⟨?_, ?_⟩⟩
    · intro w x _ hx y _ hy
      dsimp only [C] at hx hy
      split_ifs at hx hy with h
      · simp only [Set.mem_ofPred_eq] at hx hy
        simp only [disjointness, decide_eq_false_iff_not, not_forall]
        exact ⟨⟨(BitString.equivFin (Nat.clog 2 n) w).val, h⟩, by simp [hx, hy]⟩
      · exact False.elim hx
    · intro x _ y _ hxy
      simp only [disjointness, decide_eq_false_iff_not, not_forall] at hxy
      obtain ⟨i, hi⟩ := hxy
      have hxi : x i = true := by cases hx : x i <;> simp_all
      have hyi : y i = true := by cases hy : y i <;> simp_all
      refine ⟨BitString.indexBits i, ?_⟩
      have hval : (BitString.equivFin (Nat.clog 2 n) (BitString.indexBits i)).val = i.val := by
        simp [BitString.indexBits]
      dsimp only [C]
      rw [dite_eq_left (hval.symm ▸ i.isLt)]
      have hfin : (⟨(BitString.equivFin (Nat.clog 2 n) (BitString.indexBits i)).val,
          hval.symm ▸ i.isLt⟩ : Fin n) = i := Fin.ext hval
      simpa [hfin] using And.intro hxi hyi

/-- **`coMA_ε(DISJ_n) ≤ ⌈log₂ n⌉ + 2`** for every `0 ≤ ε`: Set Intersection (`!disjointness`)
has an `O(log n)` zero-error `MA` protocol. -/
theorem MAProtocol.coEcomplexity_disjointness_le {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    MAProtocol.coEcomplexity ε (disjointness : BitString n → BitString n → Bool) ≤
      ((Nat.clog 2 n + 2 : ℕ) : ℕ∞) := by
  rw [MAProtocol.coEcomplexity]
  refine (MAProtocol.ecomplexity_le_nondeterministic_add_two hε _).trans ?_
  rw [Nondeterministic.ecomplexityFun_not, Bool.not_true]
  exact add_le_add (Nondeterministic.ecomplexityFun_false_disjointness_le n) le_rfl

/-- **`MA_{1/3}(EQ_n) ≤ 2`**: public-coin equality gives a constant-cost `MA` protocol, yielding
an exponential separation against `N¹(EQ_n) = n`. -/
theorem MAProtocol.ecomplexity_equality_le (n : ℕ) :
    MAProtocol.ecomplexity (1 / 3) (equality : BitString n → BitString n → Bool) ≤ 2 :=
  (MAProtocol.ecomplexity_le_publicCoin (1 / 3) _).trans
    (PublicCoin.ecomplexityFun_equality_one_third_le (X := BitString n))

/-- For all `n ≥ 2 ^ 10`, `(Nat.log 2 n) ^ 3 ≤ n`. -/
private theorem log_cube_le_self {n : ℕ} (hn : 2 ^ 10 ≤ n) : (Nat.log 2 n) ^ 3 ≤ n := by
  have hcube : ∀ m, 10 ≤ m → m ^ 3 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        rw [pow_succ' 2 k]
        have hk2 : 10 * k ^ 2 ≤ k ^ 3 := by
          calc 10 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right (k ^ 2) hk
            _ = k ^ 3 := by ring
        have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith
        exact hstep.trans (Nat.mul_le_mul_left 2 ih)
  have hlog : 10 ≤ Nat.log 2 n := by
    have h1 := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow one_lt_two] at h1
  exact (hcube (Nat.log 2 n) hlog).trans (Nat.pow_log_le_self 2 (by omega))

/-- Shared asymptotic arithmetic helper: if `n ≥ 2 ^ (4 * D ^ 2 + 100)`, then
`D * (Nat.sqrt n + 1) * (Nat.log 2 n) < n`. -/
private theorem mul_sqrt_log_lt {D n : ℕ} (hn : 2 ^ (4 * D ^ 2 + 100) ≤ n) :
    D * (Nat.sqrt n + 1) * Nat.log 2 n < n := by
  set m := Nat.log 2 n
  have hm_ge : 4 * D ^ 2 + 100 ≤ m := by
    have h1 := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow one_lt_two] at h1
  have hn10 : 2 ^ 10 ≤ n := (Nat.pow_le_pow_right two_pos (by omega)).trans hn
  have hm_cube : m ^ 3 ≤ n := log_cube_le_self hn10
  have hsqrt_le : (Nat.sqrt n + 1) ^ 2 ≤ 4 * n := by
    have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have h2 : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    nlinarith
  have hsq_lt : (D * (Nat.sqrt n + 1) * m) ^ 2 < n ^ 2 := by
    calc (D * (Nat.sqrt n + 1) * m) ^ 2
        = D ^ 2 * m ^ 2 * (Nat.sqrt n + 1) ^ 2 := by ring
      _ ≤ D ^ 2 * m ^ 2 * (4 * n) := Nat.mul_le_mul_left _ hsqrt_le
      _ = (4 * D ^ 2 * m ^ 2) * n := by ring
      _ < n * n := by
          have hlt_m : 4 * D ^ 2 < m := by omega
          have hm2_pos : 0 < m ^ 2 := Nat.pow_pos (by omega)
          have hlt_n : 4 * D ^ 2 * m ^ 2 < n :=
            (Nat.mul_lt_mul_of_pos_right hlt_m hm2_pos).trans_le
              ((le_of_eq (by ring : m * m ^ 2 = m ^ 3)).trans hm_cube)
          exact Nat.mul_lt_mul_of_pos_right hlt_n (by omega)
      _ = n ^ 2 := by ring
  by_contra hge
  have hle : n ≤ D * (Nat.sqrt n + 1) * m := Nat.not_lt.mp hge
  have hsq_ge : n ^ 2 ≤ (D * (Nat.sqrt n + 1) * m) ^ 2 := Nat.pow_le_pow_left hle 2
  omega

/-- Shared asymptotic domination of the Aaronson–Wigderson `O(√n log n)` upper bound: for any
linear constants `A, B, C : ℕ` and `n ≥ 2 ^ (4 * ((8 * A + B + 1) * max (C + 1) 1) ^ 2 + 100)`,
`A * (C * (3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1)) + B < n`. -/
private theorem linear_mul_aw_bound_lt {A B C n : ℕ}
    (hn : 2 ^ (4 * ((8 * A + B + 1) * max (C + 1) 1) ^ 2 + 100) ≤ n) :
    A * (C * (3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1)) + B < n := by
  set K := max (C + 1) 1
  set D := (8 * A + B + 1) * K
  set m := Nat.log 2 n
  have hm_ge : 4 * D ^ 2 + 100 ≤ m := by
    have h1 := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow one_lt_two] at h1
  have hclog_le : Nat.clog 2 (n + 1) ≤ m + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have hlt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    rw [pow_succ']
    omega
  set U := 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1
  have hD_lt : D * (Nat.sqrt n + 1) * m < n := mul_sqrt_log_lt hn
  have hU_le : U ≤ 8 * (Nat.sqrt n + 1) * m := by
    have hcl2 : Nat.clog 2 (n + 1) + 4 ≤ 2 * m := by omega
    have h1 : 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) ≤ 6 * (Nat.sqrt n + 1) * m := by
      calc 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4)
          ≤ 3 * (Nat.sqrt n + 1) * (2 * m) := Nat.mul_le_mul_left _ hcl2
        _ = 6 * (Nat.sqrt n + 1) * m := by ring
    have h2 : 1 ≤ (Nat.sqrt n + 1) * m := Nat.mul_pos (Nat.succ_pos _) (by omega)
    dsimp only [U]
    linarith
  have hprod_pos : 1 ≤ K * (Nat.sqrt n + 1) * m :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (by omega)
  have hC_le : C ≤ K := by omega
  have hCU_le : C * U ≤ 8 * (K * (Nat.sqrt n + 1) * m) :=
    (Nat.mul_le_mul hC_le hU_le).trans_eq (by ring)
  have hACU_le : A * (C * U) ≤ (8 * A) * (K * (Nat.sqrt n + 1) * m) :=
    (Nat.mul_le_mul_left A hCU_le).trans_eq (by ring)
  have hB_le : B ≤ B * (K * (Nat.sqrt n + 1) * m) := Nat.le_mul_of_pos_right B hprod_pos
  have hD_eq : D * (Nat.sqrt n + 1) * m = (8 * A + B + 1) * (K * (Nat.sqrt n + 1) * m) := by
    dsimp only [D]; ring
  have htot : A * (C * U) + B ≤ D * (Nat.sqrt n + 1) * m := by
    rw [hD_eq]
    have hsum : (8 * A) * (K * (Nat.sqrt n + 1) * m) + B * (K * (Nat.sqrt n + 1) * m) ≤
        (8 * A + B + 1) * (K * (Nat.sqrt n + 1) * m) := by nlinarith
    omega
  exact lt_of_le_of_lt htot hD_lt

/-- For sufficiently large `n` (`log₂ n > 161280 * K^2 + 2400`), `C * coMA_{1/3}(DISJ_n) <
MA_{1/3}(DISJ_n)`. -/
private theorem mul_coEcomplexity_lt_ecomplexity_disjointness {C n : ℕ}
    (hn10 : 2 ^ 10 ≤ n) (hlog : 161280 * (max (C + 1) 1) ^ 2 + 2400 < Nat.log 2 n) :
    (C : ℕ∞) * MAProtocol.coEcomplexity (1 / 3)
      (disjointness : BitString n → BitString n → Bool) <
      MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) := by
  set m := Nat.log 2 n
  set K := max (C + 1) 1
  have hm_cube : m ^ 3 ≤ n := log_cube_le_self hn10
  have hclog_n_le : Nat.clog 2 n ≤ m + 2 := by
    refine Nat.clog_le_of_le_pow ?_
    have hlt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    rw [pow_succ']
    omega
  have hco : MAProtocol.coEcomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      ((m + 4 : ℕ) : ℕ∞) :=
    (MAProtocol.coEcomplexity_disjointness_le (by norm_num) n).trans (Nat.cast_le.mpr (by omega))
  have hmul_co : (C : ℕ∞) * MAProtocol.coEcomplexity (1 / 3)
      (disjointness : BitString n → BitString n → Bool) ≤ ((C * (m + 4) : ℕ) : ℕ∞) := by
    calc (C : ℕ∞) * _ ≤ (C : ℕ∞) * ((m + 4 : ℕ) : ℕ∞) := mul_le_mul_right hco _
      _ = ((C * (m + 4) : ℕ) : ℕ∞) := by norm_cast
  refine lt_of_le_of_lt hmul_co ?_
  by_contra hnot
  push Not at hnot
  have hlb := MAProtocol.le_mul_sq_ecomplexity_disjointness_add n
  have hle_n : (n : ℕ∞) ≤ ((40320 * (C * (m + 4) + 1) ^ 2 + 2400 : ℕ) : ℕ∞) := by
    refine hlb.trans ?_
    have hadd1 : MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) + 1 ≤
        ((C * (m + 4) + 1 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_add, Nat.cast_one] using add_le_add_left hnot (1 : ℕ∞)
    have hstep : (MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) + 1) ^ 2 ≤
        ((C * (m + 4) + 1 : ℕ) : ℕ∞) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul' hadd1 hadd1
    exact_mod_cast add_le_add_left (mul_le_mul_right hstep (40320 : ℕ∞)) (2400 : ℕ∞)
  have hnat : n ≤ 40320 * (C * (m + 4) + 1) ^ 2 + 2400 := Nat.cast_le.mp hle_n
  have hcm : C * (m + 4) + 1 ≤ 2 * K * m := by
    have h1 : C * (m + 4) ≤ K * (m + 4) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 5 * K ≤ K * m := (mul_comm 5 K).trans_le (Nat.mul_le_mul_left K (by omega))
    have hK1 : 1 ≤ K := by omega
    linarith
  have hsq : (C * (m + 4) + 1) ^ 2 ≤ 4 * K ^ 2 * m ^ 2 :=
    (Nat.pow_le_pow_left hcm 2).trans_eq (by ring)
  have hm2_pos : 0 < m ^ 2 := Nat.pow_pos (by omega)
  have h2 : (161280 * K ^ 2 + 2400) * m ^ 2 < m * m ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hlog hm2_pos
  have h3 : m * m ^ 2 = m ^ 3 := by ring
  nlinarith

/-- **Four-way strict separation on Set Disjointness** (`coMA^{cc} ≪ MA^{cc} ≪ R^{pub}` and
`MA^{cc} ≪ NP^{cc}`): for every multiplicative gap `C : ℕ`, there exists `N : ℕ` such that for all
`n ≥ N`, on `disjointness : BitString n → BitString n → Bool`:
1. `C * coMA_{1/3}(DISJ_n) < MA_{1/3}(DISJ_n)` (`O(log n)` vs. `Ω(√n)`),
2. `C * MA_{1/3}(DISJ_n) < R^{pub}_{1/3}(DISJ_n)` (`O(√n log n)` vs. `Ω(n)`),
3. `C * MA_{1/3}(DISJ_n) < N¹(DISJ_n)` (`O(√n log n)` vs. `n`). -/
theorem exists_mul_fourWay_disjointness_separation (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      (C : ℕ∞) * MAProtocol.coEcomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
        MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) ∧
      (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
        PublicCoin.ecomplexityFun (1 / 3) (disjointness : BitString n → BitString n → Bool) ∧
      (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
        Nondeterministic.ecomplexityFun true (disjointness : BitString n → BitString n → Bool)
          Set.univ Set.univ := by
  let K : ℕ := max (C + 1) 1
  let D : ℕ := (8 * 2 ^ 16 + 2 ^ 12 + 1) * K
  let M : ℕ := 4 * D ^ 2 + 100
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hm_ge : M ≤ Nat.log 2 n := by
    have h1 := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow one_lt_two] at h1
  have hn10 : 2 ^ 10 ≤ n := (Nat.pow_le_pow_right two_pos (by omega)).trans hn
  have hlog_big : 161280 * K ^ 2 + 2400 < Nat.log 2 n := by
    have hD : 4 * D ^ 2 = 4 * (8 * 2 ^ 16 + 2 ^ 12 + 1) ^ 2 * K ^ 2 := by dsimp only [D]; ring
    have hM : M = 4 * (8 * 2 ^ 16 + 2 ^ 12 + 1) ^ 2 * K ^ 2 + 100 := by dsimp only [M]; rw [hD]
    have hK1 : 1 ≤ K ^ 2 := Nat.pow_pos (by omega)
    omega
  have h1 := mul_coEcomplexity_lt_ecomplexity_disjointness hn10 hlog_big
  set U := 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1
  have hma_le : MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool) ≤
      (U : ℕ∞) := MAProtocol.ecomplexity_disjointness_le n
  have hCU_small : 2 ^ 16 * (C * U) + 2 ^ 12 < n :=
    linear_mul_aw_bound_lt (A := 2 ^ 16) (B := 2 ^ 12) (C := C) hn
  have h2 : (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
      PublicCoin.ecomplexityFun (1 / 3) (disjointness : BitString n → BitString n → Bool) := by
    have hmul_ma : (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) ≤ ((C * U : ℕ) : ℕ∞) := by
      calc (C : ℕ∞) * _ ≤ (C : ℕ∞) * (U : ℕ∞) := mul_le_mul_right hma_le _
        _ = ((C * U : ℕ) : ℕ∞) := by norm_cast
    refine lt_of_le_of_lt hmul_ma ?_
    by_contra hnot
    push Not at hnot
    have hpub := PublicCoin.le_mul_ecomplexityFun_disjointness_add n
    have hle : (n : ℕ∞) ≤ ((2 ^ 16 * (C * U) + 2 ^ 12 : ℕ) : ℕ∞) := by
      refine hpub.trans ?_
      exact_mod_cast add_le_add_left (mul_le_mul_right hnot (2 ^ 16 : ℕ∞)) (2 ^ 12 : ℕ∞)
    have : n ≤ 2 ^ 16 * (C * U) + 2 ^ 12 := Nat.cast_le.mp hle
    omega
  have h3 : (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3)
        (disjointness : BitString n → BitString n → Bool) <
      Nondeterministic.ecomplexityFun true (disjointness : BitString n → BitString n → Bool)
        Set.univ Set.univ := by
    rw [Nondeterministic.ecomplexityFun_disjointness]
    calc (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (disjointness : BitString n → BitString n → Bool)
        ≤ (C : ℕ∞) * (U : ℕ∞) := mul_le_mul_right hma_le _
      _ = ((C * U : ℕ) : ℕ∞) := by norm_cast
      _ < (n : ℕ∞) := Nat.cast_lt.mpr (by omega)
  exact ⟨h1, h2, h3⟩

/-- **Quadratic separation `MA^{cc} ≪ NP^{cc}` and `MA^{cc} ≪ coNP^{cc}` on Inner Product mod 2**:
for every `C : ℕ`, there exists `N : ℕ` such that for all `n ≥ N`,
`C * MA_{1/3}(IP_n) < N¹(IP_n)` and `C * MA_{1/3}(IP_n) < N⁰(IP_n)`. -/
theorem exists_mul_ma_lt_nondeterministic_dotProduct (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) <
        Nondeterministic.ecomplexityFun true (fun x y : BitString n => x ⬝ᵥ y)
          Set.univ Set.univ ∧
      (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) <
        Nondeterministic.ecomplexityFun false (fun x y : BitString n => x ⬝ᵥ y)
          Set.univ Set.univ := by
  refine ⟨2 ^ (4 * ((8 * 1 + 1 + 1) * max (C + 1) 1) ^ 2 + 100), fun n hn => ?_⟩
  set U := 3 * (Nat.sqrt n + 1) * (Nat.clog 2 (n + 1) + 4) + 1
  have hma_le : MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y) ≤ (U : ℕ∞) :=
    MAProtocol.ecomplexity_dotProduct_le n
  have hCU_lt : C * U < n - 1 := by
    have h : 1 * (C * U) + 1 < n := linear_mul_aw_bound_lt (A := 1) (B := 1) (C := C) hn
    omega
  constructor
  · calc (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y)
        ≤ (C : ℕ∞) * (U : ℕ∞) := mul_le_mul_right hma_le _
      _ = ((C * U : ℕ) : ℕ∞) := by norm_cast
      _ < ((n - 1 : ℕ) : ℕ∞) := Nat.cast_lt.mpr hCU_lt
      _ ≤ Nondeterministic.ecomplexityFun true (fun x y : BitString n => x ⬝ᵥ y)
            Set.univ Set.univ := Nondeterministic.le_ecomplexityFun_true_dotProduct n
  · calc (C : ℕ∞) * MAProtocol.ecomplexity (1 / 3) (fun x y : BitString n => x ⬝ᵥ y)
        ≤ (C : ℕ∞) * (U : ℕ∞) := mul_le_mul_right hma_le _
      _ = ((C * U : ℕ) : ℕ∞) := by norm_cast
      _ < (n : ℕ∞) := Nat.cast_lt.mpr (by omega)
      _ ≤ Nondeterministic.ecomplexityFun false (fun x y : BitString n => x ⬝ᵥ y)
            Set.univ Set.univ := Nondeterministic.le_ecomplexityFun_false_dotProduct n

end Separations

end Cslib.Communication

