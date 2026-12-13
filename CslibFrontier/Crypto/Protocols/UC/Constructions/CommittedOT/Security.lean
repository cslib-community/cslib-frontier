/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.HonestRun
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop1
import CslibFrontier.Crypto.Protocols.UC.Constructions.CommittedOT.Hop2

/-!
# Unconditional Statistical UC Security of Bidirectional Committed OT (`comOTProtocol`)

Combines Hop 1 (`eval_exec_comOTReal_eq_mid`, exact `0`-error intertwining via `midKernel`) and
Hop 2 (`closeTo_mid_ideal`, unconditional `3 * otCap κ * 2⁻¹ ^ κ` supermartingale escape bound),
with `comOTSim_polyBounded` to establish unconditional statistical UC realization of `fComOT`
in the 3-slot `(fHComAnd (comOTExtCap cap otCap), dynFotFwd, dynFotRev)`-hybrid model with zero
cryptographic assumptions and zero `fcoin` dependency.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_comOT_le`: concrete statistical distinguishing advantage
  `≤ 3 * otCap κ * 2⁻¹ ^ κ` against the dummy adversary, for every environment `Z`, static
  corruption set `C ⊆ Fin 2`, security parameter `κ`, and auxiliary input `z`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_comOT`: concrete `RealizesWithin` with straight-line
  simulator overhead `compSimPoly 6` and statistical error `3 * otCap κ * 2⁻¹ ^ κ`.
* `Cslib.Crypto.Protocols.UC.realizes_comOT`: unconditional `Realizes (comOTProtocol cap otCap)
  (fComOT cap otCap)` whenever `otCap` is polynomially bounded (`PolynomiallyBounded otCap`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Section 6.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.Probability
open scoped NNReal ENNReal

/-- Concrete advantage bound against the dummy adversary: for every environment `Z`, static
corruption set `C ⊆ Fin 2`, security parameter `κ`, and auxiliary input `z`, the straight-line
simulator `comOTSim cap otCap` achieves statistical distinguishing advantage at most
`3 * (otCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ` (zero cryptographic assumptions). -/
theorem advantage_comOT_le (cap otCap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 ComOTInput ComOTOutput
      (RoutedNetQ 2 ComOTInput ComOTFullNetQ) (RoutedNetR ComOTOutput ComOTFullNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (comOTProtocol cap otCap) (fComOT cap otCap).toProtocol
      (dummyAdversary 2 _ _) (comOTSim cap otCap) C Z κ z ≤
      3 * (otCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  have hclose : CloseTo
      (exec (comOTProtocol cap otCap) (dummyAdversary 2 _ _) C Z κ z).eval
      (exec (fComOT cap otCap).toProtocol (comOTSim cap otCap) C Z κ z).eval
      ((3 * (otCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ : ℝ≥0) : ℝ≥0∞) := by
    rw [exec_dummyAdversary, eval_exec_comOTReal_eq_mid]
    have hcast : ((3 * (otCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ : ℝ≥0) : ℝ≥0∞) =
        3 * (otCap κ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
      push_cast
      rfl
    rw [hcast]
    exact closeTo_mid_ideal cap otCap κ C (Z κ z)
  exact ENNReal.coe_le_coe.mp (Game.closeTo_iff_coe_advantage_le.mp hclose)

/-- Concrete unconditional statistical UC realization of `fComOT cap otCap` in the 3-slot
`(fHComAnd (comOTExtCap cap otCap), dynFotFwd, dynFotRev)`-hybrid model with straight-line
black-box simulator overhead `compSimPoly 6` and statistical error `3 * otCap κ * 2⁻¹ ^ κ`,
independent of adversary and environment call budgets. -/
theorem realizesWithin_comOT (cap otCap : ℕ → ℕ) :
    RealizesWithin (comOTProtocol cap otCap) (fComOT cap otCap)
      (compSimPoly 6) (fun _ _ κ => 3 * (otCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  have hdummy : EmulatesDummyWithin (comOTProtocol cap otCap) (fComOT cap otCap).toProtocol
      6 (fun _ κ => 3 * (otCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
    ⟨comOTSim cap otCap, comOTSim_polyBounded cap otCap,
      fun C Z _ _ κ z => advantage_comOT_le cap otCap C Z κ z⟩
  exact hdummy.emulatesWithin

/-- Unconditional statistical UC realization of bidirectional committed 1-out-of-2 oblivious
transfer `fComOT cap otCap` in the 3-slot `(fHComAnd (comOTExtCap cap otCap), dynFotFwd,
dynFotRev)`-hybrid model whenever the OT slot capacity `otCap` is polynomially bounded, with zero
cryptographic assumptions and zero `fcoin` dependency.

*Source.* Cut-and-choose committed 1-out-of-2 oblivious transfer with XOR privacy amplification,
binary-counter majority combiner, and Beaver linear derandomization in the UC
`(fHComAnd, fot)`-hybrid model ([Canetti2020], Sections 4 and 6; [CanettiFischlin2001], Figure 2),
specialized to this library's call-bounded static-corruption statistical UC framework
(`UC.Realizes`). -/
theorem realizes_comOT {cap otCap : ℕ → ℕ} (hotCap : PolynomiallyBounded otCap) :
    Realizes (comOTProtocol cap otCap) (fComOT cap otCap) := by
  refine (realizesWithin_comOT cap otCap).emulates fun _ _ => ?_
  have hneg : Negligible (fun κ => (otCap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
    simpa only [inv_pow] using hotCap.negligible_mul_inv_two_pow
  simpa only [mul_assoc] using hneg.const_mul 3

/-! ### Concrete boundary examples -/

/-- Forward (`0 → 1`) honest-run completeness with choice bit `c = false`, `b0 = true`, `b1 = false`
at concrete capacities `cap = 4`, `otCap = 2`, and `κ = 1`. -/
private example :
    (exec (comOTProtocol (fun _ => 4) (fun _ => 2)) (dummyAdversary 2 _ _) ∅
      (comOTHonestEnv (fun _ => 4) 0 0 0 1 0 1 true false false) 1 []).eval = PMF.pure true :=
  eval_exec_comOTHonestEnv (fun _ => 4) (fun _ => 2) 1 0 0 0 1 0 1 true false false
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) []

/-- Forward (`0 → 1`) honest-run completeness with choice bit `c = true`, `b0 = true`, `b1 = false`
at concrete capacities `cap = 4`, `otCap = 2`, and `κ = 1`. -/
private example :
    (exec (comOTProtocol (fun _ => 4) (fun _ => 2)) (dummyAdversary 2 _ _) ∅
      (comOTHonestEnv (fun _ => 4) 0 0 0 1 0 1 true false true) 1 []).eval = PMF.pure true :=
  eval_exec_comOTHonestEnv (fun _ => 4) (fun _ => 2) 1 0 0 0 1 0 1 true false true
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) []

/-- Reverse (`1 → 0`) honest-run completeness with choice bit `c = true`, `b0 = false`, `b1 = true`
at concrete capacities `cap = 4`, `otCap = 2`, and `κ = 1`. -/
private example :
    (exec (comOTProtocol (fun _ => 4) (fun _ => 2)) (dummyAdversary 2 _ _) ∅
      (comOTHonestEnv (fun _ => 4) 1 1 0 1 0 1 false true true) 1 []).eval = PMF.pure true :=
  eval_exec_comOTHonestEnv (fun _ => 4) (fun _ => 2) 1 1 1 0 1 0 1 false true true
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) []

/-- Concrete unconditional `Realizes` instance for constant capacities `cap = 4`, `otCap = 2`. -/
private example :
    Realizes (comOTProtocol (fun _ => 4) (fun _ => 2)) (fComOT (fun _ => 4) (fun _ => 2)) :=
  realizes_comOT (PolynomiallyBounded.const 2)

end Cslib.Crypto.Protocols.UC
