/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.SelfReduction.Family
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Event

/-!
# Concrete self-reduction, amplification, and finite-group transfers for DL, CDH, and DDH

This module lifts the discrete-logarithm and Diffie–Hellman random self-reductions of
`CslibFrontier/Crypto/Computational/DiffieHellman/SelfReduction/Family.lean` and the fixed-group
DL ≤ CDH ≤ DDH + `1 / q` bounds of
`CslibFrontier/Crypto/Computational/DiffieHellman/Finite.lean` to resource-indexed
`Cslib.Crypto.Game.SuccWithin` and `Cslib.Crypto.Game.IndistinguishableWithin`:

1. **Concrete DL and CDH worst-case / average-case transfers
   (`discreteLog_succWithin_of_dlWorstCase`, `dlWorstCase_succWithin_of_discreteLog`,
   `cdh_succWithin_of_cdhWorstCase`, `cdhWorstCase_succWithin_of_cdh`)**:
   Concrete `Game.SuccWithin` transfers with exact `1 / 2 ^ n` (DL) and `2 / 2 ^ n` (CDH)
   `sampleExp` statistical losses.
2. **Concrete worst-case retry amplification (`dlSelfReduceRetryErrorGame`,
   `dlSelfReduceRetry_error_succWithin`)**:
   Lifts `discreteLogAdversary_dlSelfReduceRetryAdversary_error_le_pow` to a `Game.SuccWithin`
   error bound `(1 / 2 : ℝ≥0) ^ n` on every instance `α n • g` after `n * (2 * invEps n)` attempts
   when the underlying adversary succeeds with probability at least `1 / invEps n`.
3. **Finite-group `DL ≤ CDH ≤ DDH + 1 / q` transfers
   (`dl_succWithin_of_cdh`, `cdh_succWithin_of_ddh_add`)**:
   Concrete `Game.SuccWithin` transfers over fixed finite groups `(G n, q n, g n)` whenever
   `fun c : ZMod (q n) => c • g n` is injective.

**Scope note:** The conditional transfer lemmas above are finite reduction step helpers
transferring a caller-supplied `(Within, ε)` premise through the corresponding constructed
reduction; meaningful computational bounds require `Within` to charge adversary descriptions
and runtime rather than transition bounds alone.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 and Section 10.5.1 (Theorem 10.2, Exercise 10.6, Attack Games 10.4–10.6).
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Worst-case vs. average-case DL and CDH `Game.SuccWithin` transfers -/

/-- Conditional reduction step helper: transfers a concrete `(WCWithin, ε)` bound on
`F.dlWorstCaseGame setup α` through `F.dlSelfReduceAdversary` to a concrete
`(DLWithin, fun n r => ε n (mapRes n r) + 1 / 2 ^ n)` bound on `F.discreteLogGame setup`. -/
theorem discreteLog_succWithin_of_dlWorstCase (F : PrimeOrderGroupFamily)
    {WCResource DLResource : Type*}
    (setup : ℕ → PMF F.Desc) (α : ∀ d : F.Desc, ZMod (F.order d))
    (WCWithin : ℕ → WCResource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop)
    (DLWithin : ℕ → DLResource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop)
    (ε : ℕ → WCResource → ℝ≥0)
    (hWC : Game.SuccWithin (F.dlWorstCaseGame setup α) WCWithin ε)
    (mapRes : ℕ → DLResource → WCResource)
    (hwithin : ∀ n r adv, DLWithin n r adv →
      WCWithin n (mapRes n r) (F.dlSelfReduceAdversary adv)) :
    Game.SuccWithin (F.discreteLogGame setup) DLWithin
      (fun n r => ε n (mapRes n r) + 1 / 2 ^ n) := by
  refine (Game.SuccWithin.of_reduction hWC F.dlSelfReduceAdversary mapRes
    (fun _ _ => 1) (fun n _ => 1 / 2 ^ n) hwithin fun n r adv _ => ?_).mono fun n r => by simp
  simpa only [one_mul] using F.succProbability_discreteLogGame_le_dlWorstCaseGame setup α adv n

/-- Conditional reduction step helper: transfers a concrete `(DLWithin, ε)` bound on
`F.discreteLogGame setup` to
`fun adv n => F.dlWorstCaseGame setup α (F.dlSelfReduceAdversary adv) n`
with `1 / 2 ^ n` sampling loss. -/
theorem dlWorstCase_succWithin_of_discreteLog (F : PrimeOrderGroupFamily)
    {DLResource TargetResource : Type*}
    (setup : ℕ → PMF F.Desc) (α : ∀ d : F.Desc, ZMod (F.order d))
    (DLWithin : ℕ → DLResource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop)
    (TargetWithin : ℕ → TargetResource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop)
    (ε : ℕ → DLResource → ℝ≥0)
    (hDL : Game.SuccWithin (F.discreteLogGame setup) DLWithin ε)
    (mapRes : ℕ → TargetResource → DLResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv → DLWithin n (mapRes n r) adv) :
    Game.SuccWithin
      (fun adv n => F.dlWorstCaseGame setup α (F.dlSelfReduceAdversary adv) n)
      TargetWithin (fun n r => ε n (mapRes n r) + 1 / 2 ^ n) := by
  intro n r adv hA
  have hle := F.advantage_dlWorstCaseGame_discreteLogGame_le setup α adv n
  have hsucc := Game.succProbability_le_add_of_advantage_le hle
  exact hsucc.trans (add_le_add (hDL n (mapRes n r) adv (hwithin n r adv hA)) le_rfl)

/-- Error-event Boolean game for `n * (2 * invEps n)` checked attempts of
`dlSelfReduceRetryAdversary` on the group element `α n • F.generator (d n)`: outputs `true` iff
the game reads an exponent other than `α n`. -/
@[expose] noncomputable def dlSelfReduceRetryErrorGame (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (α : ∀ n, ZMod (F.order (d n))) (invEps : ℕ → ℕ)
    (adv : ℕ → F.Desc × List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  (ProbComp.eval (F.discreteLogAdversary
      (F.dlSelfReduceRetryAdversary adv (fun m => m * (2 * invEps m))) n (d n)
      (α n • F.generator (d n)))).map
    fun x => decide (x ≠ α n)

/-- **Concrete worst-case DL retry amplification (`Game.SuccWithin`)**: for every adversary
family in `Within` whose discrete-logarithm success probability in `d n` is at least `1 / invEps n`
with `1 / 2 ^ n ≤ 1 / (2 * invEps n)`, the `n * (2 * invEps n)`-attempt retry loop errs on any
worst-case instance `α n • F.generator (d n)` with probability at most `(1 / 2 : ℝ≥0) ^ n`. -/
theorem dlSelfReduceRetry_error_succWithin (F : PrimeOrderGroupFamily) {Resource : Type*}
    (d : ℕ → F.Desc) (α : ∀ n, ZMod (F.order (d n))) (invEps : ℕ → ℕ)
    (Within : ℕ → Resource → (ℕ → F.Desc × List Bool → ProbComp (List Bool)) → Prop)
    (hadv : ∀ n r adv, Within n r adv →
      1 / (invEps n : ℝ) ≤
        Game.succProbability (F.discreteLogGame (fun _ => PMF.pure (d n)) adv n))
    (hmod : ∀ n r adv, Within n r adv → 1 / (2 ^ n : ℝ) ≤ 1 / (2 * (invEps n : ℝ))) :
    Game.SuccWithin (dlSelfReduceRetryErrorGame F d α invEps) Within
      (fun n _ => (1 / 2 : ℝ≥0) ^ n) := by
  intro n r adv hW
  have hreal := F.discreteLogAdversary_dlSelfReduceRetryAdversary_error_le_pow adv invEps n (d n)
    (α n) (hadv n r adv hW) (hmod n r adv hW)
  have hprob :
      (Game.succProbability (dlSelfReduceRetryErrorGame F d α invEps adv n) : ℝ) =
        ((ProbComp.eval (F.discreteLogAdversary
          (F.dlSelfReduceRetryAdversary adv (fun m => m * (2 * invEps m))) n (d n)
          (α n • F.generator (d n)))).toOuterMeasure {x | x ≠ α n}).toReal := by
    rw [dlSelfReduceRetryErrorGame, Game.succProbability]
    have hmap :
        ((ProbComp.eval (F.discreteLogAdversary
            (F.dlSelfReduceRetryAdversary adv (fun m => m * (2 * invEps m))) n (d n)
            (α n • F.generator (d n)))).map fun x => decide (x ≠ α n)) true =
          (ProbComp.eval (F.discreteLogAdversary
            (F.dlSelfReduceRetryAdversary adv (fun m => m * (2 * invEps m))) n (d n)
            (α n • F.generator (d n)))).toOuterMeasure {x | x ≠ α n} := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      exact tsum_congr fun x => by by_cases hx : x ≠ α n <;> simp [hx]
    rw [hmap]
    rfl
  rw [← NNReal.coe_le_coe, hprob]
  exact hreal.trans (le_of_eq (by push_cast; rfl))

/-- Conditional reduction step helper: transfers a concrete `(WCWithin, ε)` bound on
`F.cdhWorstCaseGame setup α β` through `F.cdhSelfReduceAdversary` to a concrete
`(CDHWithin, fun n r => ε n (mapRes n r) + 2 / 2 ^ n)` bound on `F.cdhGame setup`. -/
theorem cdh_succWithin_of_cdhWorstCase (F : PrimeOrderGroupFamily)
    {WCResource CDHResource : Type*}
    (setup : ℕ → PMF F.Desc) (α β : ∀ d : F.Desc, ZMod (F.order d))
    (WCWithin : ℕ → WCResource → F.CDHAdversary → Prop)
    (CDHWithin : ℕ → CDHResource → F.CDHAdversary → Prop)
    (ε : ℕ → WCResource → ℝ≥0)
    (hWC : Game.SuccWithin (F.cdhWorstCaseGame setup α β) WCWithin ε)
    (mapRes : ℕ → CDHResource → WCResource)
    (hwithin : ∀ n r adv, CDHWithin n r adv →
      WCWithin n (mapRes n r) (F.cdhSelfReduceAdversary adv)) :
    Game.SuccWithin (F.cdhGame setup) CDHWithin
      (fun n r => ε n (mapRes n r) + 2 / 2 ^ n) := by
  refine (Game.SuccWithin.of_reduction hWC F.cdhSelfReduceAdversary mapRes
    (fun _ _ => 1) (fun n _ => 2 / 2 ^ n) hwithin fun n r adv _ => ?_).mono fun n r => by simp
  simpa only [one_mul] using F.succProbability_cdhGame_le_cdhWorstCaseGame setup α β adv n

/-- Conditional reduction step helper: transfers a concrete `(CDHWithin, ε)` bound on
`F.cdhGame setup` to `fun adv n => F.cdhWorstCaseGame setup α β (F.cdhSelfReduceAdversary adv) n`
with `2 / 2 ^ n` sampling loss. -/
theorem cdhWorstCase_succWithin_of_cdh (F : PrimeOrderGroupFamily)
    {CDHResource TargetResource : Type*}
    (setup : ℕ → PMF F.Desc) (α β : ∀ d : F.Desc, ZMod (F.order d))
    (CDHWithin : ℕ → CDHResource → F.CDHAdversary → Prop)
    (TargetWithin : ℕ → TargetResource → F.CDHAdversary → Prop)
    (ε : ℕ → CDHResource → ℝ≥0)
    (hCDH : Game.SuccWithin (F.cdhGame setup) CDHWithin ε)
    (mapRes : ℕ → TargetResource → CDHResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv → CDHWithin n (mapRes n r) adv) :
    Game.SuccWithin (fun adv n => F.cdhWorstCaseGame setup α β (F.cdhSelfReduceAdversary adv) n)
      TargetWithin (fun n r => ε n (mapRes n r) + 2 / 2 ^ n) := by
  intro n r adv hA
  have hle := F.advantage_cdhWorstCaseGame_cdhGame_le setup α β adv n
  have hsucc := Game.succProbability_le_add_of_advantage_le hle
  exact hsucc.trans (add_le_add (hCDH n (mapRes n r) adv (hwithin n r adv hA)) le_rfl)

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.FiniteGroup

open Probability
open scoped NNReal

/-! ### 2. Fixed-group `Game.SuccWithin` chain (`DL ≤ CDH ≤ DDH + 1/q`) and `g = 0` break -/

/-- Fixed-group discrete-logarithm game family over `(G n, q n, g n)`. -/
@[expose] noncomputable def dlGameFam {G : ℕ → Type} [∀ n, AddCommGroup (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    (A : ∀ n, G n → ProbComp (ZMod (q n))) (n : ℕ) : Game :=
  ProbComp.eval (dlExperiment (q n) (g n) (A n))

/-- Fixed-group Computational Diffie–Hellman game family over `(G n, q n, g n)`. -/
@[expose] noncomputable def cdhGameFam {G : ℕ → Type} [∀ n, AddCommGroup (G n)]
    [∀ n, DecidableEq (G n)] (q : ℕ → ℕ) [∀ n, NeZero (q n)]
    [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    (A : ∀ n, G n → G n → ProbComp (G n)) (n : ℕ) : Game :=
  ProbComp.eval (cdhExperiment (q n) (g n) (A n))

/-- Fixed-group real Decisional Diffie–Hellman game family over `(G n, q n, g n)`. -/
@[expose] noncomputable def ddhRealGameFam {G : ℕ → Type} [∀ n, AddCommGroup (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    (D : ∀ n, G n → G n → G n → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (ddhRealExperiment (q n) (g n) (D n))

/-- Fixed-group random Decisional Diffie–Hellman game family over `(G n, q n, g n)`. -/
@[expose] noncomputable def ddhRandomGameFam {G : ℕ → Type} [∀ n, AddCommGroup (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    (D : ∀ n, G n → G n → G n → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (ddhRandomExperiment (q n) (g n) (D n))

/-- Conditional reduction step helper: transfers a concrete `(CDHWithin, ε)` CDH bound with zero
loss to `dlGameFam q g` through `dlToCDH`. -/
theorem dl_succWithin_of_cdh {G : ℕ → Type} {CDHResource DLResource : Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    (CDHWithin : ℕ → CDHResource → (∀ n, G n → G n → ProbComp (G n)) → Prop)
    (DLWithin : ℕ → DLResource → (∀ n, G n → ProbComp (ZMod (q n))) → Prop)
    (ε : ℕ → CDHResource → ℝ≥0)
    (hCDH : Game.SuccWithin (cdhGameFam q g) CDHWithin ε)
    (mapRes : ℕ → DLResource → CDHResource)
    (hwithin : ∀ n r A, DLWithin n r A → CDHWithin n (mapRes n r) (fun k => dlToCDH (A k))) :
    Game.SuccWithin (dlGameFam q g) DLWithin (fun n r => ε n (mapRes n r)) := by
  refine (Game.SuccWithin.of_reduction hCDH (fun A k => dlToCDH (A k)) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun n r A _ => ?_).mono fun n r => by simp
  simpa only [dlGameFam, cdhGameFam, dlAdvantage, cdhAdvantage, Experiment.succProbability, one_mul,
    add_zero] using dlAdvantage_le_cdhAdvantage_dlToCDH (q n) (g n) (A n)

/-- Conditional reduction step helper: transfers a concrete `(DDHWithin, ε)` DDH bound to
`cdhGameFam q g` with additive `1 / q n` error whenever `fun c : ZMod (q n) => c • g n` is
injective. -/
theorem cdh_succWithin_of_ddh_add {G : ℕ → Type} {DDHResource CDHResource : Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, DecidableEq (G n)]
    (q : ℕ → ℕ) [∀ n, NeZero (q n)] [∀ n, Module (ZMod (q n)) (G n)] (g : ∀ n, G n)
    (hg : ∀ n, Function.Injective fun c : ZMod (q n) => c • g n)
    (DDHWithin : ℕ → DDHResource → (∀ n, G n → G n → G n → ProbComp Bool) → Prop)
    (CDHWithin : ℕ → CDHResource → (∀ n, G n → G n → ProbComp (G n)) → Prop)
    (ε : ℕ → DDHResource → ℝ≥0)
    (hDDH : Game.IndistinguishableWithin (ddhRealGameFam q g) (ddhRandomGameFam q g) DDHWithin ε)
    (mapRes : ℕ → CDHResource → DDHResource)
    (hwithin : ∀ n r A, CDHWithin n r A →
      DDHWithin n (mapRes n r) (fun k => cdhToDDH (A k))) :
    Game.SuccWithin (cdhGameFam q g) CDHWithin
      (fun n r => ε n (mapRes n r) + 1 / (q n : ℝ≥0)) := by
  intro n r A hA
  have hle := cdhAdvantage_le_ddhAdvantage_cdhToDDH_add (q n) (g n) (hg n) (A n)
  have hddh := hDDH n (mapRes n r) (fun k => cdhToDDH (A k)) (hwithin n r A hA)
  exact hle.trans (add_le_add hddh le_rfl)

end Cslib.Crypto.FiniteGroup
