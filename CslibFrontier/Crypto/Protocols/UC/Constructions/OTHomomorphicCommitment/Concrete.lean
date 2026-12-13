/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

import CslibFrontier.Crypto.Game.Mixture
public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Security
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Protocol
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimCore
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.MultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.UpdateSimp

/-!
# Concrete Call-Bounded UC Security of `fHCom`, `fHCom2`, and `fHComAnd`

Non-asymptotic, explicit call-budgeted UC emulation bounds, protocol/simulator activation cost
formulas, corruption-pattern analyses, non-vacuity checks, and sharpness witnesses for the
unconditional XOR-homomorphic commitment and committed-AND stack (`fHCom`, `fHCom2`, `fHComAnd`)
in the statistical, call-bounded, fixed-party, static-corruption, pull-only UC model.

Every theorem in this file operates for **arbitrary** capacity schedules `cap : ℕ → ℕ` (without
requiring `PolynomiallyBounded cap`, since `hComProtocol0` and `stringOTProtocol` depend on
`cap κ` only at the current security parameter `κ`).

## Corruption-pattern structure

For two-party `fHCom sender cap` and `fHCom2 cap`, the static corruption set `C : Finset (Fin 2)`
falls into four cases:

1. `C = ∅` or `C = Finset.univ`: in both the `fotFixedLen`-hybrid (`hComProtocolOfFotFixedLen`,
   `hCom2ProtocolOfFotFixedLen`) and the 1-out-of-2 bit-OT hybrid (`hComProtocolOfFot`,
   `hCom2ProtocolOfFot`), simulation is **exact** (error `0`).
2. `C = {sender}`: only the one-sided `hCom0` cheating-committer error
   `((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ` (and in `hCom2ProtocolOfFot`, the opposite-direction
   `stringOT` privacy-amplification term `((b + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ (κ + 1)`) arises.
3. `C = {1 - sender}`: `hCom0` itself has error `0`, and only the dynamic `stringOT` reduction
   contributes `((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ (κ + 1)`.
4. Crucially, `C` cannot equal `{0}` and `{1}` simultaneously, so `hCom2` incurs only one copy of
   the `fHCom` error and (under `fot Bool`) one copy of the `stringOT` error, rather than `2 *`.

For `hComAndProtocolOfFot cap`, composing `comAndHybrid cap` adds `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`
across all `C` (plus `hCom2FotError` on single-party corruptions `{0}` or `{1}`).

## Non-vacuity and sharpness

* **Realizability / non-vacuity:** at `cap := fun κ => κ + 4`, `κ = 80`, `qA = 4`, `qZ = 340`,
  `hCom0HonestEnv 0 1 true false 80 []` lies strictly within `ucWithinCalls 80 340`, runs with
  output `true` (`eval = PMF.pure true`), and both `hComFixedLenError 0 {0} 80 < 1` and
  `hComAndFotError cap {0} 80 (ucAbsorbBound 340 4) < 1`.
* **Soundness sharpness (`κ = 0`):** at `κ = 0`, `C = {0}`, `cap := fun _ => 3`, the explicit
  18-call environment `comAndCheatEnv` convinces honest party `1` of a false AND proof on
  `(true, true, false)` in `comAndProtocol cap` with probability `1`, whereas `(fHComAnd cap)`
  maintains `AndConsistent` across all simulators `S`, yielding exact `advantage = 1` and refuting
  `Game.IndistinguishableWithin`, `ConcreteWitness`, and `ConcreteEmulates` whenever `ε < 1`.

## Main results

* `Cslib.Crypto.Protocols.UC.ucCallProfile`,
  `Cslib.Crypto.Protocols.UC.concreteWitness_of_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.concreteEmulates_of_dummy_indistinguishableWithin`: call-budgeted
  `ConcreteProfile` / `ConcreteWitness` / `ConcreteEmulates` bridges.
* `Cslib.Crypto.Protocols.UC.stringOTProtocol_isBounded`,
  `Cslib.Crypto.Protocols.UC.hComProtocolOfFotFixedLen_isBounded`,
  `Cslib.Crypto.Protocols.UC.hComProtocolOfFot_isBounded`,
  `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFotFixedLen_isBounded`,
  `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFot_isBounded`,
  `Cslib.Crypto.Protocols.UC.hComAndProtocolOfFot_isBounded`: protocol activation call budgets
  for arbitrary `len, cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.hComProtocolOfFotFixedLen_dummy_exists`,
  `Cslib.Crypto.Protocols.UC.hComProtocolOfFot_dummy_exists`,
  `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFotFixedLen_dummy_exists`,
  `Cslib.Crypto.Protocols.UC.hCom2ProtocolOfFot_dummy_exists`,
  `Cslib.Crypto.Protocols.UC.comAndProtocol_dummy_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.hComAndProtocolOfFot_dummy_exists` (and their `ConcreteWitness`
  and `ConcreteEmulates` theorems): explicit concrete UC emulation bounds across all corruption
  patterns.
* `Cslib.Crypto.Protocols.UC.hCom0HonestEnv_nonvacuous_regime`: concrete `< 1` regime check.
* `Cslib.Crypto.Protocols.UC.advantage_comAndCheatEnv_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_indistinguishableWithin_comAndCheatEnv`,
  `Cslib.Crypto.Protocols.UC.not_concreteWitness_comAndCheatEnv`,
  `Cslib.Crypto.Protocols.UC.not_concreteEmulates_comAndCheatEnv`: exact `1`-advantage soundness
  sharpness at `κ = 0`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Call-budgeted `ConcreteProfile` and `ConcreteWitness` / `ConcreteEmulates` bridges -/

section ConcreteProfileBridge

/-- Concrete UC call-budget profile parameterized by an adversary per-activation call budget
`qA : ℕ → ℕ`, admitting environments `Z` whose queries at `(κ, z)` are bounded by `qZ : ℕ`. -/
@[expose] def ucCallProfile (n : ℕ) (I O NQ NR Q R : Type) (qA : ℕ → ℕ) :
    Computational.ConcreteProfile n I O NQ NR Q R ℕ where
  adversary A := ∀ κ C, (A κ C).IsBounded (qA κ)
  tester κ qZ _ _ Z _ := ∀ z, OracleComp.IsQueryBounded (Z κ z) qZ

/-- Any concrete `Game.IndistinguishableWithin` bound under `ucWithinCalls` yields a
`ConcreteWitness` between `ucCallProfile` endpoints against arbitrary auxiliary samplers. -/
theorem concreteWitness_of_indistinguishableWithin {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {π : Protocol n I O N₁ R₁} {φ : Protocol n I O N₂ R₂}
    {A : ExecAdversary n I O N₁ R₁ Q R} {S : ExecAdversary n I O N₂ R₂ Q R}
    {qA qS : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : ∀ κ C, (S κ C).IsBounded (qS κ))
    (hInd : Game.IndistinguishableWithin (ucGame π A) (ucGame φ S) ucWithinCalls ε) :
    Computational.ConcreteWitness
      (ucCallProfile n I O N₁ R₁ Q R qA)
      (ucCallProfile n I O N₂ R₂ Q R qS)
      π φ A S (fun _ qZ => qZ) ε := by
  refine ⟨hS, fun _ _ _ _ _ hz => hz, fun κ qZ C Z draw hZ => ?_⟩
  rw [← ENNReal.coe_le_coe]
  refine (Game.coe_advantage_bind_le_tsum (draw κ).eval
    (fun z => (exec π A C Z κ z).eval) (fun z => (exec φ S C Z κ z).eval)).trans ?_
  have hterm : ∀ z, (draw κ).eval z *
      (Game.advantage (exec π A C Z κ z).eval (exec φ S C Z κ z).eval : ℝ≥0∞) ≤
      (draw κ).eval z * (ε κ qZ : ℝ≥0∞) := fun z =>
    mul_le_mul' le_rfl (ENNReal.coe_le_coe.mpr (hInd κ qZ ⟨C, Z, z⟩ (hZ z)))
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Dummy-adversary specialization of `concreteWitness_of_indistinguishableWithin`. -/
theorem concreteWitness_dummy_of_indistinguishableWithin {n : ℕ} {I O N₁ R₁ N₂ R₂ : Type}
    {π : Protocol n I O N₁ R₁} {φ : Protocol n I O N₂ R₂}
    {S_D : Adversary n (RoutedNetQ n I N₁) (RoutedNetR O R₁)
      (RoutedNetQ n I N₂) (RoutedNetR O R₂)}
    {qD : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    Computational.ConcreteWitness
      (ucCallProfile n I O N₁ R₁ (RoutedNetQ n I N₁) (RoutedNetR O R₁) (fun _ => 1))
      (ucCallProfile n I O N₂ R₂ (RoutedNetQ n I N₁) (RoutedNetR O R₁) qD)
      π φ (dummyAdversary n _ _) S_D (fun _ qZ => qZ) ε :=
  concreteWitness_of_indistinguishableWithin hS hInd

/-- Black-box lifting of a dummy-adversary `Game.IndistinguishableWithin` bound to a
`ConcreteEmulates` relation against any `qA`-bounded adversary `A`. -/
theorem concreteEmulates_of_dummy_indistinguishableWithin {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {π : Protocol n I O N₁ R₁} {φ : Protocol n I O N₂ R₂}
    {S_D : Adversary n (RoutedNetQ n I N₁) (RoutedNetR O R₁)
      (RoutedNetQ n I N₂) (RoutedNetR O R₂)}
    {qD qA : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : ∀ κ C, (S_D κ C).IsBounded (qD κ))
    (hInd : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S_D) ucWithinCalls ε) :
    Computational.ConcreteEmulates
      (ucCallProfile n I O N₁ R₁ Q R qA)
      (ucCallProfile n I O N₂ R₂ Q R (fun κ => ucCompSimBound (qD κ) (qA κ)))
      π φ (fun _ qZ => qZ) (fun κ qZ => ε κ (ucAbsorbBound qZ (qA κ))) := by
  intro A hA
  obtain ⟨hcomp, hgame⟩ := compSim_indistinguishableWithin hS hInd A hA
  exact ⟨compSim S_D A, concreteWitness_of_indistinguishableWithin hcomp hgame⟩

/-- Corruption-pattern-indexed `ConcreteProfile` admitting only tests at static corruption set
`C`. -/
@[expose] def ucFixedCorruptCallProfile (n : ℕ) (I O NQ NR Q R : Type)
    (C : Finset (Fin n)) (qA : ℕ → ℕ) :
    Computational.ConcreteProfile n I O NQ NR Q R ℕ where
  adversary A := ∀ κ C', (A κ C').IsBounded (qA κ)
  tester κ qZ _ C' Z _ := C' = C ∧ ∀ z, OracleComp.IsQueryBounded (Z κ z) qZ

/-- Black-box lifting of a corruption-pattern-specific dummy-adversary bound to `ConcreteEmulates`
over `ucFixedCorruptCallProfile ... C qA`. -/
theorem concreteEmulates_fixedC_of_dummy_bound {n : ℕ} {I O N₁ R₁ N₂ R₂ Q R : Type}
    {π : Protocol n I O N₁ R₁} {φ : Protocol n I O N₂ R₂}
    {S_D : Adversary n (RoutedNetQ n I N₁) (RoutedNetR O R₁)
      (RoutedNetQ n I N₂) (RoutedNetR O R₂)}
    {qD qA : ℕ → ℕ} {ε : Finset (Fin n) → ℕ → ℕ → ℝ≥0} (C : Finset (Fin n))
    (hS : ∀ κ C', (S_D κ C').IsBounded (qD κ))
    (hbound : ∀ κ qZ Z z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage π φ (dummyAdversary n _ _) S_D C Z κ z ≤ ε C κ qZ) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile n I O N₁ R₁ Q R C qA)
      (ucCallProfile n I O N₂ R₂ Q R (fun κ => ucCompSimBound (qD κ) (qA κ)))
      π φ (fun _ qZ => qZ) (fun κ qZ => ε C κ (ucAbsorbBound qZ (qA κ))) := by
  intro A hA
  have hcomp : ∀ κ C', (compSim S_D A κ C').IsBounded (ucCompSimBound (qD κ) (qA κ)) :=
    fun κ C' => (hA κ C').comp (hS κ C')
  refine ⟨compSim S_D A, hcomp, fun _ _ _ _ _ h => h.2, fun κ qZ C' Z draw ⟨hC, hZ⟩ => ?_⟩
  rcases hC with rfl
  rw [← ENNReal.coe_le_coe]
  refine (Game.coe_advantage_bind_le_tsum (draw κ).eval
    (fun z => (exec π A C' Z κ z).eval) (fun z => (exec φ (compSim S_D A) C' Z κ z).eval)).trans ?_
  have hterm : ∀ z, (draw κ).eval z *
      (Game.advantage (exec π A C' Z κ z).eval
        (exec φ (compSim S_D A) C' Z κ z).eval : ℝ≥0∞) ≤
      (draw κ).eval z * (ε C' κ (ucAbsorbBound qZ (qA κ)) : ℝ≥0∞) := fun z => by
    refine mul_le_mul' le_rfl (ENNReal.coe_le_coe.mpr ?_)
    change advantage π φ A (compSim S_D A) C' Z κ z ≤ ε C' κ (ucAbsorbBound qZ (qA κ))
    rw [advantage_compSim]
    exact hbound κ (ucAbsorbBound qZ (qA κ)) (absorbAdversary C' A Z) z
      (ucWithinCalls_ucAbsorbTest (test := ⟨C', Z, z⟩) (hA κ C') (hZ z))
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end ConcreteProfileBridge

/-! ### 2. Explicit activation call-budget helpers -/

section ActivationBudgets

private theorem isBounded_embedPair {n : ℕ} {In Out NQ NR : Type}
    {π : Protocol 2 In Out NQ NR} {p0 p1 : Fin n} (hne : p0 ≠ p1)
    {κ q : ℕ} {C : Finset (Fin n)}
    (h : (π κ (pairCorrupt p0 p1 hne C)).IsBounded q) :
    (π.embedPair p0 p1 hne κ C).IsBounded q := by
  let π₀ : Protocol 2 In Out NQ NR := fun _ _ => π κ (pairCorrupt p0 p1 hne C)
  have hπ₀ : Protocol.PolyBounded π₀ (Polynomial.C q) := fun _ _ => by
    simpa [π₀, Polynomial.eval_C] using h
  change (π₀.embedPair p0 p1 hne κ C).IsBounded q
  simpa [Polynomial.eval_C] using (hπ₀.embedPair p0 p1 hne κ C)

/-- Per-activation call budget of `hComSim0 cap` (`4 * κ + 3`). -/
@[expose] def hComSimBudget (κ : ℕ) : ℕ :=
  4 * κ + 3

/-- Per-activation call budget of `stringOTSim len` (`8`). -/
@[expose] def stringOTSimBudget : ℕ :=
  8

/-- Per-activation dummy-simulator call budget of `hComProtocolOfFot sender cap` (`72 * κ + 71`).
-/
@[expose] def hComFotDummySimBudget (κ : ℕ) : ℕ :=
  ucCompSimBound (hComSimBudget κ) (2 * stringOTSimBudget + 1)

/-- Per-activation dummy-simulator call budget of `hCom2ProtocolOfFotFixedLen cap`
(`16 * κ + 15`). -/
@[expose] def hCom2FotFixedLenDummySimBudget (κ : ℕ) : ℕ :=
  ucCompSimBound 1 (ucMultiSimBound 2 (hComSimBudget κ))

/-- Per-activation dummy-simulator call budget of `hCom2ProtocolOfFot cap` (`288 * κ + 287`). -/
@[expose] def hCom2FotDummySimBudget (κ : ℕ) : ℕ :=
  ucCompSimBound 1 (ucMultiSimBound 2 (hComFotDummySimBudget κ))

/-- Per-activation call budget of `comAndSim cap` (`κ + 2`). -/
@[expose] def comAndSimBudget (κ : ℕ) : ℕ :=
  κ + 2

/-- Per-activation dummy-simulator call budget of `hComAndProtocolOfFot cap`. -/
@[expose] def hComAndFotDummySimBudget (κ : ℕ) : ℕ :=
  ucCompSimBound (comAndSimBudget κ) (hCom2FotDummySimBudget κ + 1)

/-- Per-activation call budget of `stringOTProtocol len` for an arbitrary length schedule `len`. -/
@[expose] def stringOTProtocolBudget (len : ℕ → ℕ) (κ : ℕ) : ℕ :=
  8 * len κ + 3 * κ + 6

/-- Per-activation call budget of `hComProtocolOfFot sender cap` for an arbitrary `cap`. -/
@[expose] def hComFotProtocolBudget (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  (8 * κ + 3) * (16 * cap κ + 22 * κ + 13)

/-- Per-activation call budget of `hCom2ProtocolOfFotFixedLen cap` (`48 * κ + 14`). -/
@[expose] def hCom2FotFixedLenProtocolBudget (κ : ℕ) : ℕ :=
  48 * κ + 14

/-- Per-activation call budget of `hCom2ProtocolOfFot cap` for an arbitrary `cap`. -/
@[expose] def hCom2FotProtocolBudget (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  6 * hComFotProtocolBudget cap κ + 2

/-- Per-activation call budget of `hComAndProtocolOfFot cap` for an arbitrary `cap`. -/
@[expose] def hComAndFotProtocolBudget (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  (3 * κ + 5) * (hCom2FotProtocolBudget (extCap cap) κ + 1) +
    hCom2FotProtocolBudget (extCap cap) κ

/-- Every activation of `hComHybrid0 cap` makes at most `8 * κ + 1` calls. -/
theorem hComHybrid0_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComHybrid0 cap κ C).IsBounded (8 * κ + 1) := by
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_ofNat] using hComHybrid0_polyBounded cap κ C

/-- Every activation of `hComProtocolOfFotFixedLen sender cap` makes at most `8 * κ + 2` calls. -/
theorem hComProtocolOfFotFixedLen_isBounded (sender : Fin 2) (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) :
    (hComProtocolOfFotFixedLen sender cap κ C).IsBounded (8 * κ + 2) := by
  have h0 : ∀ C', (hComProtocol0 cap κ C').IsBounded (8 * κ + 2) := fun C' => by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat] using hComProtocol0_polyBounded cap κ C'
  fin_cases sender
  · exact h0 C
  · exact isBounded_embedPair (by decide) (h0 _)

private theorem composeDyn_congr_at {SID : Type} [DecidableEq SID] {n : ℕ}
    {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ₁ ρ₂ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {σ₁ σ₂ : Protocol n SubIn SubOut NQ NR} {κ : ℕ} {C : Finset (Fin n)}
    (hρ : ρ₁ κ C = ρ₂ κ C) (hσ : σ₁ κ C = σ₂ κ C) :
    composeDyn ρ₁ σ₁ κ C = composeDyn ρ₂ σ₂ κ C := by
  dsimp only [composeDyn]
  rw [hρ, hσ]

private theorem composeFamily_congr_at {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ₁ ρ₂ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {σ₁ σ₂ : Fin m → Protocol n SubIn SubOut NQ NR} {κ : ℕ} {C : Finset (Fin n)}
    (hρ : ρ₁ κ C = ρ₂ κ C) (hσ : ∀ j, σ₁ j κ C = σ₂ j κ C) :
    composeFamily ρ₁ σ₁ κ C = composeFamily ρ₂ σ₂ κ C := by
  dsimp only [composeFamily, pkgComposeHetFamily, hetSessionRouter]
  rw [hρ]
  congr 1
  congr 1
  funext j
  exact congrArg (routeCorrupt C) (hσ j)

private theorem embedPair_congr_at {n : ℕ} {In Out NQ NR : Type}
    {π₁ π₂ : Protocol 2 In Out NQ NR} (p0 p1 : Fin n) (hne : p0 ≠ p1)
    {κ : ℕ} {C : Finset (Fin n)}
    (hπ : π₁ κ (pairCorrupt p0 p1 hne C) = π₂ κ (pairCorrupt p0 p1 hne C)) :
    π₁.embedPair p0 p1 hne κ C = π₂.embedPair p0 p1 hne κ C := by
  dsimp only [Protocol.embedPair]
  rw [hπ]

private theorem stringOTProtocol_eq_const (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    stringOTProtocol len κ C = stringOTProtocol (fun _ => len κ) κ C :=
  composeDyn_congr_at rfl rfl

private theorem hComProtocolOfFot_eq_const (sender : Fin 2) (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) :
    hComProtocolOfFot sender cap κ C = hComProtocolOfFot sender (fun _ => cap κ) κ C := by
  fin_cases sender
  · exact composeDyn_congr_at rfl (stringOTProtocol_eq_const (hComOTLen cap) κ C)
  · exact embedPair_congr_at 1 0 (by decide)
      (composeDyn_congr_at rfl (stringOTProtocol_eq_const (hComOTLen cap) κ _))

private theorem hCom2ProtocolOfFot_eq_const (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    hCom2ProtocolOfFot cap κ C = hCom2ProtocolOfFot (fun _ => cap κ) κ C :=
  composeFamily_congr_at rfl fun s => hComProtocolOfFot_eq_const s cap κ C

/-- Every activation of `stringOTProtocol len` makes at most `8 * len κ + 3 * κ + 6` calls, for
any capacity/length function `len : ℕ → ℕ`. -/
theorem stringOTProtocol_isBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTProtocol len κ C).IsBounded (stringOTProtocolBudget len κ) := by
  rw [stringOTProtocol_eq_const]
  have hconst : (stringOTProtocol (fun _ => len κ)).PolyBounded
      (8 * Polynomial.C (len κ) + 3 * Polynomial.X + 6) :=
    stringOTProtocol_polyBounded fun _ => by simp
  simpa [stringOTProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat] using hconst κ C

/-- Every activation of `hComProtocolOfFot sender cap` makes at most `hComFotProtocolBudget cap κ`
calls, for any `cap : ℕ → ℕ`. -/
theorem hComProtocolOfFot_isBounded (sender : Fin 2) (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) :
    (hComProtocolOfFot sender cap κ C).IsBounded (hComFotProtocolBudget cap κ) := by
  rw [hComProtocolOfFot_eq_const]
  have hpb := hComProtocolOfFot_polyBounded sender (cap := fun _ => cap κ)
    (pCap := Polynomial.C (cap κ)) fun _ => by simp
  simpa [hComFotProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat] using hpb κ C

/-- Every activation of `hCom2ProtocolOfFotFixedLen cap` makes at most `48 * κ + 14` calls. -/
theorem hCom2ProtocolOfFotFixedLen_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hCom2ProtocolOfFotFixedLen cap κ C).IsBounded (hCom2FotFixedLenProtocolBudget κ) := by
  simpa [hCom2FotFixedLenProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat] using hCom2ProtocolOfFotFixedLen_polyBounded cap κ C

/-- Every activation of `hCom2ProtocolOfFot cap` makes at most `hCom2FotProtocolBudget cap κ`
calls, for any `cap : ℕ → ℕ`. -/
theorem hCom2ProtocolOfFot_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hCom2ProtocolOfFot cap κ C).IsBounded (hCom2FotProtocolBudget cap κ) := by
  rw [hCom2ProtocolOfFot_eq_const]
  have hpb := hCom2ProtocolOfFot_polyBounded (cap := fun _ => cap κ)
    (pCap := Polynomial.C (cap κ)) fun _ => by simp
  simpa [hCom2FotProtocolBudget, hComFotProtocolBudget, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] using hpb κ C

/-- Every activation of `comAndHybrid cap` makes at most `3 * κ + 4` calls. -/
theorem comAndHybrid_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndHybrid cap κ C).IsBounded (3 * κ + 4) := by
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] using
    comAndHybrid_polyBounded cap κ C

/-- Every activation of `comAndProtocol cap` makes at most `3 * κ + 5` calls. -/
theorem comAndProtocol_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndProtocol cap κ C).IsBounded (3 * κ + 5) := by
  simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] using
    comAndProtocol_polyBounded cap κ C

/-- Every activation of `hComAndProtocolOfFot cap` makes at most `hComAndFotProtocolBudget cap κ`
calls, for any `cap : ℕ → ℕ`. -/
theorem hComAndProtocolOfFot_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComAndProtocolOfFot cap κ C).IsBounded (hComAndFotProtocolBudget cap κ) := by
  dsimp only [hComAndProtocolOfFot, compose, hComAndFotProtocolBudget]
  exact (isBounded_hybridWrap (comAndHybrid_isBounded cap κ C)).comp
    (isBounded_routeCorrupt C (hCom2ProtocolOfFot_isBounded (extCap cap) κ C))

private theorem hComSim0_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hComSim0 cap κ C).IsBounded (hComSimBudget κ) := by
  simpa [hComSimBudget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] using hComSim0_polyBounded cap κ C

private theorem stringOTSim_isBounded (len : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (stringOTSim len κ C).IsBounded stringOTSimBudget := by
  simpa [stringOTSimBudget] using stringOTSim_polyBounded len κ C

private theorem comAndSim_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (comAndSim cap κ C).IsBounded (comAndSimBudget κ) := by
  simpa [comAndSimBudget, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using
    comAndSim_polyBounded cap κ C

end ActivationBudgets

/-! ### 3. Corruption-pattern-indexed concrete error formulas -/

section ConcreteErrors

/-- Concrete dummy-adversary error of `hComProtocolOfFotFixedLen sender cap` at corruption set
`C : Finset (Fin 2)`: exact `0` whenever `C ≠ {sender}`, and `((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ`
when only the committer `sender` is corrupted (`C = {sender}`). -/
@[expose] noncomputable def hComFixedLenError (sender : Fin 2) (C : Finset (Fin 2)) (κ : ℕ) :
    ℝ≥0 :=
  if C = {sender} then ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ else 0

/-- Concrete dummy-adversary error of `stringOTProtocol len` at corruption set `C`: exact `0`
unless `C = {1}` (corrupt receiver, honest sender), where it is `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
@[expose] noncomputable def stringOTError (C : Finset (Fin 2)) (κ : ℕ) : ℝ≥0 :=
  if C = {1} then (2 : ℝ≥0)⁻¹ ^ (κ + 1) else 0

/-- Concrete dummy-adversary error of `hComProtocolOfFot sender cap` at corruption set `C`,
security parameter `κ`, and environment query bound `qZ`: exact `0` on `∅` and `Finset.univ`,
`((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ` on `{sender}`, and
`((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ (κ + 1)` on `{1 - sender}`. -/
@[expose] noncomputable def hComFotError (sender : Fin 2) (C : Finset (Fin 2)) (κ qZ : ℕ) : ℝ≥0 :=
  if C = {sender} then ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ
  else if C = {1 - sender} then
    ((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)
  else 0

/-- Concrete dummy-adversary error of `hCom2ProtocolOfFotFixedLen cap` at corruption set `C`:
exact `0` on `∅` and `Finset.univ`, and a single `((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ` term on `{0}`
or `{1}` (since `C` cannot equal both `{0}` and `{1}`). -/
@[expose] noncomputable def hCom2FixedLenError (C : Finset (Fin 2)) (κ : ℕ) : ℝ≥0 :=
  if C = {0} ∨ C = {1} then ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ else 0

/-- Single-session `Fin 2` environment call bound inside `hCom2ProtocolOfFot cap` when composing
two `hComProtocolOfFot` sessions inside `hCom2Hybrid`. -/
@[expose] def hCom2HopQueryBound (cap : ℕ → ℕ) (κ qZ : ℕ) : ℕ :=
  ucSessionHopBound 2 qZ 1 (hComFotProtocolBudget cap κ) 0 (hComFotDummySimBudget κ)

/-- Concrete dummy-adversary error of `hCom2ProtocolOfFot cap` at corruption set `C`: exact `0` on
`∅` and `Finset.univ`, and on `{0}` or `{1}` the single-direction `fHCom` error plus one
`stringOT` privacy-amplification error at absorbed query count `hCom2HopQueryBound cap κ qZ`. -/
@[expose] noncomputable def hCom2FotError (cap : ℕ → ℕ) (C : Finset (Fin 2)) (κ qZ : ℕ) : ℝ≥0 :=
  if C = {0} ∨ C = {1} then
    ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
      ((ucAbsorbBound (hCom2HopQueryBound cap κ qZ) (8 * κ + 1) + 1 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (κ + 1)
  else 0

/-- Concrete `fHCom2`-hybrid error of `comAndProtocol cap` (`(cap κ : ℝ≥0) * 2⁻¹ ^ κ`). -/
@[expose] noncomputable def hComAndError (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ

/-- Concrete dummy-adversary error of `hComAndProtocolOfFot cap` at corruption set `C`:
`hComAndError cap κ` plus `hCom2FotError (extCap cap) C κ (ucAbsorbBound qZ (3 * κ + 4))` (so on
`∅` and `Finset.univ`, only `(cap κ : ℝ≥0) * 2⁻¹ ^ κ` remains). -/
@[expose] noncomputable def hComAndFotError (cap : ℕ → ℕ) (C : Finset (Fin 2)) (κ qZ : ℕ) :
    ℝ≥0 :=
  hComAndError cap κ + hCom2FotError (extCap cap) C κ (ucAbsorbBound qZ (3 * κ + 4))

private theorem fin2_not_corruptCommitter_iff {sender : Fin 2} {C : Finset (Fin 2)} :
    (sender ∉ C ∨ (1 - sender) ∈ C) ↔ C ≠ {sender} := by
  constructor
  · rintro (h | h) rfl
    · exact h (Finset.mem_singleton_self _)
    · fin_cases sender <;> simp at h
  · intro hne
    by_contra hcon
    push Not at hcon
    apply hne
    ext x
    fin_cases sender <;> fin_cases x <;> simp_all

private theorem mem_pairCorrupt_swap {C : Finset (Fin 2)} :
    ((0 : Fin 2) ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C ↔ (1 : Fin 2) ∈ C) ∧
      ((1 : Fin 2) ∈ pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C ↔ (0 : Fin 2) ∈ C) := by
  simp only [pairCorrupt, Finset.mem_filter, Finset.mem_univ, true_and, pairEmb_zero,
    pairEmb_one, and_self]

private theorem fin2_pairCorrupt_swap_singleton {C : Finset (Fin 2)} :
    pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C = {0} ↔ C = {1} := by
  obtain ⟨h0, h1⟩ := mem_pairCorrupt_swap (C := C)
  by_cases hC0 : (0 : Fin 2) ∈ C <;> by_cases hC1 : (1 : Fin 2) ∈ C
  all_goals
    constructor <;> intro h <;> ext x <;> fin_cases x <;>
    simp_all [Finset.ext_iff]

private theorem fin2_pairCorrupt_swap_other {C : Finset (Fin 2)} :
    pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C = {1} ↔ C = {0} := by
  obtain ⟨h0, h1⟩ := mem_pairCorrupt_swap (C := C)
  by_cases hC0 : (0 : Fin 2) ∈ C <;> by_cases hC1 : (1 : Fin 2) ∈ C
  all_goals
    constructor <;> intro h <;> ext x <;> fin_cases x <;>
    simp_all [Finset.ext_iff]

private theorem hComFixedLenError_swap {C : Finset (Fin 2)} (κ : ℕ) :
    hComFixedLenError 0 (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) κ =
      hComFixedLenError 1 C κ := by
  simp only [hComFixedLenError, fin2_pairCorrupt_swap_singleton]

private theorem hComFotError_swap {C : Finset (Fin 2)} (κ qZ : ℕ) :
    hComFotError 0 (pairCorrupt (1 : Fin 2) (0 : Fin 2) (by decide) C) κ qZ =
      hComFotError 1 C κ qZ := by
  simp only [hComFotError, Fin.reduceSub, fin2_pairCorrupt_swap_singleton,
    fin2_pairCorrupt_swap_other]

private theorem hComFixedLenError_sum_eq (C : Finset (Fin 2)) (κ : ℕ) :
    (∑ s : Fin 2, hComFixedLenError s C κ) = hCom2FixedLenError C κ := by
  rw [Fin.sum_univ_two]
  unfold hComFixedLenError hCom2FixedLenError
  by_cases h0 : C = {0}
  · subst h0
    simp
  · by_cases h1 : C = {1}
    · subst h1
      simp
    · simp [h0, h1]

private theorem hComFotError_sum_eq (C : Finset (Fin 2)) (κ qZ : ℕ) :
    (∑ s : Fin 2, hComFotError s C κ qZ) =
      if C = {0} ∨ C = {1} then
        ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ +
          ((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)
      else 0 := by
  rw [Fin.sum_univ_two]
  unfold hComFotError
  by_cases h0 : C = {0}
  · subst h0
    simp
  · by_cases h1 : C = {1}
    · subst h1
      simp [add_comm]
    · simp [h0, h1]

/-- Exact `0` error for `hComFixedLenError` when no party is corrupted (`C = ∅`). -/
theorem hComFixedLenError_eq_zero_empty (sender : Fin 2) (κ : ℕ) :
    hComFixedLenError sender ∅ κ = 0 := by
  fin_cases sender <;> simp [hComFixedLenError]

/-- Exact `0` error for `hComFixedLenError` when both parties are corrupted (`C = Finset.univ`). -/
theorem hComFixedLenError_eq_zero_univ (sender : Fin 2) (κ : ℕ) :
    hComFixedLenError sender Finset.univ κ = 0 := by
  fin_cases sender <;> simp [hComFixedLenError,
    show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide]

/-- Exact `0` error for `hCom2FixedLenError` when no party is corrupted (`C = ∅`). -/
theorem hCom2FixedLenError_eq_zero_empty (κ : ℕ) : hCom2FixedLenError ∅ κ = 0 := by
  simp [hCom2FixedLenError]

/-- Exact `0` error for `hCom2FixedLenError` when both parties are corrupted (`C = Finset.univ`).
-/
theorem hCom2FixedLenError_eq_zero_univ (κ : ℕ) : hCom2FixedLenError Finset.univ κ = 0 := by
  simp [hCom2FixedLenError, show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide]

/-- Exact `0` error for `hCom2FotError` when no party is corrupted (`C = ∅`). -/
theorem hCom2FotError_eq_zero_empty (cap : ℕ → ℕ) (κ qZ : ℕ) :
    hCom2FotError cap ∅ κ qZ = 0 := by
  simp [hCom2FotError]

/-- Exact `0` error for `hCom2FotError` when both parties are corrupted (`C = Finset.univ`). -/
theorem hCom2FotError_eq_zero_univ (cap : ℕ → ℕ) (κ qZ : ℕ) :
    hCom2FotError cap Finset.univ κ qZ = 0 := by
  simp [hCom2FotError, show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide]

/-- On `C = ∅`, `hComAndFotError` collapses to `hComAndError cap κ`. -/
theorem hComAndFotError_eq_empty (cap : ℕ → ℕ) (κ qZ : ℕ) :
    hComAndFotError cap ∅ κ qZ = hComAndError cap κ := by
  simp [hComAndFotError, hCom2FotError_eq_zero_empty]

/-- On `C = Finset.univ`, `hComAndFotError` collapses to `hComAndError cap κ`. -/
theorem hComAndFotError_eq_univ (cap : ℕ → ℕ) (κ qZ : ℕ) :
    hComAndFotError cap Finset.univ κ qZ = hComAndError cap κ := by
  simp [hComAndFotError, hCom2FotError_eq_zero_univ]

end ConcreteErrors

/-! ### 4. Concrete UC emulation theorems across `stringOT`, `fHCom`, `fHCom2`, and `fHComAnd` -/

section ConcreteSecurityTheorems

/-- Concrete dummy-adversary advantage bound for `stringOTProtocol len`: `0` on `∅`, `{0}`, and
`Finset.univ`, and `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` on `{1}`, for any length schedule `len : ℕ → ℕ`. -/
theorem stringOT_dummy_advantage_le (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (stringOTProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2 _ _) (stringOTSim len) C Z κ z ≤ stringOTError C κ := by
  unfold stringOTError
  by_cases hC : C = {1}
  · simp only [hC, ↓reduceIte]
    exact advantage_stringOT_dummy_le len {1} Z κ z
  · have hnot : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C :=
      Or.symm ((fin2_not_corruptCommitter_iff (sender := (1 : Fin 2)) (C := C)).mpr hC)
    simp only [hC, ↓reduceIte]
    unfold advantage
    rw [eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hnot Z κ z, Game.advantage_self]

/-- Concrete `Game.IndistinguishableWithin` bound for `stringOTProtocol len` for fixed corruption
pattern `C` (`0` on `C = ∅`, `C = {0}`, `C = Finset.univ`). -/
theorem stringOT_dummy_indistinguishableWithin (len : ℕ → ℕ) (C : Finset (Fin 2)) :
    Game.IndistinguishableWithin
      (ucDummyGame (stringOTProtocol len))
      (ucGame (fotFixedLen len).toProtocol (stringOTSim len))
      (fun κ qZ test => test.corrupted = C ∧ ucWithinCalls κ qZ test)
      (fun κ _ => stringOTError C κ) := by
  intro κ qZ test ⟨hC, _⟩
  change advantage (stringOTProtocol len) (fotFixedLen len).toProtocol
    (dummyAdversary 2 _ _) (stringOTSim len) test.corrupted test.env κ test.aux ≤ stringOTError C κ
  rw [hC]
  exact stringOT_dummy_advantage_le len C test.env κ test.aux

/-- Concrete UC emulation of `fotFixedLen len` by `stringOTProtocol len` against any
`qA`-bounded adversary, with uniform error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all `C`. -/
theorem stringOT_concreteEmulates (len qA : ℕ → ℕ) {Q R : Type} :
    Computational.ConcreteEmulates
      (ucCallProfile 2 (OTInput (List Bool)) (OTOutput (List Bool)) StringOTCompNetQ
        StringOTCompNetR Q R qA)
      (ucCallProfile 2 (OTInput (List Bool)) (OTOutput (List Bool)) OTBackdoor OTBackdoorReply
        Q R (fun κ => ucCompSimBound stringOTSimBudget (qA κ)))
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (fun _ qZ => qZ) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  concreteEmulates_of_dummy_indistinguishableWithin (stringOTSim_isBounded len)
    fun κ _ test _ => advantage_stringOT_dummy_le len test.corrupted test.env κ test.aux

/-- Concrete dummy-adversary advantage bound of `hComProtocol0 cap` matching `hComFixedLenError 0`
(`0` on `∅`, `{1}`, `Finset.univ`). -/
theorem hCom0_dummy_advantage_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput (RoutedNetQ 2 HComInput HComCompNetQ)
      (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hComProtocol0 cap) (fHCom 0 cap).toProtocol
      (dummyAdversary 2 _ _) (hComSim0 cap) C Z κ z ≤ hComFixedLenError 0 C κ := by
  unfold hComFixedLenError
  by_cases hC : C = {0}
  · simp only [hC, ↓reduceIte]
    exact advantage_hCom0_dummy_le cap {0} Z κ z
  · have hnot : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C := by
      simpa using (fin2_not_corruptCommitter_iff (sender := (0 : Fin 2)) (C := C)).mpr hC
    simp only [hC, ↓reduceIte]
    unfold advantage
    rw [eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap hnot Z κ z, Game.advantage_self]

/-- Concrete dummy-adversary simulator for `hComProtocolOfFotFixedLen sender cap` of per-activation
call budget `4 * κ + 3`, achieving pointwise error `hComFixedLenError sender C κ`. -/
theorem hComProtocolOfFotFixedLen_dummy_exists (sender : Fin 2) (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hComSimBudget κ)) ∧
      ∀ C Z κ z, advantage (hComProtocolOfFotFixedLen sender cap) (fHCom sender cap).toProtocol
        (dummyAdversary 2 _ _) S_D C Z κ z ≤ hComFixedLenError sender C κ := by
  fin_cases sender
  · exact ⟨hComSim0 cap, hComSim0_isBounded cap,
      fun C Z κ z => hCom0_dummy_advantage_le cap C Z κ z⟩
  · have hswap :=
      exists_embedPair_dummy_of_pointwise_unbounded (1 : Fin 2) (0 : Fin 2) (by decide)
        (hComSim0 cap) (hComSim0_isBounded cap)
        (ν := fun C₂ κ => hComFixedLenError 0 C₂ κ)
        fun C₂ Z₂ κ z => hCom0_dummy_advantage_le cap C₂ Z₂ κ z
    obtain ⟨S_out, hS_out, hadv⟩ := hswap
    refine ⟨S_out, hS_out, fun C Z κ z => ?_⟩
    change advantage ((hComProtocol0 cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide))
        (fHCom 1 cap).toProtocol (dummyAdversary 2 _ _) S_out C Z κ z ≤ hComFixedLenError 1 C κ
    rw [← fHCom_embedPair_swap cap, IdealFunctionality.toProtocol_embedPair]
    exact (hadv C Z κ z).trans_eq (hComFixedLenError_swap κ)

/-- Concrete `ConcreteEmulates` theorem for `hComProtocolOfFotFixedLen sender cap` at corruption
pattern `C`, for any `cap : ℕ → ℕ` and adversary bound `qA`. -/
theorem hComProtocolOfFotFixedLen_concreteEmulates (sender : Fin 2) (cap qA : ℕ → ℕ)
    {Q R : Type} (C : Finset (Fin 2)) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R C qA)
      (ucCallProfile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R
        (fun κ => ucCompSimBound (hComSimBudget κ) (qA κ)))
      (hComProtocolOfFotFixedLen sender cap) (fHCom sender cap).toProtocol
      (fun _ qZ => qZ) (fun κ _ => hComFixedLenError sender C κ) := by
  obtain ⟨S_D, hSD, hadv⟩ := hComProtocolOfFotFixedLen_dummy_exists sender cap
  exact concreteEmulates_fixedC_of_dummy_bound (π := hComProtocolOfFotFixedLen sender cap)
    (φ := (fHCom sender cap).toProtocol) (Q := Q) (R := R)
    (ε := fun C κ _ => hComFixedLenError sender C κ) C hSD fun κ _ Z z _ => hadv C Z κ z

/-- Concrete dummy-adversary simulator for `hComProtocolOfFot sender cap` (composing
`hComHybrid0` with `stringOTProtocol (hComOTLen cap)`): call budget `hComFotDummySimBudget κ`
(`72 * κ + 71`) and corruption-pattern error `hComFotError sender C κ qZ`. -/
theorem hComProtocolOfFot_dummy_exists (sender : Fin 2) (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hComFotDummySimBudget κ)) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (hComProtocolOfFot sender cap) (fHCom sender cap).toProtocol
          (dummyAdversary 2 _ _) S_D C Z κ z ≤ hComFotError sender C κ qZ := by
  let S_ot := stringOTSim (hComOTLen cap)
  let S_dyn : Adversary 2 _ _ _ _ :=
    dynHybridSim (SID := ℕ) (In := HComInput) (Out := HComOutput)
      (NetQ := HCom.HComNetQ) (NetR := HCom.HComNetR) S_ot
  have hS_dyn : ∀ κ C, (S_dyn κ C).IsBounded (2 * stringOTSimBudget + 1) := fun κ C => by
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_ofNat] using dynHybridSim_polyBounded (SID := ℕ)
      (fun κ' C' => by simpa [Polynomial.eval_C] using stringOTSim_isBounded _ κ' C' :
        S_ot.PolyBounded (Polynomial.C stringOTSimBudget)) κ C
  have hdyn_adv : ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap)))
        (hComProtocol0 cap) (dummyAdversary 2 _ _) S_dyn C Z κ z ≤
        ((ucAbsorbBound qZ (8 * κ + 1) + 1 : ℕ) : ℝ≥0) * stringOTError C κ := by
    intro C Z qZ κ z hZ
    refine (advantage_composeDyn_le_sum (hComHybrid0 cap)
      (stringOTProtocol (hComOTLen cap)) (fotFixedLen (hComOTLen cap)).toProtocol S_ot
      C Z κ z (isQueryBounded_absorbDynHybrid_concrete C (hComHybrid0_isBounded cap κ C) hZ)).trans
      ?_
    refine (Finset.sum_le_sum fun j _ =>
      stringOT_dummy_advantage_le (hComOTLen cap) C _ κ z).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  let S₀ := compSim (hComSim0 cap) S_dyn
  have hS₀ : ∀ κ C, (S₀ κ C).IsBounded (hComFotDummySimBudget κ) := fun κ C =>
    (hS_dyn κ C).comp (hComSim0_isBounded cap κ C)
  have hadv₀ : ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap)))
        (fHCom 0 cap).toProtocol (dummyAdversary 2 _ _) S₀ C Z κ z ≤
        hComFotError 0 C κ qZ := by
    intro C Z qZ κ z hZ
    refine (Game.advantage_triangle _
      (exec (hComProtocol0 cap) S_dyn C Z κ z).eval _).trans ?_
    have h2 : advantage (hComProtocol0 cap) (fHCom 0 cap).toProtocol
        S_dyn (compSim (hComSim0 cap) S_dyn) C Z κ z ≤ hComFixedLenError 0 C κ := by
      rw [advantage_compSim]
      exact hCom0_dummy_advantage_le cap C _ κ z
    refine (add_le_add (hdyn_adv C Z qZ κ z hZ) h2).trans_eq ?_
    unfold hComFotError hComFixedLenError stringOTError
    by_cases h0 : C = {0}
    · subst h0; simp
    · by_cases h1c : C = {1}
      · subst h1c; simp
      · simp [h0, h1c]
  fin_cases sender
  · exact ⟨S₀, hS₀, hadv₀⟩
  · obtain ⟨S₁, hS₁, hadv₁⟩ :=
      exists_embedPair_dummy_of_pointwise (1 : Fin 2) (0 : Fin 2) (by decide)
        (π := composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap)))
        (φ := (fHCom 0 cap).toProtocol)
        S₀ hS₀ (ν := fun C₂ κ qZ => hComFotError 0 C₂ κ qZ)
        fun C₂ Z₂ qZ hZ₂ κ z => hadv₀ C₂ Z₂ qZ κ z (hZ₂ κ z)
    refine ⟨S₁, hS₁, fun C Z qZ κ z hZ => ?_⟩
    change advantage
        ((composeDyn (hComHybrid0 cap) (stringOTProtocol (hComOTLen cap))).embedPair
          (1 : Fin 2) (0 : Fin 2) (by decide))
        (fHCom 1 cap).toProtocol (dummyAdversary 2 _ _) S₁ C Z κ z ≤ hComFotError 1 C κ qZ
    rw [← fHCom_embedPair_swap cap, IdealFunctionality.toProtocol_embedPair]
    exact (hadv₁ C Z qZ κ z hZ).trans_eq (hComFotError_swap κ qZ)

/-- Network query interface of `hComProtocolOfFot sender cap`. -/
abbrev HComFotNetQ : Type :=
  DynNetQ ℕ HCom.HComNetQ
    (RoutedNetQ 2 (OTInput (List Bool))
      (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))

/-- Network reply interface of `hComProtocolOfFot sender cap`. -/
abbrev HComFotNetR : Type :=
  HCom.HComNetR ⊕ RoutedNetR (OTOutput (List Bool))
    (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)

/-- Network query interface of `hCom2ProtocolOfFot cap`. -/
abbrev HCom2FotNetQ : Type :=
  MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComFotNetQ)

/-- Network reply interface of `hCom2ProtocolOfFot cap`. -/
abbrev HCom2FotNetR : Type :=
  Empty ⊕ RoutedNetR HComOutput HComFotNetR

/-- Network query interface of `hComAndProtocolOfFot cap`. -/
abbrev HComAndFotNetQ : Type :=
  ComAndNetQ ⊕ RoutedNetQ 2 HComInput HCom2FotNetQ

/-- Network reply interface of `hComAndProtocolOfFot cap`. -/
abbrev HComAndFotNetR : Type :=
  ComAndNetR ⊕ RoutedNetR HComOutput HCom2FotNetR

/-- Concrete `ConcreteEmulates` theorem for `hComProtocolOfFot sender cap` at corruption pattern
`C`, for any `cap : ℕ → ℕ` and adversary bound `qA`. -/
theorem hComProtocolOfFot_concreteEmulates (sender : Fin 2) (cap qA : ℕ → ℕ)
    {Q R : Type} (C : Finset (Fin 2)) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HComFotNetQ HComFotNetR Q R C qA)
      (ucCallProfile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R
        (fun κ => ucCompSimBound (hComFotDummySimBudget κ) (qA κ)))
      (hComProtocolOfFot sender cap) (fHCom sender cap).toProtocol
      (fun _ qZ => qZ) (fun κ qZ => hComFotError sender C κ (ucAbsorbBound qZ (qA κ))) := by
  obtain ⟨S_D, hSD, hadv⟩ := hComProtocolOfFot_dummy_exists sender cap
  exact concreteEmulates_fixedC_of_dummy_bound (π := hComProtocolOfFot sender cap)
    (φ := (fHCom sender cap).toProtocol) (Q := Q) (R := R) C hSD
    fun κ qZ Z z hZ => hadv C Z qZ κ z hZ

private theorem composeFamily_hCom2_dummy_of_bound {NQ₁ NR₁ : Type}
    {π : Fin 2 → Protocol 2 HComInput HComOutput NQ₁ NR₁}
    {S : (s : Fin 2) → Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput HComBackdoor) (RoutedNetR HComOutput (Option HComOutput))}
    {cap qπ qD : ℕ → ℕ} {ε : Fin 2 → Finset (Fin 2) → ℕ → ℕ → ℝ≥0}
    (hπ : ∀ s κ C, (π s κ C).IsBounded (qπ κ))
    (hS : ∀ s κ C, (S s κ C).IsBounded (qD κ))
    (hadv : ∀ s C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (π s) (fHCom s cap).toProtocol (dummyAdversary 2 _ _) (S s) C Z κ z ≤
        ε s C κ qZ) :
    ∃ S_out, (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound 1 (ucMultiSimBound 2 (qD κ)))) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (composeFamily hCom2Hybrid π) (fHCom2 cap).toProtocol
          (dummyAdversary 2 _ _) S_out C Z κ z ≤
          ∑ s : Fin 2, ε s C κ (ucSessionHopBound 2 qZ 1 (qπ κ) 0 (qD κ)) := by
  obtain ⟨S₂, hS₂_poly, hadv₂⟩ := emulatesDummyWithin_hCom2_of_fHCom cap
  have hS₂ : ∀ κ C, (S₂ κ C).IsBounded 1 := fun κ C => by
    simpa [Polynomial.eval_one] using hS₂_poly κ C
  let S_fam := multiHybridSim (In := HComInput) (Out := HComOutput) (NetQ := Empty)
    (NetR := Empty) S
  have hS_fam : ∀ κ C, (S_fam κ C).IsBounded (ucMultiSimBound 2 (qD κ)) := fun κ C => by
    simpa only [S_fam, ucMultiSimBound] using
      pkgMultiHybridSim_isBounded_at (In := HComInput) (Out := HComOutput) (NetQ := Empty)
        (NetR := Empty) (multiReplyPkg 2 HComOutput NR₁)
        (multiReplyPkg 2 HComOutput (Option HComOutput)) (fun j => hS j κ C)
  let S_out := compSim S₂ S_fam
  refine ⟨S_out, fun κ C => (hS_fam κ C).comp (hS₂ κ C), fun C Z qZ κ z hZ => ?_⟩
  refine (Game.advantage_triangle _
    (exec (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      S_fam C Z κ z).eval _).trans ?_
  have h1 : advantage (composeFamily hCom2Hybrid π)
      (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      (dummyAdversary 2 _ _) S_fam C Z κ z ≤
      ∑ s : Fin 2, ε s C κ (ucSessionHopBound 2 qZ 1 (qπ κ) 0 (qD κ)) := by
    refine advantage_pkgComposeHetFamily_le_sum_of_bound (multiReplyPkg 2 HComOutput NR₁)
      (multiReplyPkg 2 HComOutput (Option HComOutput)) C
      (by simpa [Polynomial.eval_one] using hCom2Hybrid_polyBounded κ C)
      (fun s => hπ s κ C) (fun s => by simpa using fHCom_polyBounded s cap κ C)
      (fun s => hS s κ C) hZ fun s Z' hb => ?_
    exact hadv s C Z' (ucSessionHopBound 2 qZ 1 (qπ κ) 0 (qD κ)) κ z (by
      simpa only [ucSessionHopBound, ucSessionUnitBound, ucAbsorbBound] using hb)
  have h2 : advantage (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      (fHCom2 cap).toProtocol S_fam S_out C Z κ z = 0 := by
    rw [advantage_compSim]
    let Z_wrap : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) :=
      fun _ _ => absorbAdversary C S_fam Z κ z
    have hZ_wrap : Z_wrap.PolyBounded
        (Polynomial.C (ucAbsorbBound qZ (ucMultiSimBound 2 (qD κ)))) := fun _ _ => by
      rw [Polynomial.eval_C]
      exact ucWithinCalls_ucAbsorbTest (test := ⟨C, Z, z⟩) (hS_fam κ C) hZ
    have hzero := hadv₂ C Z_wrap
      (Polynomial.C (ucAbsorbBound qZ (ucMultiSimBound 2 (qD κ)))) hZ_wrap κ z
    exact le_antisymm (by simpa [advantage, exec, Z_wrap] using hzero) zero_le
  exact (add_le_add h1 (le_of_eq h2)).trans_eq (add_zero _)

/-- Concrete dummy-adversary simulator for `hCom2ProtocolOfFotFixedLen cap` of call budget
`16 * κ + 15` (`hCom2FotFixedLenDummySimBudget κ`), achieving exact `0` error on `∅` and
`Finset.univ`, and `((κ + 1 : ℕ) : ℝ≥0) * 2⁻¹ ^ κ` on `{0}` and `{1}`. -/
theorem hCom2ProtocolOfFotFixedLen_dummy_exists (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hCom2FotFixedLenDummySimBudget κ)) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (hCom2ProtocolOfFotFixedLen cap) (fHCom2 cap).toProtocol
          (dummyAdversary 2 _ _) S_D C Z κ z ≤ hCom2FixedLenError C κ := by
  classical
  have h0 := hComProtocolOfFotFixedLen_dummy_exists 0 cap
  have h1 := hComProtocolOfFotFixedLen_dummy_exists 1 cap
  let S : (s : Fin 2) → Adversary 2 _ _ _ _
    | 0 => h0.choose
    | 1 => h1.choose
  have hS : ∀ s κ C, (S s κ C).IsBounded (hComSimBudget κ) := fun s κ C => by
    fin_cases s
    · exact h0.choose_spec.1 κ C
    · exact h1.choose_spec.1 κ C
  have hadv : ∀ s C Z (qZ : ℕ) κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (hComProtocolOfFotFixedLen s cap) (fHCom s cap).toProtocol
        (dummyAdversary 2 _ _) (S s) C Z κ z ≤ hComFixedLenError s C κ := fun s C Z _ κ z _ => by
    fin_cases s
    · exact h0.choose_spec.2 C Z κ z
    · exact h1.choose_spec.2 C Z κ z
  obtain ⟨S_out, hS_out, hbound⟩ := composeFamily_hCom2_dummy_of_bound (cap := cap)
    (fun s κ C => hComProtocolOfFotFixedLen_isBounded s cap κ C) hS hadv
  refine ⟨S_out, hS_out, fun C Z qZ κ z hZ => ?_⟩
  exact (hbound C Z qZ κ z hZ).trans_eq (hComFixedLenError_sum_eq C κ)

/-- Concrete dummy-adversary simulator for `hCom2ProtocolOfFot cap` of call budget `288 * κ + 287`
(`hCom2FotDummySimBudget κ`), achieving exact `0` error on `∅` and `Finset.univ`, and
`hCom2FotError cap C κ qZ` on `{0}` and `{1}`. -/
theorem hCom2ProtocolOfFot_dummy_exists (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hCom2FotDummySimBudget κ)) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (hCom2ProtocolOfFot cap) (fHCom2 cap).toProtocol
          (dummyAdversary 2 _ _) S_D C Z κ z ≤ hCom2FotError cap C κ qZ := by
  classical
  have h0 := hComProtocolOfFot_dummy_exists 0 cap
  have h1 := hComProtocolOfFot_dummy_exists 1 cap
  let S : (s : Fin 2) → Adversary 2 _ _ _ _
    | 0 => h0.choose
    | 1 => h1.choose
  have hS : ∀ s κ C, (S s κ C).IsBounded (hComFotDummySimBudget κ) := fun s κ C => by
    fin_cases s
    · exact h0.choose_spec.1 κ C
    · exact h1.choose_spec.1 κ C
  have hadv : ∀ s C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage (hComProtocolOfFot s cap) (fHCom s cap).toProtocol
        (dummyAdversary 2 _ _) (S s) C Z κ z ≤ hComFotError s C κ qZ := fun s C Z qZ κ z hZ => by
    fin_cases s
    · exact h0.choose_spec.2 C Z qZ κ z hZ
    · exact h1.choose_spec.2 C Z qZ κ z hZ
  obtain ⟨S_out, hS_out, hbound⟩ := composeFamily_hCom2_dummy_of_bound (cap := cap)
    (fun s κ C => hComProtocolOfFot_isBounded s cap κ C) hS hadv
  refine ⟨S_out, hS_out, fun C Z qZ κ z hZ => ?_⟩
  exact (hbound C Z qZ κ z hZ).trans_eq (by
    simpa [hCom2HopQueryBound, hCom2FotError] using
      hComFotError_sum_eq C κ (hCom2HopQueryBound cap κ qZ))

/-- Concrete `ConcreteEmulates` theorem for `hCom2ProtocolOfFot cap` at corruption pattern `C`,
for any `cap : ℕ → ℕ` and adversary bound `qA`. -/
theorem hCom2ProtocolOfFot_concreteEmulates (cap qA : ℕ → ℕ) {Q R : Type}
    (C : Finset (Fin 2)) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 HComInput HComOutput HCom2FotNetQ HCom2FotNetR Q R C qA)
      (ucCallProfile 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R
        (fun κ => ucCompSimBound (hCom2FotDummySimBudget κ) (qA κ)))
      (hCom2ProtocolOfFot cap) (fHCom2 cap).toProtocol
      (fun _ qZ => qZ) (fun κ qZ => hCom2FotError cap C κ (ucAbsorbBound qZ (qA κ))) := by
  obtain ⟨S_D, hSD, hadv⟩ := hCom2ProtocolOfFot_dummy_exists cap
  exact concreteEmulates_fixedC_of_dummy_bound (π := hCom2ProtocolOfFot cap)
    (φ := (fHCom2 cap).toProtocol) (Q := Q) (R := R) C hSD
    fun κ qZ Z z hZ => hadv C Z qZ κ z hZ

/-- Concrete `Game.IndistinguishableWithin` bound for `comAndProtocol cap` against
`(fHComAnd cap).toProtocol` with simulator `comAndSim cap` (call budget `κ + 2`) and error
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ`. -/
theorem comAndProtocol_dummy_indistinguishableWithin (cap : ℕ → ℕ) :
    Game.IndistinguishableWithin
      (ucDummyGame (comAndProtocol cap))
      (ucGame (fHComAnd cap).toProtocol (comAndSim cap))
      ucWithinCalls
      (fun κ _ => hComAndError cap κ) := fun κ _ test _ =>
  advantage_comAnd_le cap test.corrupted test.env κ test.aux

/-- Concrete UC emulation of `fHComAnd cap` by `comAndProtocol cap` against any `qA`-bounded
adversary, with simulator budget `ucCompSimBound (κ + 2) (qA κ)` and error
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ`. -/
theorem comAndProtocol_concreteEmulates (cap qA : ℕ → ℕ) {Q R : Type} :
    Computational.ConcreteEmulates
      (ucCallProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R qA)
      (ucCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) Q R
        (fun κ => ucCompSimBound (comAndSimBudget κ) (qA κ)))
      (comAndProtocol cap) (fHComAnd cap).toProtocol
      (fun _ qZ => qZ) (fun κ _ => hComAndError cap κ) :=
  concreteEmulates_of_dummy_indistinguishableWithin (comAndSim_isBounded cap)
    (comAndProtocol_dummy_indistinguishableWithin cap)

private theorem compose_comAnd_dummy_of_bound {NQ₁ NR₁ : Type}
    {cap : ℕ → ℕ} {σ : Protocol 2 HComInput HComOutput NQ₁ NR₁}
    (S₂ : Adversary 2 (RoutedNetQ 2 HComInput NQ₁) (RoutedNetR HComOutput NR₁)
      (RoutedNetQ 2 HComInput HCom2Backdoor) (RoutedNetR HComOutput (Option HComOutput)))
    {qD : ℕ → ℕ} {ε : Finset (Fin 2) → ℕ → ℕ → ℝ≥0}
    (hS₂ : ∀ κ C, (S₂ κ C).IsBounded (qD κ))
    (hadv₂ : ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
      advantage σ (fHCom2 (extCap cap)).toProtocol (dummyAdversary 2 _ _) S₂ C Z κ z ≤ ε C κ qZ) :
    ∃ S_out, (∀ κ C, (S_out κ C).IsBounded (ucCompSimBound (comAndSimBudget κ) (qD κ + 1))) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (compose (comAndHybrid cap) σ) (fHComAnd cap).toProtocol
          (dummyAdversary 2 _ _) S_out C Z κ z ≤
          hComAndError cap κ + ε C κ (ucAbsorbBound qZ (3 * κ + 4)) := by
  let S_hyb : Adversary 2 _ _ _ _ :=
    hybridSim (In := HComAndInput) (Out := HComAndOutput) (NetQ := ComAndNetQ)
      (NetR := ComAndNetR) S₂
  have hS_hyb : ∀ κ C, (S_hyb κ C).IsBounded (qD κ + 1) := fun κ C =>
    hybridSim_isBounded_at (hS₂ κ C)
  let S_out := compSim (comAndSim cap) S_hyb
  refine ⟨S_out, fun κ C => (hS_hyb κ C).comp (comAndSim_isBounded cap κ C),
    fun C Z qZ κ z hZ => ?_⟩
  refine (Game.advantage_triangle _
    (exec (comAndProtocol cap) S_hyb C Z κ z).eval _).trans ?_
  have hZ_abs : OracleComp.IsQueryBounded (absorbHybrid C (comAndHybrid cap) Z κ z)
      (ucAbsorbBound qZ (3 * κ + 4)) :=
    Machine.isQueryBounded_link
      (isBounded_routeCorrupt C (isBounded_hybridWrap (comAndHybrid_isBounded cap κ C))) hZ
  have h1 : advantage (compose (comAndHybrid cap) σ) (comAndProtocol cap)
      (dummyAdversary 2 _ _) S_hyb C Z κ z ≤ ε C κ (ucAbsorbBound qZ (3 * κ + 4)) := by
    rw [comAndProtocol, advantage_compose]
    exact hadv₂ C (absorbHybrid C (comAndHybrid cap) Z) (ucAbsorbBound qZ (3 * κ + 4)) κ z hZ_abs
  have h2 : advantage (comAndProtocol cap) (fHComAnd cap).toProtocol
      S_hyb S_out C Z κ z ≤ hComAndError cap κ := by
    rw [advantage_compSim]
    exact advantage_comAnd_le cap C _ κ z
  refine (add_le_add h1 h2).trans_eq (add_comm _ _)

/-- Concrete end-to-end dummy-adversary simulator for `hComAndProtocolOfFot cap` (realizing
`fHComAnd cap` from bidirectional bit OT `fot Bool`) of per-activation call budget
`hComAndFotDummySimBudget κ` and corruption-pattern error `hComAndFotError cap C κ qZ`, valid
for any `cap : ℕ → ℕ`. -/
theorem hComAndProtocolOfFot_dummy_exists (cap : ℕ → ℕ) :
    ∃ S_D, (∀ κ C, (S_D κ C).IsBounded (hComAndFotDummySimBudget κ)) ∧
      ∀ C Z qZ κ z, OracleComp.IsQueryBounded (Z κ z) qZ →
        advantage (hComAndProtocolOfFot cap) (fHComAnd cap).toProtocol
          (dummyAdversary 2 _ _) S_D C Z κ z ≤ hComAndFotError cap C κ qZ := by
  obtain ⟨S₂, hS₂, hadv₂⟩ := hCom2ProtocolOfFot_dummy_exists (extCap cap)
  exact compose_comAnd_dummy_of_bound (cap := cap) (σ := hCom2ProtocolOfFot (extCap cap))
    S₂ hS₂ hadv₂

/-- Concrete end-to-end `ConcreteEmulates` theorem for `hComAndProtocolOfFot cap` against
`(fHComAnd cap).toProtocol` at corruption pattern `C`, for any `cap : ℕ → ℕ` and adversary bound
`qA`. -/
theorem hComAndProtocolOfFot_concreteEmulates (cap qA : ℕ → ℕ) {Q R : Type}
    (C : Finset (Fin 2)) :
    Computational.ConcreteEmulates
      (ucFixedCorruptCallProfile 2 HComAndInput HComAndOutput HComAndFotNetQ HComAndFotNetR
        Q R C qA)
      (ucCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) Q R
        (fun κ => ucCompSimBound (hComAndFotDummySimBudget κ) (qA κ)))
      (hComAndProtocolOfFot cap) (fHComAnd cap).toProtocol
      (fun _ qZ => qZ) (fun κ qZ => hComAndFotError cap C κ (ucAbsorbBound qZ (qA κ))) := by
  obtain ⟨S_D, hSD, hadv⟩ := hComAndProtocolOfFot_dummy_exists cap
  exact concreteEmulates_fixedC_of_dummy_bound (π := hComAndProtocolOfFot cap)
    (φ := (fHComAnd cap).toProtocol) (Q := Q) (R := R) C hSD
    fun κ qZ Z z hZ => hadv C Z qZ κ z hZ

end ConcreteSecurityTheorems

/-! ### 5. Non-vacuity and soundness sharpness witnesses -/

section NonVacuityAndSharpness

private theorem isQueryBounded_probQuery_bind {ι : Type} {spec : OracleSpec ι} {β : Type}
    {q : ι} {k : spec q → ProbOracleComp spec β} {n : ℕ}
    (hk : ∀ r, OracleComp.IsQueryBounded (k r) n) :
    OracleComp.IsQueryBounded (ProbOracleComp.query q >>= k) (n + 1) :=
  ((OracleComp.IsCostBounded.query (Sum.inr q)).bind (m := n) hk).mono (by omega)

private theorem hCom0DeliverSubLoop_isQueryBounded :
    ∀ k, OracleComp.IsQueryBounded (hCom0DeliverSubLoop k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 =>
    ((hCom0DeliverSubLoop_isQueryBounded k).bind (m := 1) fun _ =>
      isQueryBounded_probQuery_bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Query bound of `hCom0HonestEnv id₀ id₁ b₀ b₁`: `4 * κ + 17` queries at security parameter `κ`.
-/
theorem hCom0HonestEnv_isQueryBounded (id₀ id₁ : ℕ) (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (hCom0HonestEnv id₀ id₁ b₀ b₁ κ z) (4 * κ + 17) := by
  dsimp only [hCom0HonestEnv, queryParty, queryAdv]
  refine (isQueryBounded_probQuery_bind fun _ =>
    isQueryBounded_probQuery_bind fun _ =>
      isQueryBounded_probQuery_bind fun _ =>
        isQueryBounded_probQuery_bind fun _ =>
          ((hCom0DeliverSubLoop_isQueryBounded (4 * κ)).bind (m := 13) fun _ => ?_).mono
            le_rfl).mono (by omega)
  iterate 13 refine isQueryBounded_probQuery_bind fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- **Realizability / non-vacuity check (`κ = 80`, `qA = 4`, `qZ = 340`):**
at `cap κ = κ + 4`, `hCom0HonestEnv 0 1 true false 80 []` lies within `ucWithinCalls 80 340`,
produces `PMF.pure true` against `hComProtocol0 cap`, and both `hComFixedLenError 0 {0} 80 < 1` and
`hComAndFotError cap {0} 80 (ucAbsorbBound 340 4) < 1`. -/
theorem hCom0HonestEnv_nonvacuous_regime :
    let cap : ℕ → ℕ := fun κ => κ + 4
    ucWithinCalls 80 340 ⟨∅, hCom0HonestEnv 0 1 true false, []⟩ ∧
      (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) ∅
        (hCom0HonestEnv 0 1 true false) 80 []).eval = PMF.pure true ∧
      hComFixedLenError 0 {0} 80 < 1 ∧
      hComAndFotError cap {0} 80 (ucAbsorbBound 340 4) < 1 := by
  dsimp only
  refine ⟨(hCom0HonestEnv_isQueryBounded 0 1 true false 80 []).mono (by omega),
    eval_exec_hCom0HonestEnv (fun κ => κ + 4) true false 80 []
      (by omega) (by omega) (by omega), ?_, ?_⟩
  · simp [hComFixedLenError]
    norm_num
  · have hnum : ucAbsorbBound
        (hCom2HopQueryBound (extCap fun κ => κ + 4) 80
          (ucAbsorbBound (ucAbsorbBound 340 4) (3 * 80 + 4))) (8 * 80 + 1) + 1 ≤
        2 ^ 70 := by
      simp only [hCom2HopQueryBound, extCap, ucSessionHopBound, ucSessionUnitBound,
        ucAbsorbBound, hComFotProtocolBudget, hComFotDummySimBudget, hComSimBudget,
        stringOTSimBudget, ucCompSimBound]
      norm_num
    have hle : hComAndFotError (fun κ => κ + 4) {0} 80 (ucAbsorbBound 340 4) ≤
        ((84 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 80 +
          (((81 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 80 + ((2 ^ 70 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 81) := by
      unfold hComAndFotError hComAndError hCom2FotError
      rw [ite_eq_left_iff.mpr fun h => (h (Or.inl rfl)).elim]
      refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      exact_mod_cast hnum
    refine lt_of_le_of_lt hle ?_
    norm_num

/-- Explicit 18-call environment separating `comAndProtocol (fun _ => 3)` from
`(fHComAnd (fun _ => 3)).toProtocol` at `κ = 0`, `C = {0}`: corrupt party `0` commits
`(0 ↦ true, 1 ↦ true, 2 ↦ false)`, opens `[0]`, `[1]`, `[2]` on `fHCom2`, completes the
`κ = 0` verification (`sendChallenge 0 0 1 2` and `finishVerify 0 2`), and queries party `1`'s
openings and `.andVerified 0 0 1 2` output. -/
@[expose] def comAndCheatEnv :
    Environment 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun _ _ => do
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inl (0, .commit 0 true))))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inl (0, .commit 1 true))))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inl (0, .commit 2 false))))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inr ⟨0, .deliverCommit 0⟩)))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inr ⟨0, .deliverCommit 1⟩)))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inr ⟨0, .deliverCommit 2⟩)))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inl (0, .openLin [0]))))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inl (0, .openLin [1]))))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inl (0, .openLin [2]))))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inr ⟨0, .deliverOpen [0]⟩)))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inr ⟨0, .deliverOpen [1]⟩)))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inr (.inr ⟨0, .deliverOpen [2]⟩)))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inl (.sendChallenge 0 0 1 2)))
    let _ ← queryAdv (n := 2) (In := HComAndInput) (Out := HComAndOutput)
      (.inr (.inl (.finishVerify 0 2)))
    let r0 ← queryParty (n := 2) (AdvQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) 1 (.queryOpen [0])
    let r1 ← queryParty (n := 2) (AdvQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) 1 (.queryOpen [1])
    let r2 ← queryParty (n := 2) (AdvQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) 1 (.queryOpen [2])
    let rA ← queryParty (n := 2) (AdvQ := RoutedNetQ 2 HComAndInput ComAndFullNetQ)
      (AdvR := RoutedNetR HComAndOutput ComAndFullNetR) 1 (.queryAnd 0 1 2)
    return decide
      (r0 = some (.openedLin [0] true) ∧
       r1 = some (.openedLin [1] true) ∧
       r2 = some (.openedLin [2] false) ∧
       rA = some (.andVerified 0 0 1 2))

/-- `comAndCheatEnv` makes exactly `18` queries. -/
theorem comAndCheatEnv_isQueryBounded (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded (comAndCheatEnv κ z) 18 := by
  dsimp only [comAndCheatEnv, queryAdv, queryParty]
  iterate 18 refine isQueryBounded_probQuery_bind fun _ => ?_
  exact OracleComp.IsCostBounded.pure _ 0

/-- Polynomial query bound (`Polynomial.C 18`) for `comAndCheatEnv`. -/
theorem comAndCheatEnv_polyBounded : comAndCheatEnv.PolyBounded (Polynomial.C 18) := fun κ z => by
  simpa only [Polynomial.eval_C] using comAndCheatEnv_isQueryBounded κ z

/-- Ideal consistency invariant on `HComAndState` for sender `0`: every recorded `opened ids`
has `allCommitted ids` and value `xorBits bits ids`, and every `.pending`/`.verified` AND slot on
bank `0` satisfies `bitsAndHolds bits idA idB idD = true`. -/
private def AndConsistent (s : HComAndState) : Prop :=
  (∀ ids v, (s.hcom.bank 0).opened ids = some v →
    (s.hcom.bank 0).allCommitted ids = true ∧ v = xorBits (s.hcom.bank 0).bits ids) ∧
  (∀ idA idB idD,
    s.andSlots 0 idD = .pending idA idB ∨ s.andSlots 0 idD = .verified idA idB →
    bitsAndHolds (s.hcom.bank 0).bits idA idB idD = true)

private theorem HComState.allCommitted_update_none {s : HComState} {id : ℕ} {b : Bool}
    (hnone : s.bits id = none) {ids : List ℕ} (hall : s.allCommitted ids = true) :
    ({ s with bits := Function.update s.bits id (some b) } : HComState).allCommitted ids =
      true := by
  simp only [HComState.allCommitted, List.all_eq_true] at hall ⊢
  intro k hk
  have hsome := hall k hk
  by_cases hkid : k = id
  · subst hkid
    simp [hnone] at hsome
  · simp [Function.update_of_ne hkid, hsome]

private theorem xorBits_update_none {bits : ℕ → Option Bool} {id : ℕ} {b : Bool}
    (hnone : bits id = none) :
    ∀ {ids : List ℕ}, (∀ k ∈ ids, (bits k).isSome = true) →
      xorBits (Function.update bits id (some b)) ids = xorBits bits ids := by
  intro ids hsome
  induction ids with
  | nil => rfl
  | cons k ks ih =>
    have hkid : k ≠ id := by
      intro h
      subst h
      have hk := hsome k List.mem_cons_self
      simp [hnone] at hk
    have hcons : xorBits (Function.update bits id (some b)) (k :: ks) =
        (xorBits (Function.update bits id (some b)) [k] ^^
          xorBits (Function.update bits id (some b)) ks) := by
      simpa using xorBits_append (Function.update bits id (some b)) [k] ks
    have hcons' : xorBits bits (k :: ks) = (xorBits bits [k] ^^ xorBits bits ks) := by
      simpa using xorBits_append bits [k] ks
    rw [hcons, hcons', ih fun x hx => hsome x (List.mem_cons_of_mem _ hx)]
    simp [xorBits, Function.update_of_ne hkid]

private theorem bitsAndHolds_update_none {bits : ℕ → Option Bool} {id : ℕ} {b : Bool}
    (hnone : bits id = none) {idA idB idD : ℕ} (hholds : bitsAndHolds bits idA idB idD = true) :
    bitsAndHolds (Function.update bits id (some b)) idA idB idD = true := by
  unfold bitsAndHolds at hholds ⊢
  cases ha : bits idA with
  | none => simp [ha] at hholds
  | some a =>
    cases hb : bits idB with
    | none => simp [ha, hb] at hholds
    | some b' =>
      cases hd : bits idD with
      | none => simp [ha, hb, hd] at hholds
      | some d =>
        have ha' : idA ≠ id := fun h => by subst h; simp [hnone] at ha
        have hb' : idB ≠ id := fun h => by subst h; simp [hnone] at hb
        have hd' : idD ≠ id := fun h => by subst h; simp [hnone] at hd
        update_simp
        simpa [ha, hb, hd] using hholds

private theorem andConsistent_setAnd {s : HComAndState} (hc : AndConsistent s)
    (sender : Fin 2) (idD : ℕ) (st : AndSlotState)
    (hst : sender = 0 → ∀ idA' idB',
      st = .pending idA' idB' ∨ st = .verified idA' idB' →
      s.andHolds 0 idA' idB' idD = true) :
    AndConsistent (s.setAnd sender idD st) := by
  refine ⟨hc.1, fun idA' idB' idD' hs => ?_⟩
  fin_cases sender
  · by_cases hd : idD' = idD
    · subst hd
      simp only [HComAndState.setAnd, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        Function.update_self] at hs
      exact hst rfl idA' idB' hs
    · simp only [HComAndState.setAnd, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        Function.update_self, Function.update_of_ne hd] at hs
      exact hc.2 idA' idB' idD' hs
  · simpa [HComAndState.setAnd] using hc.2 idA' idB' idD' hs

private theorem andConsistent_stepInput {s : HComAndState} (hc : AndConsistent s)
    (i : Fin 2) (x : HComAndInput) :
    AndConsistent (s.stepInput i x).2 := by
  have hmk0 : ∀ pf, (⟨0, pf⟩ : Fin 2) = 0 := fun _ => rfl
  cases x with
  | commit id b =>
    rcases s with ⟨⟨bank⟩, andSlots⟩
    fin_cases i
    · dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
      split_ifs with hlt
      · obtain ⟨hc1, hc2⟩ := hc
        have hnone : (bank 0).bits id = none :=
          Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hlt).2
        refine ⟨fun ids v hv => ?_, fun idA idB idD hs => ?_⟩
        · simp only [hmk0, Function.update_self] at hv ⊢
          have hall := (hc1 ids v hv).1
          refine ⟨HComState.allCommitted_update_none hnone hall, ?_⟩
          rw [(hc1 ids v hv).2,
            xorBits_update_none hnone (by simpa [HComState.allCommitted] using hall)]
        · simp only [hmk0, Function.update_self] at hs ⊢
          exact bitsAndHolds_update_none hnone (hc2 idA idB idD hs)
      · exact hc
    · simpa [HComAndState.stepInput, HCom2State.stepInput, AndConsistent] using hc
  | openLin ids =>
    rcases s with ⟨⟨bank⟩, andSlots⟩
    fin_cases i
    · dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
      split_ifs with hall
      · refine ⟨fun ids' v hv => ?_, hc.2⟩
        simp only [hmk0, Function.update_self] at hv ⊢
        by_cases hEq : ids' = ids
        · subst hEq; rw [Function.update_self, Option.some.injEq] at hv; exact ⟨hall, hv.symm⟩
        · rw [Function.update_of_ne hEq] at hv; exact hc.1 ids' v hv
      · exact hc
    · simpa [HComAndState.stepInput, HCom2State.stepInput, AndConsistent] using hc
  | queryCommit _ | queryOpen _ =>
    simpa [HComAndState.stepInput, HCom2State.stepInput, HComState.stepInput] using hc
  | queryAnd _ _ _ =>
    dsimp only [HComAndState.stepInput]
    cases s.andSlots (1 - i) _ <;> dsimp only <;> (try split_ifs) <;> exact hc
  | proveAnd idA idB idD =>
    dsimp only [HComAndState.stepInput]
    split_ifs with hp
    · refine andConsistent_setAnd hc i idD (.pending idA idB) fun hi _ _ h => ?_
      rcases h with h1 | h2
      · rcases (AndSlotState.pending.injEq _ _ _ _).mp h1 with ⟨rfl, rfl⟩
        subst hi
        exact (Bool.and_eq_true_iff.mp hp).2
      · cases h2
    · exact hc

private theorem hcomState_stepBackdoor_bits_opened (cmd : HComBackdoor) (s : HComState) :
    (s.stepBackdoor cmd).2.bits = s.bits ∧ (s.stepBackdoor cmd).2.opened = s.opened := by
  cases cmd <;> simp only [HComState.stepBackdoor] <;> (try split_ifs) <;> simp

private theorem hcom2State_stepBackdoor_bits_opened (bq : HCom2Backdoor) (s : HCom2State) :
    ((s.stepBackdoor bq).2.bank 0).bits = (s.bank 0).bits ∧
      ((s.stepBackdoor bq).2.bank 0).opened = (s.bank 0).opened := by
  rcases bq with ⟨sender, cmd⟩
  by_cases h : sender = 0
  · subst h
    simp [HCom2State.stepBackdoor, hcomState_stepBackdoor_bits_opened]
  · simp [HCom2State.stepBackdoor, Function.update_of_ne (Ne.symm h)]

private theorem andConsistent_stepBackdoor {s : HComAndState} (hc : AndConsistent s)
    (q : HComAndBackdoor) :
    AndConsistent (s.stepBackdoor q).2 := by
  cases q with
  | hcom bq =>
    have ⟨hbits, hop⟩ := hcom2State_stepBackdoor_bits_opened bq s.hcom
    refine ⟨fun ids v hv => ?_, fun idA idB idD hs => ?_⟩
    · simp only [HComAndState.stepBackdoor, HComState.allCommitted, hbits, hop] at hv ⊢
      simpa [HComState.allCommitted] using hc.1 ids v hv
    · simp only [HComAndState.stepBackdoor, hbits] at hs ⊢
      exact hc.2 idA idB idD hs
  | queryAnd _ _ =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots _ _ <;> exact hc
  | deliverAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    split_ifs
    · cases hs_eq : s.andSlots sender idD <;> dsimp only
      · exact hc
      · next idA idB =>
        refine andConsistent_setAnd hc sender idD (.verified idA idB) fun hs0 _ _ h => ?_
        rcases h with h1 | h2
        · cases h1
        · rcases (AndSlotState.verified.injEq _ _ _ _).mp h2 with ⟨rfl, rfl⟩
          subst hs0
          exact hc.2 idA idB idD (Or.inl hs_eq)
      · exact hc
      · exact hc
    · exact hc
  | abortAnd sender idD =>
    dsimp only [HComAndState.stepBackdoor]
    cases s.andSlots sender idD <;> dsimp only <;> first
      | exact hc
      | exact andConsistent_setAnd hc sender idD .aborted fun _ _ _ h => by
          rcases h with h | h <;> cases h

private theorem andConsistent_corruptRouter_runFrom {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (p : ProbOracleComp (protocolSpec 2 HComAndInput HComAndOutput
      (RoutedNetQ 2 HComAndInput HComAndBackdoor)
      (RoutedNetR HComAndOutput (Option HComAndOutput))) α)
    (s : HComAndState) (hc : AndConsistent s) {r : α} {s' : HComAndState}
    (hmem : (r, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom p s)).support) :
    AndConsistent s' := by
  induction p using OracleComp.induction generalizing s with
  | pure a =>
    erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hmem
    rcases Prod.mk.inj hmem with ⟨_, rfl⟩
    exact hc
  | query_bind q f ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hmem
    rcases q with k | (⟨i, x⟩ | bq)
    · erw [Machine.runFrom_bind, Machine.runFrom_query_inl, Machine.closeEval_bind,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨a, s₁⟩, h₁, h₂⟩
      simp only [Machine.closeEval_map, PMF.mem_support_map_iff] at h₁
      rcases h₁ with ⟨_, _, _, rfl⟩
      exact ih a s hc h₂
    · erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨ro, s₁⟩, hs₁, hmem₂⟩
      dsimp only [corruptRouter, IdealFunctionality.toProtocol, fHComAnd] at hs₁
      split_ifs at hs₁
      · erw [Machine.closeEval_pure, PMF.mem_support_pure_iff] at hs₁
        cases congrArg Prod.snd hs₁
        exact ih ro s hc hmem₂
      · dsimp only [StateT.run] at hs₁
        erw [Machine.closeEval_sample, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs₁
        cases congrArg Prod.snd hs₁
        exact ih ro _ (andConsistent_stepInput hc i x) hmem₂
    · erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind,
        PMF.mem_support_bind_iff] at hmem
      rcases hmem with ⟨⟨ro, s₁⟩, hs₁, hmem₂⟩
      rcases bq with ⟨j, y⟩ | cmd
      · dsimp only [corruptRouter, IdealFunctionality.toProtocol, fHComAnd, routeNet] at hs₁
        split_ifs at hs₁
        · erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample,
            ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hs₁
          cases congrArg Prod.snd hs₁
          exact ih ro _ (andConsistent_stepInput hc j y) hmem₂
        · erw [StateT.run_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hs₁
          cases congrArg Prod.snd hs₁
          exact ih ro s hc hmem₂
      · dsimp only [corruptRouter, IdealFunctionality.toProtocol, fHComAnd, routeNet] at hs₁
        erw [StateT.run_map, Machine.closeEval_map, Machine.closeEval_sample,
          ProbComp.eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hs₁
        cases congrArg Prod.snd hs₁
        exact ih ro _ (andConsistent_stepBackdoor hc cmd) hmem₂

private theorem andConsistent_contradiction {s : HComAndState} (hc : AndConsistent s)
    (h0 : (s.stepInput 1 (.queryOpen [0])).1 = some (.openedLin [0] true))
    (h1 : (s.stepInput 1 (.queryOpen [1])).1 = some (.openedLin [1] true))
    (h2 : (s.stepInput 1 (.queryOpen [2])).1 = some (.openedLin [2] false))
    (ha : (s.stepInput 1 (.queryAnd 0 1 2)).1 = some (.andVerified 0 0 1 2)) : False := by
  have hb (id : ℕ) (v : Bool)
      (hq : (s.stepInput 1 (.queryOpen [id])).1 = some (.openedLin [id] v)) :
      (s.hcom.bank 0).bits id = some v := by
    simp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepReceiver,
      show (1 - (1 : Fin 2) : Fin 2) = 0 by decide] at hq
    split_ifs at hq with hd hsab
    · cases hop : (s.hcom.bank 0).opened [id] with
      | none => simp [hop] at hq
      | some w =>
        simp only [hop, Option.map_some, HComOutput.toAnd, Option.some.injEq,
          HComAndOutput.openedLin.injEq] at hq
        rcases hq with ⟨_, rfl⟩
        obtain ⟨hall, hval⟩ := hc.1 [id] w hop
        simp only [HComState.allCommitted, List.all_eq_true, List.mem_singleton,
          forall_eq] at hall
        cases hbi : (s.hcom.bank 0).bits id with
        | none => simp [hbi] at hall
        | some bit =>
          simp only [xorBits, List.foldl_cons, List.foldl_nil, hbi, Option.getD_some,
            Bool.false_bne] at hval
          exact congrArg some hval.symm
    · simp [HComOutput.toAnd] at hq
    · simp at hq
  have hb0 := hb 0 true h0
  have hb1 := hb 1 true h1
  have hb2 := hb 2 false h2
  simp only [HComAndState.stepInput, Fin.reduceSub] at ha
  cases hslot : s.andSlots 0 2 with
  | idle => simp [hslot] at ha
  | pending _ _ => simp [hslot] at ha
  | aborted => simp [hslot] at ha
  | verified idA' idB' =>
    simp only [hslot] at ha
    split_ifs at ha with heq
    · have hholds := hc.2 idA' idB' 2 (Or.inr hslot)
      rcases Bool.and_eq_true_iff.mp heq with ⟨hA, hB⟩
      simp only [decide_eq_true_eq] at hA hB
      subst hA hB
      simp [bitsAndHolds, hb0, hb1, hb2] at hholds
    · simp at ha

private theorem advQuery_preserves_pure_false
    {S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)}
    {κ : ℕ}
    (hadv_pres : ∀ q st st' r, AndConsistent st.2 →
      (r, st') ∈ (Machine.closeEval (((execMachine (fHComAnd (fun _ => 3)).toProtocol
        S κ {0}).handle (.inr q)).run st)).support →
      AndConsistent st'.2)
    {q : RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {p : RoutedNetR HComAndOutput ComAndFullNetR →
      ProbOracleComp (execSpec 2 HComAndInput HComAndOutput
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR)) Bool}
    {st : (execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).State}
    (hc : AndConsistent st.2)
    (hcont : ∀ r st', AndConsistent st'.2 →
      (Machine.closeEval
        ((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).runFrom (p r) st')).map
          Prod.fst = PMF.pure false) :
    (Machine.closeEval
      ((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).runFrom
        (ProbOracleComp.query (.inr q) >>= p) st)).map Prod.fst = PMF.pure false := by
  rw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind, PMF.map_bind]
  exact PMF.bind_eq_pure_of_forall_mem_support fun ⟨r, st'⟩ hmem =>
    hcont r st' (hadv_pres q st st' r hc hmem)

private theorem closeEval_execMachine_fHComAnd_inl
    {S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)}
    {κ : ℕ} (st : (execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).State)
    (x : HComAndInput) :
    Machine.closeEval (((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).handle
        (.inl (1, x))).run st) =
      PMF.pure ((st.2.stepInput 1 x).1, (st.1, (st.2.stepInput 1 x).2)) := by
  rcases st with ⟨sS, sF⟩
  dsimp only [execMachine, Machine.liftRight, Machine.comp]
  change Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter {0} ((fHComAnd (fun _ => 3)).toProtocol κ {0})).runFrom
      ((StateT.lift (ProbOracleComp.query (.inl (1, x)))).run sS) sF) = _
  rw [StateT.run_lift, Machine.runFrom, ProbOracleComp.query, OracleComp.interpret_bind,
    OracleComp.interpret_query]
  simp only [OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure]
  dsimp only [Machine.handler, corruptRouter, IdealFunctionality.toProtocol, fHComAnd,
    OracleComp.sumHandler, StateT.run]
  simp only [show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide, ↓reduceIte,
    ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_map, Machine.closeEval_bind,
    Machine.closeEval_sample, Machine.closeEval_pure, PMF.pure_map]
  rfl

private theorem eval_ideal_comAndCheat_tail
    {S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)}
    {κ : ℕ}
    (st : (execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).State)
    (hc : AndConsistent st.2) :
    (Machine.closeEval ((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).runFrom
      (do
        let r0 ← ProbOracleComp.query (spec := execSpec 2 HComAndInput HComAndOutput
          (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
          (Sum.inl (1, HComAndInput.queryOpen [0]))
        let r1 ← ProbOracleComp.query (spec := execSpec 2 HComAndInput HComAndOutput
          (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
          (Sum.inl (1, HComAndInput.queryOpen [1]))
        let r2 ← ProbOracleComp.query (spec := execSpec 2 HComAndInput HComAndOutput
          (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
          (Sum.inl (1, HComAndInput.queryOpen [2]))
        let rA ← ProbOracleComp.query (spec := execSpec 2 HComAndInput HComAndOutput
          (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
          (Sum.inl (1, HComAndInput.queryAnd 0 1 2))
        return decide
          (r0 = some (HComAndOutput.openedLin [0] true) ∧
           r1 = some (HComAndOutput.openedLin [1] true) ∧
           r2 = some (HComAndOutput.openedLin [2] false) ∧
           rA = some (HComAndOutput.andVerified 0 0 1 2))) st)).map Prod.fst = PMF.pure false := by
  erw [Machine.closeEval_runFrom_query_pure _ _ _ _ st _
      (closeEval_execMachine_fHComAnd_inl st (.queryOpen [0])),
    Machine.closeEval_runFrom_query_pure _ _ _ _ st _
      (closeEval_execMachine_fHComAnd_inl st (.queryOpen [1])),
    Machine.closeEval_runFrom_query_pure _ _ _ _ st _
      (closeEval_execMachine_fHComAnd_inl st (.queryOpen [2])),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _
      (closeEval_execMachine_fHComAnd_inl st (.queryAnd 0 1 2)),
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  dsimp only
  refine congrArg PMF.pure ?_
  rw [decide_eq_false_iff_not]
  intro hmatch
  exact andConsistent_contradiction hc hmatch.1 hmatch.2.1 hmatch.2.2.1 hmatch.2.2.2

/-- **Ideal impossibility for `comAndCheatEnv`:** against every simulator `S`,
`fHComAnd (fun _ => 3)` outputs `false` with probability `1` on `comAndCheatEnv κ z`
under `C = {0}`. -/
theorem eval_exec_fHComAnd_comAndCheatEnv_eq_pure_false
    (S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (fHComAnd (fun _ => 3)).toProtocol S {0} comAndCheatEnv κ z).eval = PMF.pure false := by
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  have hinit : ∀ s ∈
      ((execMachine (fHComAnd (fun _ => 3)).toProtocol S κ {0}).init).eval.support,
      AndConsistent s.2 := by
    intro s hs
    dsimp only [execMachine, Machine.init, Machine.liftRight, Machine.comp,
      corruptRouter, IdealFunctionality.toProtocol, fHComAnd] at hs
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] at hs
    obtain ⟨_, _, hs''⟩ := (PMF.mem_support_bind_iff _ _ _).mp hs
    erw [PMF.mem_support_pure_iff] at hs''
    have hF : s.2 = HComAndState.init 3 := congrArg Prod.snd hs''
    rw [hF]
    exact ⟨fun _ _ h => by simp [HComAndState.init, HCom2State.init] at h, fun _ _ _ h => by
      rcases h with h1 | h2
      · exact absurd h1 (by simp [HComAndState.init])
      · exact absurd h2 (by simp [HComAndState.init])⟩
  have hadv_pres : ∀ q st st' r, AndConsistent st.2 →
      (r, st') ∈ (Machine.closeEval (((execMachine (fHComAnd (fun _ => 3)).toProtocol
        S κ {0}).handle (.inr q)).run st)).support →
      AndConsistent st'.2 := by
    intro q st st' r hc hmem
    dsimp only [execMachine, Machine.liftRight, Machine.comp, StateT.run] at hmem
    erw [Machine.closeEval_map, PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨⟨_, _⟩, sF₁⟩, hrf, hEq⟩
    have hF' : sF₁ = st'.2 := congrArg (fun p : _ × _ => p.2.2) hEq
    rw [← hF']
    exact andConsistent_corruptRouter_runFrom (fun _ => 3) κ {0} _ st.2 hc hrf
  refine PMF.bind_eq_pure_of_forall_mem_support fun st₀ hst₀ => ?_
  dsimp only [comAndCheatEnv, queryAdv, queryParty]
  have hc0 := hinit st₀ hst₀
  iterate 14
    refine advQuery_preserves_pure_false hadv_pres (by assumption) fun _ _ hc => ?_
  exact eval_ideal_comAndCheat_tail _ (by assumption)

private def cheatF2State : HCom2State :=
  ((((((((((((HCom2State.init 3
    |>.stepInput 0 (.commit 0 true)).2
    |>.stepInput 0 (.commit 1 true)).2
    |>.stepInput 0 (.commit 2 false)).2
    |>.stepBackdoor ⟨0, .deliverCommit 0⟩).2
    |>.stepBackdoor ⟨0, .deliverCommit 1⟩).2
    |>.stepBackdoor ⟨0, .deliverCommit 2⟩).2
    |>.stepInput 0 (.openLin [0])).2
    |>.stepInput 0 (.openLin [1])).2
    |>.stepInput 0 (.openLin [2])).2
    |>.stepBackdoor ⟨0, .deliverOpen [0]⟩).2
    |>.stepBackdoor ⟨0, .deliverOpen [1]⟩).2
    |>.stepBackdoor ⟨0, .deliverOpen [2]⟩).2

private theorem cheatF2State_queryOpen :
    (cheatF2State.stepInput 1 (.queryOpen [0])).1 = some (.openedLin [0] true) ∧
      (cheatF2State.stepInput 1 (.queryOpen [1])).1 = some (.openedLin [1] true) ∧
      (cheatF2State.stepInput 1 (.queryOpen [2])).1 = some (.openedLin [2] false) := by
  simp [cheatF2State, HCom2State.init, HCom2State.stepInput, HCom2State.stepBackdoor,
    HComState.stepSender, HComState.stepReceiver, HComState.stepBackdoor,
    HComState.allCommitted, xorBits]

private theorem closeEval_comAndProtocol_comAndCheat_tail :
    PMF.map Prod.fst (Machine.closeEval ((corruptRouter {0}
      (comAndProtocol (fun _ => 3) 0 {0})).runFrom
      (do
        let _ ← ProbOracleComp.query (.inr (.inr (.inl (.sendChallenge 0 0 1 2))))
        let _ ← ProbOracleComp.query (.inr (.inr (.inl (.finishVerify 0 2))))
        let r0 ← ProbOracleComp.query (.inl (1, .queryOpen [0]))
        let r1 ← ProbOracleComp.query (.inl (1, .queryOpen [1]))
        let r2 ← ProbOracleComp.query (.inl (1, .queryOpen [2]))
        let rA ← ProbOracleComp.query (.inl (1, .queryAnd 0 1 2))
        pure (decide
          (r0 = some (.openedLin [0] true) ∧ r1 = some (.openedLin [1] true) ∧
           r2 = some (.openedLin [2] false) ∧ rA = some (.andVerified 0 0 1 2))))
      ({}, cheatF2State))) = PMF.pure true := by
  let sC1 : ComAndHybridState := ({} : ComAndHybridState).setVerifier 0 2 (.challenged 0 1 [])
  let sC2 : ComAndHybridState := sC1.setVerifier 0 2 (.verified 0 1)
  have hsb0 : (sampleBits 0).eval = PMF.pure ([] : List Bool) := by
    rw [eval_sampleBits 0]
    refine PMF.ext fun xs => ?_
    simp only [PMF.map_apply, PMF.uniformOfFintype_apply, PMF.pure_apply,
      tsum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun b hb => (hb (Subsingleton.elim b _)).elim)]
    by_cases h : xs = []
    · subst h; simp
    · simp [List.ofFn_zero]
  have hchal : Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
        (.inr (.inr (.inl (.sendChallenge 0 0 1 2))))).run ({}, cheatF2State)) =
      PMF.pure (.inr (.inl (.challenge (some []))), (sC1, cheatF2State)) := by
    rw [closeEval_real_sendChallenge 0 0 1 2 {} cheatF2State (by rfl), hsb0]
    simp only [show (1 - (0 : Fin 2) : Fin 2) = 1 by decide,
      show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide,
      show (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) by decide, ↓reduceIte,
      cheatF2State, evalCheckAuxCom, HCom2State.init,
      HCom2State.stepInput, HCom2State.stepBackdoor, HComState.stepSender, HComState.stepBackdoor,
      Function.update_self, PMF.pure_map]
    rfl
  have hfin : Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
        (.inr (.inr (.inl (.finishVerify 0 2))))).run (sC1, cheatF2State)) =
      PMF.pure (.inr (.inl .ack), (sC2, cheatF2State)) := by
    rw [closeEval_real_finishVerify 0 2 sC1 cheatF2State (by rfl)]
    simp only [show (1 - (0 : Fin 2) : Fin 2) = 1 by decide,
      show (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) by decide, ↓reduceIte, sC1, sC2,
      cheatF2State, evalVerifyAux, HCom2State.init,
      HCom2State.stepInput, HCom2State.stepBackdoor, HComState.stepSender, HComState.stepBackdoor,
      Function.update_self, ComAndHybridState.setVerifier]
    rfl
  have hqOpen : ∀ id : ℕ, id < 3 →
      Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
          (.inl (1, .queryOpen [id]))).run (sC2, cheatF2State)) =
        PMF.pure ((cheatF2State.stepInput 1 (.queryOpen [id])).1.map HComOutput.toAnd,
          (sC2, cheatF2State)) := fun id hid => by
    rw [closeEval_real_queryOpen (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) [id]
      sC2 cheatF2State]
    simp only [show ([id] : List ℕ).all (· < 3) = true by simp [hid], ↓reduceIte]
    rfl
  have hqAnd : Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
        (.inl (1, .queryAnd 0 1 2))).run (sC2, cheatF2State)) =
      PMF.pure (some (.andVerified 0 0 1 2), (sC2, cheatF2State)) := by
    have hsub1 : (1 - (1 : Fin 2) : Fin 2) = 0 := rfl
    rw [closeEval_real_queryAnd (by decide : (1 : Fin 2) ∉ ({0} : Finset (Fin 2))) 0 1 2
      sC2 cheatF2State, hsub1]
    simp only [sC2, ComAndHybridState.setVerifier, Function.update_self, Bool.and_self]
    rfl
  erw [Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ hchal,
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ hfin,
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hqOpen 0 (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hqOpen 1 (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hqOpen 2 (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ hqAnd,
    Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp only [cheatF2State_queryOpen.1, cheatF2State_queryOpen.2.1, cheatF2State_queryOpen.2.2,
    Option.map_some, HComOutput.toAnd]
  rfl

/-- **Real cheating success (`κ = 0`):** on `comAndCheatEnv 0 z` under `C = {0}`,
`comAndProtocol (fun _ => 3)` accepts the false AND proof with probability `1`. -/
theorem eval_exec_comAndProtocol_comAndCheatEnv_eq_pure_true (z : List Bool) :
    (exec (comAndProtocol (fun _ => 3)) (dummyAdversary 2 _ _) {0}
      comAndCheatEnv 0 z).eval = PMF.pure true := by
  rw [exec_dummyAdversary (π := comAndProtocol (fun _ => 3)),
    Machine.eval_run_eq_bind_closeEval, realMachine_init_eval]
  erw [PMF.pure_bind]
  dsimp only [comAndCheatEnv, queryAdv, queryParty]
  have hsub_in : ∀ (q : Fin 2 × HComInput) (st : ComAndHybridState × HCom2State),
      q.1 ∈ ({0} : Finset (Fin 2)) →
      Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
          (.inr (.inr (.inr (.inl q))))).run st) =
        PMF.pure (.inr (.inr (.inl (st.2.stepInput q.1 q.2).1)),
          (st.1, (st.2.stepInput q.1 q.2).2)) := fun q st hmem => by
    rw [closeEval_comAndProtocol_subNet]
    simp only [routedPure, routeNet, hmem, ↓reduceIte]
    rfl
  have hsub_bd : ∀ (bq : HCom2Backdoor) (st : ComAndHybridState × HCom2State),
      Machine.closeEval (((corruptRouter {0} (comAndProtocol (fun _ => 3) 0 {0})).handle
          (.inr (.inr (.inr (.inr bq))))).run st) =
        PMF.pure (.inr (.inr (.inr (st.2.stepBackdoor bq).1)),
          (st.1, (st.2.stepBackdoor bq).2)) := fun bq st => by
    rw [closeEval_comAndProtocol_subNet]
    rfl
  erw [Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_in _ _ (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_in _ _ (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_in _ _ (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_bd _ _),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_bd _ _),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_bd _ _),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_in _ _ (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_in _ _ (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_in _ _ (by decide)),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_bd _ _),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_bd _ _),
    Machine.closeEval_runFrom_query_pure _ _ _ _ _ _ (hsub_bd _ _)]
  exact closeEval_comAndProtocol_comAndCheat_tail

/-- **Exact `1`-advantage soundness sharpness at `κ = 0`, `C = {0}`:** against every simulator `S`,
`comAndCheatEnv` distinguishes `comAndProtocol (fun _ => 3)` from `(fHComAnd (fun _ => 3))`
with advantage `1`. -/
theorem advantage_comAndCheatEnv_eq_one
    (S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    (z : List Bool) :
    advantage (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol
      (dummyAdversary 2 _ _) S {0} comAndCheatEnv 0 z = 1 := by
  rw [advantage]
  change Game.advantage
      (exec (comAndProtocol (fun _ => 3)) (dummyAdversary 2 _ _) {0} comAndCheatEnv 0 z).eval
      (exec (fHComAnd (fun _ => 3)).toProtocol S {0} comAndCheatEnv 0 z).eval = 1
  rw [eval_exec_comAndProtocol_comAndCheatEnv_eq_pure_true z,
    eval_exec_fHComAnd_comAndCheatEnv_eq_pure_false S 0 z]
  apply NNReal.eq
  rw [Game.coe_advantage]
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, Bool.true_eq_false]
  norm_num

/-- **Concrete `Game.IndistinguishableWithin` refutation (`κ = 0`, `C = {0}`):** no simulator `S`
achieves `ε 0 q < 1` for `q ≥ 18`. -/
theorem not_indistinguishableWithin_comAndCheatEnv
    (S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    {q : ℕ} (hq : 18 ≤ q) {ε : ℕ → ℕ → ℝ≥0} (hlt : ε 0 q < 1) :
    ¬ Game.IndistinguishableWithin (ucDummyGame (comAndProtocol (fun _ => 3)))
      (ucGame (fHComAnd (fun _ => 3)).toProtocol S) ucWithinCalls ε := by
  intro hInd
  refine Game.IndistinguishableWithin.not_of_lt 0 q ⟨{0}, comAndCheatEnv, []⟩
    ((comAndCheatEnv_isQueryBounded 0 []).mono hq) ?_ hInd
  dsimp only [ucDummyGame, ucGame]
  change ε 0 q < advantage (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol
    (dummyAdversary 2 _ _) S {0} comAndCheatEnv 0 []
  rwa [advantage_comAndCheatEnv_eq_one S []]

/-- **Concrete `ConcreteWitness` refutation (`κ = 0`, `C = {0}`):** no simulator `S₀`
witnesses `ConcreteWitness` against `comAndCheatEnv` whenever `ε 0 q < 1` and `18 ≤ q`. -/
theorem not_concreteWitness_comAndCheatEnv {qS : ℕ → ℕ} {Φ : ℕ → ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (S₀ : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
      (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR))
    {q : ℕ} (hq : 18 ≤ q) (hlt : ε 0 q < 1) :
    ¬ Computational.ConcreteWitness
      (ucCallProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR _ _ (fun _ => 1))
      (ucCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) _ _ qS)
      (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol
      (dummyAdversary 2 _ _) S₀ Φ ε := by
  intro hw
  have hbd := hw.bound 0 q {0} comAndCheatEnv (fun _ => pure []) fun z =>
    (comAndCheatEnv_isQueryBounded 0 z).mono hq
  have hadv : Game.advantage
      (Computational.sampled
        (exec (comAndProtocol (fun _ => 3)) (dummyAdversary 2 _ _) {0} comAndCheatEnv)
        (fun _ => pure []) 0)
      (Computational.sampled
        (exec (fHComAnd (fun _ => 3)).toProtocol S₀ {0} comAndCheatEnv)
        (fun _ => pure []) 0) = 1 := by
    simp only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind]
    exact advantage_comAndCheatEnv_eq_one S₀ []
  rw [hadv] at hbd
  exact not_lt_of_ge hbd hlt

/-- **Concrete `ConcreteEmulates` refutation (`κ = 0`):** no simulator achieves
`ConcreteEmulates` between `comAndProtocol (fun _ => 3)` and `(fHComAnd (fun _ => 3)).toProtocol`
with `ε 0 q < 1` for `q ≥ 18`. -/
theorem not_concreteEmulates_comAndCheatEnv {qS : ℕ → ℕ} {Φ : ℕ → ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ≥0} {q : ℕ} (hq : 18 ≤ q) (hlt : ε 0 q < 1) :
    ¬ Computational.ConcreteEmulates
      (ucCallProfile 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR)
        (fun _ => 1))
      (ucCallProfile 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput)
        (RoutedNetQ 2 HComAndInput ComAndFullNetQ) (RoutedNetR HComAndOutput ComAndFullNetR) qS)
      (comAndProtocol (fun _ => 3)) (fHComAnd (fun _ => 3)).toProtocol Φ ε := by
  intro hem
  obtain ⟨S₀, hw⟩ := hem (dummyAdversary 2 _ _) (fun κ C => by
    simpa [Polynomial.eval_one] using dummyAdversary_polyBounded 2 _ _ κ C)
  exact not_concreteWitness_comAndCheatEnv S₀ hq hlt hw

end NonVacuityAndSharpness

end Cslib.Crypto.Protocols.UC
