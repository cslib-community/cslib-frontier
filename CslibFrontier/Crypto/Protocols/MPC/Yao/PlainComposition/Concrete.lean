/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete Composition Bounds and Leakage Attacks for Plain-Model Yao

This module packages the hybrid-to-plain-model composition bounds of
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainComposition.lean` into resource-indexed
`Game.IndistinguishableWithin` theorems, concrete-to-asymptotic recovery, and exact `= 1`
leakage attacks when either the OT subprotocol or the garbling scheme lacks privacy:

* **Concrete OT-replacement composition (`yaoComposedOneSidedIdealGame`,
  `yaoComposedOneSidedRealGame`, `yaoComposedIdealGame`, `yaoComposedRealGame`):**
  - Corrupted garbler (`{0}`): concrete `(WithinOT, ε_OT)` security of the transfer subprotocol `OT`
    yields concrete `(fun n res D => 0 < n ∧ Within n res D, fun n r => ε_OT n (mapResOT n r))`-
    indistinguishability for both `composedOneSidedProtocol` and `composedProtocol`, with `0` hybrid
    garbler loss.
  - Corrupted evaluator (`{1}`): concrete `(WithinG, ε_G)` `prv.sim` security of `G` plus
    `(WithinOT, ε_OT)` security of `OT` yields concrete `ε_G + ε_OT` indistinguishability over
    `fun n res D => 0 < n ∧ Within n res D` for `composedProtocol`.
* **Concrete-to-asymptotic recovery (`yaoComposed_indistinguishable_of_concrete`):** negligible
  `ε_G` and `ε_OT` schedules along `PolyResource` recover asymptotic `Game.Indistinguishable`
  directly via `negligible_of_eventually_le` for `n ≥ 1`.
* **Exact `= 1` failure attacks over arbitrary `{Within}`:**
  - `transparentChoiceOTProtocol`: plain-model `noOracleSpec` OT protocol sending the receiver's
    choice bit in the clear, enabling a corrupted garbler to recover `x₁` with advantage `1`
    (`not_transparentOT_composed_indistinguishableWithin_lt`).
  - `leakyAndGarbling`: `Correct` projective garbling scheme encoding input wire `0` as `[false]` /
    `[true]`, enabling a corrupted evaluator to recover `x₀` with advantage `1` against any
    simulator for `x₁ = ![false]` (`not_leakyGarbling_composed_indistinguishableWithin_lt`).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC.Yao

open Cslib.Crypto Cslib.Crypto.Garbling Cslib.Probability
open scoped ENNReal NNReal

/-! ### 1. Concrete games and `ε_G + ε_OT` composition bounds -/

section Composition

variable {Fn Λ : Type} {G : Scheme Fn}
variable {spec₂ : MultiOracleSpec} {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}

/-- Concrete ideal joint view-and-output game for `composedOneSidedProtocol`. -/
noncomputable def yaoComposedOneSidedIdealGame (G : Scheme Fn) (c : Params G)
    (I : Finset (Fin 2))
    (sim : ∀ (_n : ℕ), CoalitionSimulator (Schedule.compose (fun _ => sc₂) (oneSidedSchedule c))
      (Input c) (Schedule.ComposedCoins (fun _ => Coins₂) Coins (oneSidedSchedule c))
      (fun _ => List Bool) I)
    (x : (i : Fin 2) → Input c i)
    (D : ∀ (_n : ℕ), ((i : I) → PartyView (Input c)
      (Schedule.ComposedCoins (fun _ => Coins₂) Coins (oneSidedSchedule c))
      (Schedule.compose (fun _ => sc₂) (oneSidedSchedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval ((idealJoint (oneSidedFunctionality G c) I (sim n) x).bind (D n))

/-- Concrete real joint view-and-output game for `composedOneSidedProtocol`. -/
noncomputable def yaoComposedOneSidedRealGame (G : Scheme Fn) (c : Params G)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂) (I : Finset (Fin 2))
    (x : (i : Fin 2) → Input c i)
    (D : ∀ (_n : ℕ), ((i : I) → PartyView (Input c)
      (Schedule.ComposedCoins (fun _ => Coins₂) Coins (oneSidedSchedule c))
      (Schedule.compose (fun _ => sc₂) (oneSidedSchedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((composedOneSidedProtocol G n c (OT n)).realJoint (W₂ n) I x).bind
    fun res => ProbComp.eval (D n res)

/-- Concrete ideal joint view-and-output game for `composedProtocol`. -/
noncomputable def yaoComposedIdealGame (G : Scheme Fn) (c : Params G) (I : Finset (Fin 2))
    (sim : ∀ (_n : ℕ), CoalitionSimulator (Schedule.compose (fun _ => sc₂) (schedule c))
      (Input c) (Schedule.ComposedCoins (fun _ => Coins₂) Coins (schedule c))
      (fun _ => List Bool) I)
    (x : (i : Fin 2) → Input c i)
    (D : ∀ (_n : ℕ), ((i : I) → PartyView (Input c)
      (Schedule.ComposedCoins (fun _ => Coins₂) Coins (schedule c))
      (Schedule.compose (fun _ => sc₂) (schedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval ((idealJoint (functionality G c) I (sim n) x).bind (D n))

/-- Concrete real joint view-and-output game for `composedProtocol`. -/
noncomputable def yaoComposedRealGame (G : Scheme Fn) (c : Params G)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂) (I : Finset (Fin 2))
    (x : (i : Fin 2) → Input c i)
    (D : ∀ (_n : ℕ), ((i : I) → PartyView (Input c)
      (Schedule.ComposedCoins (fun _ => Coins₂) Coins (schedule c))
      (Schedule.compose (fun _ => sc₂) (schedule c)) i) ×
      ((i : Fin 2) → List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((composedProtocol G n c (OT n)).realJoint (W₂ n) I x).bind
    fun res => ProbComp.eval (D n res)

/-- Concrete ideal/real game wrapper for the batched `OT` subprotocol on query tuple `q`. -/
noncomputable def batchOTIdealGame (k : ℕ) (L : Type) {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (J : Finset (Fin 2))
    (S₂ : ∀ (_n : ℕ), CoalitionSimulator sc₂ ((batchOTSpec k L).Query ()) Coins₂
      ((batchOTSpec k L).Answer ()) J)
    (q : (i : Fin 2) → (batchOTSpec k L).Query () i)
    (D : ∀ (_n : ℕ), ((i : J) → PartyView ((batchOTSpec k L).Query ()) Coins₂ sc₂ i) ×
      ((i : Fin 2) → (batchOTSpec k L).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval ((idealJoint (batchOTFunctionality k L) J (S₂ n) q).bind (D n))

/-- Concrete real game wrapper for the batched `OT` subprotocol on query tuple `q`. -/
noncomputable def batchOTRealGame (k : ℕ) (L : Type) {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂ ((batchOTSpec k L).Query ()) Coins₂
      ((batchOTSpec k L).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂) (J : Finset (Fin 2))
    (q : (i : Fin 2) → (batchOTSpec k L).Query () i)
    (D : ∀ (_n : ℕ), ((i : J) → PartyView ((batchOTSpec k L).Query ()) Coins₂ sc₂ i) ×
      ((i : Fin 2) → (batchOTSpec k L).Answer () i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((OT n).realJoint (W₂ n) J q).bind fun res => ProbComp.eval (D n res)

private theorem tsum_pmf_mul_le_of_bound {α : Type} (μ : PMF α) (f : α → ℝ≥0∞) (ε : ℝ≥0)
    (hf : ∀ a, f a ≤ ε) :
    ∑' a, μ a * f a ≤ ε := by
  calc ∑' a, μ a * f a
      ≤ ∑' a, μ a * (ε : ℝ≥0∞) :=
        tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hf a) zero_le
    _ = (∑' a, μ a) * (ε : ℝ≥0∞) := ENNReal.tsum_mul_right
    _ = ε := by rw [μ.tsum_coe, one_mul]

/-- **Corrupted garbler (`{0}`) concrete composition bound for `composedOneSidedProtocol`**:
when `OT` satisfies `Game.IndistinguishableWithin` at `ε_OT` on `transferQueries`, the composed
one-sided protocol achieves `ε_OT` concrete security over
`fun n res D => 0 < n ∧ Within n res D`. -/
theorem indistinguishableWithin_composedOneSidedProtocol_garbler
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : Params G)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂)
    (S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    {Resource ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinOT : ℕ → ResourceOT →
      (∀ (_n : ℕ), ((s : Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) →
          PartyView ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂ sc₂ s) ×
        ((s : Fin 2) → (batchOTSpec c.evaluatorLen (List Bool)).Answer () s) → ProbComp Bool) →
      Prop)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hot : ∀ n r_coins, Game.IndistinguishableWithin
      (batchOTIdealGame c.evaluatorLen (List Bool)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => S₂ k () _) (transferQueries n c x r_coins))
      (batchOTRealGame c.evaluatorLen (List Bool) OT W₂
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (transferQueries n c x r_coins))
      WithinOT ε_OT)
    (hwithinOT : ∀ n res r_coins D, 0 < n → Within n res D →
      WithinOT n (mapResOT n res) (fun _ =>
        oneSidedTransferDistinguisher n c (S₂ n) {0} x r_coins (D n))) :
    Game.IndistinguishableWithin
      (yaoComposedOneSidedIdealGame G c {0}
        (fun n => composeSim (oneSidedProtocol G n c) (oneSidedGarblerSim G n c) (S₂ n)) x)
      (yaoComposedOneSidedRealGame G c OT W₂ {0} x)
      (fun n res D => 0 < n ∧ Within n res D) (fun n res => ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  have hle := semiHonestAdvantage_composedOneSidedProtocol_garbler_le_transfer
    hproj hcorrect hn c (OT n) (W₂ n) (S₂ n) x (D n)
  have hgoal : (semiHonestAdvantage (composedOneSidedProtocol G n c (OT n)) (W₂ n)
      (oneSidedFunctionality G c) {0}
      (composeSim (oneSidedProtocol G n c) (oneSidedGarblerSim G n c) (S₂ n)) x (D n) : ℝ≥0∞) ≤
      (ε_OT n (mapResOT n res) : ℝ≥0∞) := by
    refine hle.trans (tsum_pmf_mul_le_of_bound _ _ (ε_OT n (mapResOT n res)) fun r_coins => ?_)
    exact ENNReal.coe_le_coe.mpr
      (hot n r_coins n (mapResOT n res) _ (hwithinOT n res r_coins D hn hD))
  have hgoal' := ENNReal.coe_le_coe.mp hgoal
  rw [semiHonestAdvantage] at hgoal'
  exact hgoal'

/-- **Corrupted garbler (`{0}`) concrete composition bound for `composedProtocol`**: transfers
`OT`'s concrete `(WithinOT, ε_OT)` bound directly with `0` hybrid garbler loss over
`fun n res D => 0 < n ∧ Within n res D`. -/
theorem indistinguishableWithin_composedProtocol_garbler
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : Params G)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂)
    (S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    {Resource ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinOT : ℕ → ResourceOT → _ → Prop)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hot : ∀ n r_coins, Game.IndistinguishableWithin
      (batchOTIdealGame c.evaluatorLen (List Bool)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => S₂ k () _) (transferQueries n c x r_coins))
      (batchOTRealGame c.evaluatorLen (List Bool) OT W₂
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (transferQueries n c x r_coins))
      WithinOT ε_OT)
    (hwithinOT : ∀ n res r_coins D, 0 < n → Within n res D →
      WithinOT n (mapResOT n res) (fun _ =>
        transferDistinguisher n c (S₂ n) {0} x r_coins (D n))) :
    Game.IndistinguishableWithin
      (yaoComposedIdealGame G c {0}
        (fun n => composeSim (protocol G n c) (garblerSim G n c) (S₂ n)) x)
      (yaoComposedRealGame G c OT W₂ {0} x)
      (fun n res D => 0 < n ∧ Within n res D) (fun n res => ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  have hle := semiHonestAdvantage_composedProtocol_garbler_le_transfer
    hproj hcorrect hn c (OT n) (W₂ n) (S₂ n) x (D n)
  have hgoal : (semiHonestAdvantage (composedProtocol G n c (OT n)) (W₂ n)
      (functionality G c) {0}
      (composeSim (protocol G n c) (garblerSim G n c) (S₂ n)) x (D n) : ℝ≥0∞) ≤
      (ε_OT n (mapResOT n res) : ℝ≥0∞) := by
    refine hle.trans (tsum_pmf_mul_le_of_bound _ _ (ε_OT n (mapResOT n res)) fun r_coins => ?_)
    exact ENNReal.coe_le_coe.mpr
      (hot n r_coins n (mapResOT n res) _ (hwithinOT n res r_coins D hn hD))
  have hgoal' := ENNReal.coe_le_coe.mp hgoal
  rw [semiHonestAdvantage] at hgoal'
  exact hgoal'

/-- Concrete `prv.sim` distinguishing game (`b = false` simulated, `b = true` real) for a garbling
scheme `G`, side information `Φ`, and simulator `S`. -/
noncomputable def prvSimGame (G : Scheme Fn) (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (b : Bool) (B : PrvSimAdversary Fn Unit) (n : ℕ) : Game :=
  ProbComp.eval (prvSimExperiment G Φ n (S n) B b)

/-- **Corrupted evaluator (`{1}`) concrete composition bound (`ε_Garble + ε_OT`)**: if the garbling
scheme `G` is concretely `(WithinG, ε_G)` `prv.sim`-secure and `OT` is concretely `(WithinOT, ε_OT)`
secure on `transferQueries`, then `composedProtocol` achieves `ε_G + ε_OT` concrete security over
`fun n res D => 0 < n ∧ Within n res D`. -/
theorem indistinguishableWithin_composedProtocol_evaluator
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : Params G)
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (OT : ∀ _n, Protocol 2 spec₂ sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ _n, MultiOracleWorld spec₂)
    (S₂ : ∀ _n, (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    {Resource ResourceG ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinG : ℕ → ResourceG → PrvSimAdversary Fn Unit → Prop)
    (WithinOT : ℕ → ResourceOT → _ → Prop)
    (mapResG : ℕ → Resource → ResourceG)
    (mapResOT : ℕ → Resource → ResourceOT)
    (ε_G : ℕ → ResourceG → ℝ≥0)
    (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hgarble : Game.IndistinguishableWithin (prvSimGame G Φ S false) (prvSimGame G Φ S true)
      WithinG ε_G)
    (hot : ∀ n r_coins, Game.IndistinguishableWithin
      (batchOTIdealGame c.evaluatorLen (List Bool)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (fun k => S₂ k () _) (transferQueries n c x r_coins))
      (batchOTRealGame c.evaluatorLen (List Bool) OT W₂
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (transferQueries n c x r_coins))
      WithinOT ε_OT)
    (hwithinG : ∀ n res D, 0 < n → Within n res D → WithinG n (mapResG n res)
      (evaluatorDistinguisherToPrvSim c x
        (composeDistinguisher (protocol G n c) (S₂ n) {1} x (D n))))
    (hwithinOT : ∀ n res r_coins D, 0 < n → Within n res D →
      WithinOT n (mapResOT n res) (fun _ =>
        transferDistinguisher n c (S₂ n) {1} x r_coins (D n))) :
    Game.IndistinguishableWithin
      (yaoComposedIdealGame G c {1}
        (fun n => composeSim (protocol G n c) (evaluatorSim G Φ S n c) (S₂ n)) x)
      (yaoComposedRealGame G c OT W₂ {1} x)
      (fun n res D => 0 < n ∧ Within n res D)
      (fun n res => ε_G n (mapResG n res) + ε_OT n (mapResOT n res)) := by
  rintro n res D ⟨hn, hD⟩
  have hle := semiHonestAdvantage_composedProtocol_evaluator_le_transfer
    hproj hcorrect hn c Φ S (OT n) (W₂ n) (S₂ n) x (D n)
  have hg : (prvSimAdvantage G Φ n (S n) (evaluatorDistinguisherToPrvSim c x
      (composeDistinguisher (protocol G n c) (S₂ n) {1} x (D n))) : ℝ≥0∞) ≤
      ε_G n (mapResG n res) :=
    ENNReal.coe_le_coe.mpr (hgarble n (mapResG n res) _ (hwithinG n res D hn hD))
  have hot' : ∑' r_coins, ProbComp.eval (OracleComp.pi (protocol G n c).sampleCoins) r_coins *
      (semiHonestAdvantage (OT n) (W₂ n) (batchOTFunctionality c.evaluatorLen (List Bool))
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (S₂ n () (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1}))
        (transferQueries n c x r_coins) (transferDistinguisher n c (S₂ n) {1} x r_coins (D n)) :
        ℝ≥0∞) ≤
      ε_OT n (mapResOT n res) :=
    tsum_pmf_mul_le_of_bound _ _ (ε_OT n (mapResOT n res)) fun r_coins =>
      ENNReal.coe_le_coe.mpr
        (hot n r_coins n (mapResOT n res) _ (hwithinOT n res r_coins D hn hD))
  exact ENNReal.coe_le_coe.mp (hle.trans (by
    simpa only [← ENNReal.coe_add] using add_le_add hg hot'))

/-- **Concrete-to-asymptotic composition recovery**: if `G` and `OT` have concrete bounds
`ε_G` and `ε_OT` that are negligible along `PolyResource`, then `composedProtocol` is
asymptotically `Game.Indistinguishable` against any `Admissible` distinguisher class whose
members admit schedules in `PolyResource` (applied eventually for `n ≥ 1`). -/
theorem yaoComposed_indistinguishable_of_concrete
    (hproj : G.encode = projectiveEncode) (hcorrect : G.Correct) (c : Params G)
    (Φ : SideInfo Fn Λ) (S : ℕ → PrvSimulator Λ)
    (OT : ∀ (_n : ℕ), Protocol 2 spec₂ sc₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
      ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()))
    (W₂ : ∀ (_n : ℕ), MultiOracleWorld spec₂)
    (S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((batchOTSpec c.evaluatorLen (List Bool)).Query ()) Coins₂
        ((batchOTSpec c.evaluatorLen (List Bool)).Answer ()) J)
    (x : (i : Fin 2) → Input c i)
    {Resource ResourceG ResourceOT : Type*}
    (Within : ℕ → Resource → _ → Prop)
    (WithinG : ℕ → ResourceG → PrvSimAdversary Fn Unit → Prop)
    (WithinOT : ℕ → ResourceOT → _ → Prop)
    (Admissible : _ → Prop) (PolyResource : (ℕ → Resource) → Prop)
    (mapResG : ℕ → Resource → ResourceG) (mapResOT : ℕ → Resource → ResourceOT)
    (ε_G : ℕ → ResourceG → ℝ≥0) (ε_OT : ℕ → ResourceOT → ℝ≥0)
    (hgarble : Game.IndistinguishableWithin (prvSimGame G Φ S false) (prvSimGame G Φ S true)
      WithinG ε_G)
    (hot : ∀ n r_coins, Game.IndistinguishableWithin
      (batchOTIdealGame c.evaluatorLen (List Bool)
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (fun k => S₂ k () _) (transferQueries n c x r_coins))
      (batchOTRealGame c.evaluatorLen (List Bool) OT W₂
        (Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (transferQueries n c x r_coins))
      WithinOT ε_OT)
    (hwithinG : ∀ n res D, 0 < n → Within n res D → WithinG n (mapResG n res)
      (evaluatorDistinguisherToPrvSim c x
        (composeDistinguisher (protocol G n c) (S₂ n) {1} x (D n))))
    (hwithinOT : ∀ n res r_coins D, 0 < n → Within n res D →
      WithinOT n (mapResOT n res) (fun _ =>
        transferDistinguisher n c (S₂ n) {1} x r_coins (D n)))
    (hsched : ∀ D, Admissible D → ∃ r : ℕ → Resource, PolyResource r ∧ ∀ n, Within n (r n) D)
    (hnegG : ∀ r : ℕ → Resource, PolyResource r → Negligible (fun n => ε_G n (mapResG n (r n))))
    (hnegOT : ∀ r : ℕ → Resource, PolyResource r →
      Negligible (fun n => ε_OT n (mapResOT n (r n)))) :
    Game.Indistinguishable
      (yaoComposedIdealGame G c {1}
        (fun n => composeSim (protocol G n c) (evaluatorSim G Φ S n c) (S₂ n)) x)
      (yaoComposedRealGame G c OT W₂ {1} x) Admissible := by
  intro D hD
  obtain ⟨r, hr, hwithin⟩ := hsched D hD
  have hconc := indistinguishableWithin_composedProtocol_evaluator hproj hcorrect c Φ S OT W₂ S₂ x
    Within WithinG WithinOT mapResG mapResOT ε_G ε_OT hgarble hot hwithinG hwithinOT
  refine negligible_of_eventually_le ((hnegG r hr).add (hnegOT r hr))
    (Filter.eventually_atTop.mpr ⟨1, fun n hn => hconc n (r n) D ⟨hn, hwithin n⟩⟩)

end Composition

/-! ### 2. Concrete `= 1` attacks when OT or garbling privacy fails -/

section ConcreteAttacks

/-- Trivial 2-input `AND` projective garbling scheme encoding wire bits identically as `[b]`
(no privacy for input tokens, yet satisfies `G.Correct` and `G.encode = projectiveEncode`). -/
def leakyAndGarbling : Garbling.Scheme Unit where
  inLen _ := 2
  outLen _ := 1
  size _ := 1
  ev _ x := [x.getD 0 false && x.getD 1 false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [false, true, false, true], []⟩
  encode := projectiveEncode
  evalGarbled _ X := X
  decode _ Y := some [Y.getD 0 false && Y.getD 1 false]

/-- `leakyAndGarbling` is correct for all `k ≥ 1`. -/
theorem leakyAndGarbling_correct : leakyAndGarbling.Correct := by
  intro k _ _ x hx g hg
  rw [Scheme.mem_support_eval_garble_iff] at hg
  rcases hg with ⟨coins, hlen, rfl⟩
  have hx2 : x.length = 2 := hx
  rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hx2
  cases a <;> cases b <;>
    exact by
      simp only [leakyAndGarbling]
      decide

/-- Two-round plain-model `noOracleSpec` OT protocol for `batchOTSpec 1 (List Bool)` where the
receiver sends its choice bit `q 1 0` in the clear to the sender (`transparentChoiceOTProtocol`).
-/
def transparentOTSchedule : Schedule 2 noOracleSpec :=
  [.message 1 0 (Fin 1 → Bool), .message 0 1 (Fin 1 → List Bool)]

/-- Plain-model transparent OT protocol leaking receiver choice bits to party `0`. -/
noncomputable def transparentChoiceOTProtocol :
    Protocol 2 noOracleSpec transparentOTSchedule
      ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (choice, _) => choice)
    (.message (fun ((offer, _), recv) j => offer j (recv rfl j))
      (.done fun (i : Fin 2) => match i with | 0 => fun _ => () | 1 => fun (_, recv) => recv rfl))

/-- Plain-model faithful OT schedule (sender sends offer table to receiver). -/
def faithfulOTSchedule : Schedule 2 noOracleSpec :=
  [.message 0 1 (Fin 1 → Bool → List Bool)]

/-- Plain-model faithful OT protocol where sender sends the offer pair `q 0` to receiver
and receiver selects locally (`faithfulOneBitOTProtocol`), leaving the corrupted garbler blind to
`q 1` while letting a corrupted evaluator see `batchOTAnswer`. -/
noncomputable def faithfulOneBitOTProtocol :
    Protocol 2 noOracleSpec faithfulOTSchedule
      ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (offer, _) => offer)
    (.done fun i => match i with
      | 0 => fun _ => ()
      | 1 => fun ((choice, _), recv) j => recv rfl j (choice j))

/-- Public parameters for the 2-bit `AND` function (`1` bit for garbler, `1` for evaluator). -/
abbrev andParams : Params leakyAndGarbling :=
  ⟨(), 1, by decide⟩

/-- Input tuple `(![x₀], ![x₁])` for `andParams`. -/
def andInput (x₀ x₁ : Bool) : (i : Fin 2) → Input andParams i :=
  Fin.cases (fun _ => x₀) (fun _ _ => x₁)

/-- Garbler distinguisher reading the receiver's choice bit `0` leaked in
`transparentChoiceOTProtocol`. -/
def otLeakChoiceDistinguisher :
    ∀ (_n : ℕ), ((i : ({0} : Finset (Fin 2))) →
      PartyView (Input andParams) (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins
        (schedule andParams)) (Schedule.compose (fun _ => transparentOTSchedule)
        (schedule andParams)) i) × ((i : Fin 2) → List Bool) → ProbComp Bool :=
  fun _ ⟨v, _⟩ =>
    let view0 : PartyView (Input andParams)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins (schedule andParams))
        (Schedule.compose (fun _ => transparentOTSchedule) (schedule andParams)) 0 :=
      v ⟨0, by decide⟩
    let ⟨_, otChoice, _⟩ := view0.received
    pure (otChoice rfl 0)

private theorem protocol_leakyAnd_sampleCoins (n : ℕ) :
    (protocol leakyAndGarbling n andParams).sampleCoins =
      fun i => pure (Fin.cases (motive := fun i => Coins i) [] (fun _ => ()) i) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change BitString.sampleList (leakyAndGarbling.coins n ()) = pure []
  simp [Scheme.coins, leakyAndGarbling, BitString.sampleList]

/-- When OT leaks the receiver's choice bit (`transparentChoiceOTProtocol`), `composedProtocol`
fails real-vs-real input privacy at `x₀ = false`, achieving advantage `1` and refuting `< 1` bounds
over arbitrary `{Within}` (and `< 1 / 2` real-vs-ideal security for any simulator). -/
theorem not_transparentOT_composed_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → _ → Prop) {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r otLeakChoiceDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (yaoComposedRealGame leakyAndGarbling andParams (fun _ => transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) {0} (andInput false false))
        (yaoComposedRealGame leakyAndGarbling andParams (fun _ => transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) {0} (andInput false true))
        Within ε := by
  intro hsec
  have hreal : ∀ b : Bool,
      yaoComposedRealGame leakyAndGarbling andParams (fun _ => transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) {0} (andInput false b) otLeakChoiceDistinguisher n =
        PMF.pure b := by
    intro b
    unfold yaoComposedRealGame composedProtocol
    erw [Protocol.realJoint_compose_eq_kernelRun]
    rw [protocol_leakyAnd_sampleCoins, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [protocol, oneSidedProtocol, Composition.kernelRun, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [transparentChoiceOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [PMF.pure_bind]
    simp only [otLeakChoiceDistinguisher, transferQuery, andInput,
      Round.deliverMessage, Fin.cases_zero, Fin.cases_succ]
    erw [ProbComp.eval_pure]
    cases b <;> rfl
  have hadv : Game.advantage
      (yaoComposedRealGame leakyAndGarbling andParams (fun _ => transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) {0} (andInput false false) otLeakChoiceDistinguisher n)
      (yaoComposedRealGame leakyAndGarbling andParams (fun _ => transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) {0} (andInput false true) otLeakChoiceDistinguisher n) = 1 := by
    rw [hreal false, hreal true]
    simp [Game.advantage, Game.succProbability]
  exact absurd (hadv.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

/-- Evaluator distinguisher reading bit `0` of the garbler's first projective wire token from
`garblerMessage` (`leakyAndGarbling`). -/
def garbleTokenLeakDistinguisher :
    ∀ (_n : ℕ), ((i : ({1} : Finset (Fin 2))) →
      PartyView (Input andParams) (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins
        (schedule andParams)) (Schedule.compose (fun _ => faithfulOTSchedule)
        (schedule andParams)) i) × ((i : Fin 2) → List Bool) → ProbComp Bool :=
  fun _ ⟨v, _⟩ =>
    let view1 : PartyView (Input andParams)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins (schedule andParams))
        (Schedule.compose (fun _ => faithfulOTSchedule) (schedule andParams)) 1 :=
      v ⟨1, by decide⟩
    let ⟨msg, _⟩ := view1.received
    pure (((msg rfl).labels.headD []).headD false)

/-- When garbling fails to hide the garbler's input (`leakyAndGarbling`), `composedProtocol` leaks
`x₀` to the evaluator (`x₁ = false`, where `AND` output `[false]` is invariant) with advantage `1`,
refuting `< 1` real-vs-real privacy (and `< 1 / 2` real-vs-ideal simulation for any simulator) over
arbitrary `{Within}`. -/
theorem not_leakyGarbling_composed_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → _ → Prop) {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r garbleTokenLeakDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (yaoComposedRealGame leakyAndGarbling andParams (fun _ => faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) {1} (andInput false false))
        (yaoComposedRealGame leakyAndGarbling andParams (fun _ => faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) {1} (andInput true false))
        Within ε := by
  intro hsec
  have hreal : ∀ b : Bool,
      yaoComposedRealGame leakyAndGarbling andParams (fun _ => faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) {1} (andInput b false) garbleTokenLeakDistinguisher n =
        PMF.pure b := by
    intro b
    unfold yaoComposedRealGame composedProtocol
    erw [Protocol.realJoint_compose_eq_kernelRun]
    rw [protocol_leakyAnd_sampleCoins, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [protocol, oneSidedProtocol, Composition.kernelRun, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [faithfulOneBitOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [PMF.pure_bind]
    simp only [garbleTokenLeakDistinguisher, garblerMessage, leakyAndGarbling, projectiveToken,
      BitString.listRow, andInput, ProbComp.eval_pure, Round.deliverMessage]
    cases b <;> rfl
  have hadv : Game.advantage
      (yaoComposedRealGame leakyAndGarbling andParams (fun _ => faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) {1} (andInput false false) garbleTokenLeakDistinguisher n)
      (yaoComposedRealGame leakyAndGarbling andParams (fun _ => faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) {1} (andInput true false) garbleTokenLeakDistinguisher n) = 1 := by
    rw [hreal false, hreal true]
    simp [Game.advantage, Game.succProbability]
  exact absurd (hadv.ge.trans (hsec n r _ hw)) (not_le_of_gt hε)

end ConcreteAttacks

end Cslib.Crypto.Protocols.MPC.Yao
