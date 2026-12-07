/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Computational.MerkleDamgard.Concrete
import CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete security tests for Schnorr ROM signatures and Merkle–Damgård

Instantiates the non-asymptotic Merkle–Damgård reductions and explicit polynomial `ComputesInTime`
overhead bounds (`Cslib.Crypto.succProbability_collisionGame_merkleDamgard_le`,
`Cslib.Crypto.exists_computesInTime_merkleDamgardWrapper`,
`Cslib.Crypto.succProbability_collisionGame_lengthStrengthenedMD_eq_of_computesInTime`,
`Cslib.Crypto.exists_computesInTime_lengthStrengthenedWrapper`) and the concrete Schnorr ROM
forking reductions (`PrimeOrderGroupFamily.exists_computesInTimeOn_schnorrConcreteForkingAdversary`,
`PrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary`,
`PrimeOrderGroupFamily.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le`,
`PrimeOrderGroupFamily.exists_schnorrConcreteForkingReduction_of_computesOracleInTime`),
together with numerical 128-bit/256-bit parameter checks and boundary cases (`q = 0`, overflow).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteSchnorrMerkle

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.Probability _root_.Turing _root_.Turing.MultiTapeTM
open scoped NNReal

/-! ### Merkle–Damgård concrete instantiations -/

/-- Explicit `2n → n` XOR compression function for Merkle–Damgård concrete tests. -/
private def xorCompress (k x : List Bool) : List Bool :=
  (padOrTake k.length (x.take k.length)).zipWith Bool.xor
    (padOrTake k.length (x.drop k.length))

private theorem length_xorCompress (k x : List Bool) (_ : x.length = 2 * k.length) :
    (xorCompress k x).length = k.length := by
  simp [xorCompress]

private theorem computableInPolyTime_xorCompress :
    ComputableInPolyTime (fun p : List Bool × List Bool => xorCompress p.1 p.2)
      (encProd encBits encBits) encBits := by
  unfold xorCompress padOrTake
  polytime

-- Numerical 256-bit parameter check: `2^60` runtime easily stays below the `2^128` block cap.
example : (2 ^ 60 + 256 / 2) / 256 + 1 < 2 ^ (256 / 2) := by norm_num

-- Overflow boundary at `n = 2`, `t = 4`: `lengthStrengthenedMD` triggers the `≤ 1` fallback.
example : ¬ ((4 + 2 / 2) / 2 + 1 < 2 ^ (2 / 2)) := by norm_num

-- Explicit `ComputesInTime` polynomial overhead certificate for `merkleDamgardWrapper xorCompress`.
noncomputable example :
    ∃ c₀ d₀ c₁ d₁ : ℕ,
      let Φ : ℕ → ℕ → ℕ := fun n t =>
        2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
          c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
      (∀ n, Monotone (Φ n)) ∧
      (∀ T : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded (fun n => Φ n (T n))) ∧
      (∀ (T : ℕ → ℕ → ℕ) (adversary : CollisionFinder),
        ComputesInTime (encProd encBits encBits) T adversary →
        ComputesInTime (encProd encBits encBits) (fun n m => Φ (max n m) (T n m))
          (merkleDamgardWrapper xorCompress adversary)) :=
  exists_computesInTime_merkleDamgardWrapper computableInPolyTime_xorCompress length_xorCompress

-- Explicit `ComputesInTime` overhead certificate for `lengthStrengthenedWrapper xorCompress`.
noncomputable example :
    ∃ c₀ d₀ c₁ d₁ : ℕ,
      let Φ : ℕ → ℕ → ℕ := fun n t =>
        2 * (c₀ * (3 * n + 3) ^ d₀ + t) +
          c₁ * (c₀ * (3 * n + 3) ^ d₀ + t + 1) ^ d₁ + 4
      (∀ n, Monotone (Φ n)) ∧
      (∀ T : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded (fun n => Φ n (T n))) ∧
      (∀ (T : ℕ → ℕ → ℕ) (adversary : CollisionFinder),
        ComputesInTime (encProd encBits encBits) T adversary →
        ComputesInTime (encProd encBits encBits) (fun n m => Φ (max n m) (T n m))
          (lengthStrengthenedWrapper xorCompress (fun _ _ => true) adversary)) :=
  exists_computesInTime_lengthStrengthenedWrapper computableInPolyTime_xorCompress
    length_xorCompress

-- Concrete collision extraction on `xorCompress` at `n = 2`: `merkleDamgardWrapper` maps
-- the `([], [false, false])` collision in `merkleDamgard xorCompress` to a probability-1 attack
-- against `xorCompress`.
example :
    Game.succProbability (ProbComp.eval (collisionGame xorCompress validCompressionInput
      (merkleDamgardWrapper xorCompress (constPairCollisionFinder [] [false, false])) 2)) =
      1 := by
  have hcol : ∀ k : List Bool, k.length = 2 →
      merkleDamgard xorCompress k [] = merkleDamgard xorCompress k [false, false] := by
    intro k hk
    match k, hk with
    | [b0, b1], _ => cases b0 <;> cases b1 <;> rfl
  have h1 := succProbability_collisionGame_constPairCollisionFinder_eq_one
    (merkleDamgard xorCompress) (fun _ _ => true) (m₁ := []) (m₂ := [false, false])
    (by decide) rfl rfl hcol
  have hle := succProbability_collisionGame_merkleDamgard_le length_xorCompress
    (constPairCollisionFinder [] [false, false]) (n := 2) (by decide)
  rw [h1] at hle
  exact le_antisymm (Game.succProbability_le_one _) hle

-- Concrete Boneh–Shoup Theorem 8.3 equality at `n = 8` for `constPairCollisionFinder`:
-- the explicit constant-time bound `T := (encProd encBits encBits ([], [false, false])).length + 2`
-- satisfies `(T + 8 / 2) / 8 + 1 < 2 ^ (8 / 2)`.
example :
    Game.succProbability (ProbComp.eval (collisionGame (lengthStrengthenedMD xorCompress)
      (fun _ _ => true) (constPairCollisionFinder [] [false, false]) 8)) =
      Game.succProbability (ProbComp.eval (collisionGame xorCompress validCompressionInput
        (lengthStrengthenedWrapper xorCompress (fun _ _ => true)
          (constPairCollisionFinder [] [false, false])) 8)) := by
  have hconst := computableInTimeAndSpace_almostConstTime
    (encIn := encProd encUnary encBits) (encOut := encProd encBits encBits)
    (fun _ : ℕ × List Bool => ([], [false, false])) ∅
    (encProd encBits encBits ([], [false, false])) (fun _ _ => rfl)
  have hcomp : ComputesInTime (encProd encBits encBits)
      (fun _ _ => (encProd encBits encBits ([], [false, false])).length + 2)
      (constPairCollisionFinder [] [false, false]) := by
    refine (hconst.computesInTimeOn.mono fun _ => ?_)
    simp [almostConstTime]
  have hblock : ((encProd encBits encBits ([], [false, false])).length + 2 + 8 / 2) / 8 + 1 <
      2 ^ (8 / 2) := by
    norm_num [encProd_apply, delimit, encBits_apply]
  exact succProbability_collisionGame_lengthStrengthenedMD_eq_of_computesInTime
    length_xorCompress hcomp hblock

/-! ### Schnorr ROM concrete bounds and parameter checks -/

/-- Fixed Schnorr group description (`p = 23`, `q = 11`, `g = 2`) for concrete tests. -/
private def d23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

private theorem width3_poly : ComputableInPolyTime (fun _ : ℕ => 3) encUnary encUnary := by
  fun_prop

private theorem width3_le_d23 (_ : ℕ) : 2 ^ 3 ≤ schnorrGroups.order d23 := by
  have hord : schnorrGroups.order d23 = 11 := rfl
  omega

-- Concrete 128-bit security parameter check: `n = 128`, `m = 128`, `q = 2^20`, `ε_DL = 2^(-256)`.
example : (schnorrConcreteError (2 ^ 20) 128 128 (1 / 2 ^ 256 : ℝ≥0) : ℝ) < 1 / 2 ^ 80 := by
  have hcoe : (schnorrConcreteError (2 ^ 20) 128 128 (1 / 2 ^ 256 : ℝ≥0) : ℝ) =
      √(1048577 * (1 / 2 ^ 256 : ℝ)) +
        ((3 * 2 ^ 20 + 1 : ℕ) : ℝ) / (2 ^ 128 : ℝ) +
        ((2 * (2 ^ 20) ^ 2 + 2 ^ 20 + 1 : ℕ) : ℝ) / (2 ^ 128 : ℝ) := by
    simp only [schnorrConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
    push_cast
    norm_num
  have hsqrt : √(1048577 * (1 / 2 ^ 256 : ℝ)) ≤ 1 / 2 ^ 117 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · norm_num
  rw [hcoe]
  norm_num at hsqrt ⊢
  linarith

-- Boundary case `q = 0` (zero signing/hash queries): statistical error only `(1/2^n + 1/2^m)`.
example (n m : ℕ) :
    schnorrConcreteError 0 n m 0 = 1 / 2 ^ n + 1 / 2 ^ m := by
  simp [schnorrConcreteError]

-- Explicit `ComputesOracleInTime` constant word-forger instantiation on `d23`:
-- yields one fixed `(machine, C, D)` valid uniformly for all `n` and clocks `≥ 3` without
-- quantifier inversion.
private noncomputable def constEmptyWordForger :
    ℕ → List Bool → WordOracleComp Bool (List Bool × List Bool) :=
  fun _ _ => pure ([], [])

example {pkLen : ℕ → ℕ}
    (hpk : ∀ n (u : schnorrGroups.Carrier d23), (schnorrGroups.encode d23 u).length ≤ pkLen n) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (C D : ℕ),
      ∀ n clock : ℕ, 3 ≤ clock →
        ComputesInTimeOn schnorrGroups.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C * (n' + (schnorrGroups.encDesc d').length + pk'.length + clock + 0 + pkLen n + 1) ^ D)
          (fun (n', d', pk') =>
            schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock 0 (pkLen n)
              n' (d', pk')) ∧
        IsPPTOn schnorrGroups.encDiscreteLogInput encBits
          (fun input =>
            schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock 0 (pkLen n)
              input.1 input.2) ∧
        Game.succProbability (wordEufCmaGame (encBitString 3)
            (schnorrGroups.schnorrNativeROMScheme n d23 3) (constEmptyWordForger n)) ≤
          schnorrConcreteError 0 n 3 (Game.succProbability
            (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
              (schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock 0
                (pkLen n)) n)) := by
  have hconst := computableInTimeAndSpace_almostConstTime
    (encIn := encProd encUnary encBits) (encOut := encProd encBits encBits)
    (fun _ : ℕ × List Bool => ([], [])) ∅ (encProd encBits encBits ([], [])) (fun _ _ => rfl)
  have hlen : almostConstTime (encProd encUnary encBits) (encProd encBits encBits)
      (fun _ : ℕ × List Bool => ([], [])) ∅ (encProd encBits encBits ([], [])) = 3 := by
    simp [almostConstTime, encProd_apply, delimit, encBits_apply]
  have hcomp : ComputesOracleInTime (encProd encBits encBits) (fun _ _ => 3)
      constEmptyWordForger := by
    refine ((hconst.computesOracleInTimeOn).mono fun _ => by rw [hlen]).congr
      (fun _ _ _ _ => rfl)
  have hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n →
      (constEmptyWordForger n pk).IsQueryBounded 0 := fun _ _ _ => by
    dsimp [constEmptyWordForger]
    exact OracleComp.IsCostBounded.pure _ 0
  obtain ⟨k, Control, hfin, machine, C, D, hred⟩ :=
    schnorrGroups.exists_schnorrConcreteForkingReduction_of_computesOracleInTime
      width3_poly width3_le_d23 hpk hcomp hq
  exact ⟨k, Control, hfin, machine, C, D, fun n clock hclock => hred n clock fun _ _ => hclock⟩

-- Direct `succProbability_wordEufCmaGame_schnorrNativeROMScheme_le` instantiation on `d23`.
example {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (n clock q pkLen : ℕ)
    (hpk : ∀ u : schnorrGroups.Carrier d23, (schnorrGroups.encode d23 u).length ≤ pkLen)
    (adv : List Bool → WordOracleComp Bool (List Bool × List Bool))
    (hq : ∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q)
    (hadv : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pk))) s) :
    Game.succProbability (wordEufCmaGame (encBitString 3)
        (schnorrGroups.schnorrNativeROMScheme n d23 3) adv) ≤
      schnorrConcreteError q n 3 (Game.succProbability
        (schnorrGroups.discreteLogGame (fun _ => PMF.pure d23)
          (schnorrGroups.schnorrConcreteForkingAdversary machine (fun _ => 3) clock q pkLen) n)) :=
  schnorrGroups.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le machine (fun _ => 3)
    n clock q pkLen d23 (width3_le_d23 n) hpk adv hq hadv

end CslibFrontierTests.Crypto.ConcreteSchnorrMerkle
