/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.GUOAccumulator.Concrete
public import CslibFrontier.Crypto.Computational.InaccessibleEntropy.Concrete
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # Concrete security instantiations for GUOAccumulator, Lyubashevsky, and InaccessibleEntropy -/

public section

namespace CslibFrontierTests.Crypto.ConcreteLyubashevskyGuo

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal _root_.Matrix

/-! ### 1. GUO Accumulator known-order break and `H x ≠ 1` sharpness witness -/

/-- Concrete `N = 35` (`5 * 7`) RSA parameter descriptor for accumulator attack tests. -/
@[expose] def desc35 : RSADesc where
  p := 5
  q := 7
  e := 5
  d := 5
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

/-- Concrete `N = 35` (`φ(35) = 24`) RSA-keyed GUO accumulator break under `H _ = 5`:
`guoKnownOrderForger` wins with probability `1` and refutes any `< 1` `Game.SuccWithin` bound at
a certified polynomially bounded halting step schedule. -/
theorem guo_rsa35_totient_break :
    ∃ t₀ : ℕ → ℕ, PolynomiallyBounded t₀ ∧ ∀ {ε : ℕ → (ℕ → ℕ) → ℝ≥0},
      ε 0 t₀ < 1 →
      ¬ Game.SuccWithin (guoAccumulatorGame (rsaGUOSetup fun _ => PMF.pure desc35) (fun _ => 5))
        WithinGUOTime ε := by
  have hH : ComputableInPolyTime (fun _ : List Bool => 5) encBits encNat :=
    ComputableInPolyTime.const _
  have htot : ComputableInPolyTime (fun _ : ℕ × GUOParams => 24)
      (encProd encUnary encGUOParams) encNat := ComputableInPolyTime.const _
  have hx : ComputableInPolyTime (fun _ : ℕ × GUOParams => ([] : List Bool))
      (encProd encUnary encGUOParams) encBits := ComputableInPolyTime.const _
  refine not_succWithin_guoAccumulatorGame_of_rsaTotient (fun _ => PMF.pure desc35)
    (H := fun _ => 5) (tot := fun _ _ => 24) (x := fun _ _ => []) hH htot hx (n₀ := 0)
    (fun d hd => by
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hd
      exact desc35.modulus_gt_one) fun p hp => ?_
  obtain ⟨d, hd, hmod, _⟩ := exists_of_mem_support_rsaGUOSetup hp
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hd
  have hmod35 : p.modulus = 35 := hmod.trans (by decide)
  rw [hmod35]
  decide

/-- Concrete `N = 35, g = 3` (`3 ^ 12 ≡ 1 [MOD 35]`) exact `1`-probability check and
`Game.SuccWithin` refutation for `guoKnownOrderForger` using order multiple `u = 12` and
hash `H _ = 5`. -/
theorem guo_mod35_knownOrder_break :
    Game.succProbability (guoAccumulatorGame (fun _ => PMF.pure ⟨35, 3⟩) (fun _ => 5)
      (guoKnownOrderForger (fun _ => 5) (fun _ _ => 12) (fun _ _ => [])) 0) = 1 ∧
    ∃ t₀ : ℕ → ℕ, PolynomiallyBounded t₀ ∧ ∀ {ε : ℕ → (ℕ → ℕ) → ℝ≥0},
      ε 0 t₀ < 1 →
      ¬ Game.SuccWithin (guoAccumulatorGame (fun _ => PMF.pure ⟨35, 3⟩) (fun _ => 5))
        WithinGUOTime ε := by
  have hH : ComputableInPolyTime (fun _ : List Bool => 5) encBits encNat :=
    ComputableInPolyTime.const _
  have hu : ComputableInPolyTime (fun _ : ℕ × GUOParams => 12)
      (encProd encUnary encGUOParams) encNat := ComputableInPolyTime.const _
  have hx : ComputableInPolyTime (fun _ : ℕ × GUOParams => ([] : List Bool))
      (encProd encUnary encGUOParams) encBits := ComputableInPolyTime.const _
  have hsup : ∀ p ∈ (PMF.pure (⟨35, 3⟩ : GUOParams)).support,
      1 < p.modulus ∧ 0 < 12 ∧ p.base ^ 12 ≡ 1 [MOD p.modulus] ∧ Nat.Coprime 5 12 := by
    intro p hp
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hp
    decide
  exact ⟨succProbability_guoAccumulatorGame_knownOrder_eq_one _ _ _ _ 0 hsup,
    not_succWithin_guoAccumulatorGame_of_knownOrder (fun _ => PMF.pure ⟨35, 3⟩)
      (H := fun _ => 5) (u := fun _ _ => 12) (x := fun _ _ => []) hH hu hx hsup⟩

/-- Sharpness witness for `hH : ∀ x, H x ≠ 1` in `succProbability_guoAccumulatorGame_le`: on any
setup with `1 < p.modulus` (here `(35, 3)`), setting `H _ = 1` allows forging `(1, [], 1, g, 0)`
with probability `1` without inverting any nontrivial exponent. -/
theorem guo_unit_exp_break_witness :
    GUOForgery.isValid (fun _ => 1) ⟨35, 3⟩ ⟨1, [], 1, 3, 0⟩ = true ∧
    Game.succProbability (guoAccumulatorGame (fun _ => PMF.pure ⟨35, 3⟩) (fun _ => 1)
      (fun _ p => pure ⟨1, [], 1, p.base, 0⟩) 0) = 1 := by
  have hv : GUOForgery.isValid (fun _ => 1) ⟨35, 3⟩ ⟨1, [], 1, 3, 0⟩ = true := by decide
  refine ⟨hv, ?_⟩
  simp [guoAccumulatorGame, Game.succProbability, hv]

/-! ### 2. Lyubashevsky concrete extraction guessing, signing availability, simulation & forking -/

/-- Concrete `(n, m, k, width, q, γ, β) = (1, 2, 3, 4, 43, 20, 3)` test parameters. -/
@[expose] def testParams : LyubashevskyParams where
  n := 1
  m := 2
  k := 3
  width := 4
  q := 43
  γ := 20
  β := 3

/-- Test matrix `A : Matrix (Fin 1) (Fin 2) (ZMod 43)` for `testParams`. -/
@[expose] def testMatA : Matrix (Fin 1) (Fin 2) (ZMod 43) := !![1, 2]

/-- Test matrix `T : Matrix (Fin 1) (Fin 3) (ZMod 43)` for `testParams`. -/
@[expose] def testMatT : Matrix (Fin 1) (Fin 3) (ZMod 43) := !![3, 5, 7]

/-- Concrete `1 / 8` zero-witness guessing lower bound and `Game.SuccWithin` refutation for
`lyubashevskyAcceptanceGame` at `k = 3`, plus unconditional `1 / 8` direct-attack bound. -/
theorem lyub_guessing_concrete_breaks :
    (1 / 8 : ℝ≥0) ≤ Game.succProbability
      (lyubashevskyDirectGame 1 2 3 43 20 3 (lyubashevskyKeyGen 1 2 3 43 1)
        (lyubashevskyDirectGuessingImpersonator 1 2 3 43) 0) ∧
    ∃ r₀ : (ℕ → ℕ) × (ℕ → ℕ), PolynomiallyBounded r₀.1 ∧ PolynomiallyBounded r₀.2 ∧
      ∀ {ε : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℝ≥0}, ε 0 r₀ < (1 / 8 : ℝ≥0) →
        ¬ Game.SuccWithin (lyubashevskyAcceptanceGame testParams (testMatA, testMatT))
          WithinLyubashevskyProverTime ε := by
  have h1 : (1 / 8 : ℝ≥0) ≤ Game.succProbability
      (lyubashevskyDirectGame 1 2 3 43 20 3 (lyubashevskyKeyGen 1 2 3 43 1)
        (lyubashevskyDirectGuessingImpersonator 1 2 3 43) 0) := by
    simpa [show ((2 ^ 3 : ℝ≥0)⁻¹) = (1 / 8 : ℝ≥0) by norm_num] using
      inv_two_pow_le_succProbability_directAttack 1 2 3 43 20 3 (lyubashevskyKeyGen 1 2 3 43 1) 0
  obtain ⟨r₀, hr1, hr2, href⟩ :=
    not_succWithin_lyubashevskyAcceptance_of_guessing
      testParams (testMatA, testMatT) (n₀ := 0)
  refine ⟨h1, r₀, hr1, hr2, fun {ε} hε => href (by
    simpa [testParams, show (1 / 8 : ℝ≥0) = (2 ^ 3 : ℝ≥0)⁻¹ by norm_num] using hε)⟩

/-- Concrete bounded signing availability and ROM query budget at `(n,m,k,q,γ,β,η,K) =
(1,2,3,43,20,3,1,3)`: at most `3` hash queries per sign call and abort probability at most
`(24 / 41) ^ 3 ≤ 1 / 4`. -/
theorem lyub_signing_three_attempts_concrete (S : Matrix (Fin 2) (Fin 3) ℤ)
    (hS : ∀ i j, |S i j| ≤ 1)
    (y : Matrix (Fin 1) (Fin 2) (ZMod 43) × Matrix (Fin 1) (Fin 3) (ZMod 43))
    (h : Unit × (Fin 1 → ZMod 43) → BitString 3)
    (coins : (lyubashevskyROMSignature Unit 1 2 3 43 1 20 3 3).SignCoins) :
    ((lyubashevskyROMSignature Unit 1 2 3 43 1 20 3 3).sign (S, y) () coins).IsQueryBounded 3 ∧
    lyubashevskySignBounded 1 2 3 43 20 3 h 3 S y () none ≤ (1 / 4 : ℝ≥0∞) := by
  refine ⟨isQueryBounded_lyubashevskyROMSignature Unit 1 2 3 43 1 20 3 3 (S, y) () coins, ?_⟩
  have hle := lyubashevskySignBounded_apply_none_le (n := 1) (m := 2) (k := 3) (q := 43)
    (by decide : 2 * 3 ≤ 20) (by decide : 3 * 1 ≤ 3) hS y h 3 ()
  have hnum : (4 * (2 : ℝ≥0∞) * 3 / (2 * 20 + 1 : ℝ≥0∞)) ^ 3 ≤ (1 / 4 : ℝ≥0∞) := by
    have h41 : (4 * (2 : ℝ≥0∞) * 3 / (2 * 20 + 1 : ℝ≥0∞)) ^ 3 = ((24 / 41 : ℝ≥0) ^ 3 : ℝ≥0∞) := by
      have hdiv : (4 * (2 : ℝ≥0∞) * 3 / (2 * 20 + 1 : ℝ≥0∞)) = ((24 / 41 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (by norm_num)]
        norm_num
      rw [hdiv, ← ENNReal.coe_pow]
    rw [h41, show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by norm_num]
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by norm_num))
  exact hle.trans hnum

/-- Concrete `K = 1` visible ROM simulation `Game.IndistinguishableWithin` instantiation under
`2`-query continuations (`q = 43` prime, `2 * γ < q`, `k * η ≤ β ≤ γ`). -/
theorem lyub_simulation_indistinguishable_one (H : Matrix (Fin 1) (Fin 2) (ZMod 43) → PMF Unit)
    (S : Unit → Matrix (Fin 2) (Fin 3) ℤ)
    (T : Matrix (Fin 1) (Fin 2) (ZMod 43) → Unit → Matrix (Fin 1) (Fin 3) (ZMod 43))
    (hvalid : ∀ A h, h ∈ (H A).support → lyubashevskyRelation 1 (S h) (A, T A h))
    (cache : Unit → List ((Unit × (Fin 1 → ZMod 43)) × BitString 3))
    (cont : Matrix (Fin 1) (Fin 2) (ZMod 43) → Unit →
      Option ((Fin 1 → ZMod 43) × (Fin 2 → ℤ)) →
      OracleComp (fun _ : Unit × (Fin 1 → ZMod 43) => BitString 3) Bool)
    (hcont : WithinLyubashevskyContQueries 1 2 43 H 3 0 2 cont) :
    Game.advantage
      (lyubashevskySignAttemptsProgGame 1 2 3 43 20 3 1 H S T (fun _ => ()) cache cont 0)
      (lyubashevskySignAttemptsSimGame 1 2 3 43 20 3 1 H T (fun _ => ()) cache cont 0) ≤
      (Finset.sum (Finset.range 1) fun j => ((2 + 1 - 1 - j : ℝ≥0∞) / (43 : ℝ≥0∞) ^ 1 +
        ENNReal.ofReal (Real.sqrt ((43 : ℝ) ^ 1 / ((2 * 20 + 1 : ℕ) : ℝ) ^ 2) / 2))).toNNReal := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    indistinguishableWithin_lyubashevskySignAttempts_le_one 1 2 3 43 1 20 3 1
      (by decide) (by decide) (by decide) le_rfl H S T hvalid (fun _ => ()) cache 0 2 cont hcont

/-- Concrete fork-to-SIS instantiation on `A : Matrix (Fin 1) (Fin 4) (ZMod 17)` (`k = 1`, `η = 1`):
accepting-fork probability is at most `εSIS + 17 / 81`. -/
theorem lyub_fork_sis_concrete (A : Matrix (Fin 1) (Fin 4) (ZMod 17))
    (kernel : Matrix (Fin 1) (Fin 1) (ZMod 17) → PMF Unit)
    (w : Unit → Fin 1 → ZMod 17) (c c' : Unit → BitString 1) (z z' : Unit → Fin 4 → ℤ)
    {εSIS : ℝ≥0}
    (hsis : Game.succProbability ((do
        let cols ← PMF.iid (PMF.uniformOfFinset (intBox (Fin 4) 1) (intBox_nonempty 1)) 1
        let S : Matrix (Fin 4) (Fin 1) ℤ := Matrix.of fun i j => cols j i
        let out ← kernel (A * S.map Int.cast)
        return (S, out)).map fun ((S, out) : Matrix (Fin 4) (Fin 1) ℤ × Unit) =>
          decide (SIS.IsSolution A (2 * (3 - 1) + 1 * 1)
            (z out - z' out - S *ᵥ (lyubashevskyChallenge (c out) -
              lyubashevskyChallenge (c' out))))) ≤ εSIS) :
    Game.succProbability ((do
        let cols ← PMF.iid (PMF.uniformOfFinset (intBox (Fin 4) 1) (intBox_nonempty 1)) 1
        let S : Matrix (Fin 4) (Fin 1) ℤ := Matrix.of fun i j => cols j i
        let out ← kernel (A * S.map Int.cast)
        return (S, out)).map fun ((S, out) : Matrix (Fin 4) (Fin 1) ℤ × Unit) =>
          decide (c out ≠ c' out ∧
          (lyubashevsky 1 4 1 17 3 1).Accepts
            (A, A * S.map Int.cast) (w out) (c out) (some (z out)) ∧
          (lyubashevsky 1 4 1 17 3 1).Accepts (A, A * S.map Int.cast)
            (w out) (c' out) (some (z' out)))) ≤ εSIS + (17 / 81 : ℝ≥0) := by
  have hle := succProbability_lyubashevskyFork_le_sis_add (k := 1) (η := 1) (γ := 3) (β := 1)
    A kernel w c c' z z' hsis
  refine hle.trans_eq ?_
  congr 1
  norm_num

/-! ### 3. Inaccessible entropy deterministic fiber-collision escape refutation -/

/-- Truncate a bit word to its `3`-bit prefix. -/
@[expose] def prefixTrunc3 (_ : ℕ) (w : List Bool) : List Bool := w.take 3

/-- Flip bit `3` (fourth bit) while preserving the `3`-bit prefix. -/
@[expose] def flipFourth (_ : ℕ) (w : List Bool) : List Bool :=
  w.take 3 ++ [!(w.getD 3 false)]

private theorem computableInPolyTime_flipFourth :
    ComputableInPolyTime (fun p : ℕ × List Bool => flipFourth p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.2)
      (encProd encUnary encBits) encBits := by fun_prop
  have htake : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take 3)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput hw (ComputableInPolyTime.const 3)
  have hbit : ComputableInPolyTime (fun p : ℕ × List Bool => !(p.2.getD 3 false))
      (encProd encUnary encBits) encBool := by
    have hget := ComputableInPolyTime.bitsGetDWithInput hw (ComputableInPolyTime.const 3)
    exact ComputableInPolyTime.bool_not.comp (hget false)
  have htail : ComputableInPolyTime (fun p : ℕ × List Bool => [!(p.2.getD 3 false)])
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsCons hbit (ComputableInPolyTime.const [])
  simpa only [flipFourth] using ComputableInPolyTime.bitsAppend htake htail

/-- Concrete `4`-bit to `3`-bit prefix truncation with singleton accessible set `{x}`: flipping the
fourth bit runs in polynomial time, achieves exact `1` escape probability, and refutes any `< 1`
`Game.SuccWithin` bound over `WithinCollisionTime`. -/
theorem inaccessible_prefixTrunc3_escape_break :
    Game.succProbability (repEscapeConcreteGame prefixTrunc3 (fun _ => 4) (fun _ x => {x})
      (fun k w => pure (flipFourth k w)) 0) = 1 ∧
    ∃ t₀ : ℕ → ℕ, PolynomiallyBounded t₀ ∧ ∀ {ε : ℕ → (ℕ → ℕ) → ℝ≥0},
      ε 0 t₀ < 1 →
      ¬ Game.SuccWithin (repEscapeConcreteGame prefixTrunc3 (fun _ => 4) (fun _ x => {x}))
        WithinCollisionTime ε := by
  have hlen : ∀ w : List Bool, w.length = 4 → (flipFourth 0 w).length = 4 := by
    intro w hw; simp [flipFourth, hw]
  have hcol : ∀ w : List Bool, w.length = 4 →
      prefixTrunc3 0 (flipFourth 0 w) = prefixTrunc3 0 w := by
    intro w hw
    simp [prefixTrunc3, flipFourth, hw]
  have hesc : ∀ w : List Bool, w.length = 4 →
      BitString.ofList 4 (flipFourth 0 w) ∉ ({BitString.ofList 4 w} : Finset (BitString 4)) := by
    intro w hw hmem
    rw [Finset.mem_singleton] at hmem
    have h3 := congrFun hmem 3
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;>
      simp_all [flipFourth, BitString.ofList]
  exact ⟨succProbability_accessibleEscape_collision_eq_one prefixTrunc3 (fun _ => 4)
      (fun _ x => {x}) flipFourth 0 hlen hcol hesc,
    not_succWithin_accessibleEscape_of_collision prefixTrunc3 (fun _ => 4) (fun _ x => {x})
      flipFourth computableInPolyTime_flipFourth hlen hcol hesc⟩

end CslibFrontierTests.Crypto.ConcreteLyubashevskyGuo
