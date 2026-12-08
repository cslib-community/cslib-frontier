/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete security, sacrifice soundness, and attacks for Beaver squaring and `randBit`

This module lifts the `BeaverSquaring` security, sacrifice, and `randBitOfSquare` results from
`CslibFrontier/Crypto/Protocols/MPC/BeaverSquaring.lean` into concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements over the shared `m`-party
`jointIdealGame` / `jointRealGame` interface of
`CslibFrontier/Crypto/Protocols/MPC/Advantage/Concrete.lean`.

* **`beaverSquareProtocol` concrete privacy, shares, and masked openings:** for any proper static
  coalition `I ≠ Finset.univ`, `beaverSquareProtocol` achieves `0`-error
  `Game.IndistinguishableWithin` between `jointIdealGame` and `jointRealGame`, `0`-error share
  uniformity (`sampleSquareShares`), and `0`-error uniformity of public masked openings
  `localMaskedSquareOpening`.
* **Squaring sacrifice soundness (`2 / q`) and sharpness:** `squareSacrificeCheatGame q Δ₁ Δ₂`
  satisfies `Game.SuccWithin` with bound `2 / (q : ℝ≥0)` when `q` is prime and `Δ₁ ≠ 0`, and
  achieves exact probability `2 / (q : ℝ≥0)` at `Δ₁ = Δ₂ = 1` when `q ≠ 2`.
* **`randBitOfSquare` uniformity and root-leakage attack:** for odd primes `q ≠ 2`, both
  `(square, bit)` (`unitSquareAndRandBitRealGame`) and the extracted bit
  (`randBitOfSquareRealGame`) are `0`-indistinguishable from uniform; conversely, leaking the unit
  root `u` enables a deterministic `1 / 2` distinguishing attack (`randBitRootLeakDistinguisher`)
  for any `[NeZero q]`.

## Scope

* **Ideal `squareTripleWorld` model and uncertified simulator (`#5293`):**
  `indistinguishableWithin_beaverSquareProtocol` holds in the ideal `squareTripleWorld`
  oracle-hybrid model with unrestricted `noncomputable` `ProbComp` simulator `beaverSquareSim`
  lacking a polynomial-time efficiency certificate (`#5293`).
* **Standalone algebraic sacrifice game:** `squareSacrificeCheatGame` wraps
  `squareSacrificePairGame`, a standalone non-interactive algebraic checking game rather than a full
  protocol execution with `MACCheck`.
* **Invertible-root conditioning (`(ZMod q)ˣ`):** `unitSquareAndRandBitRealGame`,
  `randBitOfSquareRealGame`, and `randBitRootLeakRealGame` condition on uniform invertible
  square roots `u ∈ (ZMod q)ˣ`, omitting `r = 0` abort/restart handling.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.squareSharesRealGame`,
  `Cslib.Crypto.Protocols.MPC.squareSharesIdealGame`,
  `Cslib.Crypto.Protocols.MPC.maskedSquareOpeningRealGame`,
  `Cslib.Crypto.Protocols.MPC.maskedSquareOpeningIdealGame`: concrete preprocessing share-uniformity
  and masked-opening games.
* `Cslib.Crypto.Protocols.MPC.squareSacrificeCheatGame`: concrete `Game` wrapper for
  `squareSacrificePairGame`.
* `Cslib.Crypto.Protocols.MPC.unitSquareAndRandBitRealGame`,
  `Cslib.Crypto.Protocols.MPC.unitSquareAndRandBitIdealGame`,
  `Cslib.Crypto.Protocols.MPC.randBitOfSquareRealGame`,
  `Cslib.Crypto.Protocols.MPC.randBitOfSquareIdealGame`,
  `Cslib.Crypto.Protocols.MPC.randBitRootLeakRealGame`,
  `Cslib.Crypto.Protocols.MPC.randBitRootLeakIdealGame`,
  `Cslib.Crypto.Protocols.MPC.randBitRootLeakDistinguisher`: concrete `randBitOfSquare` games and
  `1 / 2`-advantage root-leakage distinguisher.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_beaverSquareProtocol`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_squareShares`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_maskedSquareOpening`: `0`-error
  proper-coalition simulation, share uniformity, and masked-opening uniformity.
* `Cslib.Crypto.Protocols.MPC.succWithin_squareSacrificeCheatGame`,
  `Cslib.Crypto.Protocols.MPC.succProbability_squareSacrificeCheatGame_one`: concrete `2 / q`
  squaring-sacrifice soundness and exact `2 / q` sharpness at `Δ₁ = Δ₂ = 1`.
* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_unitSquareAndRandBit`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_randBitOfSquare`,
  `Cslib.Crypto.Protocols.MPC.advantage_randBitRootLeakDistinguisher`: `0`-error joint/marginal
  uniformity for odd primes vs exact `1 / 2` root-leakage attack for any `[NeZero q]`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.Crypto.Protocols.MPC.BeaverSquaring
open scoped ENNReal NNReal

private def boolEqEquiv (b₀ : Bool) : Bool ≃ Bool where
  toFun b := decide (b₀ = b)
  invFun b := decide (b₀ = b)
  left_inv b := by cases b₀ <;> cases b <;> rfl
  right_inv b := by cases b₀ <;> cases b <;> rfl

/-! ### Concrete `beaverSquareProtocol` privacy, share uniformity, and masked openings -/

/-- Against every proper static coalition `I ≠ Finset.univ`, `beaverSquareProtocol` achieves
`0`-error `Game.IndistinguishableWithin` in `squareTripleWorld` with unrestricted `ProbComp`
simulator `beaverSquareSim` (`#5293`). -/
theorem indistinguishableWithin_beaverSquareProtocol (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*}
    (Within : ℕ → Resource → JointDistinguisher (beaverSquareSchedule q m) _ _ _ I → Prop)
    (x : Fin m → ZMod q) :
    Game.IndistinguishableWithin
      (jointIdealGame (sharedSquareFunctionality m (R := ZMod q)) I
        (beaverSquareSim q m I) x)
      (jointRealGame (beaverSquareProtocol q m) (squareTripleWorld q m) I x)
      Within (fun _ _ => 0) :=
  perfectSemiHonestPrivateProper_indistinguishableWithin
    (perfectSemiHonestPrivateProper_beaverSquare q m) I hI Within x

/-- Corrupted-coalition preprocessing game sampling `sampleSquareShares q m` restricted to `I`. -/
@[expose] noncomputable def squareSharesRealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((i : I) → SquareShare (ZMod q)) → ProbComp Bool) (_n : ℕ) : Game :=
  ((ProbComp.eval (sampleSquareShares q m)).map I.restrict).bind fun sh => ProbComp.eval (D sh)

/-- Ideal uniform corrupted-coalition preprocessing game. -/
@[expose] noncomputable def squareSharesIdealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((i : I) → SquareShare (ZMod q)) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((i : I) → SquareShare (ZMod q))).bind fun sh => ProbComp.eval (D sh)

/-- For any proper coalition `I ≠ Finset.univ`, corrupted `sampleSquareShares` shares are
`0`-indistinguishable from uniform. -/
theorem indistinguishableWithin_squareShares (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*}
    (Within : ℕ → Resource → (((i : I) → SquareShare (ZMod q)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (squareSharesRealGame q m I) (squareSharesIdealGame q m I)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    rw [squareSharesRealGame, squareSharesIdealGame, eval_restrict_sampleSquareShares I hI,
      Game.advantage_self]

/-- Public masked-opening experiment for `beaverSquareProtocol`. -/
@[expose] noncomputable def maskedSquareOpeningRealGame (q m : ℕ) [NeZero q] (x : Fin m → ZMod q)
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  (ProbComp.eval do
    let t ← sampleSquareShares q m
    pure (∑ j : Fin m, localMaskedSquareOpening (x j) (t j))).bind fun d => ProbComp.eval (D d)

/-- Ideal uniform public masked-opening experiment over `ZMod q`. -/
@[expose] noncomputable def maskedSquareOpeningIdealGame (q : ℕ) [NeZero q]
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun d => ProbComp.eval (D d)

/-- Public masked opening `∑ j, (x_j - r_j)` is `0`-indistinguishable from uniform over
`ZMod q`. -/
theorem indistinguishableWithin_maskedSquareOpening (q m : ℕ) [NeZero q] [NeZero m]
    (x : Fin m → ZMod q)
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (maskedSquareOpeningRealGame q m x)
      (maskedSquareOpeningIdealGame q) Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    rw [maskedSquareOpeningRealGame, maskedSquareOpeningIdealGame,
      eval_maskedSquareOpening_eq_uniform x, Game.advantage_self]

/-! ### Squaring sacrifice soundness (`≤ 2 / q`) and exact `2 / q` sharpness -/

/-- Concrete `Game` wrapper for `squareSacrificePairGame q Δ₁ Δ₂`. -/
@[expose] noncomputable def squareSacrificeCheatGame (q : ℕ) [NeZero q] (Δ₁ Δ₂ : ZMod q)
    (_A : Unit) (_n : ℕ) : Game :=
  ProbComp.eval (squareSacrificePairGame q Δ₁ Δ₂)

/-- Concrete `2 / q` squaring-sacrifice soundness (`Game.SuccWithin`) for prime `q` and nonzero
squaring error `Δ₁ ≠ 0`. -/
theorem succWithin_squareSacrificeCheatGame {q : ℕ} [Fact (Nat.Prime q)]
    {Δ₁ : ZMod q} (hΔ : Δ₁ ≠ 0) (Δ₂ : ZMod q)
    {Resource : Type*} (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (squareSacrificeCheatGame q Δ₁ Δ₂) Within (fun _ _ => 2 / (q : ℝ≥0)) := by
  intro n _ adversary _
  have hle : (ProbComp.eval (squareSacrificePairGame q Δ₁ Δ₂)) true ≤ 2 / (q : ℝ≥0∞) :=
    eval_squareSacrificePairGame_le hΔ Δ₂
  have htop : (2 / (q : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (by norm_num) (by simp [NeZero.ne q])
  have hnn : Game.succProbability (squareSacrificeCheatGame q Δ₁ Δ₂ adversary n) ≤
      (2 / (q : ℝ≥0∞)).toNNReal :=
    ENNReal.toNNReal_mono htop hle
  simpa [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat] using hnn

/-- For any odd prime `q ≠ 2`, `squareSacrificeCheatGame q 1 1` passes with exact probability
`2 / (q : ℝ≥0)`, matching `succWithin_squareSacrificeCheatGame` tightly. -/
theorem succProbability_squareSacrificeCheatGame_one {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    (A : Unit) (n : ℕ) :
    Game.succProbability (squareSacrificeCheatGame q 1 1 A n) = 2 / (q : ℝ≥0) := by
  rw [Game.succProbability, squareSacrificeCheatGame, eval_squareSacrificePairGame_one_eq hq]
  simp [ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat]

/-! ### `randBitOfSquare` concrete uniformity and `1 / 2` root-leakage attack -/

/-- Joint `(square, bit)` experiment sampling `u ← uniform (ZMod q)ˣ` and revealing both
`u * u` and the parity bit `decide (randBitOfSquare q (canonicalSqrt q (u * u)) u = 1)`. -/
@[expose] noncomputable def unitSquareAndRandBitRealGame (q : ℕ) [NeZero q]
    (D : SquareRooted q × Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ =>
      (⟨(u : ZMod q) * u, u, rfl⟩,
       decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))).bind
    fun sb => ProbComp.eval (D sb)

/-- Ideal uniform `(SquareRooted q × Bool)` experiment. -/
@[expose] noncomputable def unitSquareAndRandBitIdealGame (q : ℕ) [Fact (Nat.Prime q)]
    (D : SquareRooted q × Bool → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (SquareRooted q × Bool)).bind fun sb => ProbComp.eval (D sb)

/-- For odd primes `q ≠ 2`, the joint `(u², bit)` output is `0`-indistinguishable from uniform on
`SquareRooted q × Bool`. -/
theorem indistinguishableWithin_unitSquareAndRandBit {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {Resource : Type*} (Within : ℕ → Resource → (SquareRooted q × Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (unitSquareAndRandBitRealGame q)
      (unitSquareAndRandBitIdealGame q) Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    rw [unitSquareAndRandBitRealGame, unitSquareAndRandBitIdealGame,
      eval_unitSquare_and_randBit_eq hq, Game.advantage_self]

/-- Extracted `ZMod q` random-bit experiment sampling `u ← uniform (ZMod q)ˣ` and computing
`randBitOfSquare q (canonicalSqrt q (u * u)) u`. -/
@[expose] noncomputable def randBitOfSquareRealGame (q : ℕ) [NeZero q]
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod q)ˣ).map
      fun u : (ZMod q)ˣ => randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u).bind
    fun b => ProbComp.eval (D b)

/-- Ideal uniform `{0, 1} ⊆ ZMod q` experiment. -/
@[expose] noncomputable def randBitOfSquareIdealGame (q : ℕ)
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype Bool).map fun b => if b then (1 : ZMod q) else 0).bind
    fun bit => ProbComp.eval (D bit)

/-- For odd primes `q ≠ 2`, the extracted field bit `randBitOfSquare` is `0`-indistinguishable from
uniform over `{0, 1} ⊆ ZMod q`. -/
theorem indistinguishableWithin_randBitOfSquare {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (randBitOfSquareRealGame q) (randBitOfSquareIdealGame q)
      Within (fun _ _ => 0) :=
  fun _ _ D _ => by
    rw [randBitOfSquareRealGame, randBitOfSquareIdealGame, eval_randBitOfSquare_uniform hq,
      Game.advantage_self]

/-- Leaky-root experiment handing the distinguisher the raw square root `u : (ZMod q)ˣ` alongside
the derived bit `decide (randBitOfSquare q (canonicalSqrt q (u * u)) u = 1)`. -/
@[expose] noncomputable def randBitRootLeakRealGame (q : ℕ) [NeZero q]
    (D : (ZMod q)ˣ × Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ =>
      (u, decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))).bind
    fun ub => ProbComp.eval (D ub)

/-- Independent ideal root-plus-bit experiment `(u, b) ← uniform ((ZMod q)ˣ × Bool)`. -/
@[expose] noncomputable def randBitRootLeakIdealGame (q : ℕ) [NeZero q]
    (D : (ZMod q)ˣ × Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u =>
      (PMF.uniformOfFintype Bool).map fun b => (u, b)).bind
    fun ub => ProbComp.eval (D ub)

/-- Deterministic distinguisher testing whether the leaked unit `u` determines the reported bit. -/
@[expose] def randBitRootLeakDistinguisher (q : ℕ) (ub : (ZMod q)ˣ × Bool) : ProbComp Bool :=
  pure (decide (decide (randBitOfSquare q (canonicalSqrt q ((ub.1 : ZMod q) * ub.1)) ub.1 = 1) =
    ub.2))

/-- If the unit root `u` is leaked, `randBitRootLeakDistinguisher` achieves advantage `1 / 2`
against an independent random bit `(u, b)` for any `q ≠ 0`. -/
theorem advantage_randBitRootLeakDistinguisher {q : ℕ} [NeZero q] (n : ℕ) :
    Game.advantage (randBitRootLeakRealGame q (randBitRootLeakDistinguisher q) n)
      (randBitRootLeakIdealGame q (randBitRootLeakDistinguisher q) n) = 1 / 2 := by
  have hreal : randBitRootLeakRealGame q (randBitRootLeakDistinguisher q) n = PMF.pure true := by
    rw [randBitRootLeakRealGame, PMF.bind_map]
    dsimp only [Function.comp_def]
    exact PMF.bind_eq_pure_of_forall_mem_support fun u _ => by
      simp [randBitRootLeakDistinguisher]
  have hideal :
      randBitRootLeakIdealGame q (randBitRootLeakDistinguisher q) n =
        PMF.uniformOfFintype Bool := by
    rw [randBitRootLeakIdealGame, PMF.bind_bind]
    have heq : (PMF.uniformOfFintype (ZMod q)ˣ).bind (fun u =>
        ((PMF.uniformOfFintype Bool).map fun b => (u, b)).bind
          fun ub => ProbComp.eval (randBitRootLeakDistinguisher q ub)) =
        (PMF.uniformOfFintype (ZMod q)ˣ).bind (fun _ => PMF.uniformOfFintype Bool) := by
      refine PMF.bind_congr_on_support _ _ _ fun u _ => ?_
      rw [PMF.bind_map]
      dsimp only [Function.comp_def]
      simp only [randBitRootLeakDistinguisher, ProbComp.eval_pure]
      exact PMF.uniformOfFintype_map_equiv (boolEqEquiv
        (decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1)))
    rw [heq, PMF.bind_const]
  rw [hreal, hideal]
  change Game.guessingAdvantage (PMF.pure true) = 1 / 2
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage]
  norm_num [Game.succProbability]

end Cslib.Crypto.Protocols.MPC
