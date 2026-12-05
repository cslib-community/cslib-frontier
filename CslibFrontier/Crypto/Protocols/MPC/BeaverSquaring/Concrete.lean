/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring

/-!
# Concrete security, sacrifice soundness, and attacks for Beaver squaring and `randBit`

This module lifts the `BeaverSquaring` security, sacrifice, random-bit-from-square, and SPDZ
`AuthShare` results from `CslibFrontier/Crypto/Protocols/MPC/BeaverSquaring.lean` into concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements, together with explicit
distinguishing and MAC-forgery attacks.

* **`beaverSquareProtocol` concrete privacy and masked openings:** for any proper static coalition
  `I ≠ Finset.univ`, `beaverSquareProtocol` achieves `0`-error `Game.IndistinguishableWithin`
  between `beaverSquareJointIdealGame` and `beaverSquareJointRealGame`, `0`-error share
  uniformity (`sampleSquareShares`), `0`-error uniformity of public masked openings
  `localMaskedSquareOpening`, and `0`-error sum-correctness `Game.SuccWithin`.
* **Squaring sacrifice soundness (`2 / q`) and sharpness:** `squareSacrificeCheatGame q Δ₁ Δ₂`
  satisfies `Game.SuccWithin` with bound `2 / (q : ℝ≥0)` when `q` is prime and `Δ₁ ≠ 0`, and
  achieves exact probability `2 / (q : ℝ≥0)` at `Δ₁ = Δ₂ = 1` when `q ≠ 2`.
* **`randBitOfSquare` uniformity and root-leakage / constant-bit attacks:** for odd primes `q ≠ 2`,
  both `(square, bit)` (`unitSquareAndRandBitRealGame`) and the extracted bit
  (`randBitOfSquareRealGame`) are `0`-indistinguishable from uniform; conversely, leaking the unit
  root `u` enables a deterministic `1 / 2` distinguishing attack (`randBitRootLeakDistinguisher`),
  and a biased constant bit `1` differs from `randBitOfSquareIdealGame` by `1 / 2`
  (`randBitConstBitDistinguisher`).
* **SPDZ `AuthShare` MAC integrity and forged-share attack:** `randBitAuthShare` preserves
  `AuthShare.Valid alpha` and secret recovery with `0` error; when `alpha ← uniform (ZMod q)` is
  hidden, party tampering with `δ_x ≠ 0` succeeds with probability at most `q⁻¹` (tightly met by
  `constMacForger 1 0`), whereas leaking `alpha` allows `knownAlphaMacForger` to forge a valid
  MAC on a shifted secret (`secret + 1 ≠ secret`) with probability `1`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.beaverSquareJointIdealGame`,
  `Cslib.Crypto.Protocols.MPC.beaverSquareJointRealGame`,
  `Cslib.Crypto.Protocols.MPC.beaverSquareWrongSumGame`: concrete `beaverSquareProtocol` games.
* `Cslib.Crypto.Protocols.MPC.squareSacrificeCheatGame`,
  `Cslib.Crypto.Protocols.MPC.squareSacrificeTestGame`: concrete `Game` wrappers for squaring
  sacrifice soundness and tightness.
* `Cslib.Crypto.Protocols.MPC.unitSquareAndRandBitRealGame`,
  `Cslib.Crypto.Protocols.MPC.unitSquareAndRandBitIdealGame`,
  `Cslib.Crypto.Protocols.MPC.randBitOfSquareRealGame`,
  `Cslib.Crypto.Protocols.MPC.randBitOfSquareIdealGame`,
  `Cslib.Crypto.Protocols.MPC.randBitRootLeakDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.randBitConstBitDistinguisher`: concrete `randBitOfSquare` games and
  `1 / 2`-advantage attacks.
* `Cslib.Crypto.Protocols.MPC.spdzMacForgeGame`,
  `Cslib.Crypto.Protocols.MPC.spdzLeakedAlphaForgeGame`,
  `Cslib.Crypto.Protocols.MPC.constMacForger`,
  `Cslib.Crypto.Protocols.MPC.knownAlphaMacForger`: SPDZ MAC-forgery soundness and leaked-key
  forgery games.

## Main results

* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_beaverSquareProtocol`: `0`-error
  proper-coalition privacy of `beaverSquareProtocol`.
* `Cslib.Crypto.Protocols.MPC.succWithin_squareSacrificeCheatGame`,
  `Cslib.Crypto.Protocols.MPC.not_squareSacrificeTest_succWithin_lt`: concrete `2 / (q : ℝ≥0)`
  squaring-sacrifice soundness and sharpness at `Δ₁ = Δ₂ = 1`.
* `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_unitSquareAndRandBit`,
  `Cslib.Crypto.Protocols.MPC.indistinguishableWithin_randBitOfSquare`: `0`-error joint and
  marginal uniformity of `randBitOfSquare`.
* `Cslib.Crypto.Protocols.MPC.not_randBitRootLeak_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.not_randBitConstBit_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.MPC.succWithin_spdzMacForgeGame`,
  `Cslib.Crypto.Protocols.MPC.not_spdzMacForge_succWithin_lt`,
  `Cslib.Crypto.Protocols.MPC.not_spdzLeakedAlphaForge_succWithin`: concrete `1 / 2`, `1 / q`,
  and `1` separation refutations over arbitrary `Within`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.Crypto.Protocols.MPC.BeaverSquaring
open Cslib.Crypto.Protocols.MPC.SPDZ
open scoped ENNReal NNReal

private theorem indistinguishableWithin_of_pmf_eq {α Resource : Type*} (p q : PMF α)
    (hpq : p = q) (Within : ℕ → Resource → (α → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (fun D _ => p.bind fun a => ProbComp.eval (D a))
      (fun D _ => q.bind fun a => ProbComp.eval (D a)) Within (fun _ _ => 0) := by
  intro _ _ D _
  rw [hpq, Game.advantage_self]

private def boolEqEquiv (b₀ : Bool) : Bool ≃ Bool where
  toFun b := decide (b₀ = b)
  invFun b := decide (b₀ = b)
  left_inv b := by cases b₀ <;> cases b <;> rfl
  right_inv b := by cases b₀ <;> cases b <;> rfl

private theorem advantage_pure_true_uniform_bool :
    Game.advantage (PMF.pure true) (PMF.uniformOfFintype Bool) = 1 / 2 := by
  rw [Game.advantage, Game.succProbability, Game.succProbability]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one, PMF.uniformOfFintype_apply,
    Fintype.card_bool, Nat.cast_ofNat, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  apply NNReal.eq
  rw [coe_nndist, NNReal.dist_eq]
  norm_num

/-! ### Concrete `beaverSquareProtocol` privacy, share uniformity, and correctness -/

/-- Joint view-and-output distinguisher for `beaverSquareProtocol q m`. -/
abbrev BeaverSquareJointDistinguisher (q m : ℕ) (I : Finset (Fin m)) :=
  (((i : I) → PartyView (fun _ => ZMod q) (fun _ => Unit) (beaverSquareSchedule q m) i) ×
    ((i : Fin m) → ZMod q)) → ProbComp Bool

/-- Ideal joint view-and-output game for `sharedSquareFunctionality m (R := ZMod q)` and
`beaverSquareSim q m`. -/
noncomputable def beaverSquareJointIdealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (x : Fin m → ZMod q) (D : BeaverSquareJointDistinguisher q m I) (_n : ℕ) : Game :=
  ProbComp.eval (idealJoint (sharedSquareFunctionality m (R := ZMod q)) I
    (beaverSquareSim q m I) x >>= D)

/-- Real joint view-and-output game for `beaverSquareProtocol q m` in `squareTripleWorld q m`. -/
noncomputable def beaverSquareJointRealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (x : Fin m → ZMod q) (D : BeaverSquareJointDistinguisher q m I) (_n : ℕ) : Game :=
  ((beaverSquareProtocol q m).realJoint (squareTripleWorld q m) I x).bind
    fun r => ProbComp.eval (D r)

/-- Against every proper static coalition `I ≠ Finset.univ`, `beaverSquareProtocol` achieves
`0`-error `Game.IndistinguishableWithin`. -/
theorem indistinguishableWithin_beaverSquareProtocol (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*} (Within : ℕ → Resource → BeaverSquareJointDistinguisher q m I → Prop)
    (x : Fin m → ZMod q) :
    Game.IndistinguishableWithin (beaverSquareJointIdealGame q m I x)
      (beaverSquareJointRealGame q m I x) Within (fun _ _ => 0) := by
  intro _ _ D _
  exact le_of_eq ((semiHonestAdvantage_eq_zero_iff (beaverSquareProtocol q m)
    (squareTripleWorld q m) (sharedSquareFunctionality m (R := ZMod q)) I
    (beaverSquareSim q m I) x).mpr
    (perfectSemiHonestPrivateProper_beaverSquare q m I hI x) D)

/-- Bad-output game returning `true` iff `beaverSquareProtocol q m` outputs shares not summing to
`(∑ i, x i) * (∑ i, x i)`. -/
noncomputable def beaverSquareWrongSumGame (q m : ℕ) [NeZero q] (x : Fin m → ZMod q)
    (_A : Unit) (_n : ℕ) : Game :=
  ((beaverSquareProtocol q m).evalWith (squareTripleWorld q m) x).map fun res =>
    decide ((∑ i : Fin m, res.snd i) ≠ (∑ i : Fin m, x i) * (∑ i : Fin m, x i))

/-- `beaverSquareProtocol` fails output-square preservation with probability `0`. -/
theorem succWithin_beaverSquareWrongSumGame (q m : ℕ) [NeZero q] [NeZero m] (x : Fin m → ZMod q)
    {Resource : Type*} (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (beaverSquareWrongSumGame q m x) Within (fun _ _ => 0) := by
  intro _ _ _ _
  have hzero : beaverSquareWrongSumGame q m x () 0 true = 0 := by
    rw [beaverSquareWrongSumGame, PMF.map_apply, tsum_eq_zero_iff]
    intro res
    by_cases hmem : res ∈ ((beaverSquareProtocol q m).evalWith (squareTripleWorld q m) x).support
    · have hsum := sum_output_beaverSquareProtocol x hmem
      simp [hsum]
    · rw [PMF.mem_support_iff, not_not] at hmem
      simp [hmem]
  change (beaverSquareWrongSumGame q m x () 0 true).toNNReal ≤ 0
  rw [hzero]
  simp

/-- Corrupted-coalition preprocessing game sampling `sampleSquareShares q m` restricted to `I`. -/
noncomputable def squareSharesRealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((i : I) → SquareShare (ZMod q)) → ProbComp Bool) (_n : ℕ) : Game :=
  ((ProbComp.eval (sampleSquareShares q m)).map I.restrict).bind fun sh => ProbComp.eval (D sh)

/-- Ideal uniform corrupted-coalition preprocessing game. -/
noncomputable def squareSharesIdealGame (q m : ℕ) [NeZero q] (I : Finset (Fin m))
    (D : ((i : I) → SquareShare (ZMod q)) → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype ((i : I) → SquareShare (ZMod q))).bind fun sh => ProbComp.eval (D sh)

/-- For any proper coalition `I ≠ Finset.univ`, corrupted `sampleSquareShares` shares are
`0`-indistinguishable from uniform. -/
theorem indistinguishableWithin_squareShares (q m : ℕ) [NeZero q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    {Resource : Type*}
    (Within : ℕ → Resource → (((i : I) → SquareShare (ZMod q)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (squareSharesRealGame q m I) (squareSharesIdealGame q m I)
      Within (fun _ _ => 0) := by
  intro _ _ D _
  rw [squareSharesRealGame, squareSharesIdealGame, eval_restrict_sampleSquareShares I hI,
    Game.advantage_self]

/-- Public masked-opening experiment for `beaverSquareProtocol`. -/
noncomputable def maskedSquareOpeningRealGame (q m : ℕ) [NeZero q] (x : Fin m → ZMod q)
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  (ProbComp.eval do
    let t ← sampleSquareShares q m
    pure (∑ j : Fin m, localMaskedSquareOpening (x j) (t j))).bind fun d => ProbComp.eval (D d)

/-- Ideal uniform public masked-opening experiment over `ZMod q`. -/
noncomputable def maskedSquareOpeningIdealGame (q : ℕ) [NeZero q]
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun d => ProbComp.eval (D d)

/-- Public masked opening `∑ j, (x_j - r_j)` is `0`-indistinguishable from uniform over
`ZMod q`. -/
theorem indistinguishableWithin_maskedSquareOpening (q m : ℕ) [NeZero q] [NeZero m]
    (x : Fin m → ZMod q)
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (maskedSquareOpeningRealGame q m x)
      (maskedSquareOpeningIdealGame q) Within (fun _ _ => 0) := by
  intro _ _ D _
  rw [maskedSquareOpeningRealGame, maskedSquareOpeningIdealGame,
    eval_maskedSquareOpening_eq_uniform x, Game.advantage_self]

/-! ### Squaring sacrifice soundness (`≤ 2 / q`) and sharpness -/

/-- Concrete `Game` wrapper for `squareSacrificePairGame q Δ₁ Δ₂`. -/
noncomputable def squareSacrificeCheatGame (q : ℕ) [NeZero q] (Δ₁ Δ₂ : ZMod q)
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

/-- Explicit challenge-test game matching `squareSacrificePairGame`: draws uniform `t : ZMod q`
and accepts iff `t * t * Δ₁ = Δ₂`. -/
noncomputable def squareSacrificeTestGame (q : ℕ) [NeZero q] (Δ₁ Δ₂ : ZMod q)
    (_A : Unit) (_n : ℕ) : Game :=
  ProbComp.eval do
    let t ← ProbComp.uniform (ZMod q)
    pure (decide (t * t * Δ₁ = Δ₂))

/-- For any odd prime `q ≠ 2`, `squareSacrificeTestGame q 1 1` passes with exact probability
`2 / (q : ℝ≥0)` (`t = ±1`). -/
theorem succProbability_squareSacrificeTest_one {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    (n : ℕ) :
    Game.succProbability (squareSacrificeTestGame q 1 1 () n) = 2 / (q : ℝ≥0) := by
  have hne : (1 : ZMod q) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod q) = 0 := by linear_combination h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
    omega
  rw [Game.succProbability, squareSacrificeTestGame, ProbComp.eval_bind, PMF.bind_apply,
    tsum_fintype]
  have hsum :
      (∑ t : ZMod q, (ProbComp.eval (ProbComp.uniform (ZMod q))) t *
          (ProbComp.eval (pure (decide (t * t = 1)))) true) =
        2 * (q : ℝ≥0∞)⁻¹ := by
    have hroots : ∀ t : ZMod q, t * t = 1 ↔ t = 1 ∨ t = -1 := fun t => by
      have : t * t - 1 = (t - 1) * (t + 1) := by ring
      rw [← sub_eq_zero, this, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    have hfilter : (Finset.univ.filter fun t : ZMod q => t * t = 1) = ({1, -1} : Finset _) := by
      ext t
      simp [hroots]
    have hcard : (Finset.univ.filter fun t : ZMod q => t * t = 1).card = 2 := by
      rw [hfilter, Finset.card_pair hne]
    have heach : ∀ t : ZMod q, (ProbComp.eval (ProbComp.uniform (ZMod q))) t *
          (ProbComp.eval (pure (decide (t * t = 1)))) true =
          if t * t = 1 then (q : ℝ≥0∞)⁻¹ else 0 := fun t => by
      by_cases ht : t * t = 1 <;>
        simp [ProbComp.eval_uniform, ProbComp.eval_pure, PMF.uniformOfFintype_apply,
          PMF.pure_apply, ZMod.card, ht]
    rw [Finset.sum_congr rfl fun t _ => heach t, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, hcard]
    norm_num
  simp_rw [mul_one]
  rw [hsum, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat,
    ENNReal.toNNReal_natCast, ← div_eq_mul_inv]

/-- No resource predicate `Within` admitting `()` can certify `Game.SuccWithin` below
`2 / (q : ℝ≥0)` for `squareSacrificeTestGame q 1 1` (`q ≠ 2` prime). -/
theorem not_squareSacrificeTest_succWithin_lt {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {Resource : Type*} {Within : ℕ → Resource → Unit → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hA : Within n r ()) (hε : ε n r < 2 / (q : ℝ≥0)) :
    ¬ Game.SuccWithin (squareSacrificeTestGame q 1 1) Within ε := by
  intro hsec
  have hle := hsec n r () hA
  rw [succProbability_squareSacrificeTest_one hq n] at hle
  exact not_lt_of_ge hle hε

/-! ### `randBitOfSquare` concrete uniformity and `1 / 2` distinguishing attacks -/

/-- Joint `(square, bit)` experiment sampling `u ← uniform (ZMod q)ˣ` and revealing both
`u * u` and the parity bit `decide (randBitOfSquare q (canonicalSqrt q (u * u)) u = 1)`. -/
noncomputable def unitSquareAndRandBitRealGame (q : ℕ) [Fact (Nat.Prime q)]
    (D : SquareRooted q × Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ =>
      (⟨(u : ZMod q) * u, u, rfl⟩,
       decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))).bind
    fun sb => ProbComp.eval (D sb)

/-- Ideal uniform `(SquareRooted q × Bool)` experiment. -/
noncomputable def unitSquareAndRandBitIdealGame (q : ℕ) [Fact (Nat.Prime q)]
    (D : SquareRooted q × Bool → ProbComp Bool) (_n : ℕ) : Game :=
  (PMF.uniformOfFintype (SquareRooted q × Bool)).bind fun sb => ProbComp.eval (D sb)

/-- For odd primes `q ≠ 2`, the joint `(u², bit)` output is `0`-indistinguishable from uniform on
`SquareRooted q × Bool`. -/
theorem indistinguishableWithin_unitSquareAndRandBit {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {Resource : Type*} (Within : ℕ → Resource → (SquareRooted q × Bool → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (unitSquareAndRandBitRealGame q)
      (unitSquareAndRandBitIdealGame q) Within (fun _ _ => 0) :=
  indistinguishableWithin_of_pmf_eq _ _ (eval_unitSquare_and_randBit_eq hq) Within

/-- Extracted `ZMod q` random-bit experiment sampling `u ← uniform (ZMod q)ˣ` and computing
`randBitOfSquare q (canonicalSqrt q (u * u)) u`. -/
noncomputable def randBitOfSquareRealGame (q : ℕ) [Fact (Nat.Prime q)]
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod q)ˣ).map
      fun u : (ZMod q)ˣ => randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u).bind
    fun b => ProbComp.eval (D b)

/-- Ideal uniform `{0, 1} ⊆ ZMod q` experiment. -/
noncomputable def randBitOfSquareIdealGame (q : ℕ)
    (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype Bool).map fun b => if b then (1 : ZMod q) else 0).bind
    fun bit => ProbComp.eval (D bit)

/-- For odd primes `q ≠ 2`, the extracted field bit `randBitOfSquare` is `0`-indistinguishable from
uniform over `{0, 1} ⊆ ZMod q`. -/
theorem indistinguishableWithin_randBitOfSquare {q : ℕ} [Fact (Nat.Prime q)] (hq : q ≠ 2)
    {Resource : Type*} (Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (randBitOfSquareRealGame q) (randBitOfSquareIdealGame q)
      Within (fun _ _ => 0) :=
  indistinguishableWithin_of_pmf_eq _ _ (eval_randBitOfSquare_uniform hq) Within

/-- Leaky-root experiment handing the distinguisher the raw square root `u : (ZMod q)ˣ` alongside
the derived bit `decide (randBitOfSquare q (canonicalSqrt q (u * u)) u = 1)`. -/
noncomputable def randBitRootLeakRealGame (q : ℕ) [Fact (Nat.Prime q)]
    (D : (ZMod q)ˣ × Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod q)ˣ).map fun u : (ZMod q)ˣ =>
      (u, decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))).bind
    fun ub => ProbComp.eval (D ub)

/-- Independent ideal root-plus-bit experiment `(u, b) ← uniform ((ZMod q)ˣ × Bool)`. -/
noncomputable def randBitRootLeakIdealGame (q : ℕ) [Fact (Nat.Prime q)]
    (D : (ZMod q)ˣ × Bool → ProbComp Bool) (_n : ℕ) : Game :=
  ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u =>
      (PMF.uniformOfFintype Bool).map fun b => (u, b)).bind
    fun ub => ProbComp.eval (D ub)

/-- Deterministic distinguisher testing whether the leaked unit `u` determines the reported bit. -/
def randBitRootLeakDistinguisher (q : ℕ) (ub : (ZMod q)ˣ × Bool) : ProbComp Bool :=
  pure (decide (decide (randBitOfSquare q (canonicalSqrt q ((ub.1 : ZMod q) * ub.1)) ub.1 = 1) =
    ub.2))

/-- If the unit root `u` is leaked, `randBitRootLeakDistinguisher` achieves advantage `1 / 2`
against an independent random bit `(u, b)`. -/
theorem advantage_randBitRootLeakDistinguisher {q : ℕ} [Fact (Nat.Prime q)] (n : ℕ) :
    Game.advantage (randBitRootLeakRealGame q (randBitRootLeakDistinguisher q) n)
      (randBitRootLeakIdealGame q (randBitRootLeakDistinguisher q) n) = 1 / 2 := by
  have hreal : randBitRootLeakRealGame q (randBitRootLeakDistinguisher q) n = PMF.pure true := by
    rw [randBitRootLeakRealGame, PMF.bind_map]
    dsimp only [Function.comp_def]
    have heq : (PMF.uniformOfFintype (ZMod q)ˣ).bind
        (fun u : (ZMod q)ˣ => ProbComp.eval (randBitRootLeakDistinguisher q
          (u, decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1)))) =
        (PMF.uniformOfFintype (ZMod q)ˣ).bind (fun _ => PMF.pure true) :=
      PMF.bind_congr_on_support _ _ _ fun u _ => by
        simp [randBitRootLeakDistinguisher]
    rw [heq, PMF.bind_const]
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
      exact (PMF.uniformOfFintype_map_equiv (boolEqEquiv
        (decide (randBitOfSquare q (canonicalSqrt q ((u : ZMod q) * u)) u = 1))))
    rw [heq, PMF.bind_const]
  rw [hreal, hideal]
  exact advantage_pure_true_uniform_bool

/-- No resource predicate `Within` admitting `randBitRootLeakDistinguisher q` can certify
`Game.IndistinguishableWithin` below `1 / 2` when the unit root `u` is leaked. -/
theorem not_randBitRootLeak_indistinguishableWithin {q : ℕ} [Fact (Nat.Prime q)]
    {Resource : Type*} {Within : ℕ → Resource → ((ZMod q)ˣ × Bool → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hD : Within n r (randBitRootLeakDistinguisher q)) (hε : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin (randBitRootLeakRealGame q) (randBitRootLeakIdealGame q)
      Within ε := by
  intro hsec
  have hle := hsec n r (randBitRootLeakDistinguisher q) hD
  rw [advantage_randBitRootLeakDistinguisher n] at hle
  exact not_lt_of_ge hle hε

/-- Biased constant-`1` random-bit distribution over `ZMod q`. -/
noncomputable def randBitConstOneGame (q : ℕ) (D : ZMod q → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (D (1 : ZMod q))

/-- Deterministic distinguisher testing whether an extracted bit equals `1 : ZMod q`. -/
def randBitConstBitDistinguisher (q : ℕ) (b : ZMod q) : ProbComp Bool :=
  pure (decide (b = 1))

/-- For any prime `q` (`q ≠ 1`), `randBitConstBitDistinguisher q` distinguishes constant `1` from
`randBitOfSquareIdealGame q` with exact advantage `1 / 2`. -/
theorem advantage_randBitConstBitDistinguisher {q : ℕ} [Fact (Nat.Prime q)] (n : ℕ) :
    Game.advantage (randBitConstOneGame q (randBitConstBitDistinguisher q) n)
      (randBitOfSquareIdealGame q (randBitConstBitDistinguisher q) n) = 1 / 2 := by
  have hne : (0 : ZMod q) ≠ 1 := zero_ne_one
  have hreal : randBitConstOneGame q (randBitConstBitDistinguisher q) n = PMF.pure true := by
    simp [randBitConstOneGame, randBitConstBitDistinguisher, ProbComp.eval_pure]
  have hideal :
      randBitOfSquareIdealGame q (randBitConstBitDistinguisher q) n =
        PMF.uniformOfFintype Bool := by
    rw [randBitOfSquareIdealGame, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hid : (fun b : Bool =>
        ProbComp.eval (randBitConstBitDistinguisher q (if b then 1 else 0))) = PMF.pure := by
      funext b
      cases b <;> simp [randBitConstBitDistinguisher, ProbComp.eval_pure, hne]
    rw [hid, PMF.bind_pure]
  rw [hreal, hideal]
  exact advantage_pure_true_uniform_bool

/-- No resource predicate `Within` admitting `randBitConstBitDistinguisher q` can certify
`Game.IndistinguishableWithin` below `1 / 2` for a biased constant `1` bit. -/
theorem not_randBitConstBit_indistinguishableWithin {q : ℕ} [Fact (Nat.Prime q)]
    {Resource : Type*} {Within : ℕ → Resource → (ZMod q → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hD : Within n r (randBitConstBitDistinguisher q)) (hε : ε n r < 1 / 2) :
    ¬ Game.IndistinguishableWithin (randBitConstOneGame q) (randBitOfSquareIdealGame q)
      Within ε := by
  intro hsec
  have hle := hsec n r (randBitConstBitDistinguisher q) hD
  rw [advantage_randBitConstBitDistinguisher n] at hle
  exact not_lt_of_ge hle hε

/-! ### SPDZ `AuthShare` integrity (`randBitAuthShare`) and MAC forgery -/

/-- Bad-MAC/secret game returning `true` if `randBitAuthShare c sr` either violates
`AuthShare.Valid alpha` or recovers a secret differing from `randBitOfSquare q c u` when
`sr.Valid alpha` and `sr.secret = u`. -/
noncomputable def randBitAuthShareBadGame (q m : ℕ) (alpha c u : ZMod q)
    (sr : AuthShare q m) (_A : Unit) (_n : ℕ) : Game :=
  open Classical in
  PMF.pure (decide ¬ ((randBitAuthShare c sr).Valid alpha ∧
    (randBitAuthShare c sr).secret = randBitOfSquare q c u))

/-- Under honest `sr.Valid alpha` and `sr.secret = u`, `randBitAuthShare c sr` fails validity or
`randBitOfSquare` recovery with probability `0`. -/
theorem succWithin_randBitAuthShareBadGame {q m : ℕ} [NeZero m] {alpha c u : ZMod q}
    {sr : AuthShare q m} (hvalid : sr.Valid alpha) (hsr : sr.secret = u)
    {Resource : Type*} (Within : ℕ → Resource → Unit → Prop) :
    Game.SuccWithin (randBitAuthShareBadGame q m alpha c u sr) Within (fun _ _ => 0) := by
  intro _ _ _ _
  have hok : (randBitAuthShare c sr).Valid alpha ∧
      (randBitAuthShare c sr).secret = randBitOfSquare q c u := by
    refine ⟨Valid.randBitAuthShare c hvalid, ?_⟩
    rw [secret_randBitAuthShare_eq c sr, hsr]
  simp [randBitAuthShareBadGame, hok, Game.succProbability]

/-- SPDZ MAC-forgery game under hidden uniform `alpha ← uniform (ZMod q)`: party `i` picks
`(δ_x, δ_t)` attempting `δ_x ≠ 0 ∧ alpha * δ_x = δ_t` (valid MAC forgery on shifted secret). -/
noncomputable def spdzMacForgeGame (q : ℕ) [NeZero q] (F : Unit → ProbComp (ZMod q × ZMod q))
    (_n : ℕ) : Game :=
  ProbComp.eval do
    let alpha ← ProbComp.uniform (ZMod q)
    let (dx, dt) ← F ()
    return decide (dx ≠ 0 ∧ alpha * dx = dt)

/-- Every adversary satisfies `Game.SuccWithin (spdzMacForgeGame q) Within (fun _ _ => q⁻¹)` over
any prime field `ZMod q`. -/
theorem succWithin_spdzMacForgeGame {q : ℕ} [Fact (Nat.Prime q)]
    {Resource : Type*} (Within : ℕ → Resource → (Unit → ProbComp (ZMod q × ZMod q)) → Prop) :
    Game.SuccWithin (spdzMacForgeGame q) Within (fun _ _ => (q : ℝ≥0)⁻¹) := by
  intro n _ F _
  have hle : (spdzMacForgeGame q F n true) ≤ (q : ℝ≥0∞)⁻¹ := by
    rw [spdzMacForgeGame]
    simp_rw [ProbComp.eval_bind]
    rw [PMF.bind_comm, PMF.bind_apply, tsum_fintype]
    calc
      ∑ p : ZMod q × ZMod q, (ProbComp.eval (F ())) p *
          ((ProbComp.eval (ProbComp.uniform (ZMod q))).bind
            fun alpha => ProbComp.eval (pure (decide (p.1 ≠ 0 ∧ alpha * p.1 = p.2)))) true
        ≤ ∑ p : ZMod q × ZMod q, (ProbComp.eval (F ())) p * (q : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_le_sum fun ⟨dx, dt⟩ _ => ?_
          gcongr
          rw [PMF.bind_apply, tsum_fintype]
          by_cases hdx : dx = 0
          · simp [hdx]
          · have huniq : ∀ alpha : ZMod q,
                (alpha * dx = dt) ↔ alpha = dt * dx⁻¹ := fun alpha => by
              constructor
              · intro h; rw [← h, mul_assoc, mul_inv_cancel₀ hdx, mul_one]
              · intro h; rw [h, mul_assoc, inv_mul_cancel₀ hdx, mul_one]
            simp only [ProbComp.eval_uniform, ProbComp.eval_pure, PMF.uniformOfFintype_apply,
              PMF.pure_apply, ZMod.card, hdx, ne_eq, not_false_eq_true, true_and]
            refine le_of_eq ?_
            refine (Finset.sum_eq_single (dt * dx⁻¹) (fun alpha _ ha => ?_) (fun hmem =>
              absurd (Finset.mem_univ _) hmem)).trans ?_
            · simp [huniq alpha, ha]
            · simp [huniq (dt * dx⁻¹)]
      _ = (q : ℝ≥0∞)⁻¹ := by
        have htot : (∑ p : ZMod q × ZMod q, (ProbComp.eval (F ())) p) = 1 := by
          simpa [tsum_fintype] using (ProbComp.eval (F ())).tsum_coe
        rw [← Finset.sum_mul, htot, one_mul]
  have htop : (q : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [NeZero.ne q]
  have hnn : Game.succProbability (spdzMacForgeGame q F n) ≤ ((q : ℝ≥0∞)⁻¹).toNNReal :=
    ENNReal.toNNReal_mono htop hle
  simpa [ENNReal.toNNReal_inv] using hnn

/-- Deterministic constant-offset MAC forger `(dx, dt)` against unknown `alpha`. -/
def constMacForger (q : ℕ) (dx dt : ZMod q) (_ : Unit) : ProbComp (ZMod q × ZMod q) :=
  pure (dx, dt)

/-- `constMacForger q 1 0` succeeds with probability `(q : ℝ≥0)⁻¹`, matching
`succWithin_spdzMacForgeGame` tightly. -/
theorem succProbability_spdzMacForge_const {q : ℕ} [Fact (Nat.Prime q)] (n : ℕ) :
    Game.succProbability (spdzMacForgeGame q (constMacForger q 1 0) n) = (q : ℝ≥0)⁻¹ := by
  have hne : (1 : ZMod q) ≠ 0 := one_ne_zero
  rw [Game.succProbability, spdzMacForgeGame, ProbComp.eval_bind, PMF.bind_apply, tsum_fintype]
  have hsum :
      (∑ alpha : ZMod q, (ProbComp.eval (ProbComp.uniform (ZMod q))) alpha *
          (ProbComp.eval (do
            let p ← constMacForger q 1 0 ()
            pure (decide (p.1 ≠ 0 ∧ alpha * p.1 = p.2)))) true) =
        (q : ℝ≥0∞)⁻¹ := by
    simp only [constMacForger, pure_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.uniformOfFintype_apply, PMF.pure_apply, ZMod.card, hne, ne_eq, not_false_eq_true,
      mul_one, true_and]
    refine (Finset.sum_eq_single 0 (fun alpha _ ha => by simp [ha])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    simp
  rw [hsum]
  simp [ENNReal.toNNReal_inv]

/-- No resource predicate `Within` admitting `constMacForger q 1 0` can certify `Game.SuccWithin`
below `(q : ℝ≥0)⁻¹` for `spdzMacForgeGame q`. -/
theorem not_spdzMacForge_succWithin_lt {q : ℕ} [Fact (Nat.Prime q)]
    {Resource : Type*} {Within : ℕ → Resource → (Unit → ProbComp (ZMod q × ZMod q)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hF : Within n r (constMacForger q 1 0)) (hε : ε n r < (q : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (spdzMacForgeGame q) Within ε := by
  intro hsec
  have hle := hsec n r (constMacForger q 1 0) hF
  rw [succProbability_spdzMacForge_const n] at hle
  exact not_lt_of_ge hle hε

/-- Leaked-`alpha` SPDZ MAC forgery game on an honest authenticated share family
`sr : ZMod q → AuthShare q m`: adversary `F` receives `alpha` and outputs tampering `(dx, dt)`
for party `i`, succeeding iff `((sr alpha).tamperParty i dx dt).Valid alpha ∧ dx ≠ 0`. -/
noncomputable def spdzLeakedAlphaForgeGame {q m : ℕ} [NeZero q]
    (sr : ZMod q → AuthShare q m) (i : Fin m)
    (F : ZMod q → ProbComp (ZMod q × ZMod q)) (_n : ℕ) : Game :=
  open Classical in
  ProbComp.eval do
    let alpha ← ProbComp.uniform (ZMod q)
    let (dx, dt) ← F alpha
    return decide (((sr alpha).tamperParty i dx dt).Valid alpha ∧ dx ≠ 0)

/-- Deterministic leaked-key MAC forger returning `(1, alpha)` so `sr.tamperParty i 1 alpha`
remains `Valid alpha` while shifting the secret by `1`. -/
def knownAlphaMacForger (q : ℕ) (alpha : ZMod q) : ProbComp (ZMod q × ZMod q) :=
  pure (1, alpha)

/-- Against any valid authenticated share family `hsr : ∀ alpha, (sr alpha).Valid alpha`,
`knownAlphaMacForger q` succeeds in `spdzLeakedAlphaForgeGame sr i` with probability `1`. -/
theorem succProbability_spdzLeakedAlphaForge {q m : ℕ} [Fact (Nat.Prime q)]
    (sr : ZMod q → AuthShare q m) (hsr : ∀ alpha, (sr alpha).Valid alpha) (i : Fin m) (n : ℕ) :
    Game.succProbability (spdzLeakedAlphaForgeGame sr i (knownAlphaMacForger q) n) =
      1 := by
  have hne : (1 : ZMod q) ≠ 0 := one_ne_zero
  have htrue : spdzLeakedAlphaForgeGame sr i (knownAlphaMacForger q) n = PMF.pure true := by
    rw [spdzLeakedAlphaForgeGame, ProbComp.eval_bind]
    have heq : (ProbComp.eval (ProbComp.uniform (ZMod q))).bind (fun alpha =>
        ProbComp.eval (do
          let (dx, dt) ← knownAlphaMacForger q alpha
          pure (decide (((sr alpha).tamperParty i dx dt).Valid alpha ∧ dx ≠ 0)))) =
        (ProbComp.eval (ProbComp.uniform (ZMod q))).bind (fun _ => PMF.pure true) := by
      refine PMF.bind_congr_on_support _ _ _ fun alpha _ => ?_
      have hvalid : ((sr alpha).tamperParty i 1 alpha).Valid alpha :=
        (AuthShare.valid_tamperParty_iff (hsr alpha) i 1 alpha).mpr (mul_one alpha)
      simp [knownAlphaMacForger, hvalid, hne]
    rw [heq, PMF.bind_const]
  rw [htrue]
  simp [Game.succProbability, PMF.pure_apply]

/-- No resource predicate `Within` admitting `knownAlphaMacForger q` can certify `Game.SuccWithin`
below `1` once `alpha` is leaked. -/
theorem not_spdzLeakedAlphaForge_succWithin {q m : ℕ} [Fact (Nat.Prime q)]
    (sr : ZMod q → AuthShare q m) (hsr : ∀ alpha, (sr alpha).Valid alpha) (i : Fin m)
    {Resource : Type*} {Within : ℕ → Resource → (ZMod q → ProbComp (ZMod q × ZMod q)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hF : Within n r (knownAlphaMacForger q)) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (spdzLeakedAlphaForgeGame sr i) Within ε := by
  intro hsec
  have hle := hsec n r (knownAlphaMacForger q) hF
  rw [succProbability_spdzLeakedAlphaForge sr hsr i n] at hle
  exact not_lt_of_ge hle hε

end Cslib.Crypto.Protocols.MPC
