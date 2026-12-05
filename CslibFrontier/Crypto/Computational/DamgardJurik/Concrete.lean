/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CompositeResiduosity.Finite
public import CslibFrontier.Crypto.Computational.DamgardJurik
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete security reductions and attacks for Damgård–Jurik encryption

This module equips fixed-modulus Damgård–Jurik encryption
(`CslibFrontier/Crypto/Computational/DamgardJurik.lean`, Damgård and Jurik, PKC 2001) with
game-level `Game.IndistinguishableWithin` reductions and concrete non-vacuity attacks:

* **Generalized `s`-DCR to IND-CPA reduction**: `djCpaToSDcr` reduces Damgård–Jurik IND-CPA
  over `ZMod (n k ^ s k)` (`djCpaGame`) to the `n k ^ s k`-th composite residuosity problem modulo
  `n k ^ (s k + 1)` (`sDcrRealGame` vs. `sDcrRandomGame`), leading to the step helper
  `djCpa_indistinguishableWithin_of_reduction_le` (`adv ≤ 2 * ε` for arbitrary `{Resource}`).
* **Paillier `s = 1` bridge**: at `s k = 1`, `sDcrRealGame` and `sDcrRandomGame` match
  `dcrRealExperiment` and `dcrRandomExperiment` from
  `CslibFrontier/Crypto/Computational/CompositeResiduosity/Finite.lean`
  (`djCpa_one_indistinguishableWithin_of_dcr_reduction_le`).
* **Totient-trapdoor `s`-DCR break**: given a trapdoor `d k` satisfying `n.totient ∣ d` and
  `Nat.Coprime d n`, `totientSDcrDistinguisher` achieves concrete distinguishing advantage at least
  `1 - (n k ^ s k : ℝ≥0)⁻¹` (`one_sub_inv_le_advantage_sDcr_totient`), showing that `s`-DCR cannot
  be proved unconditionally without hiding the totient.
* **1-query IND-CCA2 (post-challenge decryption query) malleability break**:
  `djMalleabilityAdversary` multiplies the challenge by `enc 1 1` and queries the decryption
  oracle once (`DjCcaQueryWithin`), breaking `djCcaGame` with exact advantage `1`
  (`not_djCca_indistinguishableWithin`).

## Scope and honest security caveats

* The CPA bounds are game-level `Game.IndistinguishableWithin` reduction steps over caller-supplied
  `Within` / `SrcWithin` resource predicates and explicit admissibility transport `hwithin`; they
  do not prove uniform machine-time bounds or `IsPPT` certificates (`#5285`, `#11120`).
* Moduli `(n k, s k, d k)` are deterministic parameter sequences indexed by the security parameter
  `k : ℕ`, matching the fixed-modulus interface of `DamgardJurik.lean`.

## Main definitions

* `Cslib.Crypto.DamgardJurik.DjCpaChoice`: challenge plaintext pair and saved adversary state.
* `Cslib.Crypto.DamgardJurik.DjCpaAdversary`: two-stage Damgård–Jurik CPA adversary.
* `Cslib.Crypto.DamgardJurik.djEncProb`: probabilistic Damgård–Jurik encryption drawing uniform
  randomness in `(ZMod (n ^ (s + 1)))ˣ`.
* `Cslib.Crypto.DamgardJurik.djCpaGame`: concrete Damgård–Jurik IND-CPA game.
* `Cslib.Crypto.DamgardJurik.sDcrRealGame`, `Cslib.Crypto.DamgardJurik.sDcrRandomGame`:
  generalized `s`-DCR real and random games modulo `n k ^ (s k + 1)`.
* `Cslib.Crypto.DamgardJurik.djCpaToSDcr`: CPA-to-`s`-DCR distinguisher reduction.
* `Cslib.Crypto.DamgardJurik.totientSDcrDistinguisher`: trapdoor `s`-DCR distinguisher testing
  `y ^ d k = 1`.
* `Cslib.Crypto.DamgardJurik.DjDecOracleSpec`, `Cslib.Crypto.DamgardJurik.DjCcaAdversary`,
  `Cslib.Crypto.DamgardJurik.DjCcaQueryWithin`, `Cslib.Crypto.DamgardJurik.djDecOracle`,
  `Cslib.Crypto.DamgardJurik.djCcaGame`, `Cslib.Crypto.DamgardJurik.djMalleabilityAdversary`:
  concrete IND-CCA2 oracle game, query-budget predicate, and 1-query malleability adversary.

## Main results

* `Cslib.Crypto.DamgardJurik.eval_sDcrRealGame_djCpaToSDcr`: real `s`-DCR world of `djCpaToSDcr`
  equals `djCpaGame`.
* `Cslib.Crypto.DamgardJurik.eval_sDcrRandomGame_djCpaToSDcr`: random `s`-DCR world of
  `djCpaToSDcr` is independent of the challenge bit.
* `Cslib.Crypto.DamgardJurik.djCpa_indistinguishableWithin_of_reduction_le`: conditional concrete
  reduction step helper from `s`-DCR to Damgård–Jurik IND-CPA.
* `Cslib.Crypto.DamgardJurik.eval_sDcrRealGame_one`,
  `Cslib.Crypto.DamgardJurik.eval_sDcrRandomGame_one`: `s = 1` equality with
  `dcrRealExperiment` and `dcrRandomExperiment`.
* `Cslib.Crypto.DamgardJurik.djCpa_one_indistinguishableWithin_of_dcr_reduction_le`: conditional
  concrete reduction step helper for `s = 1` from `dcrRealExperiment`/`dcrRandomExperiment`.
* `Cslib.Crypto.DamgardJurik.one_sub_inv_le_advantage_sDcr_totient`: concrete
  `1 - (n k ^ s k : ℝ≥0)⁻¹` `s`-DCR advantage lower bound for `totientSDcrDistinguisher`.
* `Cslib.Crypto.DamgardJurik.djMalleabilityAdversary_guess_isQueryBounded`: `1`-query bound for
  `djMalleabilityAdversary`.
* `Cslib.Crypto.DamgardJurik.advantage_djCca_malleability_eq_one`,
  `Cslib.Crypto.DamgardJurik.not_djCca_indistinguishableWithin`: unconditional `1`-query IND-CCA2
  (post-challenge decryption query) malleability break with advantage `1`.

## References

* I. Damgård and M. Jurik, *A Generalisation, a Simplification and Some Applications of Paillier's
  Probabilistic Public-Key System*, PKC 2001.
-/

@[expose] public section

namespace Cslib.Crypto.DamgardJurik

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Two-stage IND-CPA game and generalized `s`-DCR reduction -/

/-- Challenge plaintext pair `(msg₀, msg₁)` and saved state returned by stage 1 of a Damgård–Jurik
IND-CPA or IND-CCA adversary. -/
structure DjCpaChoice (n s : ℕ → ℕ) (State : Type) (k : ℕ) : Type where
  /-- Left plaintext in `ZMod (n k ^ s k)`. -/
  msg₀ : ZMod (n k ^ s k)
  /-- Right plaintext in `ZMod (n k ^ s k)`. -/
  msg₁ : ZMod (n k ^ s k)
  /-- State passed from `choose` to `guess`. -/
  state : State

/-- Two-stage IND-CPA adversary against Damgård–Jurik encryption for parameter families `(n, s)`. -/
structure DjCpaAdversary (n s : ℕ → ℕ) (State : Type) : Type where
  /-- Stage 1 selects challenge plaintexts and outputs a saved state. -/
  choose : (k : ℕ) → ProbComp (DjCpaChoice n s State k)
  /-- Stage 2 receives the saved state and challenge ciphertext and guesses the challenge bit. -/
  guess : (k : ℕ) → State → ZMod (n k ^ (s k + 1)) → ProbComp Bool

/-- Probabilistic Damgård–Jurik encryption drawing uniform randomness in `(ZMod (n ^ (s + 1)))ˣ`. -/
noncomputable def djEncProb (n s : ℕ) [NeZero n] (m : ZMod (n ^ s)) :
    ProbComp (ZMod (n ^ (s + 1))) :=
  haveI : NeZero (n ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  do
    let r ← ProbComp.uniform (ZMod (n ^ (s + 1)))ˣ
    return enc m r

/-- Concrete Damgård–Jurik IND-CPA game with fixed challenge bit `b : Bool`. -/
noncomputable def djCpaGame (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (b : Bool) (adv : DjCpaAdversary n s State) (k : ℕ) : Game :=
  ProbComp.eval do
    let choice ← adv.choose k
    let c ← djEncProb (n k) (s k) (bif b then choice.msg₁ else choice.msg₀)
    adv.guess k choice.state c

/-- Generalized `s`-DCR real game at parameter `k`: gives the distinguisher `r ^ (n k ^ s k)` for a
uniform `r : (ZMod (n k ^ (s k + 1)))ˣ`. -/
noncomputable def sDcrRealGame (n s : ℕ → ℕ) [∀ k, NeZero (n k)]
    (dist : (k : ℕ) → (ZMod (n k ^ (s k + 1)))ˣ → ProbComp Bool) (k : ℕ) : Game :=
  haveI : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  ProbComp.eval do
    let r ← ProbComp.uniform (ZMod (n k ^ (s k + 1)))ˣ
    dist k (r ^ (n k ^ s k))

/-- Generalized `s`-DCR random game at parameter `k`: gives the distinguisher a uniform unit
`y : (ZMod (n k ^ (s k + 1)))ˣ`. -/
noncomputable def sDcrRandomGame (n s : ℕ → ℕ) [∀ k, NeZero (n k)]
    (dist : (k : ℕ) → (ZMod (n k ^ (s k + 1)))ˣ → ProbComp Bool) (k : ℕ) : Game :=
  haveI : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  ProbComp.eval do
    let y ← ProbComp.uniform (ZMod (n k ^ (s k + 1)))ˣ
    dist k y

/-- Reduction mapping a Damgård–Jurik IND-CPA adversary `adv` and challenge bit `b` to an
`s`-DCR distinguisher modulo `n k ^ (s k + 1)`. -/
noncomputable def djCpaToSDcr (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (b : Bool) (adv : DjCpaAdversary n s State) (k : ℕ)
    (y : (ZMod (n k ^ (s k + 1)))ˣ) : ProbComp Bool := do
  let choice ← adv.choose k
  let m := bif b then choice.msg₁ else choice.msg₀
  let c : ZMod (n k ^ (s k + 1)) :=
    ((oneAddPowHom (n k) (s k) (.ofAdd m) * y : (ZMod (n k ^ (s k + 1)))ˣ) :
      ZMod (n k ^ (s k + 1)))
  adv.guess k choice.state c

private theorem val_oneAddPowHom_mul_pow {n s : ℕ} [NeZero n] (m : ZMod (n ^ s))
    (r : (ZMod (n ^ (s + 1)))ˣ) :
    ((oneAddPowHom n s (.ofAdd m) * r ^ (n ^ s) : (ZMod (n ^ (s + 1)))ˣ) : ZMod (n ^ (s + 1))) =
      enc m r := by
  rw [Units.val_mul, Units.val_pow_eq_pow_val, coe_oneAddPowHom, toAdd_ofAdd]
  rfl

/-- In the real `s`-DCR game, `djCpaToSDcr n s b adv` has the exact law of `djCpaGame n s b adv`. -/
theorem eval_sDcrRealGame_djCpaToSDcr (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (b : Bool) (adv : DjCpaAdversary n s State) (k : ℕ) :
    sDcrRealGame n s (djCpaToSDcr n s b adv) k = djCpaGame n s b adv k := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  simp only [sDcrRealGame, djCpaGame, djEncProb, djCpaToSDcr, ProbComp.eval_bind,
    ProbComp.eval_uniform, bind_assoc, pure_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  refine congrArg _ (funext fun r => ?_)
  rw [val_oneAddPowHom_mul_pow]

/-- In the random `s`-DCR game, `djCpaToSDcr n s b adv` is independent of the challenge bit `b`. -/
theorem eval_sDcrRandomGame_djCpaToSDcr (n s : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (adv : DjCpaAdversary n s State) (k : ℕ) :
    sDcrRandomGame n s (djCpaToSDcr n s false adv) k =
      sDcrRandomGame n s (djCpaToSDcr n s true adv) k := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  have uniform_eq : ∀ b : Bool,
      sDcrRandomGame n s (djCpaToSDcr n s b adv) k =
        (ProbComp.eval (adv.choose k)).bind fun choice =>
          (PMF.uniformOfFintype (ZMod (n k ^ (s k + 1)))ˣ).bind fun u =>
            ProbComp.eval (adv.guess k choice.state (u : ZMod (n k ^ (s k + 1)))) := by
    intro b
    simp only [sDcrRandomGame, djCpaToSDcr, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun choice => ?_)
    relabel_uniform
      (Equiv.mulLeft (oneAddPowHom (n k) (s k)
        (.ofAdd (bif b then choice.msg₁ else choice.msg₀))))
      with u
  rw [uniform_eq false, uniform_eq true]

/-- Conditional concrete reduction step helper (see `#5285`, `#11120`): transfers concrete
`s`-DCR `Game.IndistinguishableWithin` security to Damgård–Jurik IND-CPA with factor `2` loss over
caller-supplied predicates `Within` and `SrcWithin`. Does not construct uniform machine-time bounds
or `IsPPT` certificates for `djCpaToSDcr`. -/
theorem djCpa_indistinguishableWithin_of_reduction_le
    {State : Type} {Resource SrcResource : Type*} {n s : ℕ → ℕ} [∀ k, NeZero (n k)]
    {Within : ℕ → Resource → DjCpaAdversary n s State → Prop}
    {SrcWithin : ℕ → SrcResource → ((k : ℕ) → (ZMod (n k ^ (s k + 1)))ˣ → ProbComp Bool) → Prop}
    {ε : ℕ → SrcResource → ℝ≥0}
    (hsDcr : Game.IndistinguishableWithin (sDcrRealGame n s) (sDcrRandomGame n s) SrcWithin ε)
    (mapRes : ℕ → Resource → SrcResource)
    (hwithin : ∀ k r adv b, Within k r adv →
      SrcWithin k (mapRes k r) (djCpaToSDcr n s b adv)) :
    Game.IndistinguishableWithin (djCpaGame n s false) (djCpaGame n s true) Within
      (fun k r => 2 * ε k (mapRes k r)) := by
  intro k r adv hw
  have h0 := hsDcr k (mapRes k r) (djCpaToSDcr n s false adv) (hwithin k r adv false hw)
  have h1 := hsDcr k (mapRes k r) (djCpaToSDcr n s true adv) (hwithin k r adv true hw)
  rw [eval_sDcrRealGame_djCpaToSDcr] at h0 h1
  have htri :
      Game.advantage (djCpaGame n s false adv k) (djCpaGame n s true adv k) ≤
        Game.advantage (djCpaGame n s false adv k)
          (sDcrRandomGame n s (djCpaToSDcr n s false adv) k) +
        Game.advantage (djCpaGame n s true adv k)
          (sDcrRandomGame n s (djCpaToSDcr n s true adv) k) := by
    refine (Game.advantage_triangle _
      (sDcrRandomGame n s (djCpaToSDcr n s false adv) k) _).trans ?_
    rw [eval_sDcrRandomGame_djCpaToSDcr, Game.advantage_comm (sDcrRandomGame n s _ k)]
  exact htri.trans ((add_le_add h0 h1).trans_eq (two_mul _).symm)

/-! ### `s = 1` bridge to `CompositeResiduosity.Finite` -/

/-- At `s = fun _ => 1`, `sDcrRealGame` evaluates `dcrRealExperiment` from
`CompositeResiduosity.Finite`. -/
theorem eval_sDcrRealGame_one (n : ℕ → ℕ) [∀ k, NeZero (n k)]
    (dist : (k : ℕ) → (ZMod (n k ^ (1 + 1)))ˣ → ProbComp Bool) (k : ℕ) :
    sDcrRealGame n (fun _ => 1) dist k =
      ProbComp.eval (dcrRealExperiment (n k) (dist k)) := by
  have : NeZero (n k ^ 2) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  simp only [sDcrRealGame, dcrRealExperiment, pow_one, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- At `s = fun _ => 1`, `sDcrRandomGame` evaluates `dcrRandomExperiment` from
`CompositeResiduosity.Finite`. -/
theorem eval_sDcrRandomGame_one (n : ℕ → ℕ) [∀ k, NeZero (n k)]
    (dist : (k : ℕ) → (ZMod (n k ^ (1 + 1)))ˣ → ProbComp Bool) (k : ℕ) :
    sDcrRandomGame n (fun _ => 1) dist k =
      ProbComp.eval (dcrRandomExperiment (n k) (dist k)) := by
  have : NeZero (n k ^ 2) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  simp only [sDcrRandomGame, dcrRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]

/-- Conditional concrete reduction step helper (see `#5285`, `#11120`): specializes
`djCpa_indistinguishableWithin_of_reduction_le` to `s = 1` against `dcrRealExperiment` and
`dcrRandomExperiment` from `CompositeResiduosity.Finite`. -/
theorem djCpa_one_indistinguishableWithin_of_dcr_reduction_le
    {State : Type} {Resource SrcResource : Type*} {n : ℕ → ℕ} [∀ k, NeZero (n k)]
    {Within : ℕ → Resource → DjCpaAdversary n (fun _ => 1) State → Prop}
    {SrcWithin : ℕ → SrcResource → ((k : ℕ) → (ZMod (n k ^ 2))ˣ → ProbComp Bool) → Prop}
    {ε : ℕ → SrcResource → ℝ≥0}
    (hdcr : Game.IndistinguishableWithin
      (fun dist k => ProbComp.eval (dcrRealExperiment (n k) (dist k)))
      (fun dist k => ProbComp.eval (dcrRandomExperiment (n k) (dist k))) SrcWithin ε)
    (mapRes : ℕ → Resource → SrcResource)
    (hwithin : ∀ k r adv b, Within k r adv →
      SrcWithin k (mapRes k r) (djCpaToSDcr n (fun _ => 1) b adv)) :
    Game.IndistinguishableWithin (djCpaGame n (fun _ => 1) false)
      (djCpaGame n (fun _ => 1) true) Within (fun k r => 2 * ε k (mapRes k r)) := by
  refine djCpa_indistinguishableWithin_of_reduction_le (n := n) (s := fun _ => 1) ?_
    mapRes hwithin
  intro k r dist hw
  change Game.advantage
      (sDcrRealGame n (fun _ => 1) dist k)
      (sDcrRandomGame n (fun _ => 1) dist k) ≤ ε k r
  rw [eval_sDcrRealGame_one, eval_sDcrRandomGame_one]
  exact hdcr k r dist hw

/-! ### Unconditional totient-trapdoor `s`-DCR distinguisher -/

/-- Trapdoor distinguisher for generalized `s`-DCR: given exponent `d k`, returns
`decide (y ^ d k = 1)`. -/
def totientSDcrDistinguisher (n s d : ℕ → ℕ) (k : ℕ)
    (y : (ZMod (n k ^ (s k + 1)))ˣ) : ProbComp Bool :=
  pure (decide (y ^ d k = 1))

private theorem totient_pow_resid_eq_one {n s d : ℕ} [NeZero n] (hd : n.totient ∣ d)
    (r : (ZMod (n ^ (s + 1)))ˣ) :
    (r ^ (n ^ s)) ^ d = 1 := by
  obtain ⟨t, rfl⟩ := hd
  ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rw [pow_mul, pow_pow_totient_eq_one n r, one_pow]

private theorem card_pow_eq_one_mul_le {n s d : ℕ} [NeZero n] (hn : 1 < n) (hs : s < n.minFac)
    (hdn : d.Coprime n) :
    n ^ s * Fintype.card { y : (ZMod (n ^ (s + 1)))ˣ // y ^ d = 1 } ≤
      Fintype.card (ZMod (n ^ (s + 1)))ˣ := by
  have : NeZero (n ^ s) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  have : NeZero (n ^ (s + 1)) := ⟨pow_ne_zero _ (NeZero.ne n)⟩
  let f : Multiplicative (ZMod (n ^ s)) × { y : (ZMod (n ^ (s + 1)))ˣ // y ^ d = 1 } →
      (ZMod (n ^ (s + 1)))ˣ :=
    fun ⟨a, ⟨y, _⟩⟩ => oneAddPowHom n s a * y
  have hf : Function.Injective f := by
    rintro ⟨a₁, ⟨y₁, hy₁⟩⟩ ⟨a₂, ⟨y₂, hy₂⟩⟩ heq
    have hpow : (oneAddPowHom n s a₁ * y₁) ^ d = (oneAddPowHom n s a₂ * y₂) ^ d :=
      congrArg (· ^ d) heq
    rw [mul_pow, mul_pow, hy₁, hy₂, mul_one, mul_one, ← map_pow, ← map_pow] at hpow
    have ha_pow : a₁ ^ d = a₂ ^ d := oneAddPowHom_injective hn hs hpow
    have hmul : (d : ZMod (n ^ s)) * Multiplicative.toAdd a₁ =
        (d : ZMod (n ^ s)) * Multiplicative.toAdd a₂ := by
      have hadd := congrArg Multiplicative.toAdd ha_pow
      simpa only [toAdd_pow, nsmul_eq_mul] using hadd
    have hu : IsUnit (d : ZMod (n ^ s)) :=
      (ZMod.isUnit_iff_coprime d (n ^ s)).mpr (hdn.pow_right s)
    have ha : a₁ = a₂ := Equiv.injective Multiplicative.toAdd (hu.mul_left_cancel hmul)
    subst ha
    exact congrArg (a₁, ·) (Subtype.ext (mul_left_cancel heq))
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, ZMod.card] at hcard
  exact hcard

private theorem sDcrRealGame_totient_eq_pure_true (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {k : ℕ}
    (hd : (n k).totient ∣ d k) :
    sDcrRealGame n s (totientSDcrDistinguisher n s d) k = PMF.pure true := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  have hconst : (fun r : (ZMod (n k ^ (s k + 1)))ˣ =>
      ProbComp.eval (totientSDcrDistinguisher n s d k (r ^ (n k ^ s k)))) =
      fun _ => PMF.pure true := by
    funext r
    simp only [totientSDcrDistinguisher, ProbComp.eval_pure, totient_pow_resid_eq_one hd,
      decide_true]
  simp only [sDcrRealGame, ProbComp.eval_bind, ProbComp.eval_uniform, hconst, PMF.bind_const]

/-- **Unconditional totient-trapdoor `s`-DCR attack:** if `d k` is a multiple of `(n k).totient`
coprime to `n k` with `1 < n k` and `s k < (n k).minFac`, then `totientSDcrDistinguisher` achieves
`s`-DCR distinguishing advantage at least `1 - (n k ^ s k : ℝ≥0)⁻¹`. -/
theorem one_sub_inv_le_advantage_sDcr_totient (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {k : ℕ}
    (hn : 1 < n k) (hs : s k < (n k).minFac) (hd : (n k).totient ∣ d k)
    (hdn : (d k).Coprime (n k)) :
    (1 : ℝ≥0) - (n k ^ s k : ℝ≥0)⁻¹ ≤
      Game.advantage (sDcrRealGame n s (totientSDcrDistinguisher n s d) k)
        (sDcrRandomGame n s (totientSDcrDistinguisher n s d) k) := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  rw [sDcrRealGame_totient_eq_pure_true n s d hd, Game.advantage_pure_true_left,
    Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  have hsucc : (Game.succProbability
      (sDcrRandomGame n s (totientSDcrDistinguisher n s d) k) : ℝ) =
      (Fintype.card { y : (ZMod (n k ^ (s k + 1)))ˣ // y ^ d k = 1 } : ℝ) /
        (Fintype.card (ZMod (n k ^ (s k + 1)))ˣ : ℝ) := by
    simp only [Game.coe_succProbability, sDcrRandomGame, totientSDcrDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_apply,
      PMF.uniformOfFintype_apply, PMF.pure_apply]
    rw [tsum_fintype, ← Finset.mul_sum]
    simp only [eq_comm (a := true), decide_eq_true_eq, Finset.sum_boole, Fintype.card_subtype,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  rw [← NNReal.coe_le_coe, hsucc, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast,
    inv_eq_one_div]
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod (n k ^ (s k + 1)))ˣ : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := (ZMod (n k ^ (s k + 1)))ˣ)
  have hns_pos : (0 : ℝ) < (n k ^ s k : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero (s k) (NeZero.ne (n k)))
  rw [div_le_div_iff₀ hcard_pos hns_pos, one_mul]
  exact_mod_cast (mul_comm _ _).trans_le (card_pow_eq_one_mul_le hn hs hdn)

/-! ### Unconditional `1`-query IND-CCA2 homomorphic malleability attack -/

/-- Decryption oracle interface for Damgård–Jurik IND-CCA2: takes a ciphertext in
`ZMod (n ^ (s + 1))` and returns `Option (ZMod (n ^ s))` (`none` when forbidden). -/
abbrev DjDecOracleSpec (n s : ℕ) : ZMod (n ^ (s + 1)) → Type :=
  fun _ => Option (ZMod (n ^ s))

/-- Two-stage adaptive IND-CCA2 adversary with access to `DjDecOracleSpec`. -/
structure DjCcaAdversary (n s : ℕ → ℕ) (State : Type) : Type where
  /-- Stage 1 chooses challenge plaintexts and saved state using `DjDecOracleSpec`. -/
  choose : (k : ℕ) → ProbOracleComp (DjDecOracleSpec (n k) (s k)) (DjCpaChoice n s State k)
  /-- Stage 2 outputs a bit guess given state, challenge ciphertext, and `DjDecOracleSpec`. -/
  guess : (k : ℕ) → State → ZMod (n k ^ (s k + 1)) →
    ProbOracleComp (DjDecOracleSpec (n k) (s k)) Bool

/-- Query budget predicate for Damgård–Jurik IND-CCA2 adversaries: at parameter `k`, both stages
make at most `q` decryption oracle queries on every execution path. -/
def DjCcaQueryWithin (n s : ℕ → ℕ) {State : Type} (k q : ℕ)
    (adv : DjCcaAdversary n s State) : Prop :=
  (adv.choose k).IsQueryBounded q ∧ ∀ st c, (adv.guess k st c).IsQueryBounded q

/-- Stateful Damgård–Jurik decryption oracle returning `none` if `c` equals the forbidden
`challenge` ciphertext and `some (dec d c)` otherwise. -/
noncomputable def djDecOracle {n s : ℕ} (d : ℕ) (challenge : Option (ZMod (n ^ (s + 1))))
    (c : ZMod (n ^ (s + 1))) (st : Unit) : PMF (Option (ZMod (n ^ s)) × Unit) :=
  PMF.pure (if challenge = some c then none else some (dec (n := n) (s := s) d c), st)

/-- Concrete Damgård–Jurik IND-CCA2 game with fixed challenge bit `b : Bool`. -/
noncomputable def djCcaGame (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {State : Type}
    (b : Bool) (adv : DjCcaAdversary n s State) (k : ℕ) : Game :=
  (ProbOracleComp.runWith (djDecOracle (d k) none) (adv.choose k) ()).bind fun ⟨choice, _⟩ =>
    (ProbComp.eval (djEncProb (n k) (s k) (bif b then choice.msg₁ else choice.msg₀))).bind
      fun cStar =>
        (ProbOracleComp.runWith (djDecOracle (d k) (some cStar))
          (adv.guess k choice.state cStar) ()).map Prod.fst

/-- Canonical `1`-query IND-CCA2 (post-challenge decryption query) malleability adversary for
Damgård–Jurik: chooses plaintexts `0` and `1`, queries the decryption oracle on `cStar * enc 1 1`,
and tests whether it decrypts to `2`. -/
def djMalleabilityAdversary (n s : ℕ → ℕ) : DjCcaAdversary n s Unit where
  choose _ := pure ⟨0, 1, ()⟩
  guess k _ cStar := do
    let m? ← ProbOracleComp.query (spec := DjDecOracleSpec (n k) (s k))
      (cStar * enc (n := n k) (s := s k) 1 1)
    return decide (m? = some (2 : ZMod (n k ^ s k)))

/-- `djMalleabilityAdversary` makes at most `1` decryption query in stage 2 (hence at most `q` for
every `1 ≤ q`). -/
theorem djMalleabilityAdversary_guess_isQueryBounded (n s : ℕ → ℕ) {k q : ℕ} (hq : 1 ≤ q)
    (st : Unit) (c : ZMod (n k ^ (s k + 1))) :
    ((djMalleabilityAdversary n s).guess k st c).IsQueryBounded q :=
  ((ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0).mono hq

private theorem mul_enc_one_ne_self {n s : ℕ} [NeZero n] (hn : 1 < n) (hsPos : 0 < s)
    (m : ZMod (n ^ s)) (r : (ZMod (n ^ (s + 1)))ˣ) :
    enc m r * enc (n := n) (s := s) 1 1 ≠ enc m r := by
  intro heq
  let cUnit : (ZMod (n ^ (s + 1)))ˣ := oneAddPowHom n s (.ofAdd m) * r ^ (n ^ s)
  have hc : (cUnit : ZMod (n ^ (s + 1))) = enc m r := val_oneAddPowHom_mul_pow m r
  have henc1 : enc (n := n) (s := s) 1 1 = 1 + (n : ZMod (n ^ (s + 1))) := by
    have hns : (1 : ZMod (n ^ s)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (one_lt_pow₀ hn (Nat.ne_of_gt hsPos))]
    simp only [enc, hns, pow_one, Units.val_one, one_pow, mul_one]
  rw [← hc, henc1, ← mul_one (cUnit : ZMod (n ^ (s + 1))), mul_assoc, one_mul] at heq
  have hunit : (1 + (n : ZMod (n ^ (s + 1)))) = 1 := cUnit.isUnit.mul_left_cancel heq
  have hzero : (n : ZMod (n ^ (s + 1))) = 0 :=
    add_left_cancel (hunit.trans (add_zero 1).symm)
  have hdvd : n ^ (s + 1) ∣ n := (ZMod.natCast_eq_zero_iff n (n ^ (s + 1))).mp hzero
  have hlt : n < n ^ (s + 1) := lt_self_pow₀ hn (by omega)
  exact absurd (Nat.le_of_dvd (Nat.lt_trans Nat.zero_lt_one hn) hdvd) (not_le_of_gt hlt)

private theorem djCcaGame_malleability_bit (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {k : ℕ}
    (hn : 1 < n k) (hsPos : 0 < s k) (hs : s k < (n k).minFac) (hd : (n k).totient ∣ d k)
    (hdn : (d k).Coprime (n k)) (b : Bool) :
    djCcaGame n s d b (djMalleabilityAdversary n s) k = PMF.pure b := by
  have : NeZero (n k ^ (s k + 1)) := ⟨pow_ne_zero _ (NeZero.ne (n k))⟩
  have hns : 1 < n k ^ s k := one_lt_pow₀ hn (Nat.ne_of_gt hsPos)
  have h12 : ((1 : ZMod (n k ^ s k)) = 2) = False := by
    refine eq_false fun h => ?_
    have : Fact (1 < n k ^ s k) := ⟨hns⟩
    have hz := congrArg (· - 1) h
    rw [sub_self, show (2 : ZMod (n k ^ s k)) - 1 = 1 by ring] at hz
    exact one_ne_zero hz.symm
  have hconst : ∀ m : ZMod (n k ^ s k), ∀ r : (ZMod (n k ^ (s k + 1)))ˣ,
      (ProbOracleComp.runWith (djDecOracle (d k) (some (enc m r)))
        ((djMalleabilityAdversary n s).guess k () (enc m r)) ()).map Prod.fst =
        PMF.pure (decide (m + 1 = (2 : ZMod (n k ^ s k)))) := by
    intro m r
    have hne : (some (enc m r) = some (enc m r * enc (n := n k) (s := s k) 1 1)) = False :=
      eq_false fun h => mul_enc_one_ne_self hn hsPos m r (Option.some.inj h).symm
    simp only [djMalleabilityAdversary, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, djDecOracle, hne, ↓reduceIte, PMF.pure_bind,
      _root_.PMF.pure_map, dec_mul hn hs hd hdn, Option.some.injEq]
  have hchoose : (djMalleabilityAdversary n s).choose k = pure ⟨0, 1, ()⟩ := rfl
  rw [djCcaGame, hchoose]
  simp only [djEncProb, ProbOracleComp.runWith_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  cases b
  · have hfalse : ∀ r, (ProbOracleComp.runWith (djDecOracle (d k) (some (enc 0 r)))
        ((djMalleabilityAdversary n s).guess k () (enc 0 r)) ()).map Prod.fst =
        PMF.pure false := fun r => by
      simpa only [zero_add, h12, decide_false] using hconst 0 r
    simp only [Bool.cond_false, hfalse, PMF.bind_const]
  · have htrue : ∀ r, (ProbOracleComp.runWith (djDecOracle (d k) (some (enc 1 r)))
        ((djMalleabilityAdversary n s).guess k () (enc 1 r)) ()).map Prod.fst =
        PMF.pure true := fun r => by
      simpa only [one_add_one_eq_two, decide_true] using hconst 1 r
    simp only [Bool.cond_true, htrue, PMF.bind_const]

/-- `djMalleabilityAdversary` achieves exact IND-CCA2 advantage `1` against Damgård–Jurik whenever
`1 < n k`, `0 < s k`, `s k < (n k).minFac`, `(n k).totient ∣ d k`, and `(d k).Coprime (n k)`. -/
theorem advantage_djCca_malleability_eq_one (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {k : ℕ}
    (hn : 1 < n k) (hsPos : 0 < s k) (hs : s k < (n k).minFac) (hd : (n k).totient ∣ d k)
    (hdn : (d k).Coprime (n k)) :
    Game.advantage (djCcaGame n s d false (djMalleabilityAdversary n s) k)
      (djCcaGame n s d true (djMalleabilityAdversary n s) k) = 1 := by
  rw [djCcaGame_malleability_bit n s d hn hsPos hs hd hdn false,
    djCcaGame_malleability_bit n s d hn hsPos hs hd hdn true,
    Game.advantage_pure_false_left, Game.succProbability]
  simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **Unconditional `1`-query IND-CCA2 break for Damgård–Jurik:** for any `q ≥ 1` and any
`ε k q < 1`, Damgård–Jurik encryption is not `Game.IndistinguishableWithin`-secure under
`DjCcaQueryWithin n s`. -/
theorem not_djCca_indistinguishableWithin (n s d : ℕ → ℕ) [∀ k, NeZero (n k)] {k q : ℕ}
    {ε : ℕ → ℕ → ℝ≥0} (hn : 1 < n k) (hsPos : 0 < s k) (hs : s k < (n k).minFac)
    (hd : (n k).totient ∣ d k) (hdn : (d k).Coprime (n k)) (hq : 1 ≤ q) (hε : ε k q < 1) :
    ¬ Game.IndistinguishableWithin
      (djCcaGame n s d false (State := Unit))
      (djCcaGame n s d true (State := Unit))
      (DjCcaQueryWithin n s) ε := by
  intro hsec
  have hw : DjCcaQueryWithin n s k q (djMalleabilityAdversary n s) :=
    ⟨(OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le q),
      djMalleabilityAdversary_guess_isQueryBounded n s hq⟩
  have hle := hsec k q (djMalleabilityAdversary n s) hw
  rw [advantage_djCca_malleability_eq_one n s d hn hsPos hs hd hdn] at hle
  exact absurd hle (not_le_of_gt hε)

end Cslib.Crypto.DamgardJurik
