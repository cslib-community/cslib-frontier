/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CollisionResistant.Concrete
public import CslibFrontier.Crypto.Computational.WatersSig.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Finite-control concrete bounds and refutations for Waters (2005) signatures

This module provides finite-control concrete `(t, q, ε)` CDH-to-Waters EUF-CMA reduction bounds,
internal finite-control efficiency witnesses, non-vacuous `< 1` regime criteria, asymptotic
recovery, and concrete attack/sharpness witnesses for Waters (2005) standard-model signatures
(`CslibFrontier/Crypto/Computational/WatersSig/Security.lean`, Waters, EUROCRYPT 2005, §7.1–7.2):

* **Finite-control word-level CDH (`WithinWordCDHControl`):** specializes
  `ControlTime.WithinControlProfile` to `PrimeOrderGroupFamily.cdhWordGame` solvers, recovers
  asymptotic `WordCDH` and `CDH` (`wordCDH_of_controlWithin`, `cdh_of_wordCDHControlWithin`), and
  gives the explicit `0`-query identity-element guesser `cdhZeroGuesser` with `(M : ℝ≥0)⁻¹` lower
  bound and concrete `WithinWordCDHControl` refutation on bounded-order groups.
* **Concrete `watersSignatureScheme` EUF-CMA bounds (`WatersSigControlResources`,
  `WithinWatersSigControl`):** bundles a saved-coin `MultiTapePTM` realization `(machine, cCoins,
  degCoins)` of `adversary` together with a `ControlProfile` `cdhProfile` for the induced
  reduction `watersCDHWordAdversary` (proved internally via `isPPTOn_watersCDHWordAdversary` in
  `exists_withinWatersSigControl_of_isPPT`, requiring no constructed-reduction premise).
  Establishes both the unguarded conditional bound (`succProbability_watersSignatureScheme_le`)
  when `K * m < P.G₀.order (description n)` and the unconditional order-guarded `Game.SuccWithin`
  transfer (`watersSignatureScheme_succWithin_of_cdhControl`) using `watersConcreteBound`, together
  with a `< 1` regime criterion (`watersConcreteError_lt_one`) and asymptotic
  `SignatureScheme.EUFCMA` recovery (`eufCma_watersSignatureScheme_of_controlWithin`,
  `eufCma_watersSignatureScheme_of_cdhControlWithin`).
* **Arbitrary-length `watersWordScheme` (`WatersWordControlResources`, `WithinWatersWordControl`):**
  composes `WithinWatersSigControl` for `HashAndSign.baseForger` with `WithinCollisionControl` for
  `HashAndSign.collisionFinder` using explicit signature-length bound `watersSigLenBound`, giving
  concrete `Game.SuccWithin` transfer (`watersWordScheme_succWithin_of_cdh_and_collision`) and
  asymptotic `WordSignatureScheme.EUFCMA` recovery (`eufCma_watersWordScheme_of_controlWithin`,
  `eufCma_watersWordScheme_of_cdh_and_collisionControlWithin`).
* **Concrete breaks and sharpness:** `watersZeroForger` is a `0`-query uniform oracle-PPT forger
  winning `watersSignatureScheme.eufCmaGame` with probability at least
  `(P.G₀.order (description n) : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n`
  (`inv_order_sub_le_succProbability_watersZeroForger`), refuting concrete `WithinWatersSigControl`
  and asymptotic `EUFCMA` on bounded-order setups (`not_watersSigControlWithin_of_order_le`,
  `not_eufCma_watersSignatureScheme_of_bounded_order`); and
  `not_watersWordControlWithin_of_collision` lifts `WordSignatureScheme.fixedPairForger` to a
  `1`-query `= 1` concrete refutation of `watersWordScheme` under key-independent hash collisions.

## References

* Brent Waters, *Efficient Identity-Based Encryption Without Random Oracles*, Advances in
  Cryptology — EUROCRYPT 2005, LNCS 3494, pp. 114–127, Springer, 2005 (not yet verified
  against PDF; tracking in #5293).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (hash-and-sign composition, locator not verified; tracking in #5293).
-/

public section

namespace Cslib.Crypto.Waters

open Probability Probability.ControlTime Turing Turing.MultiTapeTM Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Finite-control word-level CDH and zero-element guessing attack -/

/-- A word-level CDH adversary over `F` runs within finite-control profile `B`
(`B.tapes`, `B.states`, `B.profile`) on `F.encWordCDHInput`. -/
abbrev WithinWordCDHControl (F : PrimeOrderGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile F.encWordCDHInput encBits n B fun x => adversary x.1 x.2

/-- Recover asymptotic `PrimeOrderGroupFamily.WordCDH` from finite-control `WithinWordCDHControl`
bounds whose error surface is negligible for every polynomially bounded step profile. -/
theorem wordCDH_of_controlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.cdhWordGame setup) (WithinWordCDHControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.WordCDH setup := by
  intro adv hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hCDH n B adv (hw n)

/-- Recover asymptotic `PrimeOrderGroupFamily.CDH` from finite-control `WithinWordCDHControl`
bounds via `PrimeOrderGroupFamily.WordCDH.cdh`. -/
theorem cdh_of_wordCDHControlWithin {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.cdhWordGame setup) (WithinWordCDHControl F) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    F.CDH setup :=
  (wordCDH_of_controlWithin hCDH hneg).cdh

/-- Explicit constant zero-element word-level CDH guesser outputting `F.encode d 0`. -/
@[expose] noncomputable def cdhZeroGuesser (F : PrimeOrderGroupFamily) :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun _ x => pure (F.encode x.1 0)

/-- `F.cdhZeroGuesser` is uniformly strict PPT on `F.encWordCDHInput`. -/
theorem isPPTOn_cdhZeroGuesser (F : PrimeOrderGroupFamily) :
    IsPPTOn F.encWordCDHInput encBits (fun x => cdhZeroGuesser F x.1 x.2) := by
  have _ := F.computableInPolyTime_encode_zero (by
    realize_ppt [PrimeOrderGroupFamily.encWordCDHInput] :
      ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool => x.2.1)
        F.encWordCDHInput F.encDesc)
  realize_ppt [cdhZeroGuesser]

/-- Whenever every supported group in `(setup n).support` has order at most `M`, `cdhZeroGuesser`
wins `F.cdhWordGame setup` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_cdhWordGame_zeroGuesser (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {n M : ℕ} (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (F.cdhWordGame setup (cdhZeroGuesser F) n) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [PrimeOrderGroupFamily.cdhWordGame, cdhZeroGuesser, Game.withSetup,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  have hsingle :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          PMF.pure (decide (F.encode d 0 = F.encode d ((α * β) • F.generator d)))) true ≥
        (F.order d : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    have h0 :
        PMF.uniformOfFintype (ZMod (F.order d)) 0 *
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
            PMF.pure (decide (F.encode d 0 = F.encode d (((0 : ZMod (F.order d)) * β) •
              F.generator d)))) true ≤
          ∑' a : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) a *
            ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
              PMF.pure (decide (F.encode d 0 = F.encode d ((a * β) • F.generator d)))) true :=
      le_tsum (f := fun a : ZMod (F.order d) => PMF.uniformOfFintype (ZMod (F.order d)) a *
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          PMF.pure (decide (F.encode d 0 = F.encode d ((a * β) • F.generator d)))) true) 0
    refine le_trans ?_ h0
    simp only [zero_mul, zero_smul, decide_true]
    rw [PMF.bind_const, PMF.pure_apply]
    simp [PMF.uniformOfFintype_apply, ZMod.card]
  exact le_trans (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))) hsingle

/-- **Concrete `WithinWordCDHControl` refutation:** whenever every supported group in
`(setup n).support` has order at most `M`, `cdhZeroGuesser` refutes any `Game.SuccWithin` bound
strictly below `(M : ℝ≥0)⁻¹` at `n`. -/
theorem not_wordCDHControlWithin_of_order_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0} (n M : ℕ)
    (hle : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ m, WithinWordCDHControl F m B (cdhZeroGuesser F)) ∧
      (ε n B < (M : ℝ≥0)⁻¹ →
        ¬ Game.SuccWithin (F.cdhWordGame setup) (WithinWordCDHControl F) ε) := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPTOn_cdhZeroGuesser F)
  refine ⟨B, hB, hw, fun hε => Game.SuccWithin.not_of_lt n B _ (hw n) ?_⟩
  exact lt_of_lt_of_le hε (inv_le_succProbability_cdhWordGame_zeroGuesser F setup hle)

/-! ### Concrete `(t, q, ε)` CDH-to-WatersSig reduction bounds and asymptotic recovery -/

/-- Explicit concrete EUF-CMA error surface
`2 * (K * m) * (εCDH + (1 + n + Q) / 2 ^ n) + (3 + n + Q) / 2 ^ n` for `watersSignatureScheme`.
-/
@[expose] noncomputable def watersConcreteError (K m Q n : ℕ) (εCDH : ℝ≥0) : ℝ≥0 :=
  2 * ((K * m : ℕ) : ℝ≥0) * (εCDH + ((1 + n + Q : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)) +
    ((3 + n + Q : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)

/-- Non-tautological `< 1` regime criterion for `watersConcreteError`: whenever the CDH
contribution is at most `1 / 2` and `2 ^ n` exceeds twice the combined statistical-loss numerator,
`watersConcreteError < 1`. -/
theorem watersConcreteError_lt_one (K m Q n : ℕ) (εCDH : ℝ≥0)
    (hε : 2 * ((K * m : ℕ) : ℝ≥0) * εCDH ≤ 1 / 2)
    (hpow : 2 * (2 * (K * m) * (1 + n + Q) + (3 + n + Q)) < 2 ^ n) :
    watersConcreteError K m Q n εCDH < 1 := by
  unfold watersConcreteError
  set num := 2 * (K * m) * (1 + n + Q) + (3 + n + Q)
  have hrew :
      2 * ((K * m : ℕ) : ℝ≥0) * (εCDH + ((1 + n + Q : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)) +
          ((3 + n + Q : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) =
        2 * ((K * m : ℕ) : ℝ≥0) * εCDH + (num : ℝ≥0) / (2 ^ n : ℝ≥0) := by
    rw [mul_add, add_assoc]
    congr 1
    rw [mul_div_assoc', ← add_div]
    congr 1
    push_cast [num]
    ring
  rw [hrew]
  have hdiv : ((num : ℝ≥0) / (2 ^ n : ℝ≥0)) < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_div_iff₀ h2pos (by positivity)]
    cast_linarith [hpow]
  simpa only [add_halves] using add_lt_add_of_le_of_lt hε hdiv

/-- Concrete finite-control resource bundle for `watersSignatureScheme`: pairs a saved-coin
`MultiTapePTM` machine `(kPT, Control, machine, cCoins, degCoins)` realizing the forger with the
finite-control `ControlProfile` `cdhProfile` of its induced `watersCDHWordAdversary`. -/
structure WatersSigControlResources where
  /-- Number of work tapes in the saved-coin realization of the forger. -/
  kPT : ℕ
  /-- Finite control state type of the saved-coin machine. -/
  Control : Type
  /-- Finiteness witness for `Control`. -/
  [finiteControl : Finite Control]
  /-- Underlying probabilistic Turing machine realizing `adversary`. -/
  machine : MultiTapePTM kPT Bool Control Unit
  /-- Multiplicative coin-length coefficient. -/
  cCoins : ℕ
  /-- Coin-length polynomial degree. -/
  degCoins : ℕ
  /-- Finite-control profile for `watersCDHWordAdversary`. -/
  cdhProfile : ControlProfile

attribute [instance] WatersSigControlResources.finiteControl

/-- Order-guarded concrete error surface for `watersSignatureScheme`: equals
`watersConcreteError (dyadicSize n) (dyadicSize (2 * Q)) Q n εCDH` whenever `K * m < order`,
falling back to the trivial `1` bound otherwise so universal `Game.SuccWithin` holds cleanly. -/
@[expose] noncomputable def watersConcreteBound (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (cEnc kEnc : ℕ) (r : WatersSigControlResources) (n : ℕ)
    (εCDH : ℝ≥0) : ℝ≥0 :=
  let Q := watersQueryBudget r.cCoins r.degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
  if Probability.dyadicSize n * Probability.dyadicSize (2 * Q) < P.G₀.order (description n) then
    watersConcreteError (Probability.dyadicSize n) (Probability.dyadicSize (2 * Q)) Q n εCDH
  else 1

/-- Finite-control admissibility predicate for a `WatersSig` `Forger`: requires `adversary` to
agree with the saved-coin execution of `(r.machine, r.cCoins, r.degCoins)` and the induced
reduction `watersCDHWordAdversary` to satisfy `WithinWordCDHControl P.G₀ n r.cdhProfile`. -/
@[expose] def WithinWatersSigControl (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (cEnc kEnc n : ℕ) (r : WatersSigControlResources)
    (adversary : Forger) : Prop :=
  (∀ a (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
    ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adversary a.1 a.2) s =
      (BitString.uniformList
          (r.cCoins * ((encProd encUnary encBits a).length + 1) ^ r.degCoins)).bind
        fun coins => ProbOracleComp.runWith oracle
          (r.machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
            (encProd encUnary encBits a)) s) ∧
  WithinWordCDHControl P.G₀ n r.cdhProfile
    (watersCDHWordAdversary P description r.machine r.cCoins r.degCoins cEnc kEnc)

/-- Any uniform strict oracle-PPT `Forger` satisfies `WithinWatersSigControl` at a single
parameter-independent `WatersSigControlResources` bundle with polynomially bounded
`cdhProfile.profile`, proving the CDH efficiency witness internally via
`isPPTOn_watersCDHWordAdversary`. -/
theorem exists_withinWatersSigControl_of_isPPT (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (cEnc kEnc : ℕ) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ r : WatersSigControlResources, PolynomiallyBounded r.cdhProfile.profile ∧
      ∀ n, WithinWatersSigControl P description cEnc kEnc n r adversary := by
  obtain ⟨kPT, Control, hfin, machine, cCoins, degCoins, _, hrunCoins⟩ :=
    hadversary.on.exists_savedCoins
  have hCDH := isPPTOn_watersCDHWordAdversary P hDesc machine cCoins degCoins cEnc kEnc
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hCDH
  exact ⟨⟨kPT, Control, machine, cCoins, degCoins, B⟩, hB, fun n => ⟨hrunCoins, hw n⟩⟩

/-- Conditional unguarded concrete bound for `watersSignatureScheme` when
`K * m < P.G₀.order (description n)`. -/
theorem succProbability_watersSignatureScheme_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (P.G₀.cdhWordGame fun j => PMF.pure (description j))
      (WithinWordCDHControl P.G₀) εCDH)
    (n : ℕ) (r : WatersSigControlResources) (adversary : Forger)
    (hA : WithinWatersSigControl P description cEnc kEnc n r adversary)
    (hOrd : Probability.dyadicSize n * Probability.dyadicSize
      (2 * watersQueryBudget r.cCoins r.degCoins cEnc kEnc n
        (P.G₀.encDesc (description n)).length) < P.G₀.order (description n)) :
    Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n)) ≤
      watersConcreteError (Probability.dyadicSize n)
        (Probability.dyadicSize (2 * watersQueryBudget r.cCoins r.degCoins cEnc kEnc n
          (P.G₀.encDesc (description n)).length))
        (watersQueryBudget r.cCoins r.degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length)
        n (εCDH n r.cdhProfile) := by
  have hraw := succProbability_eufCmaGame_waters_le P hSym description hDesc adversary
    r.machine r.cCoins r.degCoins cEnc kEnc n hlen hA.1 hOrd
  have hcdh := hCDH n r.cdhProfile
    (watersCDHWordAdversary P description r.machine r.cCoins r.degCoins cEnc kEnc) hA.2
  rw [← NNReal.coe_le_coe]
  refine hraw.trans ?_
  push_cast [watersConcreteError]
  have hcdhR :
      (Game.succProbability (P.G₀.cdhWordGame (fun j => PMF.pure (description j))
        (watersCDHWordAdversary P description r.machine r.cCoins r.degCoins cEnc kEnc) n) : ℝ) ≤
        (εCDH n r.cdhProfile : ℝ) := by
    exact_mod_cast hcdh
  rw [mul_assoc (2 : ℝ) (Probability.dyadicSize n : ℝ)]
  refine add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hcdhR _) ?_) _
  exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- **Unconditional concrete `(t, q, ε)` EUF-CMA transfer** for `watersSignatureScheme` from a
finite-control `Game.SuccWithin` bound on `P.G₀.cdhWordGame` (`WithinWordCDHControl`). -/
theorem watersSignatureScheme_succWithin_of_cdhControl (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (P.G₀.cdhWordGame fun j => PMF.pure (description j))
      (WithinWordCDHControl P.G₀) εCDH) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
      (WithinWatersSigControl P description cEnc kEnc)
      (fun n r => watersConcreteBound P description cEnc kEnc r n (εCDH n r.cdhProfile)) := by
  intro n r adversary hA
  unfold watersConcreteBound
  dsimp only
  split_ifs with hOrd
  · exact succProbability_watersSignatureScheme_le P hSym description hDesc hlen hCDH n r adversary
      hA hOrd
  · exact Game.succProbability_le_one _

/-- Recover asymptotic `SignatureScheme.EUFCMA` for `watersSignatureScheme` directly from concrete
`Game.SuccWithin` bounds on `WithinWatersSigControl` whose error surface is negligible for every
polynomially bounded `cdhProfile.profile`. -/
theorem eufCma_watersSignatureScheme_of_controlWithin (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (cEnc kEnc : ℕ)
    {ε : ℕ → WatersSigControlResources → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame adversary n))
      (WithinWatersSigControl P description cEnc kEnc) ε)
    (hneg : ∀ r : WatersSigControlResources,
      PolynomiallyBounded r.cdhProfile.profile → Negligible fun n => ε n r) :
    (watersSignatureScheme P hSym description hDesc).EUFCMA := by
  refine SignatureScheme.EUFCMA.of_negligible fun adversary hadversary => ?_
  obtain ⟨r, hr, hw⟩ := exists_withinWatersSigControl_of_isPPT P hDesc cEnc kEnc hadversary
  exact negligible_of_le (hneg r hr) fun n => hconc n r adversary (hw n)

/-- Recover asymptotic `SignatureScheme.EUFCMA` for `watersSignatureScheme` directly from concrete
finite-control `WithinWordCDHControl` bounds on `P.G₀.cdhWordGame`. -/
theorem eufCma_watersSignatureScheme_of_cdhControlWithin (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (P.G₀.cdhWordGame fun j => PMF.pure (description j))
      (WithinWordCDHControl P.G₀) εCDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCDH n B) :
    (watersSignatureScheme P hSym description hDesc).EUFCMA := by
  have hCDH_asymp : P.G₀.CDH fun n => PMF.pure (description n) :=
    cdh_of_wordCDHControlWithin hCDH hneg
  refine SignatureScheme.EUFCMA.of_negligible fun adversary hadversary => ?_
  obtain ⟨r, hr, hw⟩ := exists_withinWatersSigControl_of_isPPT P hDesc cEnc kEnc hadversary
  let Q (n : ℕ) : ℕ :=
    watersQueryBudget r.cCoins r.degCoins cEnc kEnc n (P.G₀.encDesc (description n)).length
  have hQPoly : ComputableInPolyTime Q encUnary encUnary :=
    computableInPolyTime_watersQueryBudget P.G₀ hDesc r.cCoins r.degCoins cEnc kEnc
  have hQPb : PolynomiallyBounded Q := by
    obtain ⟨cQ, dQ, hQle⟩ := hQPoly.polyBounded_length.exists_le
    exact polynomiallyBounded_iff_le.mpr ⟨cQ, dQ, fun n => by simpa using hQle n⟩
  have hKmPoly : PolynomiallyBounded fun n =>
      Probability.dyadicSize n * Probability.dyadicSize (2 * Q n) := by fun_prop
  have hOrd := eventually_lt_order_of_cdh P.G₀ hCDH_asymp hKmPoly
  have herrNeg : Negligible fun n =>
      watersConcreteError (Probability.dyadicSize n) (Probability.dyadicSize (2 * Q n))
        (Q n) n (εCDH n r.cdhProfile) := by
    unfold watersConcreteError
    have hK : PolynomiallyBounded Probability.dyadicSize := by fun_prop
    have hm : PolynomiallyBounded (fun n => Probability.dyadicSize (2 * Q n)) := by fun_prop
    have hKm := hK.mul hm
    have hcdh := hneg r.cdhProfile hr
    negligible
  negligible eventually (hOrd.mono fun n hn => by
    exact succProbability_watersSignatureScheme_le P hSym description hDesc hlen hCDH n r
      adversary (hw n) hn)

/-! ### Arbitrary-length `watersWordScheme` (`HashAndSign`) concrete transfer and recovery -/

/-- Explicit bit-length upper bound on signatures produced by `watersSign` at parameter `n`. -/
@[expose] def watersSigLenBound (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (cEnc kEnc n : ℕ) : ℕ :=
  3 * (cEnc * ((P.G₀.encDesc (description n)).length + 1) ^ kEnc) + 1

/-- Every signature in the support of `watersSign` under a supported `watersKeyGen` key pair has
bit-length at most `watersSigLenBound P description cEnc kEnc n`. -/
theorem length_watersSign_le (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (watersKeyGen P description n)).support)
    (msg : List Bool) (_hmsg : msg.length = n) (sigWord : List Bool)
    (hsig : sigWord ∈ (ProbComp.eval (watersSign P description keys.2 msg)).support) :
    sigWord.length ≤ watersSigLenBound P description cEnc kEnc n := by
  supp_cases hkeys [watersKeyGen] with ⟨a, _, b, _, α', _, αs, _, rfl⟩
  dsimp only [watersKeyPairOfExps] at hsig
  rw [watersSign, watersSKDecoder.decode_enc] at hsig
  simp only [beq_self_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  rcases hsig with ⟨r, _, rfl⟩
  let d := description n
  obtain ⟨y₁, hy₁⟩ := P.elem₀OrZero_mem_range d (P.G₀.smul (d, a * b, P.G₀.encode d
    (P.G₀.generator d)))
  have hhash := watersHashWord_encode_eq P d
    ((α' : ZMod (P.G₀.order d)) • P.G₀.generator d)
    (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order d)) • P.G₀.generator d) msg
  have hus : (αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d (P.G₀.generator d))) =
      (αs.map fun αi : ℕ => (αi : ZMod (P.G₀.order d)) • P.G₀.generator d).map
        (P.G₀.encode d) := by
    rw [List.map_map]
    exact List.map_congr_left fun αi _ => P.G₀.smul_encode d αi (P.G₀.generator d)
  have h1 : (P.G₀.add (d, P.elem₀OrZero d (P.G₀.smul (d, a * b, P.G₀.encode d (P.G₀.generator d))),
      P.G₀.smul (d, r, watersHashWord P d (P.G₀.smul (d, α', P.G₀.encode d (P.G₀.generator d)))
        (αs.map fun αi => P.G₀.smul (d, αi, P.G₀.encode d (P.G₀.generator d))) msg))).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc := by
    rw [← hy₁, P.G₀.smul_encode, hus, hhash, P.G₀.smul_encode, P.G₀.add_encode]
    exact hlen d _
  have h2 : (P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc := by
    rw [P.G₀.smul_encode]
    exact hlen d _
  dsimp only [watersSigLenBound]
  rw [encWatersSig_apply, length_encProd, encBits_apply, encBits_apply]
  dsimp only [d] at h1 h2 ⊢
  omega

/-- `watersSigLenBound` is polynomial-time computable in unary `n` when `description` is
polynomial-time computable. -/
theorem computableInPolyTime_watersSigLenBound (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (cEnc kEnc : ℕ) :
    ComputableInPolyTime (watersSigLenBound P description cEnc kEnc) encUnary encUnary := by
  realize_ppt [watersSigLenBound]

/-- Combined finite-control resource bundle for `watersWordScheme`: pairs `sig` for the fixed-length
`HashAndSign.baseForger` reduction with `coll` for `HashAndSign.collisionFinder`. -/
structure WatersWordControlResources where
  /-- Finite-control bundle for `HashAndSign.baseForger` on `watersSignatureScheme`. -/
  sig : WatersSigControlResources
  /-- Finite-control profile for `HashAndSign.collisionFinder`. -/
  coll : ControlProfile

/-- Finite-control admissibility predicate for a `watersWordScheme` `Forger`. -/
@[expose] def WithinWatersWordControl (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlenEq : ∀ s msg, (H s msg).length = s.length)
    (cEnc kEnc n : ℕ) (r : WatersWordControlResources) (adversary : Forger) : Prop :=
  WithinWatersSigControl P description cEnc kEnc n r.sig
      (HashAndSign.baseForger H (watersSigLenBound P description cEnc kEnc) adversary) ∧
    WithinCollisionControl encBits n r.coll
      (HashAndSign.collisionFinder (watersSignatureScheme P hSym description hDesc) H hH hlenEq
        adversary)

/-- Any uniform strict oracle-PPT `Forger` satisfies `WithinWatersWordControl` at a single
parameter-independent `WatersWordControlResources` bundle with polynomially bounded
`cdhProfile.profile` and `coll.profile`. -/
theorem exists_withinWatersWordControl_of_isPPT (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlenEq : ∀ s msg, (H s msg).length = s.length)
    (cEnc kEnc : ℕ) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ r : WatersWordControlResources,
      PolynomiallyBounded r.sig.cdhProfile.profile ∧
      PolynomiallyBounded r.coll.profile ∧
      ∀ n, WithinWatersWordControl P hSym description hDesc H hH hlenEq cEnc kEnc n
        r adversary := by
  have hBasePPT := HashAndSign.isOraclePPT_baseForger H hH
    (computableInPolyTime_watersSigLenBound P hDesc cEnc kEnc) hadversary
  obtain ⟨rSig, hrSig, hwSig⟩ :=
    exists_withinWatersSigControl_of_isPPT P hDesc cEnc kEnc hBasePPT
  have hCollPPT := HashAndSign.isPPT_collisionFinder
    (watersSignatureScheme P hSym description hDesc) H hH hlenEq hadversary
  obtain ⟨rColl, hrColl, hwColl⟩ := exists_withinControlProfile_of_isPPTOn hCollPPT
  exact ⟨⟨rSig, rColl⟩, hrSig, hrColl, fun n => ⟨hwSig n, hwColl n⟩⟩

/-- **Concrete `(t, q, ε)` EUF-CMA transfer for `watersWordScheme`** from finite-control
`WithinWordCDHControl` and `WithinCollisionControl` bounds. -/
theorem watersWordScheme_succWithin_of_cdh_and_collision (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlenEq : ∀ s msg, (H s msg).length = s.length)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    {εCDH εColl : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (P.G₀.cdhWordGame fun j => PMF.pure (description j))
      (WithinWordCDHControl P.G₀) εCDH)
    (hCR : Game.SuccWithin (fun c k => ProbComp.eval (collisionGame H (fun _ _ => true) c k))
      (WithinCollisionControl encBits) εColl) :
    Game.SuccWithin
      (fun adversary n => ProbComp.eval
        ((watersWordScheme P hSym description hDesc H hH hlenEq).eufCmaGame adversary n))
      (WithinWatersWordControl P hSym description hDesc H hH hlenEq cEnc kEnc)
      (fun n r =>
        watersConcreteBound P description cEnc kEnc r.sig n (εCDH n r.sig.cdhProfile) +
          εColl n r.coll) := by
  intro n r adversary hA
  have hle := HashAndSign.succProbability_eufCmaGame_le
    (watersSignatureScheme P hSym description hDesc) H hH hlenEq
    (fun m keys hkeys msg hmsg sig hsig =>
      length_watersSign_le P description hlen m keys hkeys msg hmsg sig hsig)
    adversary n
  have hsig := watersSignatureScheme_succWithin_of_cdhControl P hSym description hDesc hlen hCDH
    n r.sig _ hA.1
  have hcol := hCR n r.coll _ hA.2
  exact hle.trans (add_le_add hsig hcol)

/-- Recover asymptotic `WordSignatureScheme.EUFCMA` for `watersWordScheme` from concrete
`WithinWordCDHControl` and `WithinCollisionControl` bounds. -/
theorem eufCma_watersWordScheme_of_cdh_and_collisionControlWithin
    (P : DecodablePairingGroupFamily) (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {H : List Bool → List Bool → List Bool} (hH : HashFamily H)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    {εCDH εColl : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (P.G₀.cdhWordGame fun j => PMF.pure (description j))
      (WithinWordCDHControl P.G₀) εCDH)
    (hnegCDH : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCDH n B)
    (hCR : Game.SuccWithin (fun c k => ProbComp.eval (collisionGame H (fun _ _ => true) c k))
      (WithinCollisionControl encBits) εColl)
    (hnegCR : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εColl n B) :
    (watersWordScheme P hSym description hDesc H hH.polyTime hH.length_eq).EUFCMA := by
  have hcr : CollisionResistant H := by
    refine CollisionResistantOn.of_negligible fun finder hF => ?_
    obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hF
    exact negligible_of_le (hnegCR B hB) fun n => hCR n B finder (hw n)
  exact (eufCma_watersSignatureScheme_of_cdhControlWithin P hSym description hDesc hlen hCDH
    hnegCDH).wordEUFCMA_hashAndSign hcr hH.polyTime hH.length_eq

/-! ### Explicit `0`-query and collision attacks and sharpness refutations -/

/-- Explicit `0`-query uniform oracle-PPT `Forger` outputting `(0ⁿ, (encode 0, encode 0))`. -/
@[expose] noncomputable def watersZeroForger (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) : Forger := fun n _ =>
  let gZero := P.G₀.encode (description n) 0
  pure (List.replicate n false, encWatersSig ⟨gZero, gZero⟩)

/-- `watersZeroForger` issues `0` signing queries. -/
theorem isQueryBounded_watersZeroForger (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool) :
    (watersZeroForger P description n pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `watersZeroForger` is uniformly strict oracle-PPT when `description` is polynomial-time
computable. -/
theorem isOraclePPT_watersZeroForger (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsOraclePPT (encProd encBits encBits) (watersZeroForger P description) := by
  have _ := P.G₀.computableInPolyTime_encode_zero
    (hDesc.comp (ComputableInPolyTime.fst encUnary encBits))
  realize_ppt [watersZeroForger]

private theorem watersZeroForger_tail_zero (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc) (n : ℕ) :
    ((ProbComp.eval (P.G₀.sampleExp n (description n))).bind fun b =>
      (ProbComp.eval (P.G₀.sampleExp n (description n))).bind fun α' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n (description n))) n).bind fun αs =>
          let pk := (watersKeyPairOfExps P n (description n) 0 b α' (List.ofFn αs)).1
          PMF.pure (watersVerify P description pk (List.replicate n false)
            (encWatersSig ⟨P.G₀.encode (description n) 0,
              P.G₀.encode (description n) 0⟩))) = PMF.pure true := by
  let d := description n
  let p := P.G₀.order d
  let g := P.G₀.generator d
  let gZero := P.G₀.encode d 0
  refine (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun α' _ => ?_).trans (PMF.bind_const _ _)
  refine (PMF.bind_congr_on_support _ _ _ fun αs _ => ?_).trans (PMF.bind_const _ _)
  have hus : ((List.ofFn αs).map fun αi => P.G₀.smul (d, αi, P.G₀.encode d g)) =
      ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g).map (P.G₀.encode d) := by
    rw [List.map_map]
    exact List.map_congr_left fun αi _ => P.G₀.smul_encode d αi g
  have hpk :
      (watersKeyPairOfExps P n d 0 b α' (List.ofFn αs)).1 =
        encWatersPK ⟨n, P.G₀.encode d ((0 : ZMod p) • g),
          P.G₀.encode d ((b : ZMod p) • g), P.G₀.encode d ((α' : ZMod p) • g),
          ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g).map (P.G₀.encode d)⟩ := by
    dsimp only [watersKeyPairOfExps]
    rw [P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.smul_encode, hus]
    simp only [Nat.cast_zero, g]
  change PMF.pure (watersVerify P description
    (watersKeyPairOfExps P n d 0 b α' (List.ofFn αs)).1
    (List.replicate n false) (encWatersSig ⟨gZero, gZero⟩)) = PMF.pure true
  rw [hpk]
  refine congrArg PMF.pure ((watersVerify_eq_true_iff P hSym description n
    ((0 : ZMod p) • g) ((b : ZMod p) • g) ((α' : ZMod p) • g)
    ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g)
    (List.replicate n false) (encWatersSig ⟨gZero, gZero⟩)).mpr ?_)
  obtain ⟨sg₀, hsg₀⟩ := P.G₀.smul_generator_surjective d
    (watersHashElem P d ((α' : ZMod p) • g)
      ((List.ofFn αs).map fun αi : ℕ => (αi : ZMod p) • g) (List.replicate n false))
  refine ⟨by simp, 0, 0, rfl, 0, b, sg₀, rfl, rfl, hsg₀.symm, 0, 0,
    by simp, by simp, by ring⟩

/-- **`0`-query lower bound on `watersSignatureScheme`:** `watersZeroForger` wins
`watersSignatureScheme.eufCmaGame` whenever the sampled secret exponent `a` vanishes modulo
`P.G₀.order (description n)`, achieving probability at least
`(P.G₀.order (description n) : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n`. -/
theorem inv_order_sub_le_succProbability_watersZeroForger (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) (n : ℕ) :
    (P.G₀.order (description n) : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n ≤
      Game.succProbability (ProbComp.eval
        ((watersSignatureScheme P hSym description hDesc).eufCmaGame
          (watersZeroForger P description) n)) := by
  let d := description n
  let p := P.G₀.order d
  let tail (a : ZMod p) : Game :=
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α' =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) n).bind fun αs =>
          let pk := (watersKeyPairOfExps P n d a.val b α' (List.ofFn αs)).1
          PMF.pure (watersVerify P description pk (List.replicate n false)
            (encWatersSig ⟨P.G₀.encode d 0, P.G₀.encode d 0⟩))
  have hgame :
      ProbComp.eval ((watersSignatureScheme P hSym description hDesc).eufCmaGame
          (watersZeroForger P description) n) =
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
          tail (a : ZMod p) := by
    simp only [SignatureScheme.eufCmaGame, watersSignatureScheme, watersKeyGen, watersZeroForger,
      OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_replicate_iid, List.contains_nil, List.length_replicate, beq_self_eq_true,
      Bool.not_false, Bool.true_and, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    have haVal : ((a : ZMod p)).val = a := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (P.G₀.lt_order_of_mem_support_sampleExp ha)]
    simp only [tail, haVal, d]
  have hpPos : 0 < p := P.G₀.prime_order d |>.pos
  have hunif :
      (p : ℝ≥0)⁻¹ ≤
        Game.succProbability ((PMF.uniformOfFintype (ZMod p)).bind fun a => tail a) := by
    refine Game.le_succProbability_iff_le_apply_true.mpr ?_
    rw [PMF.bind_apply, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hpPos.ne'), ENNReal.coe_natCast]
    have h0 :
        PMF.uniformOfFintype (ZMod p) 0 * tail 0 true ≤
          ∑' a : ZMod p, PMF.uniformOfFintype (ZMod p) a * tail a true :=
      le_tsum (f := fun a : ZMod p => PMF.uniformOfFintype (ZMod p) a * tail a true) 0
    refine le_trans ?_ h0
    have htail0 : tail 0 = PMF.pure true := by
      simpa only [tail, ZMod.val_zero] using watersZeroForger_tail_zero P hSym description n
    simp [htail0, PMF.uniformOfFintype_apply, ZMod.card]
  have hadv := P.G₀.advantage_bind_sampleExp_le n d tail
  rw [← hgame, Game.advantage_comm] at hadv
  rw [tsub_le_iff_right]
  exact hunif.trans (Game.succProbability_le_add_of_advantage_le hadv)

/-- **Concrete `WithinWatersSigControl` refutation:** whenever `P.G₀.order (description n) ≤ M`,
`watersZeroForger` refutes every `Game.SuccWithin` bound strictly below
`(M : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n` at `n`. -/
theorem not_watersSigControlWithin_of_order_le (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc) (cEnc kEnc : ℕ)
    {ε : ℕ → WatersSigControlResources → ℝ≥0} (n M : ℕ)
    (hle : P.G₀.order (description n) ≤ M) :
    ∃ r : WatersSigControlResources, PolynomiallyBounded r.cdhProfile.profile ∧
      (∀ m, WithinWatersSigControl P description cEnc kEnc m r (watersZeroForger P description)) ∧
      (ε n r < (M : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n →
        ¬ Game.SuccWithin
          (fun adv m => ProbComp.eval
            ((watersSignatureScheme P hSym description hDesc).eufCmaGame adv m))
          (WithinWatersSigControl P description cEnc kEnc) ε) := by
  obtain ⟨r, hr, hw⟩ := exists_withinWatersSigControl_of_isPPT P hDesc cEnc kEnc
    (isOraclePPT_watersZeroForger P hDesc)
  refine ⟨r, hr, hw, fun hε => Game.SuccWithin.not_of_lt n r _ (hw n) ?_⟩
  have hord : (M : ℝ≥0)⁻¹ ≤ (P.G₀.order (description n) : ℝ≥0)⁻¹ := by
    rcases eq_or_ne M 0 with rfl | hM
    · simp
    exact inv_anti₀ (by exact_mod_cast (P.G₀.prime_order _).pos) (by exact_mod_cast hle)
  exact lt_of_lt_of_le hε ((tsub_le_tsub_right hord _).trans
    (inv_order_sub_le_succProbability_watersZeroForger P hSym description hDesc n))

/-- **Asymptotic `EUFCMA` necessity of super-polynomial group order:** if a deterministic group
setup has bounded order (`∃ M, ∀ᶠ n, P.G₀.order (description n) ≤ M`), then
`watersSignatureScheme` is not `EUFCMA` secure even against `0`-query forgers. -/
theorem not_eufCma_watersSignatureScheme_of_bounded_order (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (M : ℕ) (hM : ∀ᶠ n in Filter.atTop, P.G₀.order (description n) ≤ M) :
    ¬ (watersSignatureScheme P hSym description hDesc).EUFCMA := by
  intro heuf
  have hMpos : 0 < M := by
    obtain ⟨n, hn⟩ := hM.exists
    exact lt_of_lt_of_le (P.G₀.prime_order _).pos hn
  have hneg := heuf.negligible _ (isOraclePPT_watersZeroForger P hDesc)
  have hsub : Negligible fun n => (M : ℝ≥0)⁻¹ - (1 : ℝ≥0) / 2 ^ n := by
    refine negligible_of_eventually_le hneg (hM.mono fun n hn => ?_)
    have hord : (M : ℝ≥0)⁻¹ ≤ (P.G₀.order (description n) : ℝ≥0)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (P.G₀.prime_order _).pos) (by exact_mod_cast hn)
    exact (tsub_le_tsub_right hord _).trans
      (inv_order_sub_le_succProbability_watersZeroForger P hSym description hDesc n)
  have hconst : Negligible fun _ : ℕ => (M : ℝ≥0)⁻¹ := by
    have hpow : Negligible fun n : ℕ => (1 : ℝ≥0) / 2 ^ n := by negligible
    refine negligible_of_le (hsub.add hpow) fun n => ?_
    exact le_tsub_add
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr hMpos.ne')) hconst

/-- **Concrete `WithinWatersWordControl` collision break:** if two distinct messages `m₀ ≠ m₁`
collide under every hash key `s` (`∀ s, H s m₀ = H s m₁`), then
`WordSignatureScheme.fixedPairForger (watersSigLenBound P description cEnc kEnc) m₀ m₁` wins
`watersWordScheme.eufCmaGame` with exact probability `1` at every `n` and refutes every concrete
`Game.SuccWithin` bound strictly below `1`. -/
theorem not_watersWordControlWithin_of_collision (P : DecodablePairingGroupFamily)
    (hSym : P.G₁ = P.G₀.self) (description : ℕ → P.G₀.Desc)
    (hDesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    (H : List Bool → List Bool → List Bool)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlenEq : ∀ s msg, (H s msg).length = s.length)
    {cEnc kEnc : ℕ}
    (hlen : ∀ d (x : P.G₀.Carrier d), (P.G₀.encode d x).length ≤
      cEnc * ((P.G₀.encDesc d).length + 1) ^ kEnc)
    {m₀ m₁ : List Bool} (hne : m₁ ≠ m₀) (hcoll : ∀ s, H s m₀ = H s m₁)
    {ε : ℕ → WatersWordControlResources → ℝ≥0} (n : ℕ) :
    let bound := watersSigLenBound P description cEnc kEnc
    let adv := WordSignatureScheme.fixedPairForger bound m₀ m₁
    ∃ r : WatersWordControlResources,
      PolynomiallyBounded r.sig.cdhProfile.profile ∧
      PolynomiallyBounded r.coll.profile ∧
      (∀ k, WithinWatersWordControl P hSym description hDesc H hH hlenEq cEnc kEnc k r adv) ∧
      Game.succProbability (ProbComp.eval
        ((watersWordScheme P hSym description hDesc H hH hlenEq).eufCmaGame adv n)) = 1 ∧
      (ε n r < 1 →
        ¬ Game.SuccWithin
          (fun a k => ProbComp.eval
            ((watersWordScheme P hSym description hDesc H hH hlenEq).eufCmaGame a k))
          (WithinWatersWordControl P hSym description hDesc H hH hlenEq cEnc kEnc) ε) := by
  intro bound adv
  have hPPT := WordSignatureScheme.isOraclePPT_fixedPairForger
    (computableInPolyTime_watersSigLenBound P hDesc cEnc kEnc) m₀ m₁
  obtain ⟨r, hrSig, hrColl, hw⟩ :=
    exists_withinWatersWordControl_of_isPPT P hSym description hDesc H hH hlenEq cEnc kEnc hPPT
  have hwin :
      Game.succProbability (ProbComp.eval
        ((watersWordScheme P hSym description hDesc H hH hlenEq).eufCmaGame adv n)) = 1 :=
    HashAndSign.succProbability_eufCmaGame_fixedCollisionForger
      (watersSignatureScheme P hSym description hDesc) H hH hlenEq
      (fun k keys hkeys msg hmsg sig hsig =>
        length_watersSign_le P description hlen k keys hkeys msg hmsg sig hsig)
      hne hcoll n
  refine ⟨r, hrSig, hrColl, hw, hwin, fun hε => Game.SuccWithin.not_of_lt n r _ (hw n) ?_⟩
  rw [hwin]
  exact hε

end Cslib.Crypto.Waters
