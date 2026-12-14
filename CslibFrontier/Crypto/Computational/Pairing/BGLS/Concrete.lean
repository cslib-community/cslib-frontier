/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.Pairing.BGLS.Security
public import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds, finite-control recovery, and rogue-key refutations for BGLS

This module complements `CslibFrontier.Crypto.Computational.Pairing.BGLS`,
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct`, and
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Security` with concrete bounds, finite-control
recovery, and attack refutations for Boneh–Gentry–Lynn–Shacham (BGLS) aggregate signatures
([BonehGentryLynnShacham2003]; [BonehShoup2023], Sections 15.5.1–15.5.2):

1. **Finite-control co-CDH (`WithinCoCDHControl`, `cocdh_of_controlWithin`, `coCdhZeroSolver`):**
   bounds co-CDH adversaries via `ControlTime.ControlProfile` (`WithinControlProfile`) over
   `P.G₀.encCoCDHInput P.G₁`, recovers asymptotic `PrimeOrderGroupFamily.CoCDH`, and proves a tight
   `0`-query guessing lower bound `(M : ℝ≥0)⁻¹` (`not_cocdh_succWithin_of_zeroSolver`).
2. **Concrete generalized KOSK reductions (`bglsKoskConcreteError`):**
   packages the zero-multiplicative-loss KOSK-to-single-BLS reduction `wordKoskToSingleForger`
   (`succProbability_wordKoskGame_le_wordEufCmaGame`,
   `exists_wordKoskToSingleForger_reduction_of_computesOracleInTime`), connects it to
   `WithinCoCDHControl` (`succProbability_wordKoskGame_le_of_cocdhControlWithin`) with a single
   saved-coin budget and `ControlProfile` hoisted outside `∀ n`, and recovers asymptotic
   `WordKoskEUFCMA`.
3. **Concrete distinct-message reductions (`bglsDistinctConcreteError`):**
   certifies `bglsDistinctBankedCoCDHAdversary` under `WithinCoCDHControl`, proves the concrete
   `bglsDistinctConcreteError` bound (`succProbability_wordDistinctGame_le_of_cocdhControlWithin`),
   and recovers asymptotic `WordDistinctEUFCMA`.
4. **Rogue-key and `0`-query baseline refutations (`wordUnrestrictedGame`, `wordRogueKeyForger`,
   `wordKoskZeroSigForger`, `wordDistinctZeroSigForger`):**
   proves that the `0`-query uniform strict oracle-PPT rogue-key forger wins unrestricted
   word-level BGLS (lacking `ms.Nodup` and KOSK) with exact probability `1` while losing
   `wordDistinctGame` with exact probability `0`, and establishes `(order d)⁻¹` `0`-query lower
   bounds for `wordKoskGame` and `wordDistinctGame`.

Note on `#5285`: `WordKoskEUFCMA` and `WordDistinctEUFCMA` recovery from
`Game.WithinTimeAndQueries` (`wordKoskEufCma_of_timeAndQueryBounded`,
`wordDistinctEufCma_of_timeAndQueryBounded`) uses `ComputesOracleInTime` for the concrete-to-
asymptotic direction only; computational security bounds against co-CDH use the finite-control
predicate `WithinCoCDHControl` with machine parameters hoisted outside `∀ n`.

## Main definitions

* `Cslib.Crypto.PairingGroupFamily.WithinCoCDHControl`: finite-control `ControlProfile` predicate
  for co-CDH adversaries.
* `Cslib.Crypto.PairingGroupFamily.coCdhZeroSolver`: `0`-query co-CDH solver outputting `0`.
* `Cslib.Crypto.BGLS.bglsKoskConcreteError`, `Cslib.Crypto.BGLS.bglsDistinctConcreteError`:
  concrete security loss formulas for generalized KOSK and distinct-message BGLS.
* `Cslib.Crypto.BGLS.wordUnrestrictedGame`, `Cslib.Crypto.BGLS.wordRogueKeyForger`: word-level
  unrestricted BGLS aggregate game (without `ms.Nodup` or KOSK) and `0`-query rogue-key attack.
* `Cslib.Crypto.BGLS.wordKoskZeroSigForger`, `Cslib.Crypto.BGLS.wordDistinctZeroSigForger`:
  `0`-query dummy forgers outputting `(0 : G₀)`.

## Main results

* `Cslib.Crypto.PairingGroupFamily.cocdh_of_controlWithin`,
  `Cslib.Crypto.PairingGroupFamily.not_cocdh_succWithin_of_zeroSolver`: finite-control recovery and
  small-order guessing refutation for co-CDH.
* `Cslib.Crypto.BGLS.succProbability_wordKoskGame_le_wordEufCmaGame`,
  `Cslib.Crypto.BGLS.exists_wordKoskToSingleForger_reduction_of_computesOracleInTime`,
  `Cslib.Crypto.BGLS.succProbability_wordKoskGame_le_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordKoskEufCma_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordKoskEufCma_of_timeAndQueryBounded`: concrete generalized KOSK bounds and
  asymptotic recovery.
* `Cslib.Crypto.BGLS.exists_withinCoCDHControl_bglsDistinctBankedCoCDHAdversary`,
  `Cslib.Crypto.BGLS.succProbability_wordDistinctGame_le_coCdh_of_savedReplay`,
  `Cslib.Crypto.BGLS.succProbability_wordDistinctGame_le_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordDistinctEufCma_of_cocdhControlWithin`,
  `Cslib.Crypto.BGLS.wordDistinctEufCma_of_timeAndQueryBounded`: concrete distinct-message BGLS
  bounds and asymptotic recovery.
* `Cslib.Crypto.BGLS.wordUnrestrictedGame_rogueKeyForger_eq_pure_true`,
  `Cslib.Crypto.BGLS.wordDistinctGame_wordRogueKeyForger_eq_pure_false`,
  `Cslib.Crypto.BGLS.not_unrestrictedGame_succWithin_of_lt_one`,
  `Cslib.Crypto.BGLS.not_wordUnrestrictedGame_succWithin_of_lt_one`,
  `Cslib.Crypto.BGLS.not_wordUnrestrictedEUFCMA`,
  `Cslib.Crypto.BGLS.not_wordKoskGame_succWithin_of_inv_order`,
  `Cslib.Crypto.BGLS.not_wordDistinctGame_succWithin_of_inv_order`: concrete and asymptotic
  rogue-key and small-order refutations.

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1–15.5.2 (pp. 627–633).
-/

public section

namespace Cslib.Crypto.PairingGroupFamily

open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Finite-control co-CDH predicate, recovery, and zero-guessing refutation -/

/-- Finite-control `ControlProfile` admissibility predicate for co-CDH adversaries over
`P.G₀.encCoCDHInput P.G₁`. -/
abbrev WithinCoCDHControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (adversary : P.G₀.CoCDHAdversary P.G₁) : Prop :=
  WithinControlProfile (P.G₀.encCoCDHInput P.G₁) encBits n B fun x =>
    P.G₀.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.leftZero x.leftOne x.rightZero

/-- Recover asymptotic `PrimeOrderGroupFamily.CoCDH` from concrete `WithinCoCDHControl` bounds
that are negligible along every polynomially bounded step profile. -/
theorem cocdh_of_controlWithin (P : PairingGroupFamily) {setup : ℕ → PMF P.G₀.Desc}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) (WithinCoCDHControl P) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    P.G₀.CoCDH P.G₁ setup := by
  intro adversary hA
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg B hB) fun n => hCoCDH n B adversary (hw n)

/-- Trivial `0`-query co-CDH adversary outputting `0 : G₀`. -/
@[expose] def coCdhZeroSolver (P : PairingGroupFamily) : P.G₀.CoCDHAdversary P.G₁ :=
  fun _ _ _ _ _ => pure 0

attribute [local fun_prop] PrimeOrderGroupFamily.encCoCDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftZero_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_rightZero_polyTime

/-- `coCdhZeroSolver` is uniform strict PPT. -/
theorem isPPT_coCdhZeroSolver (P : PairingGroupFamily) : (coCdhZeroSolver P).IsPPT := by
  have hd : ComputableInPolyTime (fun x : P.G₀.CoCDHInput P.G₁ => x.groupParameters)
      (P.G₀.encCoCDHInput P.G₁) P.G₀.encDesc := by fun_prop
  exact (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd).isPPTOn.congr fun _ => by
    simp [coCdhZeroSolver, pmf_norm]

/-- `coCdhZeroSolver` runs within a single polynomially bounded finite-control `ControlProfile`
across all `n`. -/
theorem exists_withinCoCDHControl_coCdhZeroSolver (P : PairingGroupFamily) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinCoCDHControl P n B (coCdhZeroSolver P) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_coCdhZeroSolver P)

/-- On fixed group description `d` of prime order `q`, `coCdhZeroSolver` succeeds in `coCdhGame`
with exact probability `(2 * q - 1) / q ^ 2` (matching `α = 0 ∨ β = 0`). -/
theorem succProbability_coCdhGame_zeroSolver_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (n : ℕ) :
    Game.succProbability (P.G₀.coCdhGame P.G₁ (fun _ => PMF.pure d) (coCdhZeroSolver P) n) =
      ((2 * P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let q : ℕ := P.G₀.order d
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (P.G₀.prime_order d).ne_zero
  have hq_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hq_ge : 1 ≤ q := (P.G₀.prime_order d).one_le
  have hiff (α β : ZMod q) :
      ((0 : P.G₀.Carrier d) = (α * β) • P.G₀.generator d) ↔ α = 0 ∨ β = 0 := by
    rw [eq_comm, ← zero_smul (ZMod q) (P.G₀.generator d),
      (P.G₀.smul_generator_injective d).eq_iff, mul_eq_zero]
  have hinner (α : ZMod (P.G₀.order d)) :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
        PMF.pure (decide ((0 : P.G₀.Carrier d) = (α * β) • P.G₀.generator d))) true =
        if α = 0 then 1 else (q : ℝ≥0∞)⁻¹ := by
    split_ifs with hα
    · subst hα
      simp
    · rw [PMF.bind_apply, tsum_eq_single (0 : ZMod (P.G₀.order d))]
      · simp [PMF.uniformOfFintype_apply, ZMod.card, q]
      · intro β hβ
        have hfalse : decide ((0 : P.G₀.Carrier d) = (α * β) • P.G₀.generator d) = false := by
          simp [hiff, hα, hβ]
        simp [hfalse]
  have hprob : P.G₀.coCdhGame P.G₁ (fun _ => PMF.pure d) (coCdhZeroSolver P) n true =
      ((2 * q - 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ^ 2 := by
    simp only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup, coCdhExperiment, coCdhZeroSolver,
      Cslib.ProbComp.eval_uniform, pmf_norm]
    rw [Probability.PMF.uniformOfFintype_bind_apply, ZMod.card]
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), ite_eq_left rfl,
      Finset.sum_congr rfl (g := fun _ => (q : ℝ≥0∞)⁻¹) fun x hx =>
        ite_eq_right (Finset.mem_erase.mp hx).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_add, mul_one]
    nth_rw 1 [show (q : ℝ≥0∞)⁻¹ = (q : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hq_ne hq_top, one_mul]]
    rw [mul_left_comm (q : ℝ≥0∞)⁻¹, ← add_mul, ← Nat.cast_add,
      show q + (q - 1) = 2 * q - 1 by omega, div_eq_mul_inv, sq,
      ENNReal.mul_inv (Or.inl hq_ne) (Or.inl hq_top)]
  apply ENNReal.coe_injective
  rw [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), hprob,
    ENNReal.coe_div (by exact_mod_cast pow_ne_zero 2 (P.G₀.prime_order d).ne_zero)]
  simp [q]

/-- Across any setup producing groups of order at most `M`, `coCdhZeroSolver` succeeds in
`coCdhGame` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_le_succProbability_coCdhGame_zeroSolver (P : PairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) {n M : ℕ} (hM : ∀ d ∈ (setup n).support, P.G₀.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤ Game.succProbability (P.G₀.coCdhGame P.G₁ setup (coCdhZeroSolver P) n) := by
  classical
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup, coCdhExperiment, coCdhZeroSolver,
    pmf_norm, ENNReal.coe_natCast]
  refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have h0 : (M : ℝ≥0∞)⁻¹ ≤ (P.G₀.order d : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))
  refine h0.trans ?_
  simp only [Cslib.ProbComp.eval_uniform, pmf_norm]
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (0 : ZMod (P.G₀.order d)))
  rw [PMF.uniformOfFintype_apply, ZMod.card]
  have hsum : (∑' a : ZMod (P.G₀.order d),
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))) a *
        PMF.pure (decide ((0 : P.G₀.Carrier d) = (0 * a) • P.G₀.generator d)) true)) = 1 := by
    simp only [zero_mul, zero_smul, decide_true, PMF.pure_apply, ↓reduceIte, mul_one,
      PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast (P.G₀.prime_order d).ne_zero)
      (ENNReal.natCast_ne_top _)
  rw [PMF.bind_apply, hsum, mul_one]

/-- Any `Within` predicate admitting `coCdhZeroSolver P` at `(n, r)` cannot satisfy
`Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) Within ε` below `(M : ℝ≥0)⁻¹` when every group in
`(setup n).support` has order at most `M`. -/
theorem not_cocdh_succWithin_of_zeroSolver (P : PairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc)
    {Resource : Type*} {Within : ℕ → Resource → P.G₀.CoCDHAdversary P.G₁ → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n M : ℕ} {r : Resource}
    (hw : Within n r (coCdhZeroSolver P))
    (hM : ∀ d ∈ (setup n).support, P.G₀.order d ≤ M)
    (hε : ε n r < (M : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (P.G₀.coCdhGame P.G₁ setup) Within ε :=
  Game.SuccWithin.not_of_lt n r (coCdhZeroSolver P) hw
    (hε.trans_le (inv_le_succProbability_coCdhGame_zeroSolver P setup hM))

-- Checked input-reading non-vacuity witness for `WithinCoCDHControl`: adds `leftZero` and
-- `rightZero` in `G₀` under `groupParameters`, reading the encoded group parameters and elements
-- across all `n`.
private example (P : PairingGroupFamily) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinCoCDHControl P n B fun _ _ u₀ _ v₀ => pure (u₀ + v₀) := by
  refine exists_withinControlProfile_of_isPPTOn ?_
  have hd : ComputableInPolyTime (fun x : P.G₀.CoCDHInput P.G₁ => x.groupParameters)
      (P.G₀.encCoCDHInput P.G₁) P.G₀.encDesc := by fun_prop
  have hu₀ : ComputableInPolyTime
      (fun x : P.G₀.CoCDHInput P.G₁ => P.G₀.encode x.groupParameters x.leftZero)
      (P.G₀.encCoCDHInput P.G₁) encBits := by fun_prop
  have hv₀ : ComputableInPolyTime
      (fun x : P.G₀.CoCDHInput P.G₁ => P.G₀.encode x.groupParameters x.rightZero)
      (P.G₀.encCoCDHInput P.G₁) encBits := by fun_prop
  have hadd := PrimeOrderGroupFamily.computableInPolyTime_encode_add hd hu₀ hv₀
  exact hadd.isPPTOn.congr fun _ => by simp [pmf_norm]

end Cslib.Crypto.PairingGroupFamily

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.Probability.ControlTime Cslib.OracleComp Cslib.Crypto.Protocols
  Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.PairingGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete generalized KOSK BGLS bounds and co-CDH recovery -/

section ConcreteKOSK

/-- Concrete Coron co-CDH loss bound for generalized KOSK BGLS (composed through
`wordKoskToSingleForger` and `blsBankedCoCDHAdversary`), parameterized by the single-signer BLS
saved-coin budget `budget`, security parameter `n`, and co-CDH success probability `εCoCDH`. -/
@[expose] noncomputable def bglsKoskConcreteError (budget n : ℕ) (εCoCDH : ℝ) : ℝ :=
  3 * ((2 * (budget + 1) : ℕ) : ℝ) * (εCoCDH + ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) +
    3 / 2 ^ n

/-- Concrete zero-multiplicative-loss KOSK-to-single-BLS reduction for a fixed replay machine
`(machine, c, e, keyC, keyD)` at parameter `n`: reduces `wordKoskGame` to `wordEufCmaGame` of
`P.blsNativeROMScheme n (description n)` on `wordKoskToSingleForger` with `2 / 2 ^ n` key-sampling
slack. -/
theorem succProbability_wordKoskGame_le_wordEufCmaGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (P.G₁.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hreplay : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF
            (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier (description n)) q)) s,
        ProbOracleComp.runWith handler
            (routeWordProgram
              ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩ (A n pk)) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (OracleComp.interpret handler
              (decWordKoskForgery.decode <$>
                OracleComp.interpret
                  (fun req => wordQuery
                    ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
                    req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, pk, coins)))).run s) :
    let replyLimit (m : ℕ) : ℕ := P.G₀.elemLenBound (description m)
    (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
      (Game.succProbability (wordEufCmaGame
        ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
        (P.blsNativeROMScheme n (description n))
        (wordKoskToSingleForger P description replyLimit A n)) : ℝ) + 2 / 2 ^ n := by
  intro replyLimit
  let d := description n
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let idealBLS := { P.blsNativeROMScheme n d with keyGen := P.G₁.toFamily.schnorrIdealKeyGen d }
  have h3 := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp
      ((P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).bind_left _ : CloseTo
        (wordEufCmaGame digestEnc idealBLS (wordKoskToSingleForger P description replyLimit A n))
        (wordEufCmaGame digestEnc (P.blsNativeROMScheme n d)
          (wordKoskToSingleForger P description replyLimit A n)) ((1 : ℝ≥0) / 2 ^ n : ℝ≥0))))
  calc (Game.succProbability (wordKoskGame P n d (A n)) : ℝ)
      ≤ (Game.succProbability (koskGame P.toPairingGroupFamily d
          (savedCoinBudget c e keyC keyD n)
          (savedCoinKoskForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n :=
        succProbability_wordKoskGame_le_koskGame P n d A machine c e keyC keyD hkey
          (fun pk hpk => hreplay pk hpk)
    _ ≤ (Game.succProbability (wordEufCmaGame digestEnc idealBLS
          (wordKoskToSingleForger P description replyLimit A n)) : ℝ) + 1 / 2 ^ n := by
        dsimp only [idealBLS, d, digestEnc]
        rw [wordEufCmaGame_wordKoskToSingleForger_eq_typed P description replyLimit A machine c e
          keyC keyD n (P.G₀.length_encode_le_elemLenBound (description n)) hkey
          (fun pk hpk => hreplay pk hpk)]
        exact add_le_add (mod_cast succProbability_koskGame_le_single P.toPairingGroupFamily
          (description n) (savedCoinBudget c e keyC keyD n)
          (savedCoinKoskForger P (description n) machine c e keyC keyD n))
          le_rfl
    _ ≤ ((Game.succProbability (wordEufCmaGame digestEnc (P.blsNativeROMScheme n d)
          (wordKoskToSingleForger P description replyLimit A n)) : ℝ) +
          ((1 : ℝ≥0) / 2 ^ n : ℝ)) + 1 / 2 ^ n := add_le_add h3 le_rfl
    _ = _ := by
        push_cast
        ring

/-- **Unpacked `ComputesOracleInTime` KOSK-to-BLS concrete reduction certificate:** unpacking a
polynomially bounded `ComputesOracleInTime` word KOSK forger once outside `∀ n` produces the
uniform `IsOraclePPT` reduced BLS forger `wordKoskToSingleForger` together with the explicit
`+ 2 / 2 ^ n` reduction inequality for all `n`. -/
theorem exists_wordKoskToSingleForger_reduction_of_computesOracleInTime
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {t : ℕ → ℕ → ℕ} {A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery}
    (ht : PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry t))
    (hcomp : ComputesOracleInTime encWordKoskForgery t A) :
    let replyLimit (m : ℕ) : ℕ := P.G₀.elemLenBound (description m)
    IsOraclePPT (encProd encBits encBits) (wordKoskToSingleForger P description replyLimit A) ∧
      ∀ n : ℕ,
        (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
          (Game.succProbability (wordEufCmaGame
            ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
            (P.blsNativeROMScheme n (description n))
            (wordKoskToSingleForger P description replyLimit A n)) : ℝ) + 2 / 2 ^ n := by
  intro replyLimit
  have hA : IsOraclePPT encWordKoskForgery A :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTime.mpr ⟨t, ht, hcomp⟩
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using hdesc.polyBounded_length.exists_le)
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_keyLenBound_G₁ P.toPairingGroupFamily description hdescPB
  obtain ⟨k, Control, _, machine, c, e, _, hreplay⟩ :=
    exists_savedRawWordReplay decWordKoskForgery keyC keyD hA
  refine ⟨isOraclePPT_wordKoskToSingleForger P hdesc
      (P.G₀.computableInPolyTime_elemLenBound hdesc) hA,
    fun n => succProbability_wordKoskGame_le_wordEufCmaGame P description A machine c e keyC keyD n
      (hkey n) (fun pk hpk => hreplay n pk hpk (P.G₀.Carrier (description n)) _)⟩

/-- `blsBankedCoCDHAdversary` runs within a single polynomially bounded finite-control
`ControlProfile` under `WithinCoCDHControl P.toPairingGroupFamily` across all `n`. -/
theorem exists_withinCoCDHControl_blsBankedCoCDHAdversary (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinCoCDHControl P.toPairingGroupFamily n B
        (P.blsBankedCoCDHAdversary machine c e keyC keyD) :=
  exists_withinControlProfile_of_isPPTOn (P.isPPT_blsBankedCoCDHAdversary machine c e keyC keyD)

/-- **Concrete finite-control generalized KOSK BGLS security from `WithinCoCDHControl`:** any
concrete finite-control co-CDH bound `εCoCDH` yields, for each `IsOraclePPT` KOSK forger `A`, a
single polynomial budget `(c, e, keyC, keyD)` and single `ControlProfile` `B` (all independent of
`n`) such that `wordKoskGame` succeeds with probability at most `bglsKoskConcreteError
(savedCoinBudget c e keyC keyD n) n (εCoCDH n B)`. -/
theorem succProbability_wordKoskGame_le_of_cocdhControlWithin
    (P : DecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    {εCoCDH : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) εCoCDH)
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery}
    (hA : IsOraclePPT encWordKoskForgery A) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ n : ℕ,
        (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
          bglsKoskConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B) := by
  obtain ⟨keyC, keyD, hkey⟩ := DecodablePairingGroupFamily.exists_keyLenBound_G₁
    P.toPairingGroupFamily description
    (polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using hdesc.polyBounded_length.exists_le))
  obtain ⟨k₁, Control₁, _, machine₁, c₁, e₁, _, hreplay₁⟩ :=
    exists_savedRawWordReplay decWordKoskForgery keyC keyD hA
  have hgen : ∀ n keys,
      keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n (description n))).support →
        keys.1.length ≤ keyC * (n + 1) ^ keyD := fun n keys hkeys => by
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
    dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hkeys
    obtain ⟨α, _, rfl⟩ := hkeys
    exact hkey n (α • P.G₁.generator (description n))
  obtain ⟨k, Control, hfin, machine, c, e, -, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger
      (gen := fun n => P.G₁.toFamily.schnorrSigKeyGen n (description n)) hgen
      (isOraclePPT_wordKoskToSingleForger P hdesc
        (P.G₀.computableInPolyTime_elemLenBound hdesc) hA)
  obtain ⟨B, hB, hwB⟩ :=
    exists_withinCoCDHControl_blsBankedCoCDHAdversary P machine c e keyC keyD
  refine ⟨c, e, keyC, keyD, B, hB, fun n => ?_⟩
  let d := description n
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let Aword := savedCoinForger machine digestEnc c e keyC keyD n
  let budget := savedCoinBudget c e keyC keyD n
  let adv := P.blsBankedCoCDHAdversary machine c e keyC keyD
  have hkosk := succProbability_wordKoskGame_le_wordEufCmaGame P description A machine₁
    c₁ e₁ keyC keyD n (hkey n) (fun pk hpk => hreplay₁ n pk hpk (P.G₀.Carrier d) _)
  obtain ⟨hcb, heqGame⟩ := hgame n (P.G₀.Carrier d) digestEnc (P.blsNativeROMScheme n d) rfl
  let Atyped := P.blsDecodedForger d Aword
  have hcoron := P.toPairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw
    d Atyped (P.callBounded_blsDecodedForger d hcb)
    (ProbComp.eval (ProbComp.sampleDyadicCoin budget 1)) (a := (dyadicSize budget : ℝ))
    (by simp [ProbComp.eval_sampleDyadicCoin_true_toReal,
      Nat.min_eq_right (dyadicSize_pos budget), one_div])
    (by exact_mod_cast lt_dyadicSize budget)
    ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
    (P.G₀.closeTo_uniform_sampleExp n d)
  rw [← P.coCdhGame_blsBankedCoCDHAdversary_eq description machine c e keyC keyD n,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat, mul_one_div] at hcoron
  have hdy : (dyadicSize budget : ℝ) ≤ (2 * (budget + 1) : ℕ) := by
    exact_mod_cast dyadicSize_le budget
  have hε := NNReal.coe_le_coe.mpr (hCoCDH n B adv (hwB n))
  have h0 : (Game.succProbability (wordKoskGame P n d (A n)) : ℝ) ≤
      (Game.succProbability (eufCmaGame (P.blsNativeROMScheme n d) Aword) : ℝ) + 2 / 2 ^ n := by
    simpa [d, digestEnc, heqGame] using hkosk
  unfold bglsKoskConcreteError
  calc (Game.succProbability (wordKoskGame P n d (A n)) : ℝ)
      ≤ (2.72 * (dyadicSize budget : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n) + 2 / 2 ^ n :=
        h0.trans (add_le_add
          ((P.succProbability_eufCmaGame_blsNativeROMScheme_le n d Aword).trans
            (add_le_add hcoron le_rfl)) le_rfl)
    _ ≤ (3 * ((2 * (budget + 1) : ℕ) : ℝ) *
          ((εCoCDH n B : ℝ) + ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n) +
          2 / 2 ^ n := by gcongr; norm_num
    _ = _ := by ring

/-- Recover asymptotic `WordKoskEUFCMA` from concrete `WithinCoCDHControl` bounds negligible
along every polynomially bounded step profile. -/
theorem wordKoskEufCma_of_cocdhControlWithin (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    WordKoskEUFCMA P description :=
  CoCDH.wordKoskEufCma_bgls P (cocdh_of_controlWithin P.toPairingGroupFamily hCoCDH hneg) hdesc

/-- Recover asymptotic `WordKoskEUFCMA` directly from a concrete `(WithinTimeAndQueries, ε)`
bound negligible along polynomial time and query schedules (concrete-to-asymptotic direction;
`WithinTimeAndQueries` leaves finite-control size unbounded under `#5285`). -/
theorem wordKoskEufCma_of_timeAndQueryBounded (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (h : Game.SuccWithin (fun forger n => wordKoskGame P n (description n) (forger n))
      (Game.WithinTimeAndQueries encWordKoskForgery) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    WordKoskEUFCMA P description :=
  Game.Indistinguishable.of_timeAndQueryBounded ε
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr h) hneg

end ConcreteKOSK

/-! ### Concrete distinct-message BGLS bounds and co-CDH recovery -/

section ConcreteDistinct

/-- Concrete Coron co-CDH loss bound for distinct-message BGLS aggregate unforgeability,
parameterized by the saved-coin budget `budget`, security parameter `n`, and co-CDH success
probability `εCoCDH`. -/
@[expose] noncomputable def bglsDistinctConcreteError (budget n : ℕ) (εCoCDH : ℝ) : ℝ :=
  3 * ((2 * (budget + budget + 1) : ℕ) : ℝ) *
    (εCoCDH + ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n

/-- `bglsDistinctBankedCoCDHAdversary` runs within a single polynomially bounded finite-control
`ControlProfile` under `WithinCoCDHControl P.toPairingGroupFamily` across all `n` whenever
`ψEncoded` is polynomial-time computable. -/
theorem exists_withinCoCDHControl_bglsDistinctBankedCoCDHAdversary
    (P : BiDecodablePairingGroupFamily) {ψEncoded : P.G₀.Desc × List Bool → List Bool}
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinCoCDHControl P.toPairingGroupFamily n B
        (bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD) :=
  exists_withinControlProfile_of_isPPTOn
    (isPPT_bglsDistinctBankedCoCDHAdversary P hψPoly machine c e keyC keyD)

/-- Fixed-machine concrete distinct-message BGLS bound for a saved-coin replay machine
`(machine, c, e, keyC, keyD)` at parameter `n`, in terms of the co-CDH success probability of
`bglsDistinctBankedCoCDHAdversary`. -/
theorem succProbability_wordDistinctGame_le_coCdh_of_savedReplay
    (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (A : ℕ → List Bool → FunctionOracleComp Bool WordForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (P.G₁.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hreplay : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF
            (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier (description n)) q)) s,
        ProbOracleComp.runWith handler
            (routeWordProgram
              ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩ (A n pk)) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (OracleComp.interpret handler
              (decWordForgery.decode <$>
                OracleComp.interpret
                  (fun req => wordQuery
                    ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
                    req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, pk, coins)))).run s) :
    let budget := savedCoinBudget c e keyC keyD n
    let adv := bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD
    (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
      bglsDistinctConcreteError budget n
        (Game.succProbability
          (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n)) := by
  intro budget adv
  let d := description n
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let coin := ProbComp.eval (ProbComp.sampleDyadicCoin (budget + budget) 1)
  have hcoron := succProbability_distinctGame_le_of_expLaw P.toPairingGroupFamily d (ψ d)
    (hψ d) (N := budget) (savedCoinDistinctForger P d machine c e keyC keyD n)
    (callBounded_savedCoinDistinctForger P d machine c e keyC keyD n) coin
    (a := (dyadicSize (budget + budget) : ℝ))
    (by simp [coin, ProbComp.eval_sampleDyadicCoin_true_toReal,
      Nat.min_eq_right (dyadicSize_pos (budget + budget)), one_div])
    (by exact_mod_cast (lt_dyadicSize (budget + budget)).le)
    ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
    (P.G₀.closeTo_uniform_sampleExp n d)
  rw [← coCdhGame_bglsDistinctBankedCoCDHAdversary_eq P description ψ ψEncoded hψEncoded
    machine c e keyC keyD n, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    mul_one_div] at hcoron
  have hdy : (dyadicSize (budget + budget) : ℝ) ≤ (2 * (budget + budget + 1) : ℕ) := by
    exact_mod_cast dyadicSize_le (budget + budget)
  unfold bglsDistinctConcreteError
  calc (Game.succProbability (wordDistinctGame P n d (A n)) : ℝ)
      ≤ (Game.succProbability (distinctGame P.toPairingGroupFamily d budget
          (savedCoinDistinctForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n :=
        succProbability_wordDistinctGame_le_distinctGame P n d A machine c e keyC keyD
          hkey (fun pk hpk => hreplay pk hpk)
    _ ≤ 2.72 * (dyadicSize (budget + budget) : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n :=
        add_le_add hcoron le_rfl
    _ ≤ _ := by
        gcongr
        norm_num

/-- **Concrete finite-control distinct-message BGLS security from `WithinCoCDHControl`:** any
concrete finite-control co-CDH bound `εCoCDH` yields, for each `IsOraclePPT` distinct-message
forger `A`, a single polynomial budget `(c, e, keyC, keyD)` and single `ControlProfile` `B` (all
independent of `n`) such that `wordDistinctGame` succeeds with probability at most
`bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B)`. -/
theorem succProbability_wordDistinctGame_le_of_cocdhControlWithin
    (P : BiDecodablePairingGroupFamily) {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    {εCoCDH : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) εCoCDH)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {A : ℕ → List Bool → FunctionOracleComp Bool WordForgery}
    (hA : IsOraclePPT encWordForgery A) :
    ∃ (c e keyC keyD : ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧
      ∀ n : ℕ,
        (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
          bglsDistinctConcreteError (savedCoinBudget c e keyC keyD n) n (εCoCDH n B) := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    DecodablePairingGroupFamily.exists_keyLenBound_G₁ P.toPairingGroupFamily description
      hdescription
  obtain ⟨k, Control, _, machine, c, e, _, hreplay⟩ :=
    exists_savedRawWordReplay decWordForgery keyC keyD hA
  obtain ⟨B, hB, hwB⟩ :=
    exists_withinCoCDHControl_bglsDistinctBankedCoCDHAdversary P hψPoly machine c e keyC keyD
  refine ⟨c, e, keyC, keyD, B, hB, fun n => ?_⟩
  let adv := bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD
  have hle := succProbability_wordDistinctGame_le_coCdh_of_savedReplay P description ψ hψ ψEncoded
    hψEncoded A machine c e keyC keyD n (hkey n)
    (fun pk hpk => hreplay n pk hpk (P.G₀.Carrier (description n)) _)
  have hε : (Game.succProbability
      (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) ≤ (εCoCDH n B : ℝ) :=
    NNReal.coe_le_coe.mpr (hCoCDH n B adv (hwB n))
  refine hle.trans ?_
  unfold bglsDistinctConcreteError
  gcongr

/-- Recover asymptotic `WordDistinctEUFCMA` from concrete `WithinCoCDHControl` bounds negligible
along every polynomially bounded step profile. -/
theorem wordDistinctEufCma_of_cocdhControlWithin (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hCoCDH : Game.SuccWithin (P.G₀.coCdhGame P.G₁ fun n => PMF.pure (description n))
      (WithinCoCDHControl P.toPairingGroupFamily) ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    WordDistinctEUFCMA P description :=
  CoCDH.wordDistinctEufCma_bgls P ψ hψ ψEncoded hψEncoded hψPoly
    (cocdh_of_controlWithin P.toPairingGroupFamily hCoCDH hneg) hdescription

/-- Recover asymptotic `WordDistinctEUFCMA` directly from a concrete `(WithinTimeAndQueries, ε)`
bound negligible along polynomial time and query schedules (concrete-to-asymptotic direction;
`WithinTimeAndQueries` leaves finite-control size unbounded under `#5285`). -/
theorem wordDistinctEufCma_of_timeAndQueryBounded (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ε : ℕ → ℕ × ℕ → ℝ≥0)
    (h : Game.SuccWithin (fun forger n => wordDistinctGame P n (description n) (forger n))
      (Game.WithinTimeAndQueries encWordForgery) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    WordDistinctEUFCMA P description :=
  Game.Indistinguishable.of_timeAndQueryBounded ε
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr h) hneg

end ConcreteDistinct

/-! ### Rogue-key refutations, `ms.Nodup` separation, and `0`-query baselines -/

section Refutations

/-- Native word-level unrestricted BGLS aggregate EUF-CMA game (without `ms.Nodup` or KOSK key
certification): accepts iff `AggregateSignature.asigFresh` holds, all public keys are canonical
`G₁` encodings, and `wordAggregateVerify` accepts on the shared lazy random oracle. -/
@[expose] noncomputable def wordUnrestrictedGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (forger : List Bool → FunctionOracleComp Bool WordForgery) : Game := do
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let ⟨forged, cache, signed⟩ ←
    ProbOracleComp.runWith (ROMSignature.handler (P.blsNativeROMScheme n d) sk)
      (routeWordProgram digestEnc (forger pk)) ([], [])
  let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
    (hashAll P.toPairingGroupFamily d forged.ms)).run cache
  return AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    forged.pks.all (fun pk' => P.isElem₁ (d, pk')) &&
    wordAggregateVerify P.toDecodablePairingGroupFamily d forged.pks hs.1 forged.sig

/-- Explicit `0`-query word-level rogue-key forger: given challenge key word `pk`, outputs
`pks = [pk, -pk]`, duplicate message `ms = [[], []]`, and zero signature `0 : G₀`. -/
@[expose] def wordRogueKeyForger (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc) :
    ℕ → List Bool → FunctionOracleComp Bool WordForgery :=
  fun n pk =>
    let d := description n
    pure ⟨[pk, P.G₁.smul (d, P.G₀.order d - 1, pk)], [[], []], P.G₀.encode d 0⟩

/-- `wordRogueKeyForger` makes zero oracle queries on every input (`Game.WithinAllQueries`). -/
theorem withinAllQueries_wordRogueKeyForger (P : PairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) :
    Game.WithinAllQueries n 0 (wordRogueKeyForger P description) := fun _ =>
  OracleComp.IsCostBounded.pure _ 0

/-- `wordRogueKeyForger` is uniform strict oracle PPT whenever `description` is computable in
polynomial time. -/
theorem isOraclePPT_wordRogueKeyForger (P : PairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsOraclePPT encWordForgery (wordRogueKeyForger P description) := by
  have hcomp : ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        let d := description x.1
        WordForgery.mk [x.2, P.G₁.smul (d, P.G₀.order d - 1, x.2)] [[], []] (P.G₀.encode d 0))
      (encProd encUnary encBits) encWordForgery := by
    have _ := P.G₀.computableInPolyTime_order.comp (hdesc.comp (.fst encUnary encBits))
    have _ := P.G₁.computableInPolyTime_smul
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
      (F := P.G₀) (hdesc.comp (.fst encUnary encBits))
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- **Exact probability-one rogue-key attack in `wordUnrestrictedGame`:** `wordRogueKeyForger`
succeeds with exact probability `1` (`PMF.pure true`) and `0` queries. -/
theorem wordUnrestrictedGame_rogueKeyForger_eq_pure_true (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] (n : ℕ) :
    wordUnrestrictedGame P n (description n)
        (wordRogueKeyForger P.toPairingGroupFamily description n) =
      PMF.pure true := by
  let d := description n
  unfold wordUnrestrictedGame
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ⟨pk, sk⟩ hkeys => ?_
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, -, hα⟩ := hkeys
  let α' : ZMod (P.G₀.order d) := α
  let pkElem : P.G₁.Carrier d := α' • P.G₁.generator d
  have hα' : P.G₁.encode d pkElem = pk := by
    simpa [pkElem, α', PrimeOrderGroupFamily.Companion.toFamily] using congrArg Prod.fst hα
  rw [← hα']
  have hneg : P.G₁.smul (d, P.G₀.order d - 1, P.G₁.encode d pkElem) = P.G₁.encode d (-pkElem) := by
    rw [P.G₁.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul]
  have he₁_pk : P.isElem₁ (d, P.G₁.encode d pkElem) = true := P.G₁Dec.isElem_encode d pkElem
  have he₁_neg : P.isElem₁ (d, P.G₁.encode d (-pkElem)) = true :=
    P.G₁Dec.isElem_encode d (-pkElem)
  have he₀_zero : P.isElem₀ (d, P.G₀.encode d 0) = true :=
    P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
  have h₁ : (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [] =
      (PMF.uniformOfFintype (P.G₀.Carrier d)).bind fun c => PMF.pure (c, [([], c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  have h₂ : ∀ c : P.G₀.Carrier d,
      (ROMSignature.oracle (P.G₀.Carrier d) ([] : List Bool)).run [([], c)] =
        PMF.pure (c, [([], c)]) :=
    fun c => ROMSignature.run_oracle_of_lookup_eq_some (by simp)
  dsimp only [d] at hneg he₁_pk he₁_neg he₀_zero h₁ h₂ ⊢
  simp only [wordRogueKeyForger, ROMSignature.routeWordProgram, OracleComp.interpret_pure,
    ProbOracleComp.runWith_pure, hashAll, interp_norm]
  rw [hneg]
  simp [h₁, h₂, he₁_pk, he₁_neg, he₀_zero, AggregateSignature.asigFresh, wordAggregateVerify,
    P.pairEncoded_encode, P.GT.add_encode, PMF.bind_const]

/-- **`ms.Nodup` rogue-key separation:** the exact same `0`-query `wordRogueKeyForger` fails with
exact probability `0` (`PMF.pure false`) in `wordDistinctGame` because `ms = [[], []]` is not
pairwise distinct. -/
theorem wordDistinctGame_wordRogueKeyForger_eq_pure_false (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] (n : ℕ) :
    wordDistinctGame P n (description n)
        (wordRogueKeyForger P.toPairingGroupFamily description n) =
      PMF.pure false := by
  simp [wordDistinctGame, wordRogueKeyForger, ROMSignature.routeWordProgram,
    ProbOracleComp.runWith_pure, interp_norm, pmf_norm, hashAll]

/-- Concrete rogue-key refutation for fixed-group typed `unrestrictedGame` over any resource
predicate `Within` admitting `fun _ => rogueKeyForger P d` at some `(n, r)` with `ε n r < 1`. -/
theorem not_unrestrictedGame_succWithin_of_lt_one (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Forger P d) → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : Within n r fun _ => rogueKeyForger P d) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun A _ => unrestrictedGame P d (A 0)) Within ε :=
  Game.SuccWithin.not_of_lt n r (fun _ => rogueKeyForger P d) hw
    (by simpa [succProbability_unrestrictedGame_rogueKeyForger_eq_one P d] using hε)

/-- Concrete rogue-key refutation for word-level `wordUnrestrictedGame` over any resource
predicate `Within` admitting `wordRogueKeyForger` (e.g. `Game.WithinAllQueries` or
`Game.WithinTimeAndQueries`) at some `(n, r)` with `ε n r < 1`. -/
theorem not_wordUnrestrictedGame_succWithin_of_lt_one (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → List Bool → FunctionOracleComp Bool WordForgery) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordRogueKeyForger P.toPairingGroupFamily description))
    (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun forger m => wordUnrestrictedGame P m (description m) (forger m))
      Within ε := by
  refine Game.SuccWithin.not_of_lt n r (wordRogueKeyForger P.toPairingGroupFamily description) hw ?_
  rw [wordUnrestrictedGame_rogueKeyForger_eq_pure_true]
  simpa [Game.succProbability] using hε

/-- Asymptotic refutation of unrestricted plain BGLS aggregate EUF-CMA against uniform strict
oracle-PPT word forgers whenever `description` is computable in polynomial time. -/
theorem not_wordUnrestrictedEUFCMA (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    ¬ Game.Indistinguishable
      (fun (forger : ℕ → List Bool → FunctionOracleComp Bool WordForgery) n =>
        wordUnrestrictedGame P n (description n) (forger n))
      (fun _ _ => PMF.pure false) (IsOraclePPT encWordForgery) := by
  intro hind
  have hneg := Game.Indistinguishable.negligible_succProbability hind
    (wordRogueKeyForger P.toPairingGroupFamily description)
    (isOraclePPT_wordRogueKeyForger P.toPairingGroupFamily hdesc)
  have hconst : (fun n => Game.succProbability
      (wordUnrestrictedGame P n (description n)
        (wordRogueKeyForger P.toPairingGroupFamily description n))) = fun _ => 1 := by
    funext n
    rw [wordUnrestrictedGame_rogueKeyForger_eq_pure_true]
    simp [Game.succProbability]
  exact not_negligible_const one_ne_zero (hconst ▸ hneg)

/-- Trivial `0`-query word KOSK forger outputting `([pk], [[]], [none], 0 : G₀)`. -/
@[expose] def wordKoskZeroSigForger (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc) :
    ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery :=
  fun n pk => pure ⟨[pk], [[]], [none], P.G₀.encode (description n) 0⟩

/-- Trivial `0`-query word distinct-message forger outputting `([pk], [[]], 0 : G₀)`. -/
@[expose] def wordDistinctZeroSigForger (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc) :
    ℕ → List Bool → FunctionOracleComp Bool WordForgery :=
  fun n pk => pure ⟨[pk], [[]], P.G₀.encode (description n) 0⟩

/-- `wordKoskZeroSigForger` makes zero oracle queries (`Game.WithinAllQueries`). -/
theorem withinAllQueries_wordKoskZeroSigForger (P : PairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) :
    Game.WithinAllQueries n 0 (wordKoskZeroSigForger P description) := fun _ =>
  OracleComp.IsCostBounded.pure _ 0

/-- `wordDistinctZeroSigForger` makes zero oracle queries (`Game.WithinAllQueries`). -/
theorem withinAllQueries_wordDistinctZeroSigForger (P : PairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) :
    Game.WithinAllQueries n 0 (wordDistinctZeroSigForger P description) := fun _ =>
  OracleComp.IsCostBounded.pure _ 0

/-- `wordKoskZeroSigForger` is uniform strict oracle PPT whenever `description` is polynomial-time
computable. -/
theorem isOraclePPT_wordKoskZeroSigForger (P : PairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsOraclePPT encWordKoskForgery (wordKoskZeroSigForger P description) := by
  have hcomp : ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        WordKoskForgery.mk [x.2] [[]] [none] (P.G₀.encode (description x.1) 0))
      (encProd encUnary encBits) encWordKoskForgery := by
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
      (F := P.G₀) (hdesc.comp (.fst encUnary encBits))
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

/-- `wordDistinctZeroSigForger` is uniform strict oracle PPT whenever `description` is
polynomial-time computable. -/
theorem isOraclePPT_wordDistinctZeroSigForger (P : PairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    IsOraclePPT encWordForgery (wordDistinctZeroSigForger P description) := by
  have hcomp : ComputableInPolyTime
      (fun x : ℕ × List Bool =>
        WordForgery.mk [x.2] [[]] (P.G₀.encode (description x.1) 0))
      (encProd encUnary encBits) encWordForgery := by
    have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero
      (F := P.G₀) (hdesc.comp (.fst encUnary encBits))
    realize_ppt
  exact (hcomp.isOraclePPTOn (Operation := Bool)).congr fun _ _ _ _ => rfl

private theorem inv_le_succProbability_wordZeroSig_aux (P : BiDecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (acc : List Bool → List (P.G₀.Carrier d) → Bool)
    (hacc : ∀ u : P.G₁.Carrier d, acc (P.G₁.encode d u) [0] = true) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability (do
        let (pk, _) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
        let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (hashAll P.toPairingGroupFamily d [[]])).run []
        return acc pk hs.1) := by
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    rw [← Nat.card_eq_fintype_card]
    exact P.G₀.card_carrier d
  have hne : (P.G₀.order d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero
  have hge : (((P.G₀.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) ≤
      (do
        let (pk, _) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
        let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (hashAll P.toPairingGroupFamily d [[]])).run []
        return acc pk hs.1) true := by
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine PMF.le_bind_apply_on_support _ fun k hk => ?_
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hk
    obtain ⟨α, -, rfl⟩ := hk
    simp only [hashAll, List.mapM_cons, List.mapM_nil, interp_norm, StateT.run_bind,
      StateT.run_pure, ROMSignature.oracle, pmf_norm]
    dsimp only [StateT.run]
    simp only [Cslib.memoize, List.lookup_nil, pmf_norm, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
    simp only [hacc, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply, PMF.pure_apply, hcard,
      ENNReal.coe_inv hne, ENNReal.coe_natCast, le_rfl]
  rw [Game.succProbability]
  exact ENNReal.coe_le_coe.mp (hge.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)

/-- `wordKoskZeroSigForger` succeeds in `wordKoskGame` with probability at least `(order d)⁻¹`. -/
theorem inv_le_succProbability_wordKoskGame_zeroSig (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] (n : ℕ) :
    (P.G₀.order (description n) : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordKoskGame P.toDecodablePairingGroupFamily n (description n)
        (wordKoskZeroSigForger P.toPairingGroupFamily description n)) := by
  let d := description n
  have he : P.isElem₀ (d, P.G₀.encode d 0) = true :=
    P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
  simpa only [wordKoskGame, wordKoskZeroSigForger, routeWordProgram, ProbOracleComp.runWith_pure,
    interp_norm, pmf_norm] using
    inv_le_succProbability_wordZeroSig_aux P n d
      (fun pk hs => wordKoskAdmissible P.toPairingGroupFamily d pk [pk] [[]] [none] [] &&
        wordAggregateVerify P.toDecodablePairingGroupFamily d [pk] hs (P.G₀.encode d 0))
      fun u => by
        simp [wordKoskAdmissible, wordKoskCertified, wordAggregateVerify, he, P.pairEncoded_encode,
          P.GT.add_encode]

/-- `wordDistinctZeroSigForger` succeeds in `wordDistinctGame` with probability at least
`(order d)⁻¹`. -/
theorem inv_le_succProbability_wordDistinctGame_zeroSig (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] (n : ℕ) :
    (P.G₀.order (description n) : ℝ≥0)⁻¹ ≤
      Game.succProbability (wordDistinctGame P n (description n)
        (wordDistinctZeroSigForger P.toPairingGroupFamily description n)) := by
  let d := description n
  have he₀ : P.isElem₀ (d, P.G₀.encode d 0) = true :=
    P.toDecodableG₀.isElem_encode d (0 : P.G₀.Carrier d)
  simpa only [wordDistinctGame, wordDistinctZeroSigForger, routeWordProgram,
    ProbOracleComp.runWith_pure, interp_norm, pmf_norm] using
    inv_le_succProbability_wordZeroSig_aux P n d
      (fun pk hs => decide ([[]] : List (List Bool)).Nodup &&
        AggregateSignature.asigFresh pk [pk] [[]] [] &&
        [pk].all (fun pk' => P.isElem₁ (d, pk')) &&
        wordAggregateVerify P.toDecodablePairingGroupFamily d [pk] hs
          (P.G₀.encode d 0))
      fun u => by
        have he₁ : P.isElem₁ (d, P.G₁.encode d u) = true := P.G₁Dec.isElem_encode d u
        simp [AggregateSignature.asigFresh, he₁, wordAggregateVerify, he₀, P.pairEncoded_encode,
          P.GT.add_encode]

/-- Concrete small-order refutation for `wordKoskGame`: any `Within` predicate admitting
`wordKoskZeroSigForger` at `(n, r)` fails `Game.SuccWithin` below `(order (description n))⁻¹`. -/
theorem not_wordKoskGame_succWithin_of_inv_order (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource →
      (ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordKoskZeroSigForger P.toPairingGroupFamily description))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
      (fun forger m => wordKoskGame P.toDecodablePairingGroupFamily m (description m) (forger m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (wordKoskZeroSigForger P.toPairingGroupFamily description) hw
    (hε.trans_le (inv_le_succProbability_wordKoskGame_zeroSig P description n))

/-- Concrete small-order refutation for `wordDistinctGame`: any `Within` predicate admitting
`wordDistinctZeroSigForger` at `(n, r)` fails `Game.SuccWithin` below
`(order (description n))⁻¹`. -/
theorem not_wordDistinctGame_succWithin_of_inv_order (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → List Bool → FunctionOracleComp Bool WordForgery) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hw : Within n r (wordDistinctZeroSigForger P.toPairingGroupFamily description))
    (hε : ε n r < (P.G₀.order (description n) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (fun forger m => wordDistinctGame P m (description m) (forger m))
      Within ε :=
  Game.SuccWithin.not_of_lt n r (wordDistinctZeroSigForger P.toPairingGroupFamily description) hw
    (hε.trans_le (inv_le_succProbability_wordDistinctGame_zeroSig P description n))

end Refutations

end Cslib.Crypto.BGLS
