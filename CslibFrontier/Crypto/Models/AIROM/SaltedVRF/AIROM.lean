/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.BFROM
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Adaptive Pseudorandomness Reduction Steps for Salted VRFs

This module lifts the concrete `(P, T)`-`BF-ROM` adaptive pseudorandomness bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedVRF.BFROM` to `(S, T)`-`AI-ROM` adversaries via
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`, proving:

* Concrete `(P, slack)` reduction steps for every `1 <= P` and `0 < slack` (both for arbitrary
  `keyGen` and for uniform secret keys with injective `spec.pkOf`, in proof-hitting and publicly
  verifiable proof-extraction forms).
* Asymptotic `Negligible` reduction lifts via `Cslib.Crypto.negligible_iff_eventually_le_inv_pow`
  over the polynomial-factor bit-fixing budget family
  `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))`, avoiding any
  hardwired exponential `P` in the bit-fixing proof-unpredictability assumption.

These conditional `AI-ROM` and asymptotic theorems are reduction steps rather than standalone
computational adaptive pseudorandomness theorems: `AIROMAdversary` is computationally unbounded
(query-bounded only, with no adversary efficiency class or PPT reduction witness), and each theorem
assumes `hHit` or `hForge` directly on `saltedVrfHitExperiment` / `saltedVrfForgeExperiment` for
`A.online σ`. Standalone computational adaptive pseudorandomness for salted VRFs in `AI-ROM`
remains open.

## Main results

* `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_pkProb_of_hit_le`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_hit_le`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_injective_of_hit_le`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_forge_le`,
  `Cslib.Crypto.AIROM.airom_saltedVrf_le_of_forge_le_of_injective`: conditional concrete
  `(S, T)`-`AI-ROM` reduction steps.
* `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_hit_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_injective_of_hit_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_forge`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedVrf_of_forge_injective`: conditional asymptotic
  `AI-ROM` adaptive pseudorandomness reduction lifts.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` Adaptive Pseudorandomness Bounds -/

section ConcreteAIROM

variable {Salt PK SK X Out Proof State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [DecidableEq X]
  [Fintype Out] [Nonempty Out] [Fintype Proof] [DecidableEq Proof]

/-- Conditional `AI-ROM` reduction step (not a standalone adaptive pseudorandomness theorem):
lifts `bfrom_saltedVrf_le_of_pkProb` (general `keyGen` with max public-key probability `pMax`)
assuming `hHit` directly on `saltedVrfHitExperiment` for the computationally unbounded `A.online σ`
(no adversary efficiency class or PPT reduction witness). Standalone computational adaptive
pseudorandomness remains open. -/
public theorem airom_saltedVrf_le_of_pkProb_of_hit_le {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK) {pMax : ℝ}
    (hpMax : ∀ pk : PK, (ProbComp.eval (spec.pkOf <$> keyGen) pk).toReal ≤ pMax)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec keyGen q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec keyGen q A)
      (saltedVrfIdealGame spec keyGen q A) : ℝ) ≤
      (P : ℝ) * pMax / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedVrfRealExperiment spec keyGen q)
    (saltedVrfIdealExperiment spec keyGen q)
    (fun _ hB => isQueryBounded_saltedVrfRealExperiment spec keyGen hB)
    (fun _ hB => (isQueryBounded_saltedVrfIdealExperiment spec keyGen hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedVrf_le_of_pkProb O spec keyGen hpMax (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- Conditional `AI-ROM` reduction step (not a standalone adaptive pseudorandomness theorem):
specializes `airom_saltedVrf_le_of_pkProb_of_hit_le` to arbitrary `keyGen`, assuming `hHit`
directly on `saltedVrfHitExperiment` for the computationally unbounded `A.online σ` (no adversary
efficiency class or PPT reduction witness). Standalone computational adaptive pseudorandomness
remains open. -/
public theorem airom_saltedVrf_le_of_hit_le {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec keyGen q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec keyGen q A)
      (saltedVrfIdealGame spec keyGen q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  simpa only [mul_one] using airom_saltedVrf_le_of_pkProb_of_hit_le spec keyGen (pMax := 1)
    (fun pk => Probability.PMF.toReal_apply_le_one _ pk) A hA hP hslack hHit

/-- Conditional `AI-ROM` reduction step (not a standalone adaptive pseudorandomness theorem):
lifts `bfrom_saltedVrf_le_of_injective` (uniform `sk`, injective `pkOf`) assuming `hHit` directly
on `saltedVrfHitExperiment` for the computationally unbounded `A.online σ` (no adversary efficiency
class or PPT reduction witness). Standalone computational adaptive pseudorandomness remains
open. -/
public theorem airom_saltedVrf_le_of_injective_of_hit_le [Fintype SK] [Nonempty SK] {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (hinj : Function.Injective spec.pkOf)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfHitExperiment spec ($ᵗ SK) q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec ($ᵗ SK) q A)
      (saltedVrfIdealGame spec ($ᵗ SK) q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedVrfRealExperiment spec ($ᵗ SK) q)
    (saltedVrfIdealExperiment spec ($ᵗ SK) q)
    (fun _ hB => isQueryBounded_saltedVrfRealExperiment spec ($ᵗ SK) hB)
    (fun _ hB => (isQueryBounded_saltedVrfIdealExperiment spec ($ᵗ SK) hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedVrf_le_of_injective O spec hinj (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- Conditional `AI-ROM` reduction step (not a standalone adaptive pseudorandomness theorem):
publicly verifiable proof-extraction form for arbitrary `keyGen`, assuming `hForge` directly on
`saltedVrfForgeExperiment` for the computationally unbounded `A.online σ` (no adversary efficiency
class or PPT reduction witness). Standalone computational adaptive pseudorandomness remains
open. -/
public theorem airom_saltedVrf_le_of_forge_le {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (keyGen : ProbComp SK)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hForge : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfForgeExperiment spec keyGen q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec keyGen q A)
      (saltedVrfIdealGame spec keyGen q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedVrf_le_of_hit_le spec keyGen A hA hP hslack fun O σ => by
    rw [bfrom_saltedVrfHit_eq_forge O spec keyGen (A.online σ)]
    exact hForge O σ

/-- Conditional `AI-ROM` reduction step (not a standalone adaptive pseudorandomness theorem):
publicly verifiable proof-extraction form for uniform `sk` and injective `pkOf`, assuming `hForge`
directly on `saltedVrfForgeExperiment` for the computationally unbounded `A.online σ` (no adversary
efficiency class or PPT reduction witness). Standalone computational adaptive pseudorandomness
remains open. -/
public theorem airom_saltedVrf_le_of_forge_le_of_injective [Fintype SK] [Nonempty SK]
    {S q T P : ℕ}
    (spec : SaltedVRFSpec PK SK X Proof) (hinj : Function.Injective spec.pkOf)
    (A : SaltedVRFAdversary Salt PK X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hForge : ∀ (O : BitFixingOracle (SaltedVRFDomain Salt PK X Proof) Out P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedVrfForgeExperiment spec ($ᵗ SK) q)
        (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedVrfRealGame spec ($ᵗ SK) q A)
      (saltedVrfIdealGame spec ($ᵗ SK) q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedVrf_le_of_injective_of_hit_le spec hinj A hA hP hslack fun O σ => by
    rw [bfrom_saltedVrfHit_eq_forge O spec ($ᵗ SK) (A.online σ)]
    exact hForge O σ

end ConcreteAIROM

/-! ### Asymptotic `AI-ROM` Reduction Lifts -/

section Asymptotic

variable {Salt PK SK X Out Proof State : ℕ → Type} {S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
  [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
  [∀ n, Fintype (Proof n)] [∀ n, DecidableEq (Proof n)]

/-- Conditional asymptotic `AI-ROM` reduction step (not a standalone adaptive pseudorandomness
theorem): lifts `airom_saltedVrf_le_of_hit_le` for arbitrary `keyGen` over the polynomial-factor
bit-fixing budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))`, assuming `hHit`
directly on `saltedVrfHitExperiment` for the computationally unbounded `(A n).online σ` (no
adversary efficiency class or PPT reduction witness). Standalone computational adaptive
pseudorandomness remains open. -/
public theorem negligible_airom_saltedVrf_of_hit_le
    (spec : ∀ n, SaltedVRFSpec (PK n) (SK n) (X n) (Proof n))
    (keyGen : ∀ n, ProbComp (SK n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedVrfHitExperiment (spec n) (keyGen n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (spec n) (keyGen n) (q n) (A n))
        (saltedVrfIdealGame (spec n) (keyGen n) (q n) (A n)) := by
  refine negligible_of_airom_poly (T_exp := fun n => (q n + 2) * T n + (q n + 1)) (c := 1)
    (by fun_prop) (fun _ => by positivity) hSalt hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn
    exact advantage_airomGame_le_of_advice_eq_zero (fun O B => by
      simpa using bfrom_saltedVrf_le O (spec n) (keyGen n) B) (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1)) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_natCast] using
      airom_saltedVrf_le_of_hit_le (spec n) (keyGen n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- Conditional asymptotic `AI-ROM` reduction step (not a standalone adaptive pseudorandomness
theorem): lifts `airom_saltedVrf_le_of_injective_of_hit_le` (uniform `sk`, injective `pkOf`),
requiring only `Negligible (S n / (|Salt n| * |SK n|))` and assuming `hHit` directly on
`saltedVrfHitExperiment` for the computationally unbounded `(A n).online σ` (no adversary
efficiency class or PPT reduction witness). Standalone computational adaptive pseudorandomness
remains open. -/
public theorem negligible_airom_saltedVrf_of_injective_of_hit_le
    [∀ n, Fintype (SK n)] [∀ n, Nonempty (SK n)]
    (spec : ∀ n, SaltedVRFSpec (PK n) (SK n) (X n) (Proof n))
    (hinj : ∀ n, Function.Injective (spec n).pkOf)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSSK : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (SK n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedVrfHitExperiment (spec n) ($ᵗ SK n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (spec n) ($ᵗ SK n) (q n) (A n))
        (saltedVrfIdealGame (spec n) ($ᵗ SK n) (q n) (A n)) := by
  refine negligible_of_airom_poly (T_exp := fun n => (q n + 2) * T n + (q n + 1)) (c := 1)
    (by fun_prop) (fun _ => by positivity) hSSK hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn
    exact advantage_airomGame_le_of_advice_eq_zero (fun O B => by
      simpa using bfrom_saltedVrf_le O (spec n) ($ᵗ SK n) B) (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1)) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_natCast] using
      airom_saltedVrf_le_of_injective_of_hit_le (spec n) (hinj n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- Conditional asymptotic `AI-ROM` reduction step (not a standalone adaptive pseudorandomness
theorem): publicly verifiable proof-extraction form for arbitrary `keyGen`, assuming `hForge`
directly on `saltedVrfForgeExperiment` for the computationally unbounded `(A n).online σ` (no
adversary efficiency class or PPT reduction witness). Standalone computational adaptive
pseudorandomness remains open. -/
public theorem negligible_airom_saltedVrf_of_forge
    (spec : ∀ n, SaltedVRFSpec (PK n) (SK n) (X n) (Proof n))
    (keyGen : ∀ n, ProbComp (SK n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hForge : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedVrfForgeExperiment (spec n) (keyGen n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (spec n) (keyGen n) (q n) (A n))
        (saltedVrfIdealGame (spec n) (keyGen n) (q n) (A n)) :=
  negligible_airom_saltedVrf_of_hit_le spec keyGen hq hT hSalt hε A hA fun d =>
    (hForge d).mono fun n hO O σ => by
      rw [bfrom_saltedVrfHit_eq_forge O (spec n) (keyGen n) ((A n).online σ)]
      exact hO O σ

/-- Conditional asymptotic `AI-ROM` reduction step (not a standalone adaptive pseudorandomness
theorem): publicly verifiable proof-extraction form for uniform `sk` and injective `pkOf`, assuming
`hForge` directly on `saltedVrfForgeExperiment` for the computationally unbounded `(A n).online σ`
(no adversary efficiency class or PPT reduction witness). Standalone computational adaptive
pseudorandomness remains open. -/
public theorem negligible_airom_saltedVrf_of_forge_injective
    [∀ n, Fintype (SK n)] [∀ n, Nonempty (SK n)]
    (spec : ∀ n, SaltedVRFSpec (PK n) (SK n) (X n) (Proof n))
    (hinj : ∀ n, Function.Injective (spec n).pkOf)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSSK : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (SK n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (PK n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hForge : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedVRFDomain (Salt n) (PK n) (X n) (Proof n)) (Out n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedVrfForgeExperiment (spec n) ($ᵗ SK n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedVrfRealGame (spec n) ($ᵗ SK n) (q n) (A n))
        (saltedVrfIdealGame (spec n) ($ᵗ SK n) (q n) (A n)) :=
  negligible_airom_saltedVrf_of_injective_of_hit_le spec hinj hq hT hSSK hε A hA fun d =>
    (hForge d).mono fun n hO O σ => by
      rw [bfrom_saltedVrfHit_eq_forge O (spec n) ($ᵗ SK n) ((A n).online σ)]
      exact hO O σ

end Asymptotic

end Cslib.Crypto.AIROM
