/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CPA
public import CslibFrontier.Crypto.Models.AIROM.SaltedKEM.CCA
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete, Pure-ROM, and Asymptotic `AI-ROM` Reduction Steps for Salted Random-Oracle KEM

This module lifts the concrete `(P, T)`-`BF-ROM` IND-CPA, IND$-CPA, IND-CCA, and IND$-CCA bounds
of `CslibFrontier.Crypto.Models.AIROM.SaltedKEM.{CPA,CCA}` through
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le` to `(S, T)`-`AI-ROM` adversaries:

* Concrete `(P, slack)` reduction steps valid for every `1 <= P` and `0 < slack`, conditioned on a
  per-adversary uniform `(O, σ)` upper bound `ε` on the forward-only trapdoor-free OWF extraction
  experiment (`saltedKEMCPAOWFExperiment` or `saltedKEMCCAOWFExperiment`).
* Junk-free pure-ROM (`S = 0`) corollaries with no `P` or `slack` parameters.
* Asymptotic `Negligible` reduction steps via `Cslib.Crypto.negligible_iff_eventually_le_inv_pow`
  over polynomial-factor bit-fixing budgets `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n`.

These conditional `AI-ROM` and asymptotic theorems are reduction steps rather than standalone
computational OWF security theorems: `AIROMAdversary` is computationally unbounded (query-bounded
only, with no adversary efficiency class or PPT / `IsOraclePPT` inverter efficiency witness), and
each theorem assumes a uniform `(O, σ)` upper bound directly on the proof-built OWF extraction
experiment (`saltedKEMCPAOWFExperiment` or `saltedKEMCCAOWFExperiment`). Standalone computational
OWF security for salted KEM in `AI-ROM` remains open. Moreover, for `T >= 1`, a non-trivial `hOW`
premise requires `P < |X|` (when `P >= |X|` and `PK = Unit`, a bit-fixing oracle can encode
`(f ()).symm` on an auxiliary salt).

## Main results

* `Cslib.Crypto.AIROM.airom_saltedKEMCPARealIdeal_le_of_owf_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCPARealUniform_le_of_owf_le`: concrete `AI-ROM` IND-CPA and
  IND$-CPA reduction steps.
* `Cslib.Crypto.AIROM.airom_saltedKEMCCARealUniform_le_of_owf_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCCARealIdeal_le_of_owf_le`: concrete `AI-ROM` explicit-
  rejection IND$-CCA and IND-CCA reduction steps.
* `Cslib.Crypto.AIROM.airom_saltedKEMCPARealIdeal_zero_advice_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCPARealUniform_zero_advice_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCCARealUniform_zero_advice_le`,
  `Cslib.Crypto.AIROM.airom_saltedKEMCCARealIdeal_zero_advice_le`: pure-ROM (`S = 0`) bounds.
* `Cslib.Crypto.AIROM.negligible_airom_saltedKEMCPARealIdeal_of_owf_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKEMCPARealUniform_of_owf_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKEMCCARealUniform_of_owf_le`,
  `Cslib.Crypto.AIROM.negligible_airom_saltedKEMCCARealIdeal_of_owf_le`: asymptotic `AI-ROM`
  reduction lifts.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `(S, T)`-`AI-ROM` Bounds -/

section ConcreteAIROM

variable {Salt PK X State : Type} {kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]

/-- **AI-ROM Salted KEM IND-CPA Reduction Step** (conditioned on a uniform `BF-ROM` OWF bound `ε`
for `saltedKEMCPAOWFExperiment`). Valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_saltedKEMCPARealIdeal_le_of_owf_le {S T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCPAAdversary Salt PK X kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedKEMCPARealGame pkGen f A) (saltedKEMCPAIdealGame pkGen f A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKEMCPARealExperiment pkGen f)
    (saltedKEMCPAIdealExperiment pkGen f)
    (fun _ hB => isQueryBounded_saltedKEMCPARealExperiment pkGen f hB)
    (fun _ hB => (isQueryBounded_saltedKEMCPAIdealExperiment pkGen f hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedKEMCPARealIdeal_le_owf O pkGen f (A.online σ)).trans
        (add_le_add le_rfl (hOW O σ))

/-- **AI-ROM Salted KEM IND$-CPA Reduction Step** (real vs. uniform `(ct, K)`). -/
public theorem airom_saltedKEMCPARealUniform_le_of_owf_le {S T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCPAAdversary Salt PK X kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedKEMCPARealGame pkGen f A) (saltedKEMCPAUniformGame pkGen A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card X : ℝ)) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKEMCPARealExperiment pkGen f)
    (saltedKEMCPAUniformExperiment pkGen)
    (fun _ hB => isQueryBounded_saltedKEMCPARealExperiment pkGen f hB)
    (fun _ hB => (isQueryBounded_saltedKEMCPAUniformExperiment pkGen hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedKEMCPARealUniform_le_owf O pkGen f (A.online σ)).trans
        (add_le_add le_rfl (hOW O σ))

/-- **AI-ROM Salted KEM Explicit-Rejection IND$-CCA Reduction Step** (conditioned on a uniform
`BF-ROM` OWF bound `ε` for `saltedKEMCCAOWFExperiment`). Valid for all `1 <= P`, `0 < slack`. -/
public theorem airom_saltedKEMCCARealUniform_le_of_owf_le {S q T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedKEMCCARealGame pkGen f q A)
      (saltedKEMCCAUniformGame pkGen f q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (q : ℝ) / (2 : ℝ) ^ kLen + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKEMCCARealExperiment pkGen f q)
    (saltedKEMCCAUniformExperiment pkGen f q)
    (fun _ hB => isQueryBounded_saltedKEMCCARealExperiment pkGen f hB)
    (fun _ hB => isQueryBounded_saltedKEMCCAUniformExperiment pkGen f hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedKEMCCARealUniform_le_owf O pkGen f (A.online σ)).trans
        (add_le_add le_rfl (hOW O σ))

/-- **AI-ROM Salted KEM Explicit-Rejection IND-CCA Reduction Step** (real vs. ideal key). -/
public theorem airom_saltedKEMCCARealIdeal_le_of_owf_le {S q T P : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hOW : ∀ (O : BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (saltedKEMCCARealGame pkGen f q A)
      (saltedKEMCCAIdealGame pkGen f q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 2 * (q : ℝ) / (2 : ℝ) ^ kLen + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKEMCCARealExperiment pkGen f q)
    (saltedKEMCCAIdealExperiment pkGen f q)
    (fun _ hB => isQueryBounded_saltedKEMCCARealExperiment pkGen f hB)
    (fun _ hB => isQueryBounded_saltedKEMCCAIdealExperiment pkGen f hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedKEMCCARealIdeal_le_owf O pkGen f (A.online σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hOW O σ) zero_le_two))

end ConcreteAIROM

/-! ### Pure-ROM (`S = 0`) Corollaries -/

private theorem empty_toPMF_eq_uniform {D M : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M] {P : ℕ} (v₀ : D → M) :
    (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P).toPMF = uniformOracle D M := by
  ext H
  have h1 := (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P).toPMF_cylinder_toReal
    (Finset.disjoint_empty_right Finset.univ) H
  have hsing : {H' : D → M | ∀ x ∈ (Finset.univ : Finset D), H' x = H x} = {H} := by
    ext H'
    simp [funext_iff]
  rw [hsing, PMF.toOuterMeasure_apply_singleton] at h1
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  simpa [uniformOracle, PMF.uniformOfFintype_apply, one_div] using h1

private theorem bfromGame_empty_eq_airomGame {D M γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M] {P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => M) α) → ProbOracleComp (fun _ : D => M) Bool)
    (A : AIROMAdversary D M 0 γ α) (v₀ : D → M) :
    bfromGame (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle D M P) exp
      (A.online (fun _ => false)) = airomGame exp A := by
  simp only [bfromGame, evalAgainstOracle, airomGame, empty_toPMF_eq_uniform]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  rw [Subsingleton.elim (A.preprocess H) (fun _ => false)]

section PureROM

variable {Salt PK X State : Type} {kLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X]

/-- **Pure-ROM (`S = 0`) Salted KEM IND-CPA Bound** (no `P` or `slack` terms). -/
public theorem airom_saltedKEMCPARealIdeal_zero_advice_le
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCPAAdversary Salt PK X kLen 0) :
    (Game.advantage (saltedKEMCPARealGame pkGen f A) (saltedKEMCPAIdealGame pkGen f A) : ℝ) ≤
      (Game.succProbability
        (airomGame (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) A) : ℝ) := by
  let v₀ : SaltedKEMDomain Salt PK X → BitString kLen := fun _ _ => false
  have h := bfrom_saltedKEMCPARealIdeal_le_owf (⟨∅, le_rfl, v₀⟩ :
    BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) 0) pkGen f
      (A.online fun _ => false)
  simpa only [saltedKEMCPARealGame, saltedKEMCPAIdealGame, bfromGame_empty_eq_airomGame,
    Nat.cast_zero, zero_div, zero_add] using h

/-- **Pure-ROM (`S = 0`) Salted KEM IND$-CPA Bound** (no `P` or `slack` terms). -/
public theorem airom_saltedKEMCPARealUniform_zero_advice_le
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCPAAdversary Salt PK X kLen 0) :
    (Game.advantage (saltedKEMCPARealGame pkGen f A) (saltedKEMCPAUniformGame pkGen A) : ℝ) ≤
      (Game.succProbability
        (airomGame (saltedKEMCPAOWFExperiment pkGen (fun pk => f pk)) A) : ℝ) := by
  let v₀ : SaltedKEMDomain Salt PK X → BitString kLen := fun _ _ => false
  have h := bfrom_saltedKEMCPARealUniform_le_owf (⟨∅, le_rfl, v₀⟩ :
    BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) 0) pkGen f
      (A.online fun _ => false)
  simpa only [saltedKEMCPARealGame, saltedKEMCPAUniformGame, bfromGame_empty_eq_airomGame,
    Nat.cast_zero, zero_div, zero_add] using h

/-- **Pure-ROM (`S = 0`) Salted KEM Explicit-Rejection IND$-CCA Bound** (no `P` or `slack`). -/
public theorem airom_saltedKEMCCARealUniform_zero_advice_le {q : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen 0) :
    (Game.advantage (saltedKEMCCARealGame pkGen f q A)
      (saltedKEMCCAUniformGame pkGen f q A) : ℝ) ≤
      2 * (q : ℝ) / (2 : ℝ) ^ kLen +
        (Game.succProbability
          (airomGame (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) A) : ℝ) := by
  let v₀ : SaltedKEMDomain Salt PK X → BitString kLen := fun _ _ => false
  have h := bfrom_saltedKEMCCARealUniform_le_owf (q := q) (⟨∅, le_rfl, v₀⟩ :
    BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) 0) pkGen f
      (A.online fun _ => false)
  simpa only [saltedKEMCCARealGame, saltedKEMCCAUniformGame, bfromGame_empty_eq_airomGame,
    Nat.cast_zero, zero_div, zero_add] using h

/-- **Pure-ROM (`S = 0`) Salted KEM Explicit-Rejection IND-CCA Bound** (no `P` or `slack`). -/
public theorem airom_saltedKEMCCARealIdeal_zero_advice_le {q : ℕ}
    (pkGen : ProbComp PK) (f : PK → X ≃ X)
    (A : SaltedKEMCCAAdversary Salt PK X State kLen 0) :
    (Game.advantage (saltedKEMCCARealGame pkGen f q A)
      (saltedKEMCCAIdealGame pkGen f q A) : ℝ) ≤
      2 * (q : ℝ) / (2 : ℝ) ^ kLen +
        2 * (Game.succProbability
          (airomGame (saltedKEMCCAOWFExperiment pkGen (fun pk => f pk) q) A) : ℝ) := by
  let v₀ : SaltedKEMDomain Salt PK X → BitString kLen := fun _ _ => false
  have h := bfrom_saltedKEMCCARealIdeal_le_owf (q := q) (⟨∅, le_rfl, v₀⟩ :
    BitFixingOracle (SaltedKEMDomain Salt PK X) (BitString kLen) 0) pkGen f
      (A.online fun _ => false)
  simpa only [saltedKEMCCARealGame, saltedKEMCCAIdealGame, bfromGame_empty_eq_airomGame,
    Nat.cast_zero, zero_div, zero_add] using h

end PureROM

/-! ### Asymptotic `AI-ROM` Security Lifts -/

private theorem negligible_of_airom_kem_poly
    {S Texp denom : ℕ → ℕ} {extra : ℕ → ℝ≥0} {ε : ℕ → ℕ → ℝ≥0} {adv : ℕ → ℝ≥0} {c : ℝ≥0}
    (hTexp_pos : ∀ n, 1 ≤ Texp n) (hTexp : PolynomiallyBounded Texp)
    (hSdenom : Negligible fun n => (S n : ℝ≥0) / (denom n : ℝ≥0))
    (hextra : Negligible extra) (hε : ∀ d, Negligible (ε d))
    (hzero : ∀ d, ∀ᶠ n in Filter.atTop, S n = 0 →
      (adv n : ℝ) ≤ (extra n : ℝ) + (c : ℝ) * (ε d n : ℝ))
    (hpos : ∀ d, ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n
      (adv n : ℝ) ≤ (P : ℝ) / (denom n : ℝ) + (extra n : ℝ) + (c : ℝ) * (ε d n : ℝ) +
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible adv := by
  refine negligible_iff_eventually_le_inv_pow.mpr fun k => ?_
  let poly : ℕ → ℕ := fun n => (n + 1) ^ (k + 1) * (n + 2) * Texp n
  have hpoly : PolynomiallyBounded poly := by fun_prop
  let rem : ℕ → ℝ≥0 := fun n =>
    (poly n : ℝ≥0) * ((S n : ℝ≥0) / (denom n : ℝ≥0)) + extra n + c * ε k n +
      ((2 : ℝ≥0) ^ (n + 1))⁻¹
  have hrem2 : Negligible fun n => 2 * rem n := by
    have hk := hε k
    simpa only [Nat.cast_ofNat, Pi.add_apply] using
      ((((hSdenom.polynomiallyBounded_mul hpoly).add hextra).add (by negligible)).add
        (by negligible)).polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  filter_upwards [hzero k, hpos k, negligible_iff_eventually_le_inv_pow.mp hrem2 k,
    Filter.eventually_ge_atTop 3] with n hz hp hrem hn3
  have hrem_r : 2 * (rem n : ℝ) ≤ 1 / (n : ℝ) ^ k := by exact_mod_cast hrem
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < n)) k
  apply NNReal.coe_le_coe.mp
  push_cast
  by_cases hS : S n = 0
  · have hle : (extra n : ℝ) + (c : ℝ) * (ε k n : ℝ) ≤ (rem n : ℝ) := by
      simp only [rem, NNReal.coe_add, NNReal.coe_mul]
      linarith [mul_nonneg (NNReal.coe_nonneg (poly n : ℝ≥0))
        (NNReal.coe_nonneg ((S n : ℝ≥0) / (denom n : ℝ≥0))),
        NNReal.coe_nonneg (((2 : ℝ≥0) ^ (n + 1))⁻¹)]
    linarith [hz hS, show (0 : ℝ) ≤ 1 / (n : ℝ) ^ k by positivity]
  · have hbd := hp (Nat.one_le_iff_ne_zero.mpr hS)
    dsimp only at hbd
    set P : ℕ := (n + 1) ^ (k + 1) * (S n + n + 1) * Texp n
    have hTpos : (0 : ℝ) < (Texp n : ℝ) := by exact_mod_cast hTexp_pos n
    have ht1 : (P : ℝ) / (denom n : ℝ) ≤ (poly n : ℝ) * ((S n : ℝ) / (denom n : ℝ)) := by
      have hP_le : (P : ℝ) ≤ (poly n : ℝ) * (S n : ℝ) := by
        dsimp only [P, poly]
        push_cast
        have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
        have h1 : (S n : ℝ) + (n : ℝ) + 1 ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
        nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ (k + 1) * (Texp n : ℝ) by positivity]
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hP_le (by positivity)
    have hden_ge : 4 * (n : ℝ) ^ k ≤ (n + 1 : ℝ) ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul (by exact_mod_cast (by omega : 4 ≤ n + 1))
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) k) (by positivity) (by positivity)
    have hcancel : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) / (P : ℝ) =
        2 * Real.log 2 / ((n + 1 : ℝ) ^ (k + 1)) := by
      dsimp only [P]
      push_cast
      field_simp [show ((S n : ℝ) + ((n : ℝ) + 1)) ≠ 0 by positivity, hTpos.ne']
      ring
    have ht3 : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (Texp n : ℝ) / (P : ℝ) ≤
        (1 / 2) * (1 / (n : ℝ) ^ k) :=
      hcancel.le.trans <|
        (div_le_div_of_nonneg_right (show 2 * Real.log 2 ≤ 2 by
          linarith [Real.log_le_sub_one_of_pos two_pos]) (by positivity)).trans <|
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge).trans_eq (by ring)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hbd
    simp only [rem, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat] at hrem_r
    linarith

section Asymptotic

variable {Salt PK X State : ℕ → Type} {kLen S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]

private theorem zero_advice_owf_le {D M γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype M] [Nonempty M] {P : ℕ}
    (exp : (γ → ProbOracleComp (fun _ : D => M) α) → ProbOracleComp (fun _ : D => M) Bool)
    (A : AIROMAdversary D M 0 γ α) (v₀ : D → M) {e : ℝ≥0}
    (h : ∀ (O : BitFixingOracle D M P) (σ : BitString 0),
      Game.succProbability (bfromGame O exp (A.online σ)) ≤ e) :
    (Game.succProbability (airomGame exp A) : ℝ) ≤ (e : ℝ) := by
  rw [← bfromGame_empty_eq_airomGame (P := P) exp A v₀]
  exact NNReal.coe_le_coe.mpr (h ⟨∅, Nat.zero_le P, v₀⟩ fun _ => false)

/-- **Asymptotic `AI-ROM` IND-CPA Reduction Lift** over the polynomial-factor bit-fixing budget
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`. -/
public theorem negligible_airom_saltedKEMCPARealIdeal_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → X n ≃ X n)
    (hT : PolynomiallyBounded T)
    (hSX : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedKEMCPAAdversary (Salt n) (PK n) (X n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedKEMCPAOWFExperiment (pkGen n) (fun pk => f n pk))
            ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedKEMCPARealGame (pkGen n) (f n) (A n))
        (saltedKEMCPAIdealGame (pkGen n) (f n) (A n)) := by
  refine negligible_of_airom_kem_poly (Texp := fun n => T n + 1)
    (denom := fun n => Fintype.card (Salt n) * Fintype.card (X n)) (extra := fun _ => 0) (c := 1)
    (fun _ => Nat.succ_pos _) (hT.add (.const 1)) (by simpa [Nat.cast_mul] using hSX)
    (by negligible) hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hOW d] with n hOWn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedKEMCPAAdversary (Salt n) (PK n) (X n) (kLen n) s)
        (hO : ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
            ((n + 1) ^ (d + 1) * (s + n + 1) * (T n + 1))) (σ : BitString s),
          Game.succProbability
            (bfromGame O (saltedKEMCPAOWFExperiment (pkGen n) (fun pk => f n pk))
              (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedKEMCPARealGame (pkGen n) (f n) An)
          (saltedKEMCPAIdealGame (pkGen n) (f n) An) : ℝ) ≤
          ((0 : ℝ≥0) : ℝ) + (1 : ℝ≥0) * (ε d n : ℝ) := by
      subst hs
      simpa only [NNReal.coe_zero, zero_add, NNReal.coe_one, one_mul] using
        (airom_saltedKEMCPARealIdeal_zero_advice_le (pkGen n) (f n) An).trans
          (zero_advice_owf_le _ An (fun _ _ => false) hO)
    exact hstep hS0 (A n) hOWn
  · filter_upwards [hA, hOW d] with n hAn hOWn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.cast_mul, NNReal.coe_zero, add_zero, NNReal.coe_one, one_mul] using
      airom_saltedKEMCPARealIdeal_le_of_owf_le (pkGen n) (f n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hOWn O σ)

/-- **Asymptotic `AI-ROM` IND$-CPA Reduction Lift** (real vs. uniform `(ct, K)`). -/
public theorem negligible_airom_saltedKEMCPARealUniform_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → X n ≃ X n)
    (hT : PolynomiallyBounded T)
    (hSX : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (X n) : ℝ≥0)))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedKEMCPAAdversary (Salt n) (PK n) (X n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedKEMCPAOWFExperiment (pkGen n) (fun pk => f n pk))
            ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedKEMCPARealGame (pkGen n) (f n) (A n))
        (saltedKEMCPAUniformGame (pkGen n) (A n)) := by
  simp_rw [← saltedKEMCPAIdealGame_eq_uniformGame (pkGen _) (f _)]
  exact negligible_airom_saltedKEMCPARealIdeal_of_owf_le pkGen f hT hSX hε A hA hOW

/-- **Asymptotic `AI-ROM` Explicit-Rejection IND$-CCA Reduction Lift** over the polynomial-factor
bit-fixing budget `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2))`. -/
public theorem negligible_airom_saltedKEMCCARealUniform_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → X n ≃ X n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hkLen : Negligible fun n => ((2 : ℝ≥0) ^ kLen n)⁻¹)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedKEMCCAAdversary (Salt n) (PK n) (X n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2))))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedKEMCCAOWFExperiment (pkGen n) (fun pk => f n pk) (q n))
            ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedKEMCCARealGame (pkGen n) (f n) (q n) (A n))
        (saltedKEMCCAUniformGame (pkGen n) (f n) (q n) (A n)) := by
  have hextra : Negligible fun n => 2 * (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n := by
    have h2q : PolynomiallyBounded fun n => 2 * q n := (PolynomiallyBounded.const 2).mul hq
    simpa only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv] using
      hkLen.polynomiallyBounded_mul h2q
  refine negligible_of_airom_kem_poly (Texp := fun n => (q n + 1) * (T n + 2))
    (denom := fun n => Fintype.card (Salt n)) (c := 1)
    (fun n => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    ((hq.add (.const 1)).mul (hT.add (.const 2))) hSaltS hextra hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hOW d] with n hOWn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedKEMCCAAdversary (Salt n) (PK n) (X n) (State n) (kLen n) s)
        (hO : ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
            ((n + 1) ^ (d + 1) * (s + n + 1) * ((q n + 1) * (T n + 2)))) (σ : BitString s),
          Game.succProbability
            (bfromGame O (saltedKEMCCAOWFExperiment (pkGen n) (fun pk => f n pk) (q n))
              (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedKEMCCARealGame (pkGen n) (f n) (q n) An)
          (saltedKEMCCAUniformGame (pkGen n) (f n) (q n) An) : ℝ) ≤
          ((2 * (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n : ℝ≥0) : ℝ) + (1 : ℝ≥0) * (ε d n : ℝ) := by
      subst hs
      simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
        NNReal.coe_pow, NNReal.coe_one, one_mul] using
        (airom_saltedKEMCCARealUniform_zero_advice_le (pkGen n) (f n) An).trans
          (add_le_add le_rfl (zero_advice_owf_le _ An (fun _ _ => false) hO))
    exact hstep hS0 (A n) hOWn
  · filter_upwards [hA, hOW d] with n hAn hOWn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2)) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_one, one_mul] using
      airom_saltedKEMCCARealUniform_le_of_owf_le (pkGen n) (f n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hOWn O σ)

/-- **Asymptotic `AI-ROM` Explicit-Rejection IND-CCA Reduction Lift** (real vs. ideal key). -/
public theorem negligible_airom_saltedKEMCCARealIdeal_of_owf_le
    (pkGen : ∀ n, ProbComp (PK n)) (f : ∀ n, PK n → X n ≃ X n)
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hkLen : Negligible fun n => ((2 : ℝ≥0) ^ kLen n)⁻¹)
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedKEMCCAAdversary (Salt n) (PK n) (X n) (State n) (kLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOW : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2))))
        (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedKEMCCAOWFExperiment (pkGen n) (fun pk => f n pk) (q n))
            ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedKEMCCARealGame (pkGen n) (f n) (q n) (A n))
        (saltedKEMCCAIdealGame (pkGen n) (f n) (q n) (A n)) := by
  have hextra : Negligible fun n => 2 * (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n := by
    have h2q : PolynomiallyBounded fun n => 2 * q n := (PolynomiallyBounded.const 2).mul hq
    simpa only [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv] using
      hkLen.polynomiallyBounded_mul h2q
  refine negligible_of_airom_kem_poly (Texp := fun n => (q n + 1) * (T n + 2))
    (denom := fun n => Fintype.card (Salt n)) (c := 2)
    (fun n => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    ((hq.add (.const 1)).mul (hT.add (.const 2))) hSaltS hextra hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hOW d] with n hOWn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : SaltedKEMCCAAdversary (Salt n) (PK n) (X n) (State n) (kLen n) s)
        (hO : ∀ (O : BitFixingOracle (SaltedKEMDomain (Salt n) (PK n) (X n)) (BitString (kLen n))
            ((n + 1) ^ (d + 1) * (s + n + 1) * ((q n + 1) * (T n + 2)))) (σ : BitString s),
          Game.succProbability
            (bfromGame O (saltedKEMCCAOWFExperiment (pkGen n) (fun pk => f n pk) (q n))
              (An.online σ)) ≤ ε d n) :
        (Game.advantage (saltedKEMCCARealGame (pkGen n) (f n) (q n) An)
          (saltedKEMCCAIdealGame (pkGen n) (f n) (q n) An) : ℝ) ≤
          ((2 * (q n : ℝ≥0) / (2 : ℝ≥0) ^ kLen n : ℝ≥0) : ℝ) + (2 : ℝ≥0) * (ε d n : ℝ) := by
      subst hs
      simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
        NNReal.coe_pow] using
        (airom_saltedKEMCCARealIdeal_zero_advice_le (pkGen n) (f n) An).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (zero_advice_owf_le _ An (fun _ _ => false) hO) zero_le_two))
    exact hstep hS0 (A n) hOWn
  · filter_upwards [hA, hOW d] with n hAn hOWn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 2)) :=
      Nat.succ_le_of_lt (by positivity)
    simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast,
      NNReal.coe_pow] using
      airom_saltedKEMCCARealIdeal_le_of_owf_le (pkGen n) (f n) (A n) hAn hP
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hOWn O σ)

end Asymptotic

end Cslib.Crypto.AIROM
