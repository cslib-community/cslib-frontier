/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Slice
import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Security
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Asymptotic `AI-ROM` Presampling Reduction Steps for Salted Hybrid KEM-DEM PKE

This module lifts the concrete `(S, T)`-`AI-ROM` presampling steps from
`CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Security` to asymptotic `Negligible`
reduction steps for `IND$-CPA` and left-vs-right `IND-CPA`.

These are rule-2 intermediate reduction steps, not standalone computational security theorems:
`AIROMAdversary` is computationally unbounded (bounded only by advice length `S n` and online
query count `T n`), both theorems assume a `Negligible` bound directly on the proof-built
reduction `hybridInvRed (T n) ((A n).online (σ n))` without an adversary efficiency class
(`IsOraclePPT`/circuit bound) or inverter efficiency witness, and computational one-wayness
security remains open. Note also that `saltedHybridPKERandExp` keeps honest `fwd pk x` in `ct.kem`,
so full ciphertext pseudorandomness requires bijective `fwd pk`.

For each target inverse-polynomial exponent `d : Nat` in `negligible_iff_eventually_le_inv_pow`, the
presampling budget family is `Q_d n := if S n = 0 then 0 else P_d n` where
`P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)`, which stays polynomially bounded
whenever `S` and `T` are polynomially bounded and lets the salt hypothesis relax to
`Negligible (S n / |Salt n|)`. A closed `T = 1`, `S = 1` non-vacuity witness exercises
`negligible_airom_saltedHybridPKERealRand_of_hybridInv_le`.

## Main results

* `Cslib.Crypto.AIROM.negligible_airom_saltedHybridPKERealRand_of_hybridInv_le`: asymptotic
  `IND$-CPA` rule-2 reduction step conditioned on `hybridInvRed`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedHybridPKELR_of_hybridInv_le`: asymptotic
  left-vs-right `IND-CPA` rule-2 reduction step conditioned on `hybridInvRed`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

private theorem exists_max_bfrom_advice {D R : Type} [Finite D] [Finite R] [Nonempty R]
    {S P : ℕ} (score : BitFixingOracle D R P → BitString S → ℝ≥0) :
    ∃ (O : BitFixingOracle D R P) (σ : BitString S),
      ∀ (O' : BitFixingOracle D R P) (σ' : BitString S), score O' σ' ≤ score O σ := by
  classical
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Finite (BitFixingOracle D R P) :=
    Finite.of_injective
      (fun O : BitFixingOracle D R P =>
        (⟨(O.fixed, O.vals), O.card_le⟩ : {p : Finset D × (D → R) // p.1.card ≤ P}))
      fun O₁ O₂ h => by
        cases O₁
        cases O₂
        have hv := congrArg Subtype.val h
        simp only [Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        rfl
  let _ : Fintype (BitFixingOracle D R P) := Fintype.ofFinite _
  let _ : Nonempty (BitFixingOracle D R P) :=
    ⟨⟨∅, Nat.zero_le P, fun _ => Classical.choice ‹Nonempty R›⟩⟩
  let _ : Nonempty (BitString S) := ⟨fun _ => false⟩
  obtain ⟨⟨O, σ⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ :
    Finset (BitFixingOracle D R P × BitString S)) (fun p => score p.1 p.2) Finset.univ_nonempty
  exact ⟨O, σ, fun O' σ' => hmax (O', σ') (Finset.mem_univ _)⟩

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

private theorem eventually_poly_budget_salt_le {Salt : ℕ → Type}
    [∀ n, Fintype (Salt n)] {S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (d : ℕ) :
    let P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
    ∀ᶠ n in Filter.atTop,
      1 ≤ S n → (P_d n : ℝ) / (Fintype.card (Salt n) : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  intro P_d
  let mult : ℕ → ℕ := fun n => 4 * (n + 1) ^ (d + 1) * (n + 2) * (2 * T n + 2)
  have hmult : PolynomiallyBounded mult := by fun_prop
  have hneg : Negligible (fun n =>
      (mult n : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))) :=
    hSalt.polynomiallyBounded_mul hmult
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hneg d] with n hn hS1
  have hnat : 4 * P_d n ≤ mult n * S n := by
    have h1 : S n + n + 1 ≤ (n + 2) * S n := by nlinarith
    calc 4 * P_d n
        = 4 * (n + 1) ^ (d + 1) * (2 * T n + 2) * (S n + n + 1) := by
            dsimp only [P_d]
            ring
      _ ≤ 4 * (n + 1) ^ (d + 1) * (2 * T n + 2) * ((n + 2) * S n) :=
            Nat.mul_le_mul_left _ h1
      _ = mult n * S n := by
            dsimp only [mult]
            ring
  have h1 : (4 : ℝ) * ((P_d n : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
      (mult n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
    rw [show (4 : ℝ) * ((P_d n : ℝ) / (Fintype.card (Salt n) : ℝ)) =
        ((4 * P_d n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) by
      push_cast
      ring,
      mul_div_assoc']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
  have h2 : (mult n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
      1 / (n : ℝ) ^ d := by exact_mod_cast hn
  have heq : (1 / 4 : ℝ) / (n : ℝ) ^ d = (1 / (n : ℝ) ^ d) / 4 := by ring
  linarith

private theorem eventually_presample_term_le {S T : ℕ → ℕ} (d : ℕ) :
    let P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
    ∀ᶠ n in Filter.atTop,
      2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 : ℕ) : ℝ) /
        (P_d n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  intro P_d
  filter_upwards [Filter.eventually_ge_atTop 7] with n hn
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have hSpos : (0 : ℝ) < (S n : ℝ) + ((n + 1 : ℕ) : ℝ) := by positivity
  have hTpos : (0 : ℝ) < ((2 * T n + 2 : ℕ) : ℝ) := by positivity
  have hPeq : (P_d n : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (d + 1) *
      ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((2 * T n + 2 : ℕ) : ℝ) := by
    dsimp only [P_d]
    push_cast
    ring
  rw [hPeq, show 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      ((2 * T n + 2 : ℕ) : ℝ) /
      (((n + 1 : ℕ) : ℝ) ^ (d + 1) * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        ((2 * T n + 2 : ℕ) : ℝ)) =
      2 * Real.log 2 / ((n + 1 : ℕ) : ℝ) ^ (d + 1) by
    field_simp [hSpos.ne', hTpos.ne', (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)).ne']]
  refine ((div_le_div_of_nonneg_right (by linarith) (by positivity)) : _ ≤
      2 / ((n + 1 : ℕ) : ℝ) ^ (d + 1)).trans ?_
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hn_le : (n : ℝ) ^ d ≤ ((n + 1 : ℕ) : ℝ) ^ d :=
    pow_le_pow_left₀ (by positivity) (by
      push_cast
      linarith) d
  have h8 : (8 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ n + 1)
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) d]

private theorem eventually_slack_term_le (d : ℕ) :
    ∀ᶠ n in Filter.atTop, (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  have hneg : Negligible (fun n => (4 : ℝ≥0) * ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    (negligible_of_le negligible_inv_two_pow fun n => by
      rw [pow_succ]
      exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)
        (le_mul_of_one_le_right zero_le (by norm_num))
    ).polynomiallyBounded_mul (PolynomiallyBounded.const 4)
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hneg d] with n hn
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have h2 : (4 : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 / (n : ℝ) ^ d := by exact_mod_cast hn
  have heq : (1 / 4 : ℝ) / (n : ℝ) ^ d = (1 / (n : ℝ) ^ d) / 4 := by ring
  linarith

private theorem eventually_mul_owf_le {T : ℕ → ℕ} {c : ℕ} {ε : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T) (hε : Negligible ε) (d : ℕ) :
    ∀ᶠ n in Filter.atTop, (c * T n : ℝ) * (ε n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by
  have hneg : Negligible (fun n => ((4 * c * T n : ℕ) : ℝ≥0) * ε n) :=
    hε.polynomiallyBounded_mul (by fun_prop)
  filter_upwards [negligible_iff_eventually_le_inv_pow.mp hneg d] with n hn
  have h2 : (((4 * c * T n : ℕ) : ℝ≥0) * ε n : ℝ) ≤ 1 / (n : ℝ) ^ d := by exact_mod_cast hn
  push_cast at h2
  have heq : (1 / 4 : ℝ) / (n : ℝ) ^ d = (1 / (n : ℝ) ^ d) / 4 := by ring
  linarith

private theorem negligible_max_of_owf_hyp {Salt PK X : ℕ → Type} {mLen S P : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
    [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]
    (pkGen : ∀ n, ProbComp (PK n)) (fwd : ∀ n, PK n → X n → X n)
    (inv : ∀ n, BitString (S n) → Salt n × PK n × X n →
      ProbOracleComp (fun _ : SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n) =>
        BitString (mLen n)) (X n))
    (hOWF : ∀ (Q : ℕ → ℕ), PolynomiallyBounded Q →
      ∀ (O : ∀ n, BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
          (BitString (mLen n)) (Q n)) (σ : ∀ n, BitString (S n)),
        Negligible (fun n => Game.succProbability
          (bfromGame (O n) (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n (σ n)))))
    (hP : PolynomiallyBounded P) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ n (O : BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
          (BitString (mLen n)) (P n)) (σ : BitString (S n)),
        Game.succProbability
          (bfromGame O (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n σ)) ≤ ε n := by
  have hmax n := exists_max_bfrom_advice
    (D := SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n)) (R := BitString (mLen n))
    (fun (O : BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
        (BitString (mLen n)) (P n)) (σ : BitString (S n)) =>
      Game.succProbability (bfromGame O (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n σ)))
  let O_star n := (hmax n).choose
  let σ_star n := (hmax n).choose_spec.choose
  exact ⟨fun n => Game.succProbability
      (bfromGame (O_star n) (saltedOWFInvExperiment (pkGen n) (fwd n)) (inv n (σ_star n))),
    hOWF P hP O_star σ_star,
    fun n O σ => (hmax n).choose_spec.choose_spec O σ⟩

private theorem negligible_of_four_terms {adv : ℕ → ℝ≥0}
    (h : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      (adv n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d +
        (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d) :
    Negligible adv :=
  negligible_iff_eventually_le_inv_pow.mpr fun d => (h d).mono fun n hn => by
    apply NNReal.coe_le_coe.mp
    push_cast
    have heq : (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d +
        (1 / 4 : ℝ) / (n : ℝ) ^ d + (1 / 4 : ℝ) / (n : ℝ) ^ d = 1 / (n : ℝ) ^ d := by ring
    linarith

end Helpers

section Asymptotic

variable {Salt PK X State : ℕ → Type} {mLen S T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, DecidableEq (X n)]

private theorem zero_advice_step_le {Salt PK X State Req : Type} {mLen s T q : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK]
    [Fintype X] [Nonempty X] [DecidableEq X]
    (e₁ e₂ : SaltedHybridOnline Salt PK X State Req Bool mLen →
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X mLen => BitString mLen) Bool)
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (A : SaltedHybridAdversary Salt PK X State Req Bool mLen s)
    (hs : s = 0) (hq : q = 0) {c ε : ℝ} (hc : 0 ≤ c)
    (hbf : ∀ (O : BitFixingOracle (SaltedHybridDomain Salt PK X mLen) (BitString mLen) 0),
      (Game.advantage (bfromGame O e₁ (A.online (hs ▸ (fun _ => false))))
        (bfromGame O e₂ (A.online (hs ▸ (fun _ => false)))) : ℝ) ≤
        ((0 : ℕ) : ℝ) / (Fintype.card Salt : ℝ) + c *
          (Game.succProbability (bfromGame O (saltedOWFInvExperiment pkGen fwd)
            (hybridInvRed T (A.online (hs ▸ (fun _ => false))))) : ℝ))
    (hε : ∀ (O : BitFixingOracle (SaltedHybridDomain Salt PK X mLen) (BitString mLen) q)
      (σ : BitString s),
      (Game.succProbability (bfromGame O (saltedOWFInvExperiment pkGen fwd)
        (hybridInvRed T (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (airomGame e₁ A) (airomGame e₂ A) : ℝ) ≤ c * ε := by
  subst hs
  subst hq
  let O₀ : BitFixingOracle (SaltedHybridDomain Salt PK X mLen) (BitString mLen) 0 :=
    ⟨∅, le_rfl, fun _ _ => false⟩
  rw [← bfromGame_empty_eq_airomGame e₁ A (fun _ _ => false) (P := 0),
    ← bfromGame_empty_eq_airomGame e₂ A (fun _ _ => false) (P := 0)]
  have hb := hbf O₀
  simp only [Nat.cast_zero, zero_div, zero_add] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (hε O₀ (fun _ => false)) hc)

private theorem bfromGame_cast_bound {D R γ α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (B : γ → ProbOracleComp (fun _ : D => R) α) (O : BitFixingOracle D R q₂) :
    bfromGame (⟨O.fixed, hq ▸ O.card_le, O.vals⟩ : BitFixingOracle D R q₁) exp B =
      bfromGame O exp B := by
  subst hq
  rfl

/-- **Asymptotic `AI-ROM` `IND$-CPA` Reduction Step (Conditioned on `hybridInvRed`).**
Intermediate rule-2 reduction step, not a standalone security theorem: `AIROMAdversary` is
computationally unbounded, `hOWF` assumes a `Negligible` bound directly on the proof-built
reduction `hybridInvRed (T n) ((A n).online (σ n))` without an adversary efficiency class or
inverter efficiency witness, and computational one-wayness security remains open. Uses
polynomial-factor presampling budgets `Q_d n := if S n = 0 then 0 else P_d n` with
`P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)`. -/
public theorem negligible_airom_saltedHybridPKERealRand_of_hybridInv_le
    (pkGen : ∀ n, ProbComp (PK n)) (fwd : ∀ n, PK n → X n → X n)
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (A : ∀ n, SaltedHybridAdversary (Salt n) (PK n) (X n) (State n)
      (BitString (mLen n)) Bool (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hOWF : ∀ (Q : ℕ → ℕ), PolynomiallyBounded Q →
      ∀ (O : ∀ n, BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
          (BitString (mLen n)) (Q n)) (σ : ∀ n, BitString (S n)),
        Negligible (fun n => Game.succProbability
          (bfromGame (O n) (saltedOWFInvExperiment (pkGen n) (fwd n))
            (hybridInvRed (T n) ((A n).online (σ n)))))) :
    Negligible (fun n =>
      Game.advantage (saltedHybridPKERealGame (pkGen n) (fwd n) (A n))
        (saltedHybridPKERandGame (pkGen n) (fwd n) (A n))) := by
  refine negligible_of_four_terms fun d => ?_
  let P_d : ℕ → ℕ := fun n => (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
  let Q_d : ℕ → ℕ := fun n => if S n = 0 then 0 else P_d n
  have hPd : PolynomiallyBounded P_d := by fun_prop
  have hQd : PolynomiallyBounded Q_d := by
    obtain ⟨C, hC⟩ := hPd
    exact ⟨C, hC.mono fun n hn => by
      dsimp only [Q_d]
      split_ifs
      · exact Nat.zero_le _
      · exact hn⟩
  obtain ⟨ε, hε_neg, hε_le⟩ := negligible_max_of_owf_hyp pkGen fwd
    (fun n σ => hybridInvRed (T n) ((A n).online σ)) hOWF hQd
  filter_upwards [eventually_poly_budget_salt_le hT hSalt d,
    eventually_mul_owf_le (c := 2) hT hε_neg d,
    eventually_presample_term_le (S := S) (T := T) d,
    eventually_slack_term_le d] with n h1 h2 h3 h4
  push_cast at h2
  by_cases hS0 : S n = 0
  · have hQ0 : Q_d n = 0 := ite_eq_left hS0
    have hbd := zero_advice_step_le (saltedHybridPKERealExp (pkGen n) (fwd n))
      (saltedHybridPKERandExp (pkGen n) (fwd n)) (pkGen n) (fwd n) (A n) hS0 hQ0
      (c := (2 * T n : ℝ)) (ε := (ε n : ℝ)) (by positivity)
      (fun O => bfrom_saltedHybridPKERealRand_le (pkGen n) (fwd n) _
        ((hA n).online_bounded _) O)
      (fun O σ => by exact_mod_cast hε_le n O σ)
    have hnn1 : (0 : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by positivity
    dsimp only [saltedHybridPKERealGame, saltedHybridPKERandGame]
    exact (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage
      (airomGame_congr_decEq _ _ _ _) (airomGame_congr_decEq _ _ _ _)))).trans
      (hbd.trans (by linarith))
  · have hQP : Q_d n = P_d n := ite_eq_right hS0
    have hP_pos : 1 ≤ P_d n := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n))
      (by omega)) (by omega)
    have hb := airom_saltedHybridPKERealRand_le_of_hybridInv_le (pkGen n) (fwd n) (A n) (hA n)
      (P_d n) hP_pos ((n + 1 : ℕ) : ℝ) (by positivity) (ε n : ℝ)
      fun O σ => by
        rw [← bfromGame_cast_bound hQP (saltedOWFInvExperiment (pkGen n) (fwd n))
          (hybridInvRed (T n) ((A n).online σ)) O]
        exact_mod_cast hε_le n ⟨O.fixed, hQP.symm ▸ O.card_le, O.vals⟩ σ
    linarith [h1 (Nat.pos_of_ne_zero hS0)]

/-- **Asymptotic `AI-ROM` Left-vs-Right `IND-CPA` Reduction Step (Conditioned on `hybridInvRed`).**
Intermediate rule-2 reduction step, not a standalone security theorem: `AIROMAdversary` is
computationally unbounded, `hOWF` assumes a `Negligible` bound directly on the proof-built
reduction `hybridInvRed (T n) ((A n).online (σ n))` without an adversary efficiency class or
inverter efficiency witness, and computational one-wayness security remains open. Uses
polynomial-factor presampling budgets `Q_d n := if S n = 0 then 0 else P_d n` with
`P_d n := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)`. -/
public theorem negligible_airom_saltedHybridPKELR_of_hybridInv_le
    (pkGen : ∀ n, ProbComp (PK n)) (fwd : ∀ n, PK n → X n → X n)
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hSalt : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (A : ∀ n, SaltedHybridAdversary (Salt n) (PK n) (X n) (State n)
      (BitString (mLen n) × BitString (mLen n)) Bool (mLen n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hOWF : ∀ (Q : ℕ → ℕ), PolynomiallyBounded Q →
      ∀ (O : ∀ n, BitFixingOracle (SaltedHybridDomain (Salt n) (PK n) (X n) (mLen n))
          (BitString (mLen n)) (Q n)) (σ : ∀ n, BitString (S n)),
        Negligible (fun n => Game.succProbability
          (bfromGame (O n) (saltedOWFInvExperiment (pkGen n) (fwd n))
            (hybridInvRed (T n) ((A n).online (σ n)))))) :
    Negligible (fun n =>
      Game.advantage (saltedHybridPKELRGame (pkGen n) (fwd n) false (A n))
        (saltedHybridPKELRGame (pkGen n) (fwd n) true (A n))) := by
  refine negligible_of_four_terms fun d => ?_
  let P_d : ℕ → ℕ := fun n => (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 2)
  let Q_d : ℕ → ℕ := fun n => if S n = 0 then 0 else P_d n
  have hPd : PolynomiallyBounded P_d := by fun_prop
  have hQd : PolynomiallyBounded Q_d := by
    obtain ⟨C, hC⟩ := hPd
    exact ⟨C, hC.mono fun n hn => by
      dsimp only [Q_d]
      split_ifs
      · exact Nat.zero_le _
      · exact hn⟩
  obtain ⟨ε, hε_neg, hε_le⟩ := negligible_max_of_owf_hyp pkGen fwd
    (fun n σ => hybridInvRed (T n) ((A n).online σ)) hOWF hQd
  filter_upwards [eventually_poly_budget_salt_le hT hSalt d,
    eventually_mul_owf_le (c := 4) hT hε_neg d,
    eventually_presample_term_le (S := S) (T := T) d,
    eventually_slack_term_le d] with n h1 h2 h3 h4
  push_cast at h2
  by_cases hS0 : S n = 0
  · have hQ0 : Q_d n = 0 := ite_eq_left hS0
    have hbd := zero_advice_step_le (saltedHybridPKELRExp (pkGen n) (fwd n) false)
      (saltedHybridPKELRExp (pkGen n) (fwd n) true) (pkGen n) (fwd n) (A n) hS0 hQ0
      (c := (4 * T n : ℝ)) (ε := (ε n : ℝ)) (by positivity)
      (fun O => bfrom_saltedHybridPKELR_le (pkGen n) (fwd n) _
        ((hA n).online_bounded _) O)
      (fun O σ => by exact_mod_cast hε_le n O σ)
    have hnn1 : (0 : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) ^ d := by positivity
    dsimp only [saltedHybridPKELRGame]
    exact (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage
      (airomGame_congr_decEq _ _ _ _) (airomGame_congr_decEq _ _ _ _)))).trans
      (hbd.trans (by linarith))
  · have hQP : Q_d n = P_d n := ite_eq_right hS0
    have hP_pos : 1 ≤ P_d n := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n))
      (by omega)) (by omega)
    have hb := airom_saltedHybridPKELR_le_of_hybridInv_le (pkGen n) (fwd n) (A n) (hA n)
      (P_d n) hP_pos ((n + 1 : ℕ) : ℝ) (by positivity) (ε n : ℝ)
      fun O σ => by
        rw [← bfromGame_cast_bound hQP (saltedOWFInvExperiment (pkGen n) (fwd n))
          (hybridInvRed (T n) ((A n).online σ)) O]
        exact_mod_cast hε_le n ⟨O.fixed, hQP.symm ▸ O.card_le, O.vals⟩ σ
    linarith [h1 (Nat.pos_of_ne_zero hS0)]

end Asymptotic

/-! ### Closed `T = 1` Non-Vacuity Witness -/

section NonVacuity

private noncomputable def asymNonVacAdv (n : ℕ) :
    SaltedHybridAdversary (BitString (n + 1)) Unit (BitString (n + 1)) Unit
      (BitString (n + 1)) Bool (n + 1) 1 where
  preprocess _ := fun _ => false
  online _
    | (a, (), none) => ProbOracleComp.query (a, (), Sum.inl (fun _ => false)) >>=
        fun pad => pure (.inl (pad, ()))
    | (_, (), some _) => pure (.inr false)

private theorem asymNonVac_invRed_avg (n : ℕ) (σ : BitString 1) (a : BitString (n + 1))
    (H : SaltedHybridDomain (BitString (n + 1)) Unit (BitString (n + 1)) (n + 1) →
      BitString (n + 1)) :
    (Fintype.card (BitString (n + 1)) : ℝ)⁻¹ * ∑ x : BitString (n + 1),
      Pr[((hybridInvRed 1 ((asymNonVacAdv n).online σ) (a, (), x)).run fun q => pure (H q)) >>=
        fun x' => pure (decide (x' = x))] = ((2 : ℝ) ^ (n + 1))⁻¹ := by
  let d : BitString (n + 1) := Classical.choice inferInstance
  have hdrop {α : Type} [Fintype α] (p : ProbComp α) (b : ProbComp Bool) :
      Pr[p >>= fun _ => b] = Pr[b] := by
    rw [ProbComp.probability_bind, ← Finset.sum_mul, Probability.PMF.sum_toReal (ProbComp.eval p),
      one_mul]
  have hpr (y x : BitString (n + 1)) [Decidable (y = x)] :
      Pr[pure (decide (y = x))] = if y = x then (1 : ℝ) else 0 := by
    by_cases h : y = x <;> simp [h, ProbComp.eval_pure]
  have hx (x : BitString (n + 1)) :
      Pr[((hybridInvRed 1 ((asymNonVacAdv n).online σ) (a, (), x)).run fun q => pure (H q)) >>=
        fun x' => pure (decide (x' = x))] =
      2⁻¹ * ((if (fun _ : Fin (n + 1) => false) = x then (1 : ℝ) else 0) +
        (if d = x then (1 : ℝ) else 0)) := by
    have hlog : ((asymNonVacAdv n).online σ (a, (), none)).runLog (fun q => pure (H q)) =
        pure (.inl (H (a, (), Sum.inl fun _ => false), ()),
          [((a, (), Sum.inl fun _ => false), H (a, (), Sum.inl fun _ => false))]) := by
      dsimp only [asymNonVacAdv, runLog]
      rw [runState_bind, runState_query]
      simp [runState_pure, StateT.run, Functor.map, StateT.map]
    rw [run_hybridInvRed_eq]
    unfold randLogProb
    rw [hlog]
    dsimp only [asymNonVacAdv]
    simp only [pure_bind, runLog, runState_pure, StateT.run_pure, List.append_nil, bind_assoc]
    rw [hdrop, hdrop, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, extractCand, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, and_self, ↓reduceIte, Sum.elim_inl, id_eq,
      Fintype.card_fin]
    rw [hpr]
    norm_num
    by_cases hd : d = x <;> simp [d, hd]
  simp_rw [hx, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have hcard : (Fintype.card (BitString (n + 1)) : ℝ) = (2 : ℝ) ^ (n + 1) := by
    simp [BitString]
  rw [hcard]
  ring

private example :
    Negligible (fun n =>
      Game.advantage
        (saltedHybridPKERealGame (pure ()) (fun _ x => x) (asymNonVacAdv n))
        (saltedHybridPKERandGame (pure ()) (fun _ x => x) (asymNonVacAdv n))) := by
  have hSalt : Negligible (fun n =>
      ((1 : ℕ) : ℝ≥0) / (Fintype.card (BitString (n + 1)) : ℝ≥0)) :=
    negligible_of_le negligible_inv_two_pow fun n => by
      have hcard : (Fintype.card (BitString (n + 1)) : ℝ≥0) = (2 : ℝ≥0) ^ (n + 1) := by
        simp [BitString]
      rw [hcard, Nat.cast_one, one_div, pow_succ]
      exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 2) n)
        (le_mul_of_one_le_right zero_le (by norm_num))
  have hA : ∀ n, (asymNonVacAdv n).IsQueryBounded 1 := fun n =>
    AIROMAdversary.isQueryBounded_of_forall fun _ c => by
      rcases c with ⟨_, ⟨⟩, _ | _⟩
      · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
      · exact .pure _ 1
  refine negligible_airom_saltedHybridPKERealRand_of_hybridInv_le
    (fun _ => pure ()) (fun _ _ x => x) (PolynomiallyBounded.const 1)
    (PolynomiallyBounded.const 1) hSalt asymNonVacAdv hA fun Q _ O σ => ?_
  refine negligible_of_le negligible_inv_two_pow fun n => ?_
  have hdeq : ∀ (d₁ d₂ : DecidableEq (SaltedHybridDomain (BitString (n + 1)) Unit
        (BitString (n + 1)) (n + 1))),
      @bfromGame _ _ _ _ _ d₁ _ _ (Q n) (O n)
        (saltedOWFInvExperiment (pure ()) (fun _ x => x))
        (hybridInvRed 1 ((asymNonVacAdv n).online (σ n))) =
      @bfromGame _ _ _ _ _ d₂ _ _ (Q n) (O n)
        (saltedOWFInvExperiment (pure ()) (fun _ x => x))
        (hybridInvRed 1 ((asymNonVacAdv n).online (σ n))) := fun d₁ d₂ => by
    cases Subsingleton.elim d₁ d₂
    rfl
  have hval : (Game.succProbability
      (@bfromGame _ _ _ _ _ (Classical.decEq _) _ _ (Q n) (O n)
        (saltedOWFInvExperiment (pure ()) (fun _ x => x))
        (hybridInvRed 1 ((asymNonVacAdv n).online (σ n)))) : ℝ) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    have hcard : (Fintype.card (BitString (n + 1)) : ℝ) ≠ 0 := by simp [BitString]
    have havg := bfrom_owfInv_eq_avg (n := n + 1) (O n) (pure ()) (fun _ x => x)
      (hybridInvRed 1 ((asymNonVacAdv n).online (σ n)))
    rw [hdeq (Classical.decEq _) _]
    refine havg.trans ?_
    simp_rw [asymNonVac_invRed_avg, tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard, one_mul, ProbComp.eval_pure, PMF.pure_apply, ite_true,
      ENNReal.toReal_one, Fintype.card_unit, Nat.cast_one]
  rw [hdeq _ (Classical.decEq _)] at *
  apply NNReal.coe_le_coe.mp
  rw [hval]
  push_cast
  rw [pow_succ]
  exact inv_anti₀ (pow_pos (by norm_num : (0 : ℝ) < 2) n)
    (le_mul_of_one_le_right (by positivity) (by norm_num))

end NonVacuity

end Cslib.Crypto.AIROM
