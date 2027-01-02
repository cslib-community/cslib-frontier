/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.SeedTrack
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Deterministic-vs-Randomized Nonce Indistinguishability for Salted EdDSA in `BF-ROM`

Proves the unconditional `(P, T)`-`BF-ROM` coupling between deterministic PRF-derived nonces
`r = H_nonce(a, (skSeed, m))` and memoized uniform randomized nonces (`lookupOrSampleNonce`):

`|Pr[det(O, B)] - Pr[rand(O, B)]| <= P_nonce / (|Salt| * |Seed|) + ((q + 1) * T) / |Seed|`,

where `P_nonce = (O.fixed.filter fun d => d.isLeft = true).card <= P`.

## Main results

* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaDet_vs_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaDet_vs_rand_le_simple`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_le_rand`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_le_rand_simple`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_le_rand`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_le_rand_simple`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal Probability

section PublicTheorems

variable {Salt Seed G M F State : Type}
  [AddCommGroup G] [Field F] [Fintype F] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]

private theorem prob_detDistLoop_eq_generic {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaDistOnline Salt Seed G M F State) (H : EddsaDomain Salt Seed G M → F) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      ProbComp.eval ((eddsaDetDistLoop g a sk skSeed B rem st).run fun d => pure (H d)) =
      ProbComp.eval (genericDetLoop g a sk skSeed B
        (fun | .sign m s => some (m, s) | .halt _ => none)
        (fun _ r _ => match r with | .halt b => b | .sign _ _ => false)
        rem log st H)
  | 0, _, _ => by
    rw [eddsaDetDistLoop, genericDetLoop, ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    dsimp only
    congr 1
    funext resp
    cases resp <;> simp
  | rem + 1, _, _ => by
    rw [eddsaDetDistLoop, genericDetLoop, ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    dsimp only
    congr 1
    funext resp
    cases resp with
    | halt _ => simp
    | sign _ _ =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]
      exact prob_detDistLoop_eq_generic g a sk skSeed B H rem _ _

private theorem prob_randDistLoop_eq_generic {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq M]
    (g : G) (a : Salt) (sk : F)
    (B : EddsaDistOnline Salt Seed G M F State) (H : EddsaDomain Salt Seed G M → F) :
    ∀ (rem : ℕ) (tbl : List (M × F)) (log : List (M × EddsaSig G F))
      (st : Option (State × EddsaSig G F)),
      ProbComp.eval ((eddsaRandDistLoop g a sk B rem tbl st).run fun d => pure (H d)) =
      ProbComp.eval (genericRandLoop g a sk B
        (fun | .sign m s => some (m, s) | .halt _ => none)
        (fun _ r _ => match r with | .halt b => b | .sign _ _ => false)
        rem tbl log st H)
  | 0, _, _, _ => by
    rw [eddsaRandDistLoop, genericRandLoop, ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    dsimp only
    congr 1
    funext resp
    cases resp <;> simp
  | rem + 1, _, _, _ => by
    rw [eddsaRandDistLoop, genericRandLoop, ProbOracleComp.run_bind, ProbComp.eval_bind,
      ProbComp.eval_bind]
    dsimp only
    congr 1
    funext resp
    cases resp with
    | halt _ => simp
    | sign _ _ =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
        pure_bind, ProbComp.eval_bind]
      congr 1
      funext ⟨_, tbl'⟩
      exact prob_randDistLoop_eq_generic g a sk B H rem tbl' _ _

private theorem prob_detForgeLoop_eq_generic {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (strong : Bool) (g : G) (a : Salt) (sk : F)
    (skSeed : Seed) (B : EddsaOnline Salt Seed G M F State)
    (H : EddsaDomain Salt Seed G M → F) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      ProbComp.eval ((eddsaDetForgeLoop strong g a sk skSeed B rem log st).run
        fun d => pure (H d)) =
      ProbComp.eval (genericDetLoop g a sk skSeed B
        (fun | .sign m s => some (m, s) | .forge _ _ => none)
        (fun lg r H' => match r with
          | .forge m sig =>
            checkEddsaFresh strong lg m sig &&
              decide (sk • g ≠ 0 ∧ sig.s • g = sig.R + H' (.inr (a, sig.R, sk • g, m)) • (sk • g))
          | .sign _ _ => false)
        rem log st H)
  | 0, _, _ => by
    unfold eddsaDetForgeLoop genericDetLoop
    rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    dsimp only
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_
    cases resp <;> simp
  | rem + 1, _, _ => by
    unfold eddsaDetForgeLoop genericDetLoop
    rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    dsimp only
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_
    cases resp with
    | forge _ _ => simp
    | sign _ _ =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]
      exact prob_detForgeLoop_eq_generic strong g a sk skSeed B H rem _ _

private theorem prob_randForgeLoop_eq_generic {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (strong : Bool) (g : G) (a : Salt) (sk : F)
    (B : EddsaOnline Salt Seed G M F State) (H : EddsaDomain Salt Seed G M → F) :
    ∀ (rem : ℕ) (tbl : List (M × F)) (log : List (M × EddsaSig G F))
      (st : Option (State × EddsaSig G F)),
      ProbComp.eval ((eddsaRandForgeLoop strong g a sk B rem tbl log st).run fun d => pure (H d)) =
      ProbComp.eval (genericRandLoop g a sk B
        (fun | .sign m s => some (m, s) | .forge _ _ => none)
        (fun lg r H' => match r with
          | .forge m sig =>
            checkEddsaFresh strong lg m sig &&
              decide (sk • g ≠ 0 ∧ sig.s • g = sig.R + H' (.inr (a, sig.R, sk • g, m)) • (sk • g))
          | .sign _ _ => false)
        rem tbl log st H)
  | 0, _, _, _ => by
    unfold eddsaRandForgeLoop genericRandLoop
    rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    dsimp only
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_
    cases resp <;> simp
  | rem + 1, _, _, _ => by
    unfold eddsaRandForgeLoop genericRandLoop
    rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbComp.eval_bind]
    dsimp only
    refine Probability.PMF.bind_congr_on_support _ _ _ fun resp _ => ?_
    cases resp with
    | forge _ _ => simp
    | sign _ _ =>
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
        pure_bind, ProbComp.eval_bind]
      congr 1
      funext ⟨_, tbl'⟩
      exact prob_randForgeLoop_eq_generic strong g a sk B H rem tbl' _ _

/-- **Unconditional `BF-ROM` deterministic-vs-randomized nonce indistinguishability.** -/
public theorem bfrom_eddsaDet_vs_rand_le {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaDistOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (eddsaDetDistExp g q) B)
      (bfromGame O (eddsaRandDistExp g q) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  have h := generic_bfrom_abs_sub_le (q := q) g O B hB
    (fun | .sign m s => some (m, s) | .halt _ => none)
    (fun _ _ _ r _ => match r with | .halt b => b | .sign _ _ => false)
    (fun _ _ _ _ _ _ _ => rfl)
  have h1 : bfromGame O (eddsaDetDistExp g q) B = O.toPMF.bind fun H =>
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        (PMF.uniformOfFintype Seed).bind fun skSeed =>
          ProbComp.eval (genericDetLoop g a (sk : F) skSeed B
            (fun | .sign m s => some (m, s) | .halt _ => none)
            (fun _ r _ => match r with | .halt b => b | .sign _ _ => false) q [] none H) := by
    simp only [bfromGame, evalAgainstOracle, eddsaDetDistExp, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun H _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun sk _ =>
          Probability.PMF.bind_congr_on_support _ _ _ fun skSeed _ =>
            prob_detDistLoop_eq_generic g a (sk : F) skSeed B H q [] none
  have h2 : bfromGame O (eddsaRandDistExp g q) B = O.toPMF.bind fun H =>
      (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype Fˣ).bind fun sk =>
        ProbComp.eval (genericRandLoop g a (sk : F) B
          (fun | .sign m s => some (m, s) | .halt _ => none)
          (fun _ r _ => match r with | .halt b => b | .sign _ _ => false) q [] [] none H) := by
    simp only [bfromGame, evalAgainstOracle, eddsaRandDistExp, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun H _ =>
      Probability.PMF.bind_congr_on_support _ _ _ fun a _ =>
        Probability.PMF.bind_congr_on_support _ _ _ fun sk _ =>
          prob_randDistLoop_eq_generic g a (sk : F) B H q [] [] none
  rw [Game.coe_advantage, h1, h2]
  exact h

/-- Simplified unconditional `BF-ROM` deterministic-vs-randomized nonce indistinguishability. -/
public theorem bfrom_eddsaDet_vs_rand_le_simple {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaDistOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (eddsaDetDistExp g q) B)
      (bfromGame O (eddsaRandDistExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  linarith [bfrom_eddsaDet_vs_rand_le (q := q) g O B hB,
    card_filter_div_prod_le (A := Salt) (B := Seed) O Sum.isLeft]

private theorem generic_bfrom_forge_abs_sub_le {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) (strong : Bool) :
    |((O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Seed).bind fun skSeed =>
          ProbComp.eval ((eddsaDetForgeLoop strong g a (sk : F) skSeed B q [] none).run
            fun d => pure (H d))) true).toReal -
      ((O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype Fˣ).bind fun sk =>
          ProbComp.eval ((eddsaRandForgeLoop strong g a (sk : F) B q [] [] none).run
            fun d => pure (H d))) true).toReal| ≤
      ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  simp_rw [prob_detForgeLoop_eq_generic, prob_randForgeLoop_eq_generic]
  exact generic_bfrom_abs_sub_le (q := q) g O B hB
    (fun | .sign m s => some (m, s) | .forge _ _ => none)
    (fun a sk lg r H' => match r with
      | .forge m sig =>
        let fresh := if strong then decide ((m, sig) ∉ lg) else decide (m ∉ lg.map Prod.fst)
        fresh &&
          decide (sk • g ≠ 0 ∧ sig.s • g = sig.R + H' (.inr (a, sig.R, sk • g, m)) • (sk • g))
      | .sign _ _ => false)
    (fun _ _ _ r _ _ heq => by
      cases r <;> simp [heq])

private theorem bfrom_eddsaForge_le_rand {P q T : ℕ} (strong : Bool) (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O
      (if strong then eddsaSufCmaExp g q else eddsaEufCmaExp g q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O
        (if strong then eddsaRandSufCmaExp g q else eddsaRandEufCmaExp g q) B) : ℝ) +
        ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  have h := generic_bfrom_forge_abs_sub_le (q := q) g O B hB strong
  have h1 : (Game.succProbability (bfromGame O
      (if strong then eddsaSufCmaExp g q else eddsaEufCmaExp g q) B) : ℝ) =
      ((O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype Fˣ).bind fun sk => (PMF.uniformOfFintype Seed).bind fun skSeed =>
          ProbComp.eval ((eddsaDetForgeLoop strong g a (sk : F) skSeed B q [] none).run
            fun d => pure (H d))) true).toReal := by
    cases strong <;> simp [Game.coe_succProbability, bfromGame, evalAgainstOracle,
      eddsaEufCmaExp, eddsaSufCmaExp, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have h2 : (Game.succProbability (bfromGame O
      (if strong then eddsaRandSufCmaExp g q else eddsaRandEufCmaExp g q) B) : ℝ) =
      ((O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        (PMF.uniformOfFintype Fˣ).bind fun sk =>
          ProbComp.eval ((eddsaRandForgeLoop strong g a (sk : F) B q [] [] none).run
            fun d => pure (H d))) true).toReal := by
    cases strong <;> simp [Game.coe_succProbability, bfromGame, evalAgainstOracle,
      eddsaRandEufCmaExp, eddsaRandSufCmaExp, ProbOracleComp.run_bind,
      ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [h1, h2]
  linarith [(abs_le.mp h).2]

/-- Unconditional `BF-ROM` reduction from deterministic-nonce `EUF-CMA` salted EdDSA to memoized
randomized-nonce `EUF-CMA` salted EdDSA. -/
public theorem bfrom_eddsaEufCma_le_rand {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (eddsaEufCmaExp g q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (eddsaRandEufCmaExp g q) B) : ℝ) +
        ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  simpa using bfrom_eddsaForge_le_rand (q := q) false g O B hB

/-- Simplified unconditional `BF-ROM` `EUF-CMA` deterministic-to-randomized reduction. -/
public theorem bfrom_eddsaEufCma_le_rand_simple {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (eddsaEufCmaExp g q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (eddsaRandEufCmaExp g q) B) : ℝ) +
        (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  linarith [bfrom_eddsaEufCma_le_rand (q := q) g O B hB,
    card_filter_div_prod_le (A := Salt) (B := Seed) O Sum.isLeft]

/-- Unconditional `BF-ROM` reduction from deterministic-nonce `SUF-CMA` salted EdDSA to memoized
randomized-nonce `SUF-CMA` salted EdDSA. -/
public theorem bfrom_eddsaSufCma_le_rand {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (eddsaRandSufCmaExp g q) B) : ℝ) +
        ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  simpa using bfrom_eddsaForge_le_rand (q := q) true g O B hB

/-- Simplified unconditional `BF-ROM` `SUF-CMA` deterministic-to-randomized reduction. -/
public theorem bfrom_eddsaSufCma_le_rand_simple {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (eddsaRandSufCmaExp g q) B) : ℝ) +
        (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  linarith [bfrom_eddsaSufCma_le_rand (q := q) g O B hB,
    card_filter_div_prod_le (A := Salt) (B := Seed) O Sum.isLeft]

end PublicTheorems

end Cslib.Crypto.AIROM.SaltedEdDSA
