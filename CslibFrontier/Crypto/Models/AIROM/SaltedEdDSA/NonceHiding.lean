/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.SeedTrack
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

section PublicTheorems

variable {Salt Seed G M F State : Type}
  [AddCommGroup G] [Field F] [Fintype F] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]

private theorem detDistLoop_eq_generic {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaDistOnline Salt Seed G M F State) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      eddsaDetDistLoop g a sk skSeed B rem st =
      genericDetOracleLoop g a sk skSeed B
        (fun | .sign m s => some (m, s) | .halt _ => none)
        (fun _ r => .inr (match r with | .halt b => b | .sign _ _ => false))
        rem log st := by
  intro rem
  induction rem with
  | zero =>
    intro _ _
    rw [eddsaDetDistLoop, genericDetOracleLoop]
    exact congrArg _ (funext fun r => by cases r <;> rfl)
  | succ _ ih =>
    intro _ _
    rw [eddsaDetDistLoop, genericDetOracleLoop]
    exact congrArg _ (funext fun r => by
      cases r with
      | halt _ => rfl
      | sign _ _ => exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => ih _ _)))

private theorem randDistLoop_eq_generic {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq M]
    (g : G) (a : Salt) (sk : F)
    (B : EddsaDistOnline Salt Seed G M F State) :
    ∀ (rem : ℕ) (tbl : List (M × F)) (log : List (M × EddsaSig G F))
      (st : Option (State × EddsaSig G F)),
      eddsaRandDistLoop g a sk B rem tbl st =
      genericRandOracleLoop g a sk B
        (fun | .sign m s => some (m, s) | .halt _ => none)
        (fun _ r => .inr (match r with | .halt b => b | .sign _ _ => false))
        rem tbl log st := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _
    rw [eddsaRandDistLoop, genericRandOracleLoop]
    exact congrArg _ (funext fun r => by cases r <;> rfl)
  | succ _ ih =>
    intro _ _ _
    rw [eddsaRandDistLoop, genericRandOracleLoop]
    exact congrArg _ (funext fun r => by
      cases r with
      | halt _ => rfl
      | sign _ _ =>
        dsimp only
        exact congrArg _ (funext fun p => by
          rcases p with ⟨_, tbl'⟩
          exact congrArg _ (funext fun _ => ih tbl' _ _)))

private theorem detForgeLoop_eq_generic {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (strong : Bool) (g : G) (a : Salt) (sk : F)
    (skSeed : Seed) (B : EddsaOnline Salt Seed G M F State) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      eddsaDetForgeLoop strong g a sk skSeed B rem log st =
      genericDetOracleLoop g a sk skSeed B
        (fun | .sign m s => some (m, s) | .forge _ _ => none)
        (fun lg r => match r with
          | .forge m sig => .inl (a, sig.R, sk • g, m, fun c =>
            checkEddsaFresh strong lg m sig &&
              decide (sk • g ≠ 0 ∧ sig.s • g = sig.R + c • (sk • g)))
          | .sign _ _ => .inr false)
        rem log st := by
  intro rem
  induction rem with
  | zero =>
    intro _ _
    rw [eddsaDetForgeLoop, genericDetOracleLoop]
    exact congrArg _ (funext fun r => by cases r <;> rfl)
  | succ _ ih =>
    intro _ _
    rw [eddsaDetForgeLoop, genericDetOracleLoop]
    exact congrArg _ (funext fun r => by
      cases r with
      | forge _ _ => rfl
      | sign _ _ => exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => ih _ _)))

private theorem randForgeLoop_eq_generic {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (strong : Bool) (g : G) (a : Salt) (sk : F)
    (B : EddsaOnline Salt Seed G M F State) :
    ∀ (rem : ℕ) (tbl : List (M × F)) (log : List (M × EddsaSig G F))
      (st : Option (State × EddsaSig G F)),
      eddsaRandForgeLoop strong g a sk B rem tbl log st =
      genericRandOracleLoop g a sk B
        (fun | .sign m s => some (m, s) | .forge _ _ => none)
        (fun lg r => match r with
          | .forge m sig => .inl (a, sig.R, sk • g, m, fun c =>
            checkEddsaFresh strong lg m sig &&
              decide (sk • g ≠ 0 ∧ sig.s • g = sig.R + c • (sk • g)))
          | .sign _ _ => .inr false)
        rem tbl log st := by
  intro rem
  induction rem with
  | zero =>
    intro _ _ _
    rw [eddsaRandForgeLoop, genericRandOracleLoop]
    exact congrArg _ (funext fun r => by cases r <;> rfl)
  | succ _ ih =>
    intro _ _ _
    rw [eddsaRandForgeLoop, genericRandOracleLoop]
    exact congrArg _ (funext fun r => by
      cases r with
      | forge _ _ => rfl
      | sign _ _ =>
        dsimp only
        exact congrArg _ (funext fun p => by
          rcases p with ⟨_, tbl'⟩
          exact congrArg _ (funext fun _ => ih tbl' _ _)))

/-- **Unconditional `BF-ROM` deterministic-vs-randomized nonce indistinguishability.** -/
public theorem bfrom_eddsaDet_vs_rand_le {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaDistOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (eddsaDetDistExp g q) B)
      (bfromGame O (eddsaRandDistExp g q) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  have h1 : eddsaDetDistExp g q B = genericDetExp g q
      (fun | .sign m s => some (m, s) | .halt _ => none)
      (fun _ _ _ r => .inr (match r with | .halt b => b | .sign _ _ => false)) B := by
    simp only [eddsaDetDistExp, genericDetExp]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      detDistLoop_eq_generic _ _ _ _ _ _ _ _)))
  have h2 : eddsaRandDistExp g q B = genericRandExp g q
      (fun | .sign m s => some (m, s) | .halt _ => none)
      (fun _ _ _ r => .inr (match r with | .halt b => b | .sign _ _ => false)) B := by
    simp only [eddsaRandDistExp, genericRandExp]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      randDistLoop_eq_generic _ _ _ _ _ _ _ _))
  rw [bfromGame_eq, bfromGame_eq, h1, h2, ← bfromGame_eq, ← bfromGame_eq]
  exact generic_bfrom_abs_sub_le (q := q) g O B hB _ _

/-- Simplified unconditional `BF-ROM` deterministic-vs-randomized nonce indistinguishability. -/
public theorem bfrom_eddsaDet_vs_rand_le_simple {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaDistOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (eddsaDetDistExp g q) B)
      (bfromGame O (eddsaRandDistExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  have hS : (1 : ℝ) ≤ (Fintype.card Seed : ℝ) := by exact_mod_cast Fintype.card_pos (α := Seed)
  have hc : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans O.card_le
  have hfrac : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) :=
    (div_le_div_of_nonneg_right hc (by positivity)).trans <| by
      simpa only [mul_one] using div_le_div_of_nonneg_left (Nat.cast_nonneg P)
        (by positivity) (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
  linarith [bfrom_eddsaDet_vs_rand_le (q := q) g O B hB]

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
  let onSign : EddsaQuery G M F State → Option (M × State)
    | .sign m s => some (m, s) | .forge _ _ => none
  let fin (a : Salt) (sk : F) (lg : List (M × EddsaSig G F)) (r : EddsaQuery G M F State) :
      (Salt × G × G × M × (F → Bool)) ⊕ Bool :=
    match r with
    | .forge m sig => .inl (a, sig.R, sk • g, m, fun c =>
        checkEddsaFresh strong lg m sig && decide (sk • g ≠ 0 ∧ sig.s • g = sig.R + c • (sk • g)))
    | .sign _ _ => .inr false
  have h1 : (if strong then eddsaSufCmaExp g q else eddsaEufCmaExp g q) B =
      genericDetExp g q onSign fin B := by
    cases strong <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, eddsaEufCmaExp, eddsaSufCmaExp,
        genericDetExp, onSign, fin]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        detForgeLoop_eq_generic _ _ _ _ _ _ _ _ _))))
  have h2 : (if strong then eddsaRandSufCmaExp g q else eddsaRandEufCmaExp g q) B =
      genericRandExp g q onSign fin B := by
    cases strong <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, eddsaRandEufCmaExp, eddsaRandSufCmaExp,
        genericRandExp, onSign, fin]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
        randForgeLoop_eq_generic _ _ _ _ _ _ _ _ _)))
  have h := generic_bfrom_abs_sub_le (q := q) g O B hB onSign fin
  rw [Game.coe_advantage] at h
  rw [bfromGame_eq, bfromGame_eq, h1, h2, ← bfromGame_eq, ← bfromGame_eq]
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

omit [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq Salt] [DecidableEq Seed]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F] in
private theorem card_left_div_prod_le {P : ℕ}
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P) :
    ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
      ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) := by
  have hS : (1 : ℝ) ≤ (Fintype.card Seed : ℝ) := by exact_mod_cast Fintype.card_pos (α := Seed)
  have hc : ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans O.card_le
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans <| by
    simpa only [mul_one] using div_le_div_of_nonneg_left (Nat.cast_nonneg P)
      (by positivity) (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))

/-- Simplified unconditional `BF-ROM` `EUF-CMA` deterministic-to-randomized reduction. -/
public theorem bfrom_eddsaEufCma_le_rand_simple {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (eddsaEufCmaExp g q) B) : ℝ) ≤
      (Game.succProbability (bfromGame O (eddsaRandEufCmaExp g q) B) : ℝ) +
        (P : ℝ) / (Fintype.card Salt : ℝ) + (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) := by
  linarith [bfrom_eddsaEufCma_le_rand (q := q) g O B hB, card_left_div_prod_le O]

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
  linarith [bfrom_eddsaSufCma_le_rand (q := q) g O B hB, card_left_div_prod_le O]

end PublicTheorems

end Cslib.Crypto.AIROM.SaltedEdDSA
