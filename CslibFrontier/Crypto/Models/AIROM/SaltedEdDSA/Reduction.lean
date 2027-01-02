/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.NonceHiding
public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.ZeroQuery
import Mathlib.Tactic.Linarith

/-!
# Concrete `(P, T)`-`BF-ROM` Reduction Steps for Salted EdDSA

Combines the unconditional `(P, T)`-`BF-ROM` deterministic-vs-randomized nonce coupling from
`CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.NonceHiding` with:

1. Per-adversary conditional `#25914` reduction steps from deterministic-nonce salted EdDSA
   (`eddsaEufCmaExp`, `eddsaSufCmaExp`) to memoized randomized-nonce key-prefixed Schnorr
   (`eddsaRandEufCmaExp`, `eddsaRandSufCmaExp`), valid for all `P, q, T` and all finite types.
2. An explicit, secret-key-free `SUF-CMA`-to-`EUF-CMA` / DLog-forking soundness bridge:
   if two verifying signatures share commitment `R` with distinct challenges `c1 != c2`, then
   `recoverSecretKey` recovers the exact secret key `sk` (`eddsa_fork_pair_recovers_sk`), and any
   pair-fresh verifying forgery in `SUF-CMA` either hits a fresh message or uses a distinct
   commitment `R != R_m` on a previously signed message (`sufCma_challenge_point_fresh`).

**Scope disclosure (intermediate reduction steps, tracking issue #25914):** The conditional
`BF-ROM` theorems assume a per-adversary upper bound `hRand` directly on the randomized-nonce
game (`eddsaRandEufCmaExp` / `eddsaRandSufCmaExp`), with no adversary efficiency class or
reduction efficiency certificate. Standalone computational discrete-logarithm security of salted
EdDSA remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_le_of_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaEufCma_le_of_rand_le_simple`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_le_of_rand_le`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.bfrom_eddsaSufCma_le_of_rand_le_simple`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.eddsa_fork_pair_recovers_sk`,
  `Cslib.Crypto.AIROM.SaltedEdDSA.sufCma_challenge_point_fresh`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section ConditionalBFROM

variable {Salt Seed G M F State : Type}
  [AddCommGroup G] [Field F] [Fintype F] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
  [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]

/-- Conditional `(P, T)`-`BF-ROM` `EUF-CMA` reduction step (tracking issue #25914; no adversary
efficiency class or reduction efficiency certificate): combines the unconditional nonce-hiding
bound `bfrom_eddsaEufCma_le_rand` with a per-adversary bound `hRand` on `eddsaRandEufCmaExp`. -/
public theorem bfrom_eddsaEufCma_le_of_rand_le {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T)
    {epsRand : ℝ}
    (hRand : (Game.succProbability (bfromGame O (eddsaRandEufCmaExp g q) B) : ℝ) ≤ epsRand) :
    (Game.succProbability (bfromGame O (eddsaEufCmaExp g q) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand := by
  linarith [bfrom_eddsaEufCma_le_rand (q := q) g O B hB]

/-- Simplified conditional `(P, T)`-`BF-ROM` `EUF-CMA` reduction step (tracking issue #25914). -/
public theorem bfrom_eddsaEufCma_le_of_rand_le_simple {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T)
    {epsRand : ℝ}
    (hRand : (Game.succProbability (bfromGame O (eddsaRandEufCmaExp g q) B) : ℝ) ≤ epsRand) :
    (Game.succProbability (bfromGame O (eddsaEufCmaExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand := by
  linarith [bfrom_eddsaEufCma_le_rand_simple (q := q) g O B hB]

/-- Conditional `(P, T)`-`BF-ROM` `SUF-CMA` reduction step (tracking issue #25914; no adversary
efficiency class or reduction efficiency certificate): combines the unconditional nonce-hiding
bound `bfrom_eddsaSufCma_le_rand` with a per-adversary bound `hRand` on `eddsaRandSufCmaExp`. -/
public theorem bfrom_eddsaSufCma_le_of_rand_le {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T)
    {epsRand : ℝ}
    (hRand : (Game.succProbability (bfromGame O (eddsaRandSufCmaExp g q) B) : ℝ) ≤ epsRand) :
    (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) ≤
      ((O.fixed.filter fun d => d.isLeft = true).card : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card Seed : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand := by
  linarith [bfrom_eddsaSufCma_le_rand (q := q) g O B hB]

/-- Simplified conditional `(P, T)`-`BF-ROM` `SUF-CMA` reduction step (tracking issue #25914). -/
public theorem bfrom_eddsaSufCma_le_of_rand_le_simple {P q T : ℕ} (g : G)
    (O : BitFixingOracle (EddsaDomain Salt Seed G M) F P)
    (B : EddsaOnline Salt Seed G M F State) (hB : ∀ c, (B c).IsQueryBounded T)
    {epsRand : ℝ}
    (hRand : (Game.succProbability (bfromGame O (eddsaRandSufCmaExp g q) B) : ℝ) ≤ epsRand) :
    (Game.succProbability (bfromGame O (eddsaSufCmaExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card Seed : ℝ) + epsRand := by
  linarith [bfrom_eddsaSufCma_le_rand_simple (q := q) g O B hB]

end ConditionalBFROM

/-! ### DLog-Forking Soundness and Strong-Unforgeability Challenge Freshness -/

section ForkingBridges

/-- **Forking extraction soundness.** Whenever two accepting transcripts for `(a, pk, m)` under
two oracles `H1, H2` share the same commitment `R` and receive distinct challenges `c1 != c2`,
`recoverSecretKey s1 s2 c1 c2` equals the secret key `sk` (for `g != 0` and `pk = sk * g`). -/
public theorem eddsa_fork_pair_recovers_sk {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (H₁ H₂ : EddsaDomain Salt Seed G M → F)
    (a : Salt) (sk : F) (m : M) {R : G} {s₁ s₂ : F}
    (h₁ : eddsaVerify g H₁ a (sk • g) m ⟨R, s₁⟩ = true)
    (h₂ : eddsaVerify g H₂ a (sk • g) m ⟨R, s₂⟩ = true)
    (hc : eddsaChallenge H₁ a R (sk • g) m ≠ eddsaChallenge H₂ a R (sk • g) m) :
    recoverSecretKey s₁ s₂ (eddsaChallenge H₁ a R (sk • g) m)
      (eddsaChallenge H₂ a R (sk • g) m) = sk := by
  simp only [eddsaVerify, decide_eq_true_eq] at h₁ h₂
  have hdiff : (s₁ - s₂) • g =
      (eddsaChallenge H₁ a R (sk • g) m - eddsaChallenge H₂ a R (sk • g) m) • (sk • g) := by
    rw [sub_smul, h₁.2, h₂.2, add_sub_add_left_eq_sub, sub_smul]
  have hne : eddsaChallenge H₁ a R (sk • g) m - eddsaChallenge H₂ a R (sk • g) m ≠ 0 :=
    sub_ne_zero.mpr hc
  have hpk : recoverSecretKey s₁ s₂ (eddsaChallenge H₁ a R (sk • g) m)
      (eddsaChallenge H₂ a R (sk • g) m) • g = sk • g := by
    rw [recoverSecretKey, div_eq_inv_mul, mul_smul, hdiff, inv_smul_smul₀ hne]
  have h0 : (recoverSecretKey s₁ s₂ (eddsaChallenge H₁ a R (sk • g) m)
      (eddsaChallenge H₂ a R (sk • g) m) - sk) • g = 0 := by
    rw [sub_smul, hpk, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hg)

/-- **Strong-unforgeability challenge freshness.** If every entry `(m', sig')` in the signing log
verifies under `(a, pk)`, then any pair-fresh verifying forgery `(m, sig) notin log` queries a
challenge point `(a, sig.R, pk, m)` distinct from every logged signing challenge point
`(a, sig'.R, pk, m')`. -/
public theorem sufCma_challenge_point_fresh {Salt Seed G M F : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (H : EddsaDomain Salt Seed G M → F)
    (a : Salt) (pk : G) (log : List (M × EddsaSig G F))
    (hlog : ∀ p ∈ log, eddsaVerify g H a pk p.1 p.2 = true)
    {m : M} {sig : EddsaSig G F}
    (hfresh : (m, sig) ∉ log) (hv : eddsaVerify g H a pk m sig = true) :
    ∀ p ∈ log, (a, sig.R, pk, m) ≠ (a, p.2.R, pk, p.1) := by
  intro ⟨m', sig'⟩ hp heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨-, hR, -, hm⟩
  subst hm
  have hv' := hlog (m, sig') hp
  have hs : sig.s = sig'.s := by
    cases sig with
    | mk R s =>
      cases sig' with
      | mk R' s' =>
        dsimp only at hR
        subst hR
        exact eddsaResponse_unique hg H a pk m hv hv'
  have hsig : sig = sig' := EddsaSig.ext hR hs
  exact hfresh (hsig ▸ hp)

end ForkingBridges

end Cslib.Crypto.AIROM.SaltedEdDSA
