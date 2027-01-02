/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Defs

/-!
# DLog-Forking Soundness and Strong-Unforgeability Challenge Freshness for Salted EdDSA

Provides the secret-key-free `SUF-CMA`-to-`EUF-CMA` / DLog-forking soundness bridges:

* `Cslib.Crypto.AIROM.SaltedEdDSA.eddsa_fork_pair_recovers_sk`: if two verifying signatures share
  commitment `R` with distinct challenges `c1 != c2`, then `recoverSecretKey` recovers the exact
  secret key `sk`.
* `Cslib.Crypto.AIROM.SaltedEdDSA.sufCma_challenge_point_fresh`: any pair-fresh verifying forgery
  in `SUF-CMA` queries a challenge point `(a, sig.R, pk, m)` distinct from every logged signing
  challenge point `(a, sig'.R, pk, m')`.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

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
  let H : EddsaDomain Salt Seed G Bool → F := fun
    | .inr (a', R', pk', false) => H₁ (.inr (a', R', pk', m))
    | .inr (a', R', pk', true) => H₂ (.inr (a', R', pk', m))
    | .inl _ => 0
  exact recoverSecretKey_eq_sk hg H a sk false true
    (by
      simp only [eddsaVerify, eddsaChallenge] at h₁ ⊢
      exact h₁)
    (by
      simp only [eddsaVerify, eddsaChallenge] at h₂ ⊢
      exact h₂)
    (by simpa [eddsaChallenge, H] using hc)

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
