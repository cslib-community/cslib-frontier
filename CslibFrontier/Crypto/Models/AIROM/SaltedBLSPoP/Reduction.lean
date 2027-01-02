/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.CDHGame
import CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.ReductionBridge
import Mathlib.Tactic.Positivity

/-!
# Conditional `BF-ROM` Unforgeability Reductions for Salted PoP-BLS Multi-Signatures

Exports conditional `(P, T)`-`BF-ROM` unforgeability reduction steps for adaptive
`q`-signing-query (`EUF-CMA`) and key-only (`EUF-KOA`) salted PoP-BLS multi-signatures, delegating
the explicit game-to-game reduction inequality to the non-re-exported internal bridge
`CslibFrontier.Crypto.Models.AIROM.SaltedBLSPoP.Internal.ReductionBridge`.

Explicit reduction inequalities are kept internal; only conditional `*_of_cdh_le` theorems
assuming an upper bound `eps_cdh` on the trapdoor-free Bellare-Rogaway co-CDH target game
(`saltedBLSPoPCDHGame` / `saltedBLSPoPKoaCDHGame`) are exported (#25914). Standalone computational
co-CDH security of salted PoP-BLS remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoP_le_of_cdh_le`: conditional `(P, T)`-`BF-ROM`
  adaptive `EUF-CMA` bound
  `P / |Salt| + ((q + 1) * (2 * T + 1) + k) / |G0| + ((q + 1) * (T + 1)) * eps_cdh`.
* `Cslib.Crypto.AIROM.SaltedBLSPoP.bfrom_saltedBLSPoPKoa_le_of_cdh_le`: conditional
  `(P, T)`-`BF-ROM` key-only `EUF-KOA` bound
  `P / |Salt| + (2 * T + 1 + k) / |G0| + (T + 1) * eps_cdh`.
-/

namespace Cslib.Crypto.AIROM.SaltedBLSPoP

open Cslib.Probability Cslib.ProbOracleComp

section MainBFROM

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Conditional `(P, T)`-`BF-ROM` unforgeability reduction step for adaptive `q`-signing-query
salted PoP-BLS multi-signatures with at most `k` cosigners (not a standalone computational co-CDH
security theorem; #25914). Assumes `hCdh` directly on the trapdoor-free `saltedBLSPoPCDHGame`. -/
public theorem bfrom_saltedBLSPoP_le_of_cdh_le {P k q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPOnline M G₁ Salt G₀ State} (hB : ∀ c, (B c).IsQueryBounded T)
    {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ q T O B) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (bfromGame O (saltedBLSPoPExp pair g₁ k q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((q + 1) * (2 * T + 1) + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        (((q + 1) * (T + 1) : ℕ) : ℝ) * eps_cdh :=
  (bfrom_saltedBLSPoP_le g₀ hg₀ pair g₁ hg₁ hpair O hB).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hCdh (by positivity)) _)

/-- Conditional `(P, T)`-`BF-ROM` unforgeability reduction step for key-only (`EUF-KOA`) salted
PoP-BLS multi-signatures with at most `k` cosigners (not a standalone computational co-CDH security
theorem; #25914). Assumes `hCdh` directly on the trapdoor-free `saltedBLSPoPKoaCDHGame`. -/
public theorem bfrom_saltedBLSPoPKoa_le_of_cdh_le {P k T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun c : F => c • g₀)
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hg₁ : Function.Bijective fun c : F => c • g₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × (M ⊕ G₁)) G₀ P)
    {B : SaltedBLSPoPKoaOnline M G₁ Salt G₀} (hB : ∀ c, (B c).IsQueryBounded T)
    {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedBLSPoPKoaCDHGame (F := F) g₀ g₁ T O B) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (bfromGame O (saltedBLSPoPKoaExp pair g₁ k) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((2 * T + 1 + k : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        ((T + 1 : ℕ) : ℝ) * eps_cdh := by
  let B' : SaltedBLSPoPOnline M G₁ Salt G₀ Unit := fun c => do
    let (m, signers, sig, pops) ← B ⟨c.pk, c.pop, c.salt⟩
    return .forge m signers sig pops
  have hB' : ∀ c, (B' c).IsQueryBounded T := fun c =>
    ((hB ⟨c.pk, c.pop, c.salt⟩).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero T).le
  have hCdh' : (Game.succProbability (saltedBLSPoPCDHGame (F := F) g₀ g₁ 0 T O B') : ℝ) ≤
      eps_cdh := hCdh
  have h := bfrom_saltedBLSPoP_le_of_cdh_le g₀ hg₀ pair g₁ hg₁ hpair O (k := k) (q := 0) hB' hCdh'
  rw [show bfromGame O (saltedBLSPoPKoaExp pair g₁ k) B =
      bfromGame O (saltedBLSPoPExp pair g₁ k 0) B' from rfl]
  simpa only [zero_add, one_mul] using h

end MainBFROM

end Cslib.Crypto.AIROM.SaltedBLSPoP
