/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.BFROM

/-!
# Auxiliary-Input Random Oracle Bounds for Salted Revocable IBE

Lifts the `(P, T)`-`BF-ROM` adaptive `IND-RID-CPA` bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.BFROM` to `(S, T)`-`AI-ROM` via the
Coretti-Dodis-Guo-Steinberger bit-fixing presampling theorem (`airom_to_bfrom_distinguish_of_le`):

* **Unconditional `T = 0` bounds**: `airom_saltedRevIbe_real_rand_zero_le`,
  `airom_saltedRevIbe_lr_zero_le` (for arbitrary `S`, `1 <= P`, `0 < slack`, without a `G2`
  generator assumption), plus exact `= 0` zero-advice corollaries
  `airom_saltedRevIbe_real_rand_pure_zero_eq` and `airom_saltedRevIbe_lr_pure_zero_eq`.
* **Conditional `(S, T)`-`AI-ROM` BDH reduction steps**: `airom_saltedRevIbe_real_rand_le_of_bdh_le`
  and `airom_saltedRevIbe_lr_le_of_bdh_le` (charging `P / |Salt|` and presampling overhead only once
  for Left-vs-Right).
* **Junk-free `S = 0` pure-ROM corollaries**: `airom_saltedRevIbe_real_rand_pure_le_of_bdh_le` and
  `airom_saltedRevIbe_lr_pure_le_of_bdh_le`, with zero presampling loss or salt-collision term.

**Scope disclosure (tracking issue #25914):** The conditional `*_of_bdh_le` theorems are concrete
per-adversary `AI-ROM` reduction steps whose `hBdh` hypothesis bounds `saltedRevIbeBDHGame`
instantiated with `A.online sigma`, without an adversary efficiency class or reduction efficiency
certificate.

## Main results

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.saltedRevIbeBDHGame_congr_empty`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_real_rand_zero_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_lr_zero_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_real_rand_pure_zero_eq`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_lr_pure_zero_eq`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_real_rand_le_of_bdh_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_lr_le_of_bdh_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_real_rand_pure_le_of_bdh_le`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.airom_saltedRevIbe_lr_pure_le_of_bdh_le`
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Id] [DecidableEq Id]
  [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]

/-! ### Oracle-Distribution Congruence and Zero-Advice Equivalence -/

/-- `saltedRevIbeBDHGame` is invariant across empty bit-fixing oracles (`O.fixed` empty) regardless
of the nominal fixing budget `P`. -/
public theorem saltedRevIbeBDHGame_congr_empty {P₁ P₂ : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (q₁ q₂ T : ℕ)
    {O₁ : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P₁}
    {O₂ : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P₂}
    (h₁ : O₁.fixed = ∅) (h₂ : O₂.fixed = ∅)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O₁ B =
      saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O₂ B := by
  unfold saltedRevIbeBDHGame
  split_ifs
  · simp only [O₁.toPMF_of_fixed_eq_empty h₁, O₂.toPMF_of_fixed_eq_empty h₂]
  · rfl

private theorem airomGame_zero_advice_eq_bfromGame_zero {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (exp : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R 0 γ α) (O : BitFixingOracle D R 0) :
    airomGame exp A = bfromGame O exp (A.online Fin.elim0) := by
  have hfixed : O.fixed = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero O.card_le)
  simp only [airomGame, bfromGame, evalAgainstOracle, O.toPMF_of_fixed_eq_empty hfixed]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  rw [Subsingleton.elim (A.preprocess H) Fin.elim0]

/-! ### Unconditional `T = 0` `(S, 0)`-`AI-ROM` Bounds -/

/-- **Unconditional `(S, 0)`-`AI-ROM` Real-vs-Random Bound.** For any `1 <= P` and `0 < slack`,
every zero-RO-query adaptive `IND-RID-CPA` adversary with `S`-bit advice has Real-vs-Random
advantage at most
`P / |Salt| + 2 * log 2 * (S + slack) * revIbeExpQueries q1 q2 0 / P + 2 ^ (-slack)`. -/
public theorem airom_saltedRevIbe_real_rand_zero_le {S P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (saltedRevIbeRealGame (F := F) pair g₁ q₁ q₂ A)
      (saltedRevIbeRandGame (F := F) g₁ q₁ q₂ A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
      2 * Real.log 2 * ((S : ℝ) + slack) * (revIbeExpQueries q₁ q₂ 0 : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedRevIbeRealExp (F := F) pair g₁ q₁ q₂) (saltedRevIbeRandExp (F := F) g₁ q₁ q₂)
    (fun _ hB => isQueryBounded_saltedRevIbeRealExp pair g₁ q₁ q₂ hB)
    (fun _ hB => isQueryBounded_saltedRevIbeRandExp g₁ q₁ q₂ hB)
    A hA hP hslack (fun O σ =>
      bfrom_saltedRevIbe_real_rand_zero_le O pair g₁ q₁ q₂ (hA.online_bounded σ))

/-- **Unconditional `(S, 0)`-`AI-ROM` Left-vs-Right Bound.** For any `1 <= P` and `0 < slack`,
every zero-RO-query adaptive `IND-RID-CPA` adversary with `S`-bit advice has Left-vs-Right
advantage at most
`P / |Salt| + 2 * log 2 * (S + slack) * revIbeExpQueries q1 q2 0 / P + 2 ^ (-slack)`. -/
public theorem airom_saltedRevIbe_lr_zero_le {S P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen)
      mLen S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ false A)
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ true A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
      2 * Real.log 2 * ((S : ℝ) + slack) * (revIbeExpQueries q₁ q₂ 0 : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ false)
    (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ true)
    (fun _ hB => isQueryBounded_saltedRevIbeLRExp pair g₁ q₁ q₂ false hB)
    (fun _ hB => isQueryBounded_saltedRevIbeLRExp pair g₁ q₁ q₂ true hB)
    A hA hP hslack (fun O σ =>
      bfrom_saltedRevIbe_lr_zero_le O pair g₁ q₁ q₂ (hA.online_bounded σ))

omit [Nonempty Salt] [DecidableEq Salt] in
private theorem airom_pure_zero_eq_of_bfrom_le {D R γ α : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (exp₁ exp₂ : (γ → ProbOracleComp (fun _ : D => R) α) → ProbOracleComp (fun _ : D => R) Bool)
    (A : AIROMAdversary D R 0 γ α) (O₀ : BitFixingOracle D R 0)
    (hle : (Game.advantage (bfromGame O₀ exp₁ (A.online Fin.elim0))
      (bfromGame O₀ exp₂ (A.online Fin.elim0)) : ℝ) ≤ (0 : ℕ) / (Fintype.card Salt : ℝ)) :
    (Game.advantage (airomGame exp₁ A) (airomGame exp₂ A) : ℝ) = 0 := by
  rw [← airomGame_zero_advice_eq_bfromGame_zero _ A O₀,
    ← airomGame_zero_advice_eq_bfromGame_zero _ A O₀] at hle
  simp only [Nat.cast_zero, zero_div] at hle
  exact le_antisymm hle (NNReal.coe_nonneg _)

/-- **Exact Pure-ROM (`S = 0, T = 0`) Real-vs-Random Identity.** With zero advice and zero RO
queries, Real-vs-Random advantage is identically `0`. -/
public theorem airom_saltedRevIbe_real_rand_pure_zero_eq
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen 0)
    (hA : A.IsQueryBounded 0) :
    (Game.advantage
      (saltedRevIbeRealGame (F := F) pair g₁ q₁ q₂ A)
      (saltedRevIbeRandGame (F := F) g₁ q₁ q₂ A) : ℝ) = 0 :=
  airom_pure_zero_eq_of_bfrom_le (Salt := Salt) _ _ A
    ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
    (bfrom_saltedRevIbe_real_rand_zero_le _ pair g₁ q₁ q₂ (hA.online_bounded Fin.elim0))

/-- **Exact Pure-ROM (`S = 0, T = 0`) Left-vs-Right Identity.** With zero advice and zero RO
queries, Left-vs-Right advantage is identically `0`. -/
public theorem airom_saltedRevIbe_lr_pure_zero_eq
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen)
      mLen 0)
    (hA : A.IsQueryBounded 0) :
    (Game.advantage
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ false A)
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ true A) : ℝ) = 0 :=
  airom_pure_zero_eq_of_bfrom_le (Salt := Salt) _ _ A
    ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
    (bfrom_saltedRevIbe_lr_zero_le _ pair g₁ q₁ q₂ (hA.online_bounded Fin.elim0))

/-! ### Conditional `(S, T)`-`AI-ROM` BDH Reduction Steps -/

/-- **Conditional `(S, T)`-`AI-ROM` Adaptive `IND-RID-CPA` Real-vs-Random Bound.**
For any `1 <= P` and `0 < slack`, if `saltedRevIbeBDHGame` succeeds with probability at most
`epsBdh` against every `P`-bit-fixing oracle `O` and advice string `sigma`, then `A`'s
Real-vs-Random advantage is at most
`P / |Salt| + 2 * (Q + 1) * Q * epsBdh + 2 * log 2 * (S + slack) * revIbeExpQueries q1 q2 T / P
+ 2 ^ (-slack)` where `Q = revIbeAdvQueries q1 q2 T`.
Per-adversary reduction step without an adversary efficiency class or reduction efficiency
certificate (tracking issue #25914). -/
public theorem airom_saltedRevIbe_real_rand_le_of_bdh_le {S T P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack epsBdh : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
      (σ : BitString S),
      (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O (A.online σ)) : ℝ) ≤
        epsBdh) :
    (Game.advantage
      (saltedRevIbeRealGame (F := F) pair g₁ q₁ q₂ A)
      (saltedRevIbeRandGame (F := F) g₁ q₁ q₂ A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
      ((2 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) * epsBdh +
      2 * Real.log 2 * ((S : ℝ) + slack) * (revIbeExpQueries q₁ q₂ T : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedRevIbeRealExp (F := F) pair g₁ q₁ q₂) (saltedRevIbeRandExp (F := F) g₁ q₁ q₂)
    (fun _ hB => isQueryBounded_saltedRevIbeRealExp pair g₁ q₁ q₂ hB)
    (fun _ hB => isQueryBounded_saltedRevIbeRandExp g₁ q₁ q₂ hB)
    A hA hP hslack (fun O σ =>
      bfrom_saltedRevIbe_real_rand_le_of_bdh_le O pair g₁ g₂ hg₂ q₁ q₂ (hA.online_bounded σ)
        (hBdh O σ))

/-- **Conditional `(S, T)`-`AI-ROM` Adaptive `IND-RID-CPA` Left-vs-Right Bound.**
For any `1 <= P` and `0 < slack`, if `saltedRevIbeBDHGame` succeeds with probability at most
`epsBdh` against every `P`-bit-fixing oracle `O` and advice string `sigma`, then `A`'s
Left-vs-Right advantage is at most
`P / |Salt| + 4 * (Q + 1) * Q * epsBdh + 2 * log 2 * (S + slack) * revIbeExpQueries q1 q2 T / P
+ 2 ^ (-slack)` where `Q = revIbeAdvQueries q1 q2 T`, charging `P / |Salt|` and the presampling
overhead only once. Per-adversary reduction step without an adversary efficiency class or
reduction efficiency certificate (tracking issue #25914). -/
public theorem airom_saltedRevIbe_lr_le_of_bdh_le {S T P : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen)
      mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack epsBdh : ℝ} (hslack : 0 < slack)
    (hBdh : ∀ (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) P)
      (σ : BitString S),
      (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O (A.online σ)) : ℝ) ≤
        epsBdh) :
    (Game.advantage
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ false A)
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ true A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
      ((4 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) * epsBdh +
      2 * Real.log 2 * ((S : ℝ) + slack) * (revIbeExpQueries q₁ q₂ T : ℝ) / (P : ℝ) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ false)
    (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ true)
    (fun _ hB => isQueryBounded_saltedRevIbeLRExp pair g₁ q₁ q₂ false hB)
    (fun _ hB => isQueryBounded_saltedRevIbeLRExp pair g₁ q₁ q₂ true hB)
    A hA hP hslack (fun O σ =>
      bfrom_saltedRevIbe_lr_le_of_bdh_le O pair g₁ g₂ hg₂ q₁ q₂ (hA.online_bounded σ) (hBdh O σ))

/-! ### Junk-Free `S = 0` Pure-ROM Corollaries -/

/-- **Pure-ROM (`S = 0`) Real-vs-Random Bound.** With zero advice bits, there is no salt-collision
or presampling loss: `Adv <= 2 * (Q + 1) * Q * epsBdh` where `Q = revIbeAdvQueries q1 q2 T`
(tracking issue #25914). -/
public theorem airom_saltedRevIbe_real_rand_pure_le_of_bdh_le {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) 0)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen 0)
    (hA : A.IsQueryBounded T) {epsBdh : ℝ}
    (hBdh : (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O (A.online Fin.elim0)) :
      ℝ) ≤ epsBdh) :
    (Game.advantage
      (saltedRevIbeRealGame (F := F) pair g₁ q₁ q₂ A)
      (saltedRevIbeRandGame (F := F) g₁ q₁ q₂ A) : ℝ) ≤
      ((2 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) * epsBdh := by
  have hbf := bfrom_saltedRevIbe_real_rand_le_of_bdh_le O pair g₁ g₂ hg₂ q₁ q₂
    (hA.online_bounded Fin.elim0) hBdh
  rw [← airomGame_zero_advice_eq_bfromGame_zero _ A O,
    ← airomGame_zero_advice_eq_bfromGame_zero _ A O] at hbf
  unfold saltedRevIbeRealGame saltedRevIbeRandGame
  simpa only [Nat.cast_zero, zero_div, zero_add] using hbf

/-- **Pure-ROM (`S = 0`) Left-vs-Right Bound.** With zero advice bits, there is no salt-collision
or presampling loss: `Adv <= 4 * (Q + 1) * Q * epsBdh` where `Q = revIbeAdvQueries q1 q2 T`
(tracking issue #25914). -/
public theorem airom_saltedRevIbe_lr_pure_le_of_bdh_le {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (hg₂ : Function.Bijective fun k : F => k • g₂) (q₁ q₂ : ℕ)
    (O : BitFixingOracle (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) 0)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen)
      mLen 0)
    (hA : A.IsQueryBounded T) {epsBdh : ℝ}
    (hBdh : (Game.succProbability (saltedRevIbeBDHGame pair g₁ g₂ q₁ q₂ T O (A.online Fin.elim0)) :
      ℝ) ≤ epsBdh) :
    (Game.advantage
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ false A)
      (saltedRevIbeLRGame (F := F) pair g₁ q₁ q₂ true A) : ℝ) ≤
      ((4 * (revIbeAdvQueries q₁ q₂ T + 1) * revIbeAdvQueries q₁ q₂ T : ℕ) : ℝ) * epsBdh := by
  have hbf := bfrom_saltedRevIbe_lr_le_of_bdh_le O pair g₁ g₂ hg₂ q₁ q₂
    (hA.online_bounded Fin.elim0) hBdh
  rw [← airomGame_zero_advice_eq_bfromGame_zero _ A O,
    ← airomGame_zero_advice_eq_bfromGame_zero _ A O] at hbf
  unfold saltedRevIbeLRGame
  simpa only [Nat.cast_zero, zero_div, zero_add] using hbf

end Cslib.Crypto.AIROM.SaltedRevocableIBE
