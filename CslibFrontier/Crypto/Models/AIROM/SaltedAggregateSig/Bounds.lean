/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Bounds
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Presampling Reduction Steps for Salted Aggregate Signatures

Lifts the `(P, T)`-`BF-ROM` BGLS aggregate reductions in
`CslibFrontier.Crypto.Models.AIROM.SaltedAggregateSig.Reduction` through the bit-fixing
presampling engine (`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`) to concrete `(S, T)`-`AI-ROM`
bounds, junk-free `S = 0` pure-ROM corollaries (via `airomGame_zero_advice_eq_bfromGame`), and sharp
asymptotic `Filter.Eventually` `Negligible` reduction steps at a single balanced bit-fixing budget
`P*` for adaptive `EUF-CMA` and key-only `EUF-KOA` salted BGLS multi-message aggregate signatures.

**Scope disclosure (intermediate reduction steps, tracked in #25914):** These theorems fall short
of standalone computational co-CDH EUF-CMA/EUF-KOA security. Every theorem assumes a bound (`hCdh`
/ `hCdhBound`) directly on the proof-built Bellare-Rogaway aggregate co-CDH target game
(`saltedAggCDHGame` / `saltedAggKoaCDHGame`), which embeds `saltedAggSimLoop` and
`saltedAggPlantOracle` for a computationally unbounded `AIROMAdversary` without an adversary
efficiency class or reduction efficiency certificate; standalone computational co-CDH security of
salted BGLS aggregate signatures remains open (see #25914). Moreover, for `T >= 1` and
`maxAgg >= 1`, `hCdhBound` requires `P n < |G0 n|` (at `P n >= |G0 n|`, a bit-fixing oracle can
embed precomputed discrete-log / co-CDH tables on an auxiliary salt).

## Main results

* `Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAgg_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAgg_le_two_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAgg_zero_le_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` and junk-free `S = 0` pure-ROM adaptive aggregate `EUF-CMA` reduction steps
  with `((1 + (maxAgg - 1) * T) / |G0|) + ((q + 1) * T) * eps_cdh`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAggKoa_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAggKoa_le_two_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.airom_saltedAggKoa_zero_le_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` and junk-free `S = 0` pure-ROM key-only (`EUF-KOA`) reduction steps
  with `((1 + (maxAgg - 1) * T) / |G0|) + T * eps_cdh`.
* `Cslib.Crypto.AIROM.SaltedAggregateSig.negligible_airom_saltedAgg_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedAggregateSig.negligible_airom_saltedAggKoa_of_cdh_le`: sharp asymptotic
  `Filter.Eventually` `Negligible` reduction steps at the single balanced budget `P*` (requiring
  only polynomially bounded `q`, `maxAgg`, `T`, negligible `S n / |Salt n|`, eventually
  `2 ^ n <= |Salt n|`, eventually `2 ^ n <= |G0 n|`, and negligible `eps_cdh`, with no size
  assumptions on `G1 n`, `Gt n`, or `M n`).
-/

namespace Cslib.Crypto.AIROM.SaltedAggregateSig

open Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedFDH
open scoped NNReal

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Aggregate Reduction Steps -/

section ConcreteAIROM

variable {F G₀ G₁ Gₜ Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

omit [DecidableEq G₀] in
private theorem saltedAggGame_zero_maxAgg {S q : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (A : SaltedAggAdversary G₁ Salt M G₀ State S) :
    saltedAggGame pair g₁ 0 q A = PMF.pure false := by
  unfold saltedAggGame airomGame
  exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun H _ =>
    saltedAggExp_eq_false_of_zero_or_empty pair g₁ 0 q (A.online (A.preprocess H)) H
      (Or.inl rfl)).trans (PMF.bind_const _ _)

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
after `bfrom_saltedAgg_le`, lifts the `(P, T)`-`BF-ROM` adaptive aggregate `EUF-CMA` reduction
through bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming `hCdh` directly on the
proof-built `saltedAggCDHGame` (no adversary efficiency class or reduction efficiency certificate).
Computational co-CDH aggregate EUF-CMA security remains open; for `T >= 1` and `maxAgg >= 1`,
`hCdh` requires `P < |G0|`. -/
public theorem airom_saltedAgg_le_of_cdh_le {S maxAgg q T P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (A : SaltedAggAdversary G₁ Salt M G₀ State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedAggCDHGame g₀ ψ g₁ maxAgg q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedAggGame pair g₁ maxAgg q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q + maxAgg : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((1 + (maxAgg - 1) * T : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedAggExp pair g₁ maxAgg q)
    (fun _ hB => isQueryBounded_saltedAggExp pair g₁ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedAgg_le g₀ hg₀ ψ pair g₁ hpair hψ O (A.online σ)
          (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity)) _)

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
specializes `airom_saltedAgg_le_of_cdh_le` to `(S + slack) * ((q + 1) * T + q + maxAgg) <= P`,
assuming `hCdh` directly on `saltedAggCDHGame`. Handles `maxAgg = 0` cleanly. Computational co-CDH
aggregate EUF-CMA security remains open; for `T >= 1` and `maxAgg >= 1`, `hCdh` requires
`P < |G0|`. -/
public theorem airom_saltedAgg_le_two_of_cdh_le {S maxAgg q T P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (A : SaltedAggAdversary G₁ Salt M G₀ State S)
    (hA : A.IsQueryBounded T) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * T + q + maxAgg : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedAggCDHGame g₀ ψ g₁ maxAgg q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedAggGame pair g₁ maxAgg q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((1 + (maxAgg - 1) * T : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  by_cases hM : 0 < maxAgg
  · have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (by omega : 0 < (q + 1) * T + q + maxAgg) hregime
    exact (airom_saltedAgg_le_of_cdh_le g₀ hg₀ ψ pair g₁ hpair hψ A hA hP hslack hCdh).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)
  · have hM0 : maxAgg = 0 := Nat.eq_zero_of_not_pos hM
    subst hM0
    rw [saltedAggGame_zero_maxAgg]
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero, NNReal.coe_zero]
    positivity

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
pure-ROM (`S = 0`) salted aggregate `EUF-CMA` specialization with no presampling budget `P` or
failure `slack`, routed directly through `airomGame_zero_advice_eq_bfromGame`, conditioned directly
on `saltedAggCDHGame` against the empty bit-fixing oracle. -/
public theorem airom_saltedAgg_zero_le_of_cdh_le {maxAgg q T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (A : SaltedAggAdversary G₁ Salt M G₀ State 0)
    (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedAggCDHGame g₀ ψ g₁ maxAgg q T
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedAggGame pair g₁ maxAgg q A) : ℝ) ≤
      ((1 + (maxAgg - 1) * T : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) * eps_cdh := by
  rw [saltedAggGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedAgg_le (P := 0) (maxAgg := maxAgg) (q := q) g₀ hg₀ ψ pair g₁ hpair hψ
    ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hm := mul_le_mul_of_nonneg_left hCdh (by positivity : (0 : ℝ) ≤ (((q + 1) * T : ℕ) : ℝ))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl hm)

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
after `bfrom_saltedAggKoa_le`, lifts the `(P, T)`-`BF-ROM` key-only (`EUF-KOA`) aggregate
reduction through bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming `hCdh` directly
on `saltedAggKoaCDHGame`. Computational co-CDH aggregate EUF-KOA security remains open; for
`T >= 1` and `maxAgg >= 1`, `hCdh` requires `P < |G0|`. -/
public theorem airom_saltedAggKoa_le_of_cdh_le {S maxAgg T P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (A : SaltedAggKoaAdversary G₁ Salt M G₀ S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedAggKoaCDHGame g₀ ψ g₁ maxAgg T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedAggKoaGame pair g₁ maxAgg A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + maxAgg : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((1 + (maxAgg - 1) * T : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
            (T : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedAggKoaExp pair g₁ maxAgg)
    (fun _ hB => isQueryBounded_saltedAggKoaExp pair g₁ hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedAggKoa_le g₀ hg₀ ψ pair g₁ hpair hψ O (A.online σ)
          (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity)) _)

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
specializes `airom_saltedAggKoa_le_of_cdh_le` to `(S + slack) * (T + maxAgg) <= P`, assuming
`hCdh` directly on `saltedAggKoaCDHGame`. Handles `maxAgg = 0` cleanly. Computational co-CDH
aggregate EUF-KOA security remains open; for `T >= 1` and `maxAgg >= 1`, `hCdh` requires
`P < |G0|`. -/
public theorem airom_saltedAggKoa_le_two_of_cdh_le {S maxAgg T P : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (A : SaltedAggKoaAdversary G₁ Salt M G₀ S)
    (hA : A.IsQueryBounded T) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + maxAgg : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (Salt × SaltedAggEntry G₁ M) G₀ P) (σ : BitString S),
      (Game.succProbability (saltedAggKoaCDHGame g₀ ψ g₁ maxAgg T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.succProbability (saltedAggKoaGame pair g₁ maxAgg A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((1 + (maxAgg - 1) * T : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) +
            (T : ℝ) * eps_cdh) +
        (2 : ℝ) ^ (-slack) := by
  have hε : 0 ≤ eps_cdh := le_trans (NNReal.coe_nonneg _)
    (hCdh ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  by_cases hM : 0 < maxAgg
  · have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (by omega : 0 < T + maxAgg) hregime
    exact (airom_saltedAggKoa_le_of_cdh_le g₀ hg₀ ψ pair g₁ hpair hψ A hA hP hslack hCdh).trans
      (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)
  · have hM0 : maxAgg = 0 := Nat.eq_zero_of_not_pos hM
    subst hM0
    let A' : SaltedAggAdversary G₁ Salt M G₀ Unit S :=
      { preprocess := A.preprocess
        online := fun σ c => A.online σ ⟨c.pk, c.salt⟩ >>= fun (items, sig) =>
          pure (.forge items sig) }
    have hEq : saltedAggKoaGame pair g₁ 0 A = saltedAggGame pair g₁ 0 0 A' := rfl
    rw [hEq, saltedAggGame_zero_maxAgg]
    simp only [Game.succProbability, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      ENNReal.toNNReal_zero, NNReal.coe_zero]
    positivity

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
pure-ROM (`S = 0`) salted aggregate `EUF-KOA` specialization with no presampling budget `P` or
failure `slack`, conditioned directly on `saltedAggKoaCDHGame` against the empty bit-fixing
oracle. -/
public theorem airom_saltedAggKoa_zero_le_of_cdh_le {maxAgg T : ℕ}
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀)
    (ψ : G₁ →ₗ[F] G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (hψ : ∀ pk : G₁, pair (ψ pk) g₁ = pair g₀ pk)
    (A : SaltedAggKoaAdversary G₁ Salt M G₀ 0)
    (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedAggKoaCDHGame g₀ ψ g₁ maxAgg T
        ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_cdh) :
    (Game.succProbability (saltedAggKoaGame pair g₁ maxAgg A) : ℝ) ≤
      ((1 + (maxAgg - 1) * T : ℕ) : ℝ) / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps_cdh := by
  rw [saltedAggKoaGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedAggKoa_le (P := 0) (maxAgg := maxAgg) g₀ hg₀ ψ pair g₁ hpair hψ
    ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hm := mul_le_mul_of_nonneg_left hCdh (by positivity : (0 : ℝ) ≤ (T : ℝ))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl hm)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

private theorem negligible_inv_card {G₀ : ℕ → Type} [∀ n, Fintype (G₀ n)]
    (hG₀ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G₀ n)) :
    Negligible (fun n => (1 : ℝ≥0) / (Fintype.card (G₀ n) : ℝ≥0)) := by
  have hle : ∀ᶠ n in Filter.atTop,
      ((1 : ℝ≥0) / (Fintype.card (G₀ n) : ℝ≥0) : ℝ) ≤ ((1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    filter_upwards [hG₀] with n hn
    have hG' : (2 : ℝ) ^ n ≤ (Fintype.card (G₀ n) : ℝ) := by exact_mod_cast hn
    push_cast
    gcongr
  have hp : PolynomiallyBounded (fun _ : ℕ => 1) := .const 1
  negligible eventually hle

variable {F G₀ G₁ Gₜ Salt M State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G₀ n)] [∀ n, Module (F n) (G₀ n)]
  [∀ n, Fintype (G₀ n)] [∀ n, DecidableEq (G₀ n)]
  [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (F n) (G₁ n)]
  [∀ n, Fintype (G₁ n)] [∀ n, DecidableEq (G₁ n)]
  [∀ n, AddCommGroup (Gₜ n)] [∀ n, Module (F n) (Gₜ n)] [∀ n, DecidableEq (Gₜ n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
after `airom_saltedAgg_le_two_of_cdh_le`, deduces negligible adaptive aggregate `EUF-CMA` forgery
probability from a negligible `Filter.Eventually` upper bound `hCdhBound` assumed directly on
`saltedAggCDHGame` at the single balanced budget
`P n = (S n + (n + 1)) * ((q n + 1) * T n + q n + maxAgg n)` (no adversary efficiency class or
reduction efficiency witness; computational co-CDH aggregate security remains open).

Exact positive sufficient hypotheses: `PolynomiallyBounded q`, `PolynomiallyBounded maxAgg`,
`PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`, eventually `2 ^ n <= |Salt n|`, eventually
`2 ^ n <= |G0 n|`, `Negligible eps_cdh`, and eventually `hCdhBound` (no size bounds needed on
`G1 n`, `Gt n`, or `M n`). For `T n >= 1` and `maxAgg n >= 1`, `hCdhBound` requires `P n < |G0 n|`.
-/
public theorem negligible_airom_saltedAgg_of_cdh_le {S maxAgg q T : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hmax : PolynomiallyBounded maxAgg) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hG₀ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G₀ n))
    (hCdh : Negligible eps_cdh)
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n)
    (ψ : ∀ n, G₁ n →ₗ[F n] G₀ n)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (hψ : ∀ n (pk : G₁ n), pair n (ψ n pk) (g₁ n) = pair n (g₀ n) pk)
    (A : ∀ n, SaltedAggAdversary (G₁ n) (Salt n) (M n) (G₀ n) (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × SaltedAggEntry (G₁ n) (M n)) (G₀ n)
          ((S n + (n + 1)) * ((q n + 1) * T n + q n + maxAgg n)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedAggCDHGame (g₀ n) (ψ n) (g₁ n) (maxAgg n) (q n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible (fun n => Game.succProbability
      (saltedAggGame (pair n) (g₁ n) (maxAgg n) (q n) (A n))) := by
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := G₀) (S := S)
    (polyQ := fun n => (q n + maxAgg n + 1) * (T n + 1))
    (eps_inv := fun n => eps_cdh n + 1 / (Fintype.card (G₀ n) : ℝ≥0))
    (((hq.add hmax).add (.const 1)).mul (hT.add (.const 1))) hSaltS hSalt hG₀
    (hCdh.add (negligible_inv_card hG₀)) ?_
  filter_upwards [hCdhBound] with n hCdhn
  have hb := airom_saltedAgg_le_two_of_cdh_le (g₀ n) (hg₀ n) (ψ n) (pair n) (g₁ n) (hpair n)
    (hψ n) (A n) (hA n) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
      (((q n + 1) * T n + q n + maxAgg n : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * ((q n + 1) * T n + q n + maxAgg n) : ℕ) : ℝ)) hCdhn
  have hle1 : (q n + 1) * T n + q n + maxAgg n ≤ (q n + maxAgg n + 1) * (T n + 1) := by nlinarith
  have hle2 : (q n + 1) * T n ≤ (q n + maxAgg n + 1) * (T n + 1) := by nlinarith
  have hle3 : (maxAgg n - 1) * T n ≤ (q n + maxAgg n + 1) * (T n + 1) := by
    have : maxAgg n - 1 ≤ maxAgg n := Nat.sub_le _ _
    nlinarith
  have ht1 : (((S n + (n + 1)) * ((q n + 1) * T n + q n + maxAgg n) : ℕ) : ℝ) /
      (Fintype.card (Salt n) : ℝ) ≤
      (((S n + (n + 1)) * ((q n + maxAgg n + 1) * (T n + 1)) : ℕ) : ℝ) /
        (Fintype.card (Salt n) : ℝ) := by
    gcongr
  have ht2 : ((1 + (maxAgg n - 1) * T n : ℕ) : ℝ) / (Fintype.card (G₀ n) : ℝ) ≤
      1 / (Fintype.card (G₀ n) : ℝ) +
        (((q n + maxAgg n + 1) * (T n + 1) : ℕ) : ℝ) *
          (1 / (Fintype.card (G₀ n) : ℝ)) := by
    have hmul : (((maxAgg n - 1) * T n : ℕ) : ℝ) / (Fintype.card (G₀ n) : ℝ) ≤
        (((q n + maxAgg n + 1) * (T n + 1) : ℕ) : ℝ) * (1 / (Fintype.card (G₀ n) : ℝ)) := by
      rw [mul_one_div]
      gcongr
    push_cast at hmul ⊢
    rw [add_div]
    linarith
  have ht3 : (((q n + 1) * T n : ℕ) : ℝ) * (eps_cdh n : ℝ) ≤
      (((q n + maxAgg n + 1) * (T n + 1) : ℕ) : ℝ) * (eps_cdh n : ℝ) := by
    gcongr
  push_cast at hb ht1 ht2 ht3 ⊢
  linarith [show ((q n : ℝ) + (maxAgg n : ℝ) + 1) * ((T n : ℝ) + 1) *
      ((eps_cdh n : ℝ) + 1 / (Fintype.card (G₀ n) : ℝ)) =
      ((q n : ℝ) + (maxAgg n : ℝ) + 1) * ((T n : ℝ) + 1) * (eps_cdh n : ℝ) +
        ((q n : ℝ) + (maxAgg n : ℝ) + 1) * ((T n : ℝ) + 1) * (1 / (Fintype.card (G₀ n) : ℝ)) by
    ring]

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
after `airom_saltedAggKoa_le_two_of_cdh_le`, deduces negligible key-only (`EUF-KOA`) aggregate
forgery probability from a negligible `Filter.Eventually` upper bound `hCdhBound` on
`saltedAggKoaCDHGame` at the single balanced budget `P n = (S n + (n + 1)) * (T n + maxAgg n)`.

Exact positive sufficient hypotheses: `PolynomiallyBounded maxAgg`, `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)`, eventually `2 ^ n <= |Salt n|`, eventually `2 ^ n <= |G0 n|`,
`Negligible eps_cdh`, and eventually `hCdhBound`. For `T n >= 1` and `maxAgg n >= 1`, `hCdhBound`
requires `P n < |G0 n|`. -/
public theorem negligible_airom_saltedAggKoa_of_cdh_le {S maxAgg T : ℕ → ℕ} {eps_cdh : ℕ → ℝ≥0}
    (hmax : PolynomiallyBounded maxAgg) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hG₀ : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G₀ n))
    (hCdh : Negligible eps_cdh)
    (g₀ : ∀ n, G₀ n) (hg₀ : ∀ n, Function.Bijective fun k : F n => k • g₀ n)
    (ψ : ∀ n, G₁ n →ₗ[F n] G₀ n)
    (pair : ∀ n, G₀ n →ₗ[F n] G₁ n →ₗ[F n] Gₜ n) (g₁ : ∀ n, G₁ n)
    (hpair : ∀ n, Function.Injective fun σ : G₀ n => pair n σ (g₁ n))
    (hψ : ∀ n (pk : G₁ n), pair n (ψ n pk) (g₁ n) = pair n (g₀ n) pk)
    (A : ∀ n, SaltedAggKoaAdversary (G₁ n) (Salt n) (M n) (G₀ n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × SaltedAggEntry (G₁ n) (M n)) (G₀ n)
          ((S n + (n + 1)) * (T n + maxAgg n)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedAggKoaCDHGame (g₀ n) (ψ n) (g₁ n) (maxAgg n) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_cdh n : ℝ)) :
    Negligible (fun n => Game.succProbability
      (saltedAggKoaGame (pair n) (g₁ n) (maxAgg n) (A n))) := by
  refine negligible_of_airom_fdh_bound (Salt := Salt) (X := G₀) (S := S)
    (polyQ := fun n => (maxAgg n + 1) * (T n + 1))
    (eps_inv := fun n => eps_cdh n + 1 / (Fintype.card (G₀ n) : ℝ≥0))
    ((hmax.add (.const 1)).mul (hT.add (.const 1))) hSaltS hSalt hG₀
    (hCdh.add (negligible_inv_card hG₀)) ?_
  filter_upwards [hCdhBound] with n hCdhn
  have hb := airom_saltedAggKoa_le_two_of_cdh_le (g₀ n) (hg₀ n) (ψ n) (pair n) (g₁ n) (hpair n)
    (hψ n) (A n) (hA n) (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + maxAgg n : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * (T n + maxAgg n) : ℕ) : ℝ)) hCdhn
  have hle1 : T n + maxAgg n ≤ (maxAgg n + 1) * (T n + 1) := by nlinarith
  have hle2 : T n ≤ (maxAgg n + 1) * (T n + 1) := by nlinarith
  have hle3 : (maxAgg n - 1) * T n ≤ (maxAgg n + 1) * (T n + 1) := by
    have : maxAgg n - 1 ≤ maxAgg n := Nat.sub_le _ _
    nlinarith
  have ht1 : (((S n + (n + 1)) * (T n + maxAgg n) : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
      (((S n + (n + 1)) * ((maxAgg n + 1) * (T n + 1)) : ℕ) : ℝ) /
        (Fintype.card (Salt n) : ℝ) := by
    gcongr
  have ht2 : ((1 + (maxAgg n - 1) * T n : ℕ) : ℝ) / (Fintype.card (G₀ n) : ℝ) ≤
      1 / (Fintype.card (G₀ n) : ℝ) +
        (((maxAgg n + 1) * (T n + 1) : ℕ) : ℝ) * (1 / (Fintype.card (G₀ n) : ℝ)) := by
    have hmul : (((maxAgg n - 1) * T n : ℕ) : ℝ) / (Fintype.card (G₀ n) : ℝ) ≤
        (((maxAgg n + 1) * (T n + 1) : ℕ) : ℝ) * (1 / (Fintype.card (G₀ n) : ℝ)) := by
      rw [mul_one_div]
      gcongr
    push_cast at hmul ⊢
    rw [add_div]
    linarith
  have ht3 : (T n : ℝ) * (eps_cdh n : ℝ) ≤
      (((maxAgg n + 1) * (T n + 1) : ℕ) : ℝ) * (eps_cdh n : ℝ) := by
    gcongr
  push_cast at hb ht1 ht2 ht3 ⊢
  linarith [show ((maxAgg n : ℝ) + 1) * ((T n : ℝ) + 1) *
      ((eps_cdh n : ℝ) + 1 / (Fintype.card (G₀ n) : ℝ)) =
      ((maxAgg n : ℝ) + 1) * ((T n : ℝ) + 1) * (eps_cdh n : ℝ) +
        ((maxAgg n : ℝ) + 1) * ((T n : ℝ) + 1) * (1 / (Fintype.card (G₀ n) : ℝ)) by
    ring]

end Asymptotic

/-! ### Closed `T = 1` Non-Vacuity and Cheating/Forgery Witnesses -/

private theorem zmod_agg_setup (p : ℕ) [Fact p.Prime] :
    (Function.Bijective fun k : ZMod p => k • (1 : ZMod p)) ∧
      (Function.Injective fun σ : ZMod p => LinearMap.mul (ZMod p) (ZMod p) σ 1) ∧
      (∀ pk : ZMod p, LinearMap.mul (ZMod p) (ZMod p) (LinearMap.id (R := ZMod p) pk) 1 =
        LinearMap.mul (ZMod p) (ZMod p) 1 pk) :=
  ⟨by simp [smul_eq_mul], fun _ _ h => by simpa using h, fun pk => by simp⟩

/-- Closed `T = 1` concrete `BF-ROM` witness on `ZMod 257` (`maxAgg = 2`, `q = 1`, `T = 1`,
`P = 4`, `Salt = BitString 8`, proving `< 1 / 16`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (BitString 8 × SaltedAggEntry (ZMod 257) Unit) (ZMod 257) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : SaltedAggOnline (ZMod 257) (BitString 8) Unit (ZMod 257) Unit :=
      fun c => pure (.forge [⟨c.pk, ()⟩] ⟨c.salt, 0⟩)
    (Game.succProbability (bfromGame O
      (saltedAggExp (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) 2 1) B) :
      ℝ) < 1 / 16 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  obtain ⟨hbij, hinj, hpsi⟩ := zmod_agg_setup 257
  intro O B
  have h := bfrom_saltedAgg_le (F := ZMod 257) (P := 4) (maxAgg := 2) (q := 1) (T := 1)
    (1 : ZMod 257) hbij LinearMap.id (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) hinj
    hpsi O B fun _ => .pure _ 1
  rw [succProbability_saltedAggCDHGame_const (by decide) Nat.one_pos] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  rw [hSalt, hZ] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` witness on `ZMod 257` (`maxAgg = 2`, `S = 4`, `q = 1`,
`T = 1`, `P = 40 < 257`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedAggAdversary (ZMod 257) (BitString 16) Unit (ZMod 257) Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => pure (.forge [⟨c.pk, ()⟩] ⟨c.salt, 0⟩) }
    (Game.succProbability
      (saltedAggGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) 2 1 A) :
      ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  obtain ⟨hbij, hinj, hpsi⟩ := zmod_agg_setup 257
  intro A
  have h := airom_saltedAgg_le_two_of_cdh_le (F := ZMod 257) (S := 4) (maxAgg := 2) (q := 1)
    (T := 1) (P := 40) (slack := 4) (eps_cdh := 1 / 257) (1 : ZMod 257) hbij LinearMap.id
    (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) hinj hpsi A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) (by norm_num)
    fun O _ => by
      refine (succProbability_saltedAggCDHGame_const (by decide) Nat.one_pos (1 : ZMod 257)
        LinearMap.id (1 : ZMod 257) O () 0).le.trans_eq ?_
      rw [ZMod.card 257]
      norm_num
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hZ, h2pow] at h
  linarith

/-- Closed `T = 1` pure-ROM (`S = 0`) witness on `ZMod 257` (`maxAgg = 2`, `q = 1`, `T = 1`,
proving `<= 4 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedAggAdversary (ZMod 257) (BitString 8) Unit (ZMod 257) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => pure (.forge [⟨c.pk, ()⟩] ⟨c.salt, 0⟩) }
    (Game.succProbability
      (saltedAggGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) 2 1 A) :
      ℝ) ≤ 4 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  obtain ⟨hbij, hinj, hpsi⟩ := zmod_agg_setup 257
  intro A
  have h := airom_saltedAgg_zero_le_of_cdh_le (F := ZMod 257) (maxAgg := 2) (q := 1) (T := 1)
    (eps_cdh := 1 / 257) (1 : ZMod 257) hbij LinearMap.id (LinearMap.mul (ZMod 257) (ZMod 257))
    (1 : ZMod 257) hinj hpsi A (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by
      refine (succProbability_saltedAggCDHGame_const (by decide) Nat.one_pos (1 : ZMod 257)
        LinearMap.id (1 : ZMod 257) ⟨∅, le_rfl, fun _ => 0⟩ () 0).le.trans_eq ?_
      rw [ZMod.card 257]
      norm_num)
  rw [ZMod.card 257] at h
  linarith

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedAgg_of_cdh_le` on prime-order `ZMod (p n)` (`max 4 (2 ^ n) <= p n`,
`Salt n = BitString n`, `S n = n`, `q n = n`, `maxAgg n = 2`, `T n = 1`). -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 4 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
    let A (n : ℕ) : SaltedAggAdversary (ZMod (p n)) (BitString n) Unit (ZMod (p n)) Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ c => pure (.forge [⟨c.pk, ()⟩] ⟨c.salt, 0⟩) }
    Negligible (fun n => Game.succProbability
      (saltedAggGame (F := ZMod (p n)) (LinearMap.mul (ZMod (p n)) (ZMod (p n)))
        (1 : ZMod (p n)) 2 n (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (le_max_right 4 (2 ^ n)).trans
      (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hCdh : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by negligible
  refine negligible_airom_saltedAgg_of_cdh_le (F := fun n => ZMod (p n))
    (eps_cdh := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) PolynomiallyBounded.id
    (PolynomiallyBounded.const 2) (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => by simp [BitString])
    (.of_forall fun n => (ZMod.card (p n)).symm ▸ hpGe n) hCdh
    (fun _ => (1 : ZMod _)) (fun n => (zmod_agg_setup (p n)).1) (fun _ => LinearMap.id)
    (fun n => LinearMap.mul (ZMod (p n)) (ZMod (p n))) (fun _ => (1 : ZMod _))
    (fun n _ _ h => by simpa using h) (fun n pk => by simp) A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1)
    (.of_forall fun n O _ => by
      refine (succProbability_saltedAggCDHGame_const (by decide) Nat.one_pos (1 : ZMod (p n))
        LinearMap.id (1 : ZMod (p n)) O () 0).le.trans ?_
      rw [ZMod.card (p n)]
      have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
      push_cast
      gcongr)

/-- Closed `T = 1` multi-signer (`maxAgg = 2`) cheating/forgery witness on `ZMod 5`: an unbounded
`1`-query adversary queries `H (a, (c.pk, false))` and outputs the valid 2-entry aggregate
`[(c.pk, false), (0, true)]` with `c.pk * H (a, (c.pk, false))`, winning `saltedAggGame` with exact
probability `1` (confirming the security-game winning predicate is non-vacuously satisfiable). -/
private example :
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    let A : SaltedAggAdversary (ZMod 5) (BitString 2) Bool (ZMod 5) Unit 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ c => do
          let h ← ProbOracleComp.query (c.salt, ⟨c.pk, false⟩)
          return .forge [⟨c.pk, false⟩, ⟨0, true⟩] ⟨c.salt, c.pk • h⟩ }
    A.IsQueryBounded 1 ∧
      Game.succProbability
        (saltedAggGame (F := ZMod 5) (LinearMap.mul (ZMod 5) (ZMod 5)) (1 : ZMod 5) 2 0 A) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro A
  refine ⟨AIROMAdversary.isQueryBounded_of_forall fun _ c =>
    (IsQueryBounded.query (c.salt, (⟨c.pk, false⟩ : SaltedAggEntry (ZMod 5) Bool))).bind
      fun _ => .pure _ 0, ?_⟩
  have hgame : saltedAggGame (F := ZMod 5) (LinearMap.mul (ZMod 5) (ZMod 5)) (1 : ZMod 5) 2 0 A =
      PMF.pure true := by
    unfold saltedAggGame airomGame saltedAggExp A
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sk _ => ?_).trans
      (PMF.bind_const _ _)
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a _ => ?_).trans
      (PMF.bind_const _ _)
    rw [saltedAggLoop]
    simp only [run_bind, run_query, run_pure, pure_bind, smul_eq_mul, mul_one]
    have hcond : ([⟨(sk : ZMod 5), false⟩, ⟨0, true⟩] :
        List (SaltedAggEntry (ZMod 5) Bool)).length ≤ 2 ∧
        ([⟨(sk : ZMod 5), false⟩, ⟨0, true⟩] :
          List (SaltedAggEntry (ZMod 5) Bool)).Nodup ∧
        True ∧
        (saltedAggFindTarget (sk : ZMod 5) []
          [⟨(sk : ZMod 5), false⟩, ⟨0, true⟩]).isSome :=
      ⟨by simp, by simp, trivial, by simp [saltedAggFindTarget]⟩
    rw [ite_eq_left hcond]
    simp only [saltedAggQueryList, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_pure,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LinearMap.mul_apply',
      mul_comm, one_mul, zero_mul, add_zero, decide_true]
  rw [hgame]
  simp [Game.succProbability]

/-- Closed `T = 1` concrete `EUF-KOA` `AI-ROM` witness on `ZMod 257` (`maxAgg = 2`, `S = 4`,
`T = 1`, `P = 24 < 257`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedAggKoaAdversary (ZMod 257) (BitString 16) Unit (ZMod 257) 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c => pure ([⟨c.pk, ()⟩], ⟨c.salt, 0⟩) }
    (Game.succProbability
      (saltedAggKoaGame (F := ZMod 257) (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) 2 A) :
      ℝ) < 1 / 8 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  obtain ⟨hbij, hinj, hpsi⟩ := zmod_agg_setup 257
  intro A
  have h := airom_saltedAggKoa_le_two_of_cdh_le (F := ZMod 257) (S := 4) (maxAgg := 2)
    (T := 1) (P := 24) (slack := 4) (eps_cdh := 1 / 257) (1 : ZMod 257) hbij LinearMap.id
    (LinearMap.mul (ZMod 257) (ZMod 257)) (1 : ZMod 257) hinj hpsi A
    (AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 1) (by norm_num) (by norm_num)
    fun O _ => by
      refine (succProbability_saltedAggKoaCDHGame_const (by decide) Nat.one_pos (1 : ZMod 257)
        LinearMap.id (1 : ZMod 257) O () 0).le.trans_eq ?_
      rw [ZMod.card 257]
      norm_num
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hZ, h2pow] at h
  linarith

end Cslib.Crypto.AIROM.SaltedAggregateSig
