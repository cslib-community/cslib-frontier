/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.ZeroQuery
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Tactic.Negligible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted Random-Oracle IPFE

Lifts the `(P, T)`-`BF-ROM` results from
`CslibFrontier.Crypto.Models.AIROM.SaltedInnerProdFE.BFROM` into concrete `(S, T)`-`AI-ROM`
bounds, junk-free `S = 0` pure-ROM corollaries, sharp `Filter.Eventually` `Negligible` lifts via
`Cslib.Crypto.AIROM.negligible_of_airom_poly`, and closed `T = 1` non-vacuity witnesses:

* **Unconditional `T = 0` selective IND-CPA** (`airom_saltedIPFE_zero_queries_le`,
  `airom_saltedIPFE_zero_zero_eq_zero`, `negligible_airom_saltedIPFE_zero_queries`).
* **Unconditional `(S, T)`-`AI-ROM` pre-challenge mask hitting** via
  `Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le` (`airom_saltedIPFEPreHit_le`,
  `airom_saltedIPFEPreHit_zero_advice_le`, `negligible_airom_saltedIPFEPreHit`).
* **Conditional `#25914` `(S, T)`-`AI-ROM` selective IND-CPA reduction steps**
  (`airom_saltedIPFE_le_of_ddh_le`, `airom_saltedIPFE_zero_advice_le_of_ddh_le`,
  `negligible_airom_saltedIPFE_of_ddh_le`).

## Scope disclosure

For `T >= 1`, `airom_saltedIPFE_le_of_ddh_le`, `airom_saltedIPFE_zero_advice_le_of_ddh_le`, and
`negligible_airom_saltedIPFE_of_ddh_le` are intermediate reduction steps (not standalone
computational DDH security theorems): they assume `hDDH` / `hDDHBound` directly on the proof-built
trapdoor-free target games `saltedIPFEDDHRealGame` and `saltedIPFEDDHRandGame` for a
computationally unbounded `AIROMAdversary`, without an adversary efficiency class or reduction
efficiency certificate (see `#25914`). Computational DDH security of salted RO IPFE remains open,
and for `T >= 1` bounding those target games requires `P < |F|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFE_zero_queries_le`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFE_zero_zero_eq_zero`: unconditional `T = 0`
  and `S = 0, T = 0` bounds.
* `Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFEPreHit_le`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFEPreHit_zero_advice_le`: pre-challenge
  mask-hitting bounds lifted via `airom_to_bfrom_search_two_of_le`.
* `Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFE_le_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.airom_saltedIPFE_zero_advice_le_of_ddh_le`: conditional
  `(S, T)`-`AI-ROM` and `S = 0` pure-ROM reduction steps.
* `Cslib.Crypto.AIROM.SaltedInnerProdFE.negligible_airom_saltedIPFE_zero_queries`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.negligible_airom_saltedIPFEPreHit`,
  `Cslib.Crypto.AIROM.SaltedInnerProdFE.negligible_airom_saltedIPFE_of_ddh_le`: sharp
  `Filter.Eventually` `Negligible` lifts.
-/

namespace Cslib.Crypto.AIROM.SaltedInnerProdFE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {F G Salt State : Type} {ell : ℕ}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- **Unconditional `(S, 0)`-`AI-ROM` Selective IND-CPA Bound.** For any `0`-RO-query
preprocessing adversary `A` with `S` advice bits, any `1 <= P`, and any `0 < slack`, the selective
IND-CPA advantage is bounded unconditionally (no DDH assumption) by
`P / (|Salt| * |F| ^ (ell + 1)) + 2 * log 2 * (S + slack) * ell / P + 2 ^ (-slack)`. -/
public theorem airom_saltedIPFE_zero_queries_le {S q P : ℕ}
    {g : G} (hg : g ≠ 0)
    (A : SaltedIPFEAdversary F G Salt State ell S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedIPFEGame g q false A) (saltedIPFEGame g q true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ) ^ (ell + 1)) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (ell : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedIPFEExp g q false) (saltedIPFEExp g q true)
    (fun _ hB => by simpa only [mul_zero, zero_add] using isQueryBounded_saltedIPFEExp g q false hB)
    (fun _ hB => by simpa only [mul_zero, zero_add] using isQueryBounded_saltedIPFEExp g q true hB)
    A hA hP hslack fun O σ => bfrom_saltedIPFE_zero_le hg O (A.online σ) (hA.online_bounded σ)

/-- **Junk-free Pure-ROM (`S = 0, T = 0`) Exact Zero Advantage.** With no advice and no online RO
queries, selective IND-CPA advantage is identically `0` (no `P`, no `slack`, no DDH assumption). -/
public theorem airom_saltedIPFE_zero_zero_eq_zero {q : ℕ}
    {g : G} (hg : g ≠ 0)
    (A : SaltedIPFEAdversary F G Salt State ell 0)
    (hA : A.IsQueryBounded 0) :
    Game.advantage (saltedIPFEGame g q false A) (saltedIPFEGame g q true A) = 0 := by
  have hle : (Game.advantage (saltedIPFEGame g q false A) (saltedIPFEGame g q true A) : ℝ) ≤ 0 := by
    rw [saltedIPFEGame, saltedIPFEGame,
      airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
      airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
    simpa only [Nat.cast_zero, zero_div] using
      bfrom_saltedIPFE_zero_le (P := 0) hg ⟨∅, le_rfl, fun _ => 0⟩
        (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  exact le_antisymm (by exact_mod_cast hle) (NNReal.coe_nonneg _)

/-- **Unconditional `(S, T)`-`AI-ROM` Pre-Challenge Mask-Hitting Bound.** Lifts
`bfrom_saltedIPFEPreHit_le` via `Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le` whenever
`(S + slack) * ((q + 2) * T) <= P`. -/
public theorem airom_saltedIPFEPreHit_le {S q T P : ℕ}
    {g : G} (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedIPFEAdversary F G Salt State ell S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 2) * T : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedIPFEPreHitGame g q A) : ℝ) ≤
      2 * ((((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ)) + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedIPFEPreHitExp g q)
    (fun _ hB => isQueryBounded_saltedIPFEPreHitExp g q hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact bfrom_saltedIPFEPreHit_le hg O (A.online σ) (hA.online_bounded σ)

/-- **Junk-free Pure-ROM (`S = 0`) Pre-Challenge Mask-Hitting Bound.** Transfers
`bfrom_saltedIPFEPreHit_le` directly with no presampling budget `P` or `slack`. -/
public theorem airom_saltedIPFEPreHit_zero_advice_le {q T : ℕ}
    {g : G} (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedIPFEAdversary F G Salt State ell 0)
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedIPFEPreHitGame g q A) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  rw [saltedIPFEPreHitGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  exact bfrom_saltedIPFEPreHit_le (P := 0) hg ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

/-- Intermediate reduction step (see `#25914`, not a standalone computational DDH security
theorem): lifts `bfrom_saltedIPFE_le_of_ddh_le` to the `(S, T)`-`AI-ROM` for any `1 <= P` and
`0 < slack`, assuming `hDDH` directly on the trapdoor-free DDH target games. For `T >= 1`,
`hDDH` requires `P < |F|`. -/
public theorem airom_saltedIPFE_le_of_ddh_le {S q T P : ℕ} {eps_ddh : ℝ}
    (g : G) (A : SaltedIPFEAdversary F G Salt State ell S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack)
    (hDDH : ∀ (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
      (σ : BitString S) (side : Bool),
      (Game.advantage (saltedIPFEDDHRealGame g q side O (A.online σ))
        (saltedIPFEDDHRandGame g q side O (A.online σ)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedIPFEGame g q false A) (saltedIPFEGame g q true A) : ℝ) ≤
      2 * eps_ddh +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 3) * T + ell : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedIPFEExp g q false) (saltedIPFEExp g q true)
    (fun _ hB => isQueryBounded_saltedIPFEExp g q false hB)
    (fun _ hB => isQueryBounded_saltedIPFEExp g q true hB)
    A hA hP hslack fun O σ => bfrom_saltedIPFE_le_of_ddh_le g O (A.online σ) (hDDH O σ)

/-- Intermediate reduction step (see `#25914`): junk-free pure-ROM (`S = 0`) selective IND-CPA
corollary with no presampling budget `P` or failure `slack`, conditioned directly on the empty-
oracle DDH target games. -/
public theorem airom_saltedIPFE_zero_advice_le_of_ddh_le {q : ℕ} {eps_ddh : ℝ}
    (g : G) (A : SaltedIPFEAdversary F G Salt State ell 0)
    (hDDH : ∀ side : Bool,
      (Game.advantage (saltedIPFEDDHRealGame g q side ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0))
        (saltedIPFEDDHRandGame g q side ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤
        eps_ddh) :
    (Game.advantage (saltedIPFEGame g q false A) (saltedIPFEGame g q true A) : ℝ) ≤
      2 * eps_ddh := by
  rw [saltedIPFEGame, saltedIPFEGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  exact bfrom_saltedIPFE_le_of_ddh_le (P := 0) g ⟨∅, le_rfl, fun _ => 0⟩
    (A.online Fin.elim0) hDDH

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

private def reindexZeroAdvice {F G Salt State : Type} {ell S : ℕ}
    (A : SaltedIPFEAdversary F G Salt State ell S) (hS : S = 0) :
    SaltedIPFEAdversary F G Salt State ell 0 :=
  { preprocess := fun _ => Fin.elim0
    online := fun _ => A.online (fun i => (Nat.not_lt_zero i.val (hS ▸ i.isLt)).elim) }

private theorem isQueryBounded_reindexZeroAdvice {F G Salt State : Type} {ell S T : ℕ}
    {A : SaltedIPFEAdversary F G Salt State ell S} (hA : A.IsQueryBounded T) (hS : S = 0) :
    (reindexZeroAdvice A hS).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c =>
    hA.online_bounded (fun i => (Nat.not_lt_zero i.val (hS ▸ i.isLt)).elim) c

private theorem saltedIPFEGame_eq_reindexZeroAdvice {F G Salt State : Type} {ell S q : ℕ}
    [CommRing F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (g : G) (side : Bool) (A : SaltedIPFEAdversary F G Salt State ell S) (hS : S = 0) :
    saltedIPFEGame g q side A = saltedIPFEGame g q side (reindexZeroAdvice A hS) := by
  have hσ (σ : BitString S) : σ = fun i => (Nat.not_lt_zero i.val (hS ▸ i.isLt)).elim :=
    funext fun i => (Nat.not_lt_zero i.val (hS ▸ i.isLt)).elim
  simp only [saltedIPFEGame, airomGame, hσ (A.preprocess _)]
  rfl

variable {F G Salt State : ℕ → Type} {ell : ℕ → ℕ}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]

/-- **Unconditional Asymptotic `T = 0` `AI-ROM` Selective IND-CPA Security.** Uses
`Cslib.Crypto.AIROM.negligible_of_airom_poly` with `T_exp n = max 1 (ell n)` and requires only
polynomially bounded `ell`, `g n != 0`, and negligible `S n / (|Salt n| * |F n| ^ (ell n + 1))`
(no DDH assumption and no bound on `q`). -/
public theorem negligible_airom_saltedIPFE_zero_queries {S q : ℕ → ℕ}
    (hell : PolynomiallyBounded ell)
    (hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (F n) : ℝ≥0) ^ (ell n + 1)))
    (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0)
    (A : ∀ n, SaltedIPFEAdversary (F n) (G n) (Salt n) (State n) (ell n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible fun n =>
      Game.advantage (saltedIPFEGame (g n) (q n) false (A n))
        (saltedIPFEGame (g n) (q n) true (A n)) := by
  let T_exp (n : ℕ) : ℕ := max 1 (ell n)
  have hT_exp : PolynomiallyBounded T_exp := by
    have hle : ∀ n, T_exp n ≤ 1 + ell n := fun n => max_le (by omega) (by omega)
    exact ((PolynomiallyBounded.const 1).add hell).mono (.of_forall hle)
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (F n) : ℝ≥0) ^ (ell n + 1))
    (ε := fun _ _ => 0) (c := 0) hT_exp (fun n => lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
    hSD (fun _ => by negligible) ?_ ?_
  · intro _
    refine .of_forall fun n hS => ?_
    have h0 : Game.advantage (saltedIPFEGame (g n) (q n) false (A n))
        (saltedIPFEGame (g n) (q n) true (A n)) = 0 := by
      rw [saltedIPFEGame_eq_reindexZeroAdvice (g n) false (A n) hS,
        saltedIPFEGame_eq_reindexZeroAdvice (g n) true (A n) hS]
      exact airom_saltedIPFE_zero_zero_eq_zero (hg n) (reindexZeroAdvice (A n) hS)
        (isQueryBounded_reindexZeroAdvice (hA n) hS)
    simp [h0]
  · intro d
    refine .of_forall fun n hS1 => ?_
    dsimp only
    let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
    have hP1 : 1 ≤ P :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega))
        (lt_of_lt_of_le Nat.one_pos (le_max_left 1 _))
    have hb := airom_saltedIPFE_zero_queries_le (q := q n) (P := P) (slack := ((n + 1 : ℕ) : ℝ))
      (hg n) (A n) (hA n) hP1 (by positivity)
    have hle_T : (ell n : ℝ) ≤ (T_exp n : ℝ) := by exact_mod_cast le_max_right 1 (ell n)
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmid : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (ell n : ℝ) / (P : ℝ) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) := by
      gcongr
    simp only [NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_zero, zero_mul,
      add_zero]
    linarith

/-- **Unconditional Asymptotic `AI-ROM` Pre-Challenge Mask-Hitting Negligibility.** Lifts
`airom_saltedIPFEPreHit_le` (built on `airom_to_bfrom_search_two_of_le`) directly from
`Negligible (fun n => ((q n + 2) * T n : NNReal) / |F n|)`. -/
public theorem negligible_airom_saltedIPFEPreHit {S q T : ℕ → ℕ}
    (hQT : Negligible fun n => (((q n + 2) * T n : ℕ) : ℝ≥0) / (Fintype.card (F n) : ℝ≥0))
    (g : ∀ n, G n) (hg : ∀ n, Function.Bijective fun k : F n => k • g n)
    (A : ∀ n, SaltedIPFEAdversary (F n) (G n) (Salt n) (State n) (ell n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible fun n => Game.succProbability (saltedIPFEPreHitGame (g n) (q n) (A n)) := by
  have hbound (n : ℕ) :
      (Game.succProbability (saltedIPFEPreHitGame (g n) (q n) (A n)) : ℝ) ≤
        ((2 * ((((q n + 2) * T n : ℕ) : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) +
          ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ) := by
    let P : ℕ := (S n + (n + 1)) * ((q n + 2) * T n)
    have hreg : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 2) * T n : ℕ) : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      push_cast
      rfl
    have hb := airom_saltedIPFEPreHit_le (P := P) (slack := ((n + 1 : ℕ) : ℝ))
      (hg n) (A n) (hA n) (by positivity) hreg
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    push_cast at hb ⊢
    linarith
  have h2QT : Negligible fun n =>
      2 * ((((q n + 2) * T n : ℕ) : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) := by
    simpa only [Nat.cast_ofNat] using hQT.polynomiallyBounded_mul (PolynomiallyBounded.const 2)
  have hrhs : Negligible fun n =>
      2 * ((((q n + 2) * T n : ℕ) : ℝ≥0) / (Fintype.card (F n) : ℝ≥0)) +
        ((2 : ℝ≥0) ^ (n + 1))⁻¹ :=
    h2QT.add (by negligible)
  exact negligible_of_le hrhs fun n => by exact_mod_cast hbound n

/-- Intermediate reduction step (see `#25914`, not a standalone computational DDH security
theorem): lifts `airom_saltedIPFE_le_of_ddh_le` through
`Cslib.Crypto.AIROM.negligible_of_airom_poly` along the polynomial-factor budget family
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 3) * T n + ell n + 1)`.

Exact positive sufficient hypotheses: `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`PolynomiallyBounded ell`, `Negligible (S n / (|Salt n| * |F n| ^ (ell n + 1)))`,
`forall d, Negligible (eps_ddh d)`, and eventually `hDDHZero` (for `S n = 0`, bounded once by
`eps_ddh 0 n` since `negligible_of_airom_poly` receives `eps_ddh d n + eps_ddh 0 n`) and
`hDDHBound` (for `1 <= S n`) on `saltedIPFEDDHRealGame` vs `saltedIPFEDDHRandGame`. For `T n >= 1`,
`hDDHBound` requires `P_d(n) < |F n|`. -/
public theorem negligible_airom_saltedIPFE_of_ddh_le {S q T : ℕ → ℕ} {eps_ddh : ℕ → ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T) (hell : PolynomiallyBounded ell)
    (hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (F n) : ℝ≥0) ^ (ell n + 1)))
    (hEps : ∀ d, Negligible (eps_ddh d))
    (g : ∀ n, G n)
    (A : ∀ n, SaltedIPFEAdversary (F n) (G n) (Salt n) (State n) (ell n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hDDHZero : ∀ᶠ n in Filter.atTop, S n = 0 →
      ∀ (σ : BitString (S n)) (side : Bool),
        (Game.advantage (saltedIPFEDDHRealGame (g n) (q n) side ⟨∅, le_rfl, fun _ => 0⟩
            ((A n).online σ))
          (saltedIPFEDDHRandGame (g n) (q n) side ⟨∅, le_rfl, fun _ => 0⟩
            ((A n).online σ)) : ℝ) ≤ (eps_ddh 0 n : ℝ))
    (hDDHBound : ∀ d, ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 3) * T n + ell n + 1)
      ∀ (O : BitFixingOracle (SaltedIPFEDomain (Salt n) (G n) (ell n)) (G n) P)
        (σ : BitString (S n)) (side : Bool),
        (Game.advantage (saltedIPFEDDHRealGame (g n) (q n) side O ((A n).online σ))
          (saltedIPFEDDHRandGame (g n) (q n) side O ((A n).online σ)) : ℝ) ≤ (eps_ddh d n : ℝ)) :
    Negligible fun n =>
      Game.advantage (saltedIPFEGame (g n) (q n) false (A n))
        (saltedIPFEGame (g n) (q n) true (A n)) := by
  let T_exp (n : ℕ) : ℕ := (q n + 3) * T n + ell n + 1
  have hT_exp : PolynomiallyBounded T_exp := by fun_prop
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (F n) : ℝ≥0) ^ (ell n + 1))
    (ε := fun d n => eps_ddh d n + eps_ddh 0 n) (c := 2) hT_exp (fun _ => Nat.succ_pos _)
    hSD (fun d => (hEps d).add (hEps 0)) ?_ ?_
  · intro d
    filter_upwards [hDDHZero] with n hzn hS
    rw [saltedIPFEGame_eq_reindexZeroAdvice (g n) false (A n) hS,
      saltedIPFEGame_eq_reindexZeroAdvice (g n) true (A n) hS]
    have hb := airom_saltedIPFE_zero_advice_le_of_ddh_le (g n) (reindexZeroAdvice (A n) hS)
      (hzn hS (fun i => (Nat.not_lt_zero i.val (hS ▸ i.isLt)).elim))
    simp only [NNReal.coe_ofNat, NNReal.coe_add]
    linarith [NNReal.coe_nonneg (eps_ddh d n)]
  · intro d
    filter_upwards [hDDHBound d] with n hbn hS1
    dsimp only
    let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
    have hP1 : 1 ≤ P :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega)) (Nat.succ_pos _)
    have hb := airom_saltedIPFE_le_of_ddh_le (P := P) (slack := ((n + 1 : ℕ) : ℝ))
      (g n) (A n) (hA n) hP1 (by positivity) (hbn hS1)
    have hle_T : (((q n + 3) * T n + ell n : ℕ) : ℝ) ≤ (T_exp n : ℝ) := by
      exact_mod_cast Nat.le_succ ((q n + 3) * T n + ell n)
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmid :
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 3) * T n + ell n : ℕ) : ℝ) /
            (P : ℝ) ≤
          2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (T_exp n : ℝ) / (P : ℝ) := by
      gcongr
    have hdenom_nn : (0 : ℝ) ≤
        (P : ℝ) / (((Fintype.card (Salt n) : ℝ≥0) *
          (Fintype.card (F n) : ℝ≥0) ^ (ell n + 1) : ℝ≥0) : ℝ) := by positivity
    simp only [NNReal.coe_ofNat, NNReal.coe_add]
    linarith [NNReal.coe_nonneg (eps_ddh 0 n)]

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem bijective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Bijective fun k : ZMod p => k • (1 : ZMod p) := by
  simp [smul_eq_mul]

private noncomputable def oneQueryDummyOnline {F G Salt : Type} {ell : ℕ}
    [Zero G] (hell : 0 < ell) : SaltedIPFEOnline F G Salt Unit ell :=
  fun inp => ProbOracleComp.query (inp.salt, (fun _ => 0, 0), ⟨0, hell⟩) >>= fun _ =>
    pure (.guess false)

private theorem isQueryBounded_oneQueryDummyOnline {F G Salt : Type} {ell : ℕ}
    [Zero G] (hell : 0 < ell) (inp : SaltedIPFEInput F G Salt Unit ell) :
    (oneQueryDummyOnline hell inp).IsQueryBounded 1 :=
  (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem ddh_adv_oneQueryDummyOnline {F G Salt : Type} {ell P q : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (hell : 0 < ell) (g : G) (side : Bool)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P) :
    Game.advantage (saltedIPFEDDHRealGame g q side O (oneQueryDummyOnline (F := F) hell))
      (saltedIPFEDDHRandGame g q side O (oneQueryDummyOnline (F := F) hell)) = 0 := by
  have hzero (exp : (SaltedIPFEOnline F G Salt Unit ell) →
      ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool)
      (hrun : ∀ (H : SaltedIPFEDomain Salt G ell → G),
        Pr[(exp (oneQueryDummyOnline (F := F) hell)).run fun x => pure (H x)] = 0) :
      Game.succProbability (bfromGame O exp (oneQueryDummyOnline (F := F) hell)) = 0 := by
    rw [← NNReal.coe_inj, Game.coe_succProbability]
    simp only [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal, hrun, mul_zero,
      Finset.sum_const_zero, NNReal.coe_zero]
  have hr : Game.succProbability
      (saltedIPFEDDHRealGame g q side O (oneQueryDummyOnline (F := F) hell)) = 0 :=
    hzero _ fun H => by
      simp [saltedIPFEDDHRealExp, saltedIPFEDDHBody, oneQueryDummyOnline, run_bind, run_sample,
        run_query, ProbComp.eval_uniform]
  have hn : Game.succProbability
      (saltedIPFEDDHRandGame g q side O (oneQueryDummyOnline (F := F) hell)) = 0 :=
    hzero _ fun H => by
      simp [saltedIPFEDDHRandExp, saltedIPFEDDHBody, oneQueryDummyOnline, run_bind, run_sample,
        run_query, ProbComp.eval_uniform]
  rw [← NNReal.coe_inj, Game.coe_advantage, hr, hn]
  norm_num

/-- Closed `T = 1` concrete `BF-ROM` witness on `ZMod 257` (`ell = 2`, `q = 1`, `T = 1`, `P = 4`,
`Salt = BitString 8`, proving `advantage = 0` and pre-challenge hit `<= 3 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedIPFEDomain (BitString 8) (ZMod 257) 2) (ZMod 257) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : SaltedIPFEOnline (ZMod 257) (ZMod 257) (BitString 8) Unit 2 :=
      oneQueryDummyOnline (by decide)
    (Game.advantage (bfromGame O (saltedIPFEExp (1 : ZMod 257) 1 false) B)
      (bfromGame O (saltedIPFEExp (1 : ZMod 257) 1 true) B) : ℝ) ≤ 0 ∧
    (Game.succProbability (bfromGame O (saltedIPFEPreHitExp (1 : ZMod 257) 1) B) : ℝ) ≤
      3 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro O B
  refine ⟨?_, ?_⟩
  · have h := bfrom_saltedIPFE_le_of_ddh_le (q := 1) (eps_ddh := 0) (1 : ZMod 257) O B
      fun side => by
        rw [ddh_adv_oneQueryDummyOnline (by decide) (1 : ZMod 257) side O]
        norm_num
    linarith
  · have h := bfrom_saltedIPFEPreHit_le (q := 1) (T := 1) (bijective_smul_one_zmod 257) O B
      (isQueryBounded_oneQueryDummyOnline (by decide))
    rw [ZMod.card 257] at h
    norm_num at h
    exact h

/-- Closed `T = 1` concrete `AI-ROM` witness on `ZMod 257` (`ell = 1`, `S = 1`, `q = 0`, `T = 1`,
`P = 256 < 257`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedIPFEAdversary (ZMod 257) (ZMod 257) (BitString 16) Unit 1 1 :=
      { preprocess := fun _ _ => false
        online := fun _ => oneQueryDummyOnline (by decide) }
    (Game.advantage (saltedIPFEGame (1 : ZMod 257) 0 false A)
      (saltedIPFEGame (1 : ZMod 257) 0 true A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  have h := airom_saltedIPFE_le_of_ddh_le (S := 1) (q := 0) (T := 1) (P := 256) (slack := 4)
    (eps_ddh := 0) (1 : ZMod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_oneQueryDummyOnline (by decide))
    (by norm_num) (by norm_num) fun O _ side => by
      rw [ddh_adv_oneQueryDummyOnline (by decide) (1 : ZMod 257) side O]
      norm_num
  have hlog : Real.log 2 < 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [h2pow] at h
  have hnum : 2 * 0 + 2 * Real.log 2 * (((1 : ℕ) : ℝ) + 4) *
      (((0 + 3) * 1 + 1 : ℕ) : ℝ) / ((256 : ℕ) : ℝ) + 1 / 16 < 1 / 4 := by
    norm_num
    linarith
  exact lt_of_le_of_lt h hnum

/-- Closed `T = 1` pure-ROM (`S = 0`) witness on `ZMod 257` (`ell = 2`, `q = 1`, `T = 1`,
proving `advantage = 0` and pre-challenge hit `<= 3 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let A : SaltedIPFEAdversary (ZMod 257) (ZMod 257) (BitString 8) Unit 2 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ => oneQueryDummyOnline (by decide) }
    Game.advantage (saltedIPFEGame (1 : ZMod 257) 1 false A)
      (saltedIPFEGame (1 : ZMod 257) 1 true A) = 0 ∧
    (Game.succProbability (saltedIPFEPreHitGame (1 : ZMod 257) 1 A) : ℝ) ≤ 3 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro A
  refine ⟨?_, ?_⟩
  · have h := airom_saltedIPFE_zero_advice_le_of_ddh_le (q := 1) (eps_ddh := 0) (1 : ZMod 257) A
      fun side => by
        rw [ddh_adv_oneQueryDummyOnline (by decide) (1 : ZMod 257) side _]
        norm_num
    have h0 : (Game.advantage (saltedIPFEGame (1 : ZMod 257) 1 false A)
        (saltedIPFEGame (1 : ZMod 257) 1 true A) : ℝ) ≤ 0 := by linarith
    exact le_antisymm (by exact_mod_cast h0) (NNReal.coe_nonneg _)
  · have h := airom_saltedIPFEPreHit_zero_advice_le (q := 1) (T := 1)
      (bijective_smul_one_zmod 257) A
      (AIROMAdversary.isQueryBounded_of_forall fun _ =>
        isQueryBounded_oneQueryDummyOnline (by decide))
    rw [ZMod.card 257] at h
    norm_num at h
    exact h

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedIPFE_of_ddh_le` and `negligible_airom_saltedIPFEPreHit` on prime-order
`ZMod (p n)` with `max 4 (2 ^ n) <= p n`, `Salt n = BitString n`, `ell n = 2`, `S n = n`,
`q n = n`, `T n = 1`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 4 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
    let A (n : ℕ) : SaltedIPFEAdversary (ZMod (p n)) (ZMod (p n)) (BitString n) Unit 2 n :=
      { preprocess := fun _ _ => false
        online := fun _ => oneQueryDummyOnline (by decide) }
    Negligible (fun n =>
      Game.advantage (saltedIPFEGame (1 : ZMod (p n)) n false (A n))
        (saltedIPFEGame (1 : ZMod (p n)) n true (A n))) ∧
    Negligible (fun n =>
      Game.succProbability (saltedIPFEPreHitGame (1 : ZMod (p n)) n (A n))) := by
  intro p A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (le_max_right 4 (2 ^ n)).trans
      (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1
  have hSD : Negligible fun n =>
      (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (ZMod (p n)) : ℝ≥0) ^ 3) := by
    have hle : ∀ n : ℕ,
        (n : ℝ≥0) / ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (ZMod (p n)) : ℝ≥0) ^ 3) ≤
          (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      have hp1 : 1 ≤ Fintype.card (ZMod (p n)) := Fintype.card_pos
      have hden : (2 : ℝ≥0) ^ n ≤
          (Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (ZMod (p n)) : ℝ≥0) ^ 3 := by
        simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hp1))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    negligible using hle
  have hQT : Negligible fun n => (((n + 2) * 1 : ℕ) : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0) := by
    have hle : ∀ n : ℕ, (((n + 2) * 1 : ℕ) : ℝ≥0) / (Fintype.card (ZMod (p n)) : ℝ≥0) ≤
        ((n + 2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      rw [mul_one, ZMod.card (p n)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hpGe n)
    negligible using hle
  refine ⟨?_, ?_⟩
  · exact negligible_airom_saltedIPFE_of_ddh_le (eps_ddh := fun _ _ => 0)
      PolynomiallyBounded.id (PolynomiallyBounded.const 1) (PolynomiallyBounded.const 2)
      hSD (fun _ => by negligible) (fun _ => (1 : ZMod _)) A
      (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ =>
        isQueryBounded_oneQueryDummyOnline (by decide))
      (.of_forall fun n _ _ side => by
        rw [ddh_adv_oneQueryDummyOnline (by decide) (1 : ZMod (p n)) side _])
      (fun _ => .of_forall fun n _ O _ side => by
        rw [ddh_adv_oneQueryDummyOnline (by decide) (1 : ZMod (p n)) side O])
  · exact negligible_airom_saltedIPFEPreHit hQT (fun _ => (1 : ZMod _))
      (fun n => bijective_smul_one_zmod (p n)) A
      (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ =>
        isQueryBounded_oneQueryDummyOnline (by decide))

end Cslib.Crypto.AIROM.SaltedInnerProdFE
