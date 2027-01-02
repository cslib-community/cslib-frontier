/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedDKG.BFROM
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Secrecy Reduction Steps for Salted DKG

Lifts the `(P, T)`-`BF-ROM` derived-session-key secrecy bounds in
`CslibFrontier.Crypto.Models.AIROM.SaltedDKG.BFROM` through bit-fixing presampling
(`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`,
`Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le`, and
`Cslib.Crypto.AIROM.negligible_of_airom_poly`) to concrete `(S, T)`-`AI-ROM` bounds, unconditional
`T = 0` bounds, junk-free `S = 0` pure-ROM corollaries, and sharp `Filter.Eventually` `Negligible`
lifts.

**Scope disclosure (intermediate reduction steps, tracked in #25914):** The conditional `T >= 1`
theorems below (`airom_saltedDKG_le_of_dlog_le`, `airom_saltedDKGHit_le_two_of_dlog_le`,
`airom_saltedDKG_pure_le_dlog`, `negligible_airom_saltedDKG_of_dlog_le`) fall short of
standalone computational discrete-log derived-key secrecy. Every conditional theorem assumes a
bound (`hDLog` / `hDLogBound`) directly on the proof-built trapdoor-free DLog target experiment
`saltedDKGDLogExp` for a computationally unbounded `AIROMAdversary` without an adversary efficiency
class or reduction efficiency certificate; standalone computational DLog secrecy of salted DKG
remains open (see #25914). At `T = 1`, `saltedDKGDLogExp` inspects only logged query inputs
(`a' = a` and `x * g = sk * g`), never oracle outputs, so success probability is independent of
`O` and `P`
(negligible `eps_dlog` requires superpolynomial `|F n|` for the `1 / |F n|` guessing floor, not
`P n < |F n|`). At `T >= 2`, a budget-`P` bit-fixing oracle can embed `min P |F|` precomputed
discrete-log table entries on a fixed salt, so `P < |F|` is only necessary for `< 1` bounds, and
negligible `eps_dlog` in `negligible_airom_saltedDKG_of_dlog_le` requires `P_d(n) / |F n|` to be
negligible (`hDenom` alone constrains only `|Salt n| * |F n|`).

By contrast, the `T = 0` bounds (`airom_saltedDKG_zero_le`, `airom_saltedDKG_zero_le_salt`,
`airom_saltedDKG_pure_zero_eq`) are fully unconditional and assume no hardness premise.

## Main results

* `Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_zero_le_salt`,
  `Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_pure_zero_eq`: unconditional `T = 0` `(S, 0)`-
  `AI-ROM` and `S = 0, T = 0` pure-ROM bounds.
* `Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_le_of_dlog_le`,
  `Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKGHit_le_two_of_dlog_le`,
  `Cslib.Crypto.AIROM.SaltedDKG.airom_saltedDKG_pure_le_dlog`: conditional `(S, T)`-`AI-ROM`
  and junk-free `S = 0` pure-ROM reduction steps (using `airom_to_bfrom_distinguish_of_le`,
  `airom_to_bfrom_search_two_of_le`, and `airomGame_zero_advice_eq_bfromGame`).
* `Cslib.Crypto.AIROM.SaltedDKG.negligible_airom_saltedDKG_of_dlog_le`: sharp `Filter.Eventually`
  `Negligible` reduction step along the polynomial-factor budget family `PolyLift`.
-/

namespace Cslib.Crypto.AIROM.SaltedDKG

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.DKG (DealerCoins)
open scoped NNReal Probability

/-! ### Unconditional `T = 0` and Conditional `T >= 1` `AI-ROM` Bounds -/

section ConcreteAIROM

variable {F Party G Salt Info Out State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Info] [DecidableEq Info]
  [Fintype Out] [Nonempty Out]

/-- **Unconditional `T = 0` `(S, 0)`-`AI-ROM` Salted DKG Derived-Key Secrecy Bound.** For every
`1 <= P`, `0 < slack`, and qualified set `Q` containing honest dealer `hStar in Q`, any `(S, 0)`-
`AI-ROM` adversary achieves distinguishing advantage at most
`P / (|Salt| * |F|) + 2 * log 2 * (S + slack) / P + 2 ^ (-slack)`, with no hardness premise. -/
public theorem airom_saltedDKG_zero_le {S P : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (saltedDKGRealGame params I Q hStar g h corrupt extra A)
      (saltedDKGIdealGame params I Q hStar g h corrupt extra A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  have hb := airom_to_bfrom_distinguish_of_le
    (saltedDKGRealExp params I Q hStar g h corrupt extra)
    (saltedDKGIdealExp params I Q hStar g h corrupt extra)
    (fun _ hB => isQueryBounded_saltedDKGRealExp params I Q hStar g h corrupt extra hB)
    (fun _ hB => (isQueryBounded_saltedDKGIdealExp params I Q hStar g h corrupt extra hB).mono
      (by omega))
    A hA hP hslack fun O σ =>
      bfrom_saltedDKG_zero_le O params I Q hhStarQ g h corrupt extra (hA.online_bounded σ)
  simpa only [saltedDKGRealGame, saltedDKGIdealGame, mul_zero, zero_add, Nat.cast_one, mul_one]
    using hb

/-- **Unconditional `T = 0` `(S, 0)`-`AI-ROM` Derived-Key Secrecy Bound (`P / |Salt|` form).** -/
public theorem airom_saltedDKG_zero_le_salt {S P : ℕ}
    (params : Shamir.Params F Party) (I Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage
      (saltedDKGRealGame params I Q hStar g h corrupt extra A)
      (saltedDKGIdealGame params I Q hStar g h corrupt extra A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  refine (airom_saltedDKG_zero_le params I Q hhStarQ g h corrupt extra A hA hP hslack).trans ?_
  have hF1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hdiv : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) :=
    div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast Fintype.card_pos (α := Salt)) (le_mul_of_one_le_right (by positivity) hF1)
  linarith

/-- **Unconditional Pure-ROM (`S = 0, T = 0`) Derived-Key Secrecy Equality.** With zero advice,
zero online random-oracle queries, and a qualified set `Q` containing honest dealer `hStar in Q`,
real and ideal derived-key games are identically indistinguishable (`advantage = 0`). -/
public theorem airom_saltedDKG_pure_zero_eq
    (params : Shamir.Params F Party) (I Q : Finset Party) {hStar : Party} (hhStarQ : hStar ∈ Q)
    (g h : G) (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I 0)
    (hA : A.IsQueryBounded 0) :
    Game.advantage
      (saltedDKGRealGame params I Q hStar g h corrupt extra A)
      (saltedDKGIdealGame params I Q hStar g h corrupt extra A) = 0 := by
  apply NNReal.coe_injective
  have hle : (Game.advantage
      (saltedDKGRealGame params I Q hStar g h corrupt extra A)
      (saltedDKGIdealGame params I Q hStar g h corrupt extra A) : ℝ) ≤ 0 := by
    rw [saltedDKGRealGame, saltedDKGIdealGame,
      airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => Classical.arbitrary Out) Fin.elim0,
      airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => Classical.arbitrary Out) Fin.elim0]
    simpa only [Nat.cast_zero, zero_div] using
      bfrom_saltedDKG_zero_le (P := 0) ⟨∅, le_rfl, fun _ => Classical.arbitrary Out⟩
        params I Q hhStarQ g h corrupt extra (hA.online_bounded Fin.elim0)
  exact le_antisymm hle (NNReal.coe_nonneg _)

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914): after
`bfrom_saltedDKG_le`, lifts the `(P, T)`-`BF-ROM` salted DKG derived-session-key bound through
bit-fixing presampling for any `1 <= P` and `0 < slack`, assuming `hDLog` directly on the
proof-built trapdoor-free `saltedDKGDLogExp` (no adversary efficiency class or reduction efficiency
certificate). Standalone computational DLog secrecy remains open (tracked in #25914). At `T = 1`,
`hDLog` is independent of `O` and `P` (only query inputs are inspected); at `T >= 2`, a budget-`P`
oracle can embed `min P |F|` discrete-log entries on a fixed salt, so `P < |F|` is necessary for
`< 1` bounds and small `eps_dlog` requires `P / |F|` small. -/
public theorem airom_saltedDKG_le_of_dlog_le [DecidableEq G] {S T P : ℕ}
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {hStar : Party} (hhStarQ : hStar ∈ Q)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hDLog : ∀ (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedDKGDLogExp params I J Q hIJ hStar g h corrupt extra)
          (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.advantage
      (saltedDKGRealGame params I Q hStar g h corrupt extra A)
      (saltedDKGIdealGame params I Q hStar g h corrupt extra A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card F : ℝ)) + eps_dlog +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le
    (saltedDKGRealExp params I Q hStar g h corrupt extra)
    (saltedDKGIdealExp params I Q hStar g h corrupt extra)
    (fun _ hB => isQueryBounded_saltedDKGRealExp params I Q hStar g h corrupt extra hB)
    (fun _ hB => (isQueryBounded_saltedDKGIdealExp params I Q hStar g h corrupt extra hB).mono
      (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_saltedDKG_le O params I J Q hIJ hJ hhStarQ hg h corrupt extra (A.online σ)).trans
        (add_le_add le_rfl (hDLog O σ))

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914): lifts
the exact zero-loss `bfrom_saltedDKGHit_eq_dlog` identity through `airom_to_bfrom_search_two_of_le`
in the regime `(S + slack) * (2 * T) <= P`, assuming `hDLog` directly on `saltedDKGDLogExp` (no
adversary efficiency class or reduction efficiency certificate; standalone computational DLog
security remains open, tracked in #25914; at `T = 1`, `hDLog` is independent of `O` and `P`, while
at `T >= 2` a budget-`P` oracle can embed `min P |F|` discrete-log entries on a fixed salt, so
`P < |F|` is necessary for `< 1` bounds and small `eps_dlog` requires `P / |F|` small). -/
public theorem airom_saltedDKGHit_le_two_of_dlog_le [DecidableEq G] {S T P : ℕ}
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {hStar : Party} (hhStarQ : hStar ∈ Q)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I S)
    (hA : A.IsQueryBounded T) {slack eps_dlog : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((2 * T : ℕ) : ℝ) ≤ (P : ℝ))
    (hDLog : ∀ (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedDKGDLogExp params I J Q hIJ hStar g h corrupt extra)
          (A.online σ)) : ℝ) ≤ eps_dlog) :
    (Game.succProbability (saltedDKGHitGame params I Q hStar g h corrupt extra A) : ℝ) ≤
      2 * eps_dlog + (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le
    (saltedDKGHitExp params I Q hStar g h corrupt extra)
    (fun _ hB => isQueryBounded_saltedDKGHitExp params I Q hStar g h corrupt extra hB)
    A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability,
        bfrom_saltedDKGHit_eq_dlog O params I J Q hIJ hJ hhStarQ hg h corrupt extra (A.online σ)]
      exact hDLog O σ

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914):
junk-free pure-ROM (`S = 0`) salted DKG derived-session-key secrecy corollary with no presampling
budget `P`, no failure `slack`, and no `BitFixingOracle` or `Fin.elim0` in its signature, directly
bounding the real-vs-ideal advantage by `saltedDKGDLogGame` (standalone computational DLog secrecy
remains open, tracked in #25914). -/
public theorem airom_saltedDKG_pure_le_dlog [DecidableEq G]
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {hStar : Party} (hhStarQ : hStar ∈ Q)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (A : SaltedDKGAdversary F Party G Salt Info Out State params I 0) :
    Game.advantage
      (saltedDKGRealGame params I Q hStar g h corrupt extra A)
      (saltedDKGIdealGame params I Q hStar g h corrupt extra A) ≤
      Game.succProbability
        (saltedDKGDLogGame params I J Q hIJ hStar g h corrupt extra A) := by
  refine NNReal.coe_le_coe.mp ?_
  rw [saltedDKGRealGame, saltedDKGIdealGame, saltedDKGDLogGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => Classical.arbitrary Out) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => Classical.arbitrary Out) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => Classical.arbitrary Out) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedDKG_le (P := 0) ⟨∅, le_rfl, fun _ => Classical.arbitrary Out⟩
      params I J Q hIJ hJ hhStarQ hg h corrupt extra (A.online Fin.elim0)

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Reduction Step -/

section Asymptotic

variable {F Party G Salt Info Out State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
  [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]

/-- Intermediate reduction step (not a standalone computational security theorem; see #25914): after
`airom_saltedDKG_le_of_dlog_le` and `negligible_of_airom_poly`, deduces negligible derived-key
distinguishing advantage from a negligible `Filter.Eventually` upper bound `hDLogBound` assumed
directly on the proof-built `saltedDKGDLogExp` along the polynomial-factor budget family
`P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)` (no adversary efficiency class or
reduction efficiency certificate; standalone computational DLog secrecy remains open, tracked in
#25914).

Exact positive sufficient hypotheses: `PolynomiallyBounded T`,
`Negligible (S n / (|Salt n| * |F n|))`, `forall d, Negligible (eps_dlog d)`, and eventually
`hDLogBound` (no size assumptions on `Party n`, `G n`, `Info n`, or `Out n`). At `T n = 1`,
`hDLogBound` is independent of `O` and `P_d(n)` and requires superpolynomial `|F n|` for negligible
`eps_dlog` (due to the `1 / |F n|` guessing floor). At `T n >= 2`, a budget-`P_d(n)` bit-fixing
oracle can embed `min (P_d n) |F n|` discrete-log entries on a fixed salt, so `P_d(n) < |F n|` is
necessary for `< 1` bounds and negligible `eps_dlog` requires `P_d(n) / |F n|` to be negligible
(`hDenom` alone constrains only `|Salt n| * |F n|`). -/
public theorem negligible_airom_saltedDKG_of_dlog_le {S T : ℕ → ℕ} {eps_dlog : ℕ → ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hDenom : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (F n) : ℝ≥0))))
    (hDLog : ∀ d, Negligible (eps_dlog d))
    (params : ∀ n, Shamir.Params (F n) (Party n))
    (I J Q : ∀ n, Finset (Party n)) (hIJ : ∀ n, I n ⊆ J n)
    (hJ : ∀ n, (J n).card = (params n).threshold)
    (hStar : ∀ n, Party n) (hhStarQ : ∀ n, hStar n ∈ Q n)
    (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0) (h : ∀ n, G n)
    (corrupt extra : ∀ n, Party n → DealerCoins (params n))
    (A : ∀ n, SaltedDKGAdversary (F n) (Party n) (G n) (Salt n) (Info n) (Out n) (State n)
      (params n) (I n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hDLogBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)
      ∀ (O : BitFixingOracle (SaltedDKGDomain (Salt n) (F n) (Info n)) (Out n) P)
        (σ : BitString (S n)),
        (Game.succProbability
          (bfromGame O (saltedDKGDLogExp (params n) (I n) (J n) (Q n) (hIJ n) (hStar n)
            (g n) (h n) (corrupt n) (extra n)) ((A n).online σ)) : ℝ) ≤
          (eps_dlog d n : ℝ)) :
    Negligible (fun n => Game.advantage
      (saltedDKGRealGame (params n) (I n) (Q n) (hStar n) (g n) (h n)
        (corrupt n) (extra n) (A n))
      (saltedDKGIdealGame (params n) (I n) (Q n) (hStar n) (g n) (h n)
        (corrupt n) (extra n) (A n))) := by
  refine negligible_of_airom_poly (T_exp := fun n => 2 * T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (F n) : ℝ≥0))
    (ε := eps_dlog) (c := 1)
    (by fun_prop) (fun n => Nat.succ_pos _) hDenom hDLog ?_ ?_
  · intro d
    filter_upwards [hDLogBound d] with n hdn hS0
    have hb := advantage_airomGame_le_of_advice_eq_zero (c := 1) (ε := eps_dlog d n)
      (P := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1))
      (real := saltedDKGRealExp (params n) (I n) (Q n) (hStar n) (g n) (h n)
        (corrupt n) (extra n))
      (ideal := saltedDKGIdealExp (params n) (I n) (Q n) (hStar n) (g n) (h n)
        (corrupt n) (extra n))
      (hit := saltedDKGHitExp (params n) (I n) (Q n) (hStar n) (g n) (h n)
        (corrupt n) (extra n))
      (fun O B => by
        simpa only [Nat.cast_zero, zero_div, zero_add, NNReal.coe_one, one_mul] using
          bfrom_saltedDKG_le_hit O (params n) (I n) (Q n) (hhStarQ n) (g n) (h n)
            (corrupt n) (extra n) B)
      (A n)
      (fun O σ => NNReal.coe_le_coe.mp (by
        rw [bfrom_saltedDKGHit_eq_dlog O (params n) (I n) (J n) (Q n) (hIJ n) (hJ n) (hhStarQ n)
          (hg n) (h n) (corrupt n) (extra n) ((A n).online σ)]
        exact hdn O σ))
      hS0
    rw [saltedDKGRealGame, saltedDKGIdealGame]
    simpa only [NNReal.coe_one, one_mul] using hb
  · intro d
    filter_upwards [hDLogBound d] with n hdn _
    dsimp only
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (2 * T n + 1)
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (by omega))
      (Nat.succ_pos _)
    have hb := airom_saltedDKG_le_of_dlog_le (params n) (I n) (J n) (Q n) (hIJ n) (hJ n)
      (hhStarQ n) (hg n) (h n) (corrupt n) (extra n) (A n) (hA n) hP
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hdn
    push_cast at hb ⊢
    linarith

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private def zeroCoins {F Party : Type} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) : Party → DealerCoins params :=
  fun _ => ⟨0, 0, 0, 0⟩

private theorem prob_dlog_const_guess {F Party G Salt Info Out State : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Info] [DecidableEq Info] [Fintype Out] [Nonempty Out]
    {P : ℕ} (O : BitFixingOracle (SaltedDKGDomain Salt F Info) Out P)
    (params : Shamir.Params F Party) (I J Q : Finset Party) (hIJ : I ⊆ J) (hStar : Party)
    {g : G} (hg : g ≠ 0) (h : G) (corrupt extra : Party → DealerCoins params)
    (info0 : Info) (x0 : F) :
    (Game.succProbability (bfromGame O
      (saltedDKGDLogExp (Info := Info) (Out := Out) (State := State)
        params I J Q hIJ hStar g h corrupt extra)
      fun c => ProbOracleComp.query (c.view.salt, x0, info0) >>= fun _ =>
        pure (.guess false)) : ℝ) = 1 / (Fintype.card F : ℝ) := by
  let B : SaltedDKGOnline F Party G Salt Info Out State params I :=
    fun c => ProbOracleComp.query (c.view.salt, x0, info0) >>= fun _ => pure (.guess false)
  have hbody (a : Salt) (sk : F) (view : DKGView F Party G Salt params I)
      (hsa : view.salt = a) (H : SaltedDKGDomain Salt F Info → Out) :
      Pr[(saltedDKGLogBody params I view
          (fun ⟨a', x, _⟩ => decide (a' = a ∧ x • g = sk • g)) B).run fun x => pure (H x)] =
        if x0 = sk then 1 else 0 := by
    have hstep : ((logHandler (a, x0, info0)).run []).run (fun x => pure (H x)) =
        pure (H (a, x0, info0), [((a, x0, info0), H (a, x0, info0))]) := by
      simp [logHandler, StateT.run, run_query]
    simp only [saltedDKGLogBody, B, simulateState_bind, simulateState_query, simulateState_pure,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, run_bind, run_pure, hsa, hstep,
      List.any_cons, List.any_nil, Bool.or_false, true_and, smul_left_inj hg, ProbComp.eval_pure]
    by_cases hx : x0 = sk <;> simp [hx, PMF.pure_apply]
  rw [Game.coe_succProbability, bfromGame]
  unfold saltedDKGDLogExp
  rw [evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  have hRne : (Fintype.card (Shamir.Randomness params) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Shamir.Randomness params)
  have hJne : (Fintype.card (J → F) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := J → F)
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal]
  have hbody' (a : Salt) (sk : F) (σ_J : J → F) (b₀ : F) (r_b : Shamir.Randomness params)
      (H : SaltedDKGDomain Salt F Info → Out) :
      Pr[(saltedDKGLogBody params I (dkgViewSim params I J Q hIJ hStar g h a corrupt extra
            (sk • g) σ_J b₀ r_b)
          (fun ⟨a', x, _⟩ => decide (a' = a ∧ x • g = sk • g))
          (fun c => ProbOracleComp.query (c.view.salt, x0, info0) >>= fun _ =>
            pure (.guess false))).run fun x => pure (H x)] =
        if x0 = sk then 1 else 0 :=
    hbody a sk _ rfl H
  simp_rw [hbody']
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
    Probability.PMF.sum_toReal, one_mul]
  field_simp [hSne, hFne, hJne, hRne]
  simp [← Finset.sum_div, hFne]

/-- Closed `T = 1` concrete `BF-ROM` witness on 2-out-of-3 `ZMod 257` (`I = J = {0}`,
`Q = {0, 1}`, `hStar = 1`, `g = 1`, `h = 2`, `P = 4`, `T = 1`, `Salt = BitString 8`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let Q : Finset (Fin 3) := {0, 1}
    let O : BitFixingOracle (SaltedDKGDomain (BitString 8) (ZMod 257) Unit) (BitString 8) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => fun _ => false }
    let B : SaltedDKGOnline (ZMod 257) (Fin 3) (ZMod 257) (BitString 8) Unit (BitString 8) Unit
        params I :=
      fun c => ProbOracleComp.query (c.view.salt, 0, ()) >>= fun _ => pure (.guess false)
    (Game.advantage
      (bfromGame O (saltedDKGRealExp params I Q 1 (1 : ZMod 257) (2 : ZMod 257)
        (zeroCoins params) (zeroCoins params)) B)
      (bfromGame O (saltedDKGIdealExp params I Q 1 (1 : ZMod 257) (2 : ZMod 257)
        (zeroCoins params) (zeroCoins params)) B) : ℝ) < 1 / 64 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro params I Q O B
  have h := bfrom_saltedDKG_le O params I I Q (Finset.Subset.refl I) rfl
    (by decide : (1 : Fin 3) ∈ Q)
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (2 : ZMod 257) (zeroCoins params) (zeroCoins params) B
  rw [prob_dlog_const_guess O params I I Q (Finset.Subset.refl I) 1
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (2 : ZMod 257) (zeroCoins params) (zeroCoins params)
    () 0] at h
  have hSalt : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  rw [hSalt, hZ] at h
  linarith

/-- Closed `T = 1` concrete `AI-ROM` witness on 2-out-of-3 `ZMod 257` (`S = 4`, `T = 1`,
`P = 240 < 257`, `slack = 4`, `Salt = BitString 16`, proving `< 1 / 2`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let Q : Finset (Fin 3) := {0, 1}
    let A : SaltedDKGAdversary (ZMod 257) (Fin 3) (ZMod 257) (BitString 16) Unit (BitString 8) Unit
        params I 4 :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.view.salt, 0, ()) >>= fun _ => pure (.guess false) }
    (Game.advantage
      (saltedDKGRealGame params I Q 1 (1 : ZMod 257) (2 : ZMod 257)
        (zeroCoins params) (zeroCoins params) A)
      (saltedDKGIdealGame params I Q 1 (1 : ZMod 257) (2 : ZMod 257)
        (zeroCoins params) (zeroCoins params) A) : ℝ) < 1 / 2 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro params I Q A
  have hA : A.IsQueryBounded 1 := AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h := airom_saltedDKG_le_of_dlog_le (S := 4) (T := 1) (P := 240) (slack := 4)
    (eps_dlog := 1 / 257) params I I Q (Finset.Subset.refl I) rfl (by decide : (1 : Fin 3) ∈ Q)
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (2 : ZMod 257) (zeroCoins params) (zeroCoins params) A hA
    (by norm_num) (by norm_num) fun O σ => by
      rw [prob_dlog_const_guess O params I I Q (Finset.Subset.refl I) 1
        (one_ne_zero : (1 : ZMod 257) ≠ 0) (2 : ZMod 257) (zeroCoins params) (zeroCoins params)
        () 0, ZMod.card 257]
      norm_num
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  rw [hSalt, hZ, h2pow] at h
  linarith

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedDKG_of_dlog_le` on a prime-order 2-out-of-3 family `ZMod (p n)` with
`max 4 (2 ^ n) <= p n`, `Salt n = BitString n`, `S n = n`, and `T n = 1`. -/
private example :
    let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (max 4 (2 ^ n)))
    letI : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
      ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
    let params : ∀ n, Shamir.Params (ZMod (p n)) (Fin 3) := fun n =>
      Shamir.zmodShamirParams (t := 1) (k := 3) (p := p n) (by decide)
        (lt_of_lt_of_le (by decide : 3 < 4)
          ((le_max_left 4 (2 ^ n)).trans
            (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1))
    let I : Finset (Fin 3) := {0}
    let Q : Finset (Fin 3) := {0, 1}
    let A (n : ℕ) : SaltedDKGAdversary (ZMod (p n)) (Fin 3) (ZMod (p n)) (BitString n) Unit
        (BitString n) Unit (params n) I n :=
      { preprocess := fun _ _ => false
        online := fun _ c =>
          ProbOracleComp.query (c.view.salt, 0, ()) >>= fun _ => pure (.guess false) }
    Negligible (fun n => Game.advantage
      (saltedDKGRealGame (params n) I Q 1 (1 : ZMod (p n)) (2 : ZMod (p n))
        (zeroCoins (params n)) (zeroCoins (params n)) (A n))
      (saltedDKGIdealGame (params n) I Q 1 (1 : ZMod (p n)) (2 : ZMod (p n))
        (zeroCoins (params n)) (zeroCoins (params n)) (A n))) := by
  intro p params I Q A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (le_max_right 4 (2 ^ n)).trans
      (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1
  have hDenom : Negligible (fun n => (n : ℝ≥0) /
      ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (ZMod (p n)) : ℝ≥0))) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) /
        ((Fintype.card (BitString n) : ℝ≥0) * (Fintype.card (ZMod (p n)) : ℝ≥0)) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      rw [ZMod.card (p n), show Fintype.card (BitString n) = 2 ^ n by simp [BitString]]
      have h1 : (1 : ℝ≥0) ≤ (p n : ℝ≥0) := by
        exact_mod_cast Nat.le_trans (by decide : 1 ≤ 4)
          ((le_max_left 4 (2 ^ n)).trans
            (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1)
      push_cast
      exact div_le_div_of_nonneg_left zero_le (by positivity)
        (le_mul_of_one_le_right (by positivity : (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n) h1)
    negligible using hle
  have hDLog : ∀ _ : ℕ, Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := fun _ => by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_saltedDKG_of_dlog_le
    (eps_dlog := fun _ n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) (PolynomiallyBounded.const 1) hDenom hDLog
    params (fun _ => I) (fun _ => I) (fun _ => Q) (fun _ => Finset.Subset.refl I) (fun _ => rfl)
    (fun _ => 1) (fun _ => by decide) (fun _ => (1 : ZMod _)) (fun n => one_ne_zero)
    (fun _ => (2 : ZMod _)) (fun n => zeroCoins (params n)) (fun n => zeroCoins (params n)) A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
    fun _ => .of_forall fun n O σ => by
      rw [prob_dlog_const_guess O (params n) I I Q (Finset.Subset.refl I) 1 one_ne_zero
        (2 : ZMod (p n)) (zeroCoins (params n)) (zeroCoins (params n)) () 0, ZMod.card (p n)]
      have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
      push_cast
      gcongr

end Cslib.Crypto.AIROM.SaltedDKG
