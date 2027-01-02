/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.CDHGame
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedThresholdOPRF.ThresholdCDH
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete `AI-ROM`, Pure-ROM (`S = 0`), and Asymptotic `Negligible` Threshold OPRF Bounds

Lifts the `(P, T)`-`BF-ROM` evaluation-hitting bound (`BFROM.bfrom_saltedThreshOPRF_hit_le`),
zero-query bound (`BFROM.bfrom_saltedThreshOPRF_zero_le`), and threshold-CDH reduction
(`ThresholdCDH.bfrom_saltedThreshOPRF_cdh_le`) through the CDGS bit-fixing presampling engine
(`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`) and polynomial-factor lift
(`Cslib.Crypto.AIROM.negligible_of_airom_poly`) to:
1. Concrete `(S, T)`-`AI-ROM` distinguishing bounds (`1 <= P`, `0 < slack`), including the
   unconditional `T = 0` bound.
2. Junk-free `S = 0` pure-ROM corollaries (no `P`, no `slack`, routed directly through
   `airomGame_zero_advice_eq_bfromGame`).
3. Sharp `Filter.Eventually` `Negligible` lifts requiring only polynomially bounded `q, T`,
   negligible `S n / |Salt n|`, and eventually `2 ^ n <= |G n|` (for the CDH lift).
4. Closed `private example` `T = 1` concrete (`BF-ROM`, `AI-ROM` with `P < |G|`, `S = 0` pure-ROM)
   and asymptotic (`ZMod (p n)`) non-vacuity witnesses exercising the real `1`-query adversary
   `constOutQueryOnline`.

**Scope disclosure (CDH-conditioned theorems):** `airom_saltedThreshOPRF_le_of_cdh_le`,
`airom_saltedThreshOPRF_zero_advice_le_of_cdh_le`, and `negligible_airom_saltedThreshOPRF_of_cdh_le`
(conditional `AI-ROM`, pure-ROM, and asymptotic bounds) are intermediate reduction steps rather than
standalone computational CDH security theorems: each assumes a bound directly on the proof-built
Bellare-Rogaway target game `saltedThreshOPRFCDHGame` for an unbounded `AIROMAdversary` without an
adversary efficiency class or reduction efficiency certificate. Moreover, for `T >= 1`, bounding
`saltedThreshOPRFCDHGame` against `P`-bit-fixing oracles requires `P < |G|` (at `P >= |G|`, `O` can
embed precomputed discrete-log / CDH tables on an auxiliary salt). Standalone computational CDH
hardness is tracked separately in `#25914`.

## Main results

* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_le_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_zero_queries_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_le_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` threshold OPRF bounds.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_zero_advice_le_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_zero_advice_zero_queries_eq_zero`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.airom_saltedThreshOPRF_zero_advice_le_of_cdh_le`:
  junk-free `S = 0` pure-ROM corollaries.
* `Cslib.Crypto.AIROM.SaltedThresholdOPRF.negligible_airom_saltedThreshOPRF_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedThresholdOPRF.negligible_airom_saltedThreshOPRF_of_cdh_le`: sharp
  asymptotic `Filter.Eventually` `Negligible` lifts.
-/

namespace Cslib.Crypto.AIROM.SaltedThresholdOPRF

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal

/-! ### Concrete `(S, T)`-`AI-ROM` and Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {F Party G Salt X Out State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]

omit [Fintype G] [DecidableEq G] [DecidableEq Salt] [Fintype X] in
private theorem ideal_queryBounded_le {q T : ℕ} (params : Shamir.Params F Party) (I : Finset Party)
    (g : G) {B : SaltedThreshOPRFOnline F Party G Salt X Out State params I}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedThreshOPRFIdealExperiment params I g q B).IsQueryBounded ((q + 2) * T + (q + 2)) :=
  (isQueryBounded_saltedThreshOPRFIdealExperiment params I g hB).mono (by omega)

/-- **Concrete `(S, T)`-`AI-ROM` Salted Threshold OPRF Pseudorandomness (Evaluation-Hitting Form).**
Valid for every `1 <= P` and `0 < slack`. -/
public theorem airom_saltedThreshOPRF_le_of_hit_le {S q T P : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_hit : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedThreshOPRFHitExperiment params I g q)
        (A.online σ)) : ℝ) ≤ eps_hit) :
    (Game.advantage (saltedThreshOPRFRealGame params I g q A)
      (saltedThreshOPRFIdealGame params I g q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + eps_hit +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedThreshOPRFRealExperiment params I g q)
    (saltedThreshOPRFIdealExperiment params I g q)
    (fun _ hB => isQueryBounded_saltedThreshOPRFRealExperiment params I g hB)
    (fun _ hB => ideal_queryBounded_le params I g hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedThreshOPRF_hit_le (q := q) params I g O (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- **Unconditional `T = 0` `(S, 0)`-`AI-ROM` Salted Threshold OPRF Pseudorandomness.** Any
`0`-RO-query adaptive `q`-partial-evaluation-query `AI-ROM` adversary has distinguishing advantage
at most `P / |Salt| + 2 * log 2 * (S + slack) * (q + 2) / P + 2 ^ (-slack)` for every `1 <= P` and
`0 < slack`. -/
public theorem airom_saltedThreshOPRF_zero_queries_le {S q P : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedThreshOPRFRealGame params I g q A)
      (saltedThreshOPRFIdealGame params I g q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((q + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h := airom_saltedThreshOPRF_le_of_hit_le (q := q) (eps_hit := 0) params I g A hA hP hslack
    fun O σ => by
      rw [succProbability_saltedThreshOPRFHit_zero_queries params I g O (hA.online_bounded σ)]
      norm_num
  simpa using h

/-- Intermediate reduction step (not a standalone computational security theorem): lifts
`bfrom_saltedThreshOPRF_cdh_le` through bit-fixing presampling for any `1 <= P` and `0 < slack`,
assuming `hCdh` directly on the proof-built `saltedThreshOPRFCDHGame` (no adversary efficiency
class or reduction efficiency certificate; for `T >= 1`, `hCdh` requires `P < |G|`). -/
public theorem airom_saltedThreshOPRF_le_of_cdh_le [DecidableEq Party] {S q T P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g : G) (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
      (σ : BitString S),
      (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.advantage (saltedThreshOPRFRealGame params I g q A)
      (saltedThreshOPRFIdealGame params I g q A) : ℝ) ≤
      ((((q + 2) * T + 1 : ℕ) : ℝ) * (P : ℝ)) / (Fintype.card Salt : ℝ) +
        (((q + 2) * T * ((q + 1) * (3 * T) + 1) : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((q + 2) * T * ((q + 1) * (3 * T)) : ℕ) : ℝ) * eps_cdh +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 2) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedThreshOPRFRealExperiment params I g q)
    (saltedThreshOPRFIdealExperiment params I g q)
    (fun _ hB => isQueryBounded_saltedThreshOPRFRealExperiment params I g hB)
    (fun _ hB => ideal_queryBounded_le params I g hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedThreshOPRF_cdh_le params I J hIJ hJ g hg O (A.online σ)
          (hA.online_bounded σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity)))

/-- **Pure-ROM (`S = 0`) Evaluation-Hitting Corollary** with no presampling budget `P` or failure
`slack`, routed directly through `airomGame_zero_advice_eq_bfromGame`. -/
public theorem airom_saltedThreshOPRF_zero_advice_le_of_hit_le {q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I 0) {eps_hit : ℝ}
    (hHit : (Game.succProbability (bfromGame
        (⟨∅, le_rfl, fun _ => ⟨0, Classical.choice ‹Nonempty Out›⟩⟩ :
          BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) 0)
        (saltedThreshOPRFHitExperiment params I g q) (A.online Fin.elim0)) : ℝ) ≤ eps_hit) :
    (Game.advantage (saltedThreshOPRFRealGame params I g q A)
      (saltedThreshOPRFIdealGame params I g q A) : ℝ) ≤ eps_hit := by
  let v₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out :=
    fun _ => ⟨0, Classical.choice ‹Nonempty Out›⟩
  rw [saltedThreshOPRFRealGame, saltedThreshOPRFIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  have h := bfrom_saltedThreshOPRF_hit_le (P := 0) (q := q) params I g
    ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans hHit

/-- **Pure-ROM (`S = 0`) Zero-Query Exact Zero Advantage Corollary:** with zero advice bits and
zero online random-oracle queries, adaptive `q`-partial-evaluation-query distinguishing advantage is
identically `0`. -/
public theorem airom_saltedThreshOPRF_zero_advice_zero_queries_eq_zero {q : ℕ}
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I 0)
    (hA : A.IsQueryBounded 0) :
    Game.advantage (saltedThreshOPRFRealGame params I g q A)
      (saltedThreshOPRFIdealGame params I g q A) = 0 := by
  have hle : (Game.advantage (saltedThreshOPRFRealGame params I g q A)
      (saltedThreshOPRFIdealGame params I g q A) : ℝ) ≤ 0 :=
    airom_saltedThreshOPRF_zero_advice_le_of_hit_le params I g A <| by
      rw [succProbability_saltedThreshOPRFHit_zero_queries params I g _ (hA.online_bounded _)]
      norm_num
  exact NNReal.coe_eq_zero.mp (le_antisymm hle (NNReal.coe_nonneg _))

/-- Intermediate reduction step (not a standalone computational security theorem): pure-ROM
(`S = 0`) CDH specialization with no presampling budget `P` or failure `slack`, conditioned directly
on `saltedThreshOPRFCDHGame` against the empty bit-fixing oracle. -/
public theorem airom_saltedThreshOPRF_zero_advice_le_of_cdh_le [DecidableEq Party] {q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g : G) (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I 0)
    (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T
        ⟨∅, le_rfl, fun _ => ⟨0, Classical.choice ‹Nonempty Out›⟩⟩ (A.online Fin.elim0)) : ℝ) ≤
      eps_cdh) :
    (Game.advantage (saltedThreshOPRFRealGame params I g q A)
      (saltedThreshOPRFIdealGame params I g q A) : ℝ) ≤
      (((q + 2) * T * ((q + 1) * (3 * T) + 1) : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((q + 2) * T * ((q + 1) * (3 * T)) : ℕ) : ℝ) * eps_cdh := by
  let v₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out :=
    fun _ => ⟨0, Classical.choice ‹Nonempty Out›⟩
  rw [saltedThreshOPRFRealGame, saltedThreshOPRFIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  have h := bfrom_saltedThreshOPRF_cdh_le (P := 0) (q := q) params I J hIJ hJ g hg
    ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCdh (by positivity)))

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {F Party G Salt X Out State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, Fintype (Party n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
  [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]

/-- **Sharp Asymptotic `AI-ROM` Threshold OPRF Security (Evaluation-Hitting Form).** Exact positive
sufficient hypotheses: `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)`, negligible `eps_hit d`, and an eventual `BF-ROM` hitting bound along
`P_d n = (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 2))` (no size bounds needed
on `Party n`, `G n`, `X n`, or `Out n`). -/
public theorem negligible_airom_saltedThreshOPRF_of_hit_le {S q T : ℕ → ℕ}
    {eps_hit : ℕ → ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hHitNeg : ∀ d, Negligible (eps_hit d))
    (params : ∀ n, Shamir.Params (F n) (Party n)) (I : ∀ n, Finset (Party n)) (g : ∀ n, G n)
    (A : ∀ n, SaltedThreshOPRFAdversary (F n) (Party n) (G n) (Salt n) (X n) (Out n) (State n)
      (params n) (I n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hHitBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 2))
      ∀ (O : BitFixingOracle (SaltedThreshOPRFDomain (Salt n) (X n) (G n))
          (OPRFOReply (G n) (Out n)) P) (σ : BitString (S n)),
        (Game.succProbability (bfromGame O
          (saltedThreshOPRFHitExperiment (params n) (I n) (g n) (q n)) ((A n).online σ)) : ℝ) ≤
          (eps_hit d n : ℝ)) :
    Negligible (fun n => Game.advantage
      (saltedThreshOPRFRealGame (params n) (I n) (g n) (q n) (A n))
      (saltedThreshOPRFIdealGame (params n) (I n) (g n) (q n) (A n))) := by
  let T_exp : ℕ → ℕ := fun n => (q n + 2) * T n + (q n + 2)
  have hTexp : PolynomiallyBounded T_exp :=
    ((hq.add (.const 2)).mul hT).add (hq.add (.const 2))
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0)) (ε := eps_hit) (c := 1)
    hTexp (fun n => by
      dsimp only [T_exp]
      omega) hSaltS hHitNeg
    (fun d => by
      filter_upwards [hHitBound d] with n hHitn hS0
      have hbd := advantage_airomGame_le_of_advice_eq_zero (c := 1)
        (real := saltedThreshOPRFRealExperiment (params n) (I n) (g n) (q n))
        (ideal := saltedThreshOPRFIdealExperiment (params n) (I n) (g n) (q n))
        (hit := saltedThreshOPRFHitExperiment (params n) (I n) (g n) (q n))
        (fun O B => by
          simpa using bfrom_saltedThreshOPRF_hit_le (P := 0) (q := q n) (params n) (I n) (g n) O B)
        (A n) (fun O σ => NNReal.coe_le_coe.mp (hHitn O σ)) hS0
      simpa [saltedThreshOPRFRealGame, saltedThreshOPRFIdealGame] using hbd)
    (fun d => by
      filter_upwards [hHitBound d] with n hHitn _
      set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
      have hTpos : 0 < T_exp n := by
        dsimp only [T_exp]
        omega
      have hP : 1 ≤ P :=
        Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega)) hTpos
      have hbd := airom_saltedThreshOPRF_le_of_hit_le (P := P) (params n) (I n) (g n) (A n) (hA n)
        hP (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hHitn
      simpa [T_exp] using hbd)

private theorem airom_saltedThreshOPRF_le_of_cdh_le_of_advice_eq_zero {F Party G Salt X Out State :
    Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype Out] [Nonempty Out]
    {S q T P : ℕ} (hS : S = 0)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold)
    (g : G) (hg : Function.Bijective fun k : F => k • g)
    (A : SaltedThreshOPRFAdversary F Party G Salt X Out State params I S)
    (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCdh : ∀ (O : BitFixingOracle (SaltedThreshOPRFDomain Salt X G) (OPRFOReply G Out) P)
      (σ : BitString S),
      (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T O (A.online σ)) : ℝ) ≤
        eps_cdh) :
    (Game.advantage (saltedThreshOPRFRealGame params I g q A)
      (saltedThreshOPRFIdealGame params I g q A) : ℝ) ≤
      (((q + 2) * T * ((q + 1) * (3 * T) + 1) : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((q + 2) * T * ((q + 1) * (3 * T)) : ℕ) : ℝ) * eps_cdh := by
  subst hS
  let v₀ : SaltedThreshOPRFDomain Salt X G → OPRFOReply G Out :=
    fun _ => ⟨0, Classical.choice ‹Nonempty Out›⟩
  have hcdh0 : (Game.succProbability (saltedThreshOPRFCDHGame params I J hIJ g q T
      ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)) : ℝ) ≤ eps_cdh := by
    have heq : (⟨∅, Nat.zero_le P, v₀⟩ : BitFixingOracle _ _ P).toPMF =
        (⟨∅, le_rfl, v₀⟩ : BitFixingOracle _ _ 0).toPMF := by
      rw [BitFixingOracle.toPMF_empty_eq_uniformOracle,
        BitFixingOracle.toPMF_empty_eq_uniformOracle]
    simpa [saltedThreshOPRFCDHGame, heq] using hCdh ⟨∅, Nat.zero_le P, v₀⟩ Fin.elim0
  exact airom_saltedThreshOPRF_zero_advice_le_of_cdh_le params I J hIJ hJ g hg A hA hcdh0

/-- Intermediate reduction step (not a standalone computational security theorem): deduces
negligible adaptive threshold OPRF distinguishing advantage from an eventual `BF-ROM` bound
`hCdhBound` assumed directly on the proof-built `saltedThreshOPRFCDHGame` along
`P_d n = (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 2))`.

Exact positive sufficient hypotheses: `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`Negligible (S n / |Salt n|)`, eventually `2 ^ n <= |G n|`, negligible `eps_cdh d`, and eventually
`hCdhBound` (no size bounds needed on `Party n`, `X n`, or `Out n`). For `T n >= 1`, `hCdhBound`
requires `P_d n < |G n|`. -/
public theorem negligible_airom_saltedThreshOPRF_of_cdh_le [∀ n, DecidableEq (Party n)]
    {S q T : ℕ → ℕ} {eps_cdh : ℕ → ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hG : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G n))
    (hCdhNeg : ∀ d, Negligible (eps_cdh d))
    (params : ∀ n, Shamir.Params (F n) (Party n))
    (I J : ∀ n, Finset (Party n)) (hIJ : ∀ n, I n ⊆ J n)
    (hJ : ∀ n, (J n).card = (params n).threshold)
    (g : ∀ n, G n) (hg : ∀ n, Function.Bijective fun k : F n => k • g n)
    (A : ∀ n, SaltedThreshOPRFAdversary (F n) (Party n) (G n) (Salt n) (X n) (Out n) (State n)
      (params n) (I n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hCdhBound : ∀ d, ∀ᶠ n in Filter.atTop,
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 2) * T n + (q n + 2))
      ∀ (O : BitFixingOracle (SaltedThreshOPRFDomain (Salt n) (X n) (G n))
          (OPRFOReply (G n) (Out n)) P) (σ : BitString (S n)),
        (Game.succProbability (saltedThreshOPRFCDHGame (params n) (I n) (J n) (hIJ n) (g n)
          (q n) (T n) O ((A n).online σ)) : ℝ) ≤ (eps_cdh d n : ℝ)) :
    Negligible (fun n => Game.advantage
      (saltedThreshOPRFRealGame (params n) (I n) (g n) (q n) (A n))
      (saltedThreshOPRFIdealGame (params n) (I n) (g n) (q n) (A n))) := by
  let T_exp : ℕ → ℕ := fun n => (q n + 2) * T n + (q n + 2)
  let polySalt : ℕ → ℕ := fun n => (q n + 2) * T n + 1
  let polyG : ℕ → ℕ := fun n => (q n + 2) * T n * ((q n + 1) * (3 * T n) + 1)
  let polyC : ℕ → ℕ := fun n => (q n + 2) * T n * ((q n + 1) * (3 * T n))
  have hTexp : PolynomiallyBounded T_exp := ((hq.add (.const 2)).mul hT).add (hq.add (.const 2))
  have hpolySalt : PolynomiallyBounded polySalt := ((hq.add (.const 2)).mul hT).add (.const 1)
  have hpolyG : PolynomiallyBounded polyG := ((hq.add (.const 2)).mul hT).mul
    (((hq.add (.const 1)).mul ((PolynomiallyBounded.const 3).mul hT)).add (.const 1))
  have hpolyC : PolynomiallyBounded polyC := ((hq.add (.const 2)).mul hT).mul
    ((hq.add (.const 1)).mul ((PolynomiallyBounded.const 3).mul hT))
  let denom : ℕ → ℝ≥0 := fun n => (Fintype.card (Salt n) : ℝ≥0) / (polySalt n : ℝ≥0)
  have hSD : Negligible fun n => (S n : ℝ≥0) / denom n := by
    have heq : (fun n => (S n : ℝ≥0) / denom n) =
        fun n => (polySalt n : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) :=
      funext fun n => by
        dsimp only [denom]
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
    rw [heq]
    exact hSaltS.polynomiallyBounded_mul hpolySalt
  let ε : ℕ → ℕ → ℝ≥0 := fun d n =>
    (polyG n : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) + (polyC n : ℝ≥0) * eps_cdh d n
  have hε : ∀ d, Negligible (ε d) := fun d => by
    have h1 : Negligible fun n => (polyG n : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) := by
      have hle : ∀ᶠ n in Filter.atTop,
          (polyG n : ℝ≥0) / (Fintype.card (G n) : ℝ≥0) ≤ (polyG n : ℝ≥0) / (2 : ℝ≥0) ^ n := by
        filter_upwards [hG] with n hGn
        have hcast : (2 : ℝ≥0) ^ n ≤ (Fintype.card (G n) : ℝ≥0) := by exact_mod_cast hGn
        gcongr
      negligible eventually hle
    exact h1.add ((hCdhNeg d).polynomiallyBounded_mul hpolyC)
  refine negligible_of_airom_poly (S := S) (T_exp := T_exp) (denom := denom) (ε := ε) (c := 1)
    hTexp (fun n => by
      dsimp only [T_exp]
      omega) hSD hε
    (fun d => by
      filter_upwards [hCdhBound d] with n hCdhn hS0
      simpa [ε, polyG, polyC] using airom_saltedThreshOPRF_le_of_cdh_le_of_advice_eq_zero hS0
        (params n) (I n) (J n) (hIJ n) (hJ n) (g n) (hg n) (A n) (hA n) hCdhn)
    (fun d => by
      filter_upwards [hCdhBound d] with n hCdhn _
      set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n
      have hTpos : 0 < T_exp n := by
        dsimp only [T_exp]
        omega
      have hP : 1 ≤ P :=
        Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (by omega)) hTpos
      have hbd := airom_saltedThreshOPRF_le_of_cdh_le (P := P) (params n) (I n) (J n) (hIJ n)
        (hJ n) (g n) (hg n) (A n) (hA n) hP (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hCdhn
      have hden : (P : ℝ) / (denom n : ℝ) =
          ((polySalt n : ℝ) * (P : ℝ)) / (Fintype.card (Salt n) : ℝ) := by
        dsimp only [denom]
        push_cast
        rw [div_div_eq_mul_div, mul_comm]
      dsimp only
      rw [hden]
      simpa [T_exp, polySalt, polyG, polyC, ε, add_assoc] using hbd)

end Asymptotic

/-! ### Closed `T = 1` Concrete and Asymptotic Non-Vacuity Witnesses -/

private theorem bijective_smul_one_zmod (p : ℕ) [Fact p.Prime] :
    Function.Bijective fun k : ZMod p => k • (1 : ZMod p) := by
  simp [smul_eq_mul]

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos h
    _ = 1 := Real.log_exp 1

/-- Closed `T = 1` concrete `BF-ROM` witness on 2-out-of-3 `ZMod 257` (`I = J = {0}`, `P = 4`,
`q = 1`, `T = 1`, `Salt = BitString 10`, exercising the `1`-query adversary `constOutQueryOnline`,
proving `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let O : BitFixingOracle (SaltedThreshOPRFDomain (BitString 10) Unit (ZMod 257))
        (OPRFOReply (ZMod 257) Unit) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => ⟨0, ()⟩ }
    let B := constOutQueryOnline (G := ZMod 257) (Salt := BitString 10) (X := Unit) (Out := Unit)
      params I () (0 : ZMod 257)
    (Game.advantage (bfromGame O (saltedThreshOPRFRealExperiment params I (1 : ZMod 257) 1) B)
      (bfromGame O (saltedThreshOPRFIdealExperiment params I (1 : ZMod 257) 1) B) : ℝ) <
      1 / 4 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro params I O B
  have h := bfrom_saltedThreshOPRF_cdh_le (P := 4) (q := 1) (T := 1) params I I
    (Finset.Subset.refl I) rfl (1 : ZMod 257) (bijective_smul_one_zmod 257) O B
    (isQueryBounded_constOutQueryOnline params I () (0 : ZMod 257))
  rw [succProbability_saltedThreshOPRFCDHGame_constOut Nat.one_pos] at h
  have hSalt : Fintype.card (BitString 10) = 2 ^ 10 := by simp [BitString]
  have hZ : Fintype.card (ZMod 257) = 257 := ZMod.card 257
  refine h.trans_lt ?_
  rw [hSalt, hZ]
  norm_num

/-- Closed `T = 1` concrete `AI-ROM` witness on 2-out-of-3 `ZMod 2053` (`I = J = {0}`, `S = 4`,
`q = 1`, `T = 1`, `P = 1024 < 2053 = |G|`, `slack = 4`, `Salt = BitString 16`, exercising the
`1`-query adversary `constOutQueryOnline`, proving `< 1 / 4`). -/
private example :
    haveI : Fact (Nat.Prime 2053) := ⟨by norm_num⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 2053) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let A : SaltedThreshOPRFAdversary (ZMod 2053) (Fin 3) (ZMod 2053) (BitString 16) Unit Unit
        Unit params I 4 :=
      { preprocess := fun _ _ => false
        online := fun _ => constOutQueryOnline params I () (0 : ZMod 2053) }
    (Game.advantage (saltedThreshOPRFRealGame params I (1 : ZMod 2053) 1 A)
      (saltedThreshOPRFIdealGame params I (1 : ZMod 2053) 1 A) : ℝ) < 1 / 4 := by
  have : Fact (Nat.Prime 2053) := ⟨by norm_num⟩
  intro params I A
  have h := airom_saltedThreshOPRF_le_of_cdh_le (S := 4) (q := 1) (T := 1) (P := 1024)
    (slack := 4) (eps_cdh := 1 / (3 * 2053)) params I I (Finset.Subset.refl I) rfl (1 : ZMod 2053)
    (bijective_smul_one_zmod 2053) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constOutQueryOnline params I () (0 : ZMod 2053))
    (by norm_num) (by norm_num) fun O σ => by
      refine (succProbability_saltedThreshOPRFCDHGame_constOut Nat.one_pos params I I
        (Finset.Subset.refl I) (1 : ZMod 2053) O () (0 : ZMod 2053)).le.trans_eq ?_
      rw [ZMod.card 2053]
      norm_num
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hZ : Fintype.card (ZMod 2053) = 2053 := ZMod.card 2053
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  have hlog : Real.log 2 ≤ 1 := log_two_le_one
  refine h.trans_lt ?_
  rw [hSalt, hZ, h2pow]
  linarith

/-- Closed `T = 1` pure-ROM (`S = 0`) witness on 2-out-of-3 `ZMod 257` (`I = J = {0}`, `q = 1`,
`T = 1`, exercising `constOutQueryOnline`, proving `<= 27 / 257`). -/
private example :
    haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    let params := Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)
    let I : Finset (Fin 3) := {0}
    let A : SaltedThreshOPRFAdversary (ZMod 257) (Fin 3) (ZMod 257) (BitString 8) Unit Unit Unit
        params I 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ => constOutQueryOnline params I () (0 : ZMod 257) }
    (Game.advantage (saltedThreshOPRFRealGame params I (1 : ZMod 257) 1 A)
      (saltedThreshOPRFIdealGame params I (1 : ZMod 257) 1 A) : ℝ) ≤ 27 / 257 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  intro params I A
  have h := airom_saltedThreshOPRF_zero_advice_le_of_cdh_le (q := 1) (T := 1)
    (eps_cdh := 1 / (3 * 257)) params I I (Finset.Subset.refl I) rfl (1 : ZMod 257)
    (bijective_smul_one_zmod 257) A
    (AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constOutQueryOnline params I () (0 : ZMod 257)) <|
      (succProbability_saltedThreshOPRFCDHGame_constOut Nat.one_pos params I I
        (Finset.Subset.refl I) (1 : ZMod 257) _ () (0 : ZMod 257)).le.trans_eq (by
        rw [ZMod.card 257]
        norm_num)
  refine h.trans_eq ?_
  rw [ZMod.card 257]
  norm_num

/-- Closed `T = 1` asymptotic `Negligible` non-vacuity witness for
`negligible_airom_saltedThreshOPRF_of_cdh_le` on a 2-out-of-3 prime-order family `ZMod (p n)` with
`max 4 (2 ^ n) <= p n`, `Salt n = BitString n`, `S n = n`, `q n = n`, `T n = 1`, exercising the
`1`-query adversary `constOutQueryOnline`. -/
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
    let A (n : ℕ) : SaltedThreshOPRFAdversary (ZMod (p n)) (Fin 3) (ZMod (p n)) (BitString n) Unit
        Unit Unit (params n) I n :=
      { preprocess := fun _ _ => false
        online := fun _ => constOutQueryOnline (params n) I () (0 : ZMod (p n)) }
    Negligible (fun n => Game.advantage
      (saltedThreshOPRFRealGame (params n) I (1 : ZMod (p n)) n (A n))
      (saltedThreshOPRFIdealGame (params n) I (1 : ZMod (p n)) n (A n))) := by
  intro p params I A
  have (n : ℕ) : Fact (Nat.Prime (p n)) :=
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).2⟩
  have hpGe (n : ℕ) : 2 ^ n ≤ p n :=
    (le_max_right 4 (2 ^ n)).trans
      (Classical.choose_spec (Nat.exists_infinite_primes (max 4 (2 ^ n)))).1
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hCdh : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_saltedThreshOPRF_of_cdh_le
    (eps_cdh := fun _ n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) PolynomiallyBounded.id
    (PolynomiallyBounded.const 1) hSaltS
    (.of_forall fun n => (ZMod.card (p n)).symm ▸ hpGe n) (fun _ => hCdh) params
    (fun _ => I) (fun _ => I) (fun _ => Finset.Subset.refl I) (fun _ => rfl)
    (fun _ => (1 : ZMod _)) (fun n => bijective_smul_one_zmod (p n)) A
    (fun n => AIROMAdversary.isQueryBounded_of_forall fun _ =>
      isQueryBounded_constOutQueryOnline (params n) I () (0 : ZMod (p n)))
    (fun _ => .of_forall fun n O _ => by
      refine (succProbability_saltedThreshOPRFCDHGame_constOut Nat.one_pos (params n) I I
        (Finset.Subset.refl I) (1 : ZMod (p n)) O () (0 : ZMod (p n))).le.trans ?_
      rw [ZMod.card (p n)]
      have hge : (2 : ℝ) ^ n ≤ (p n : ℝ) := by exact_mod_cast hpGe n
      have hmul : (2 : ℝ) ^ n ≤ (((n + 2) * 1 : ℕ) : ℝ) * (p n : ℝ) := by
        have h1 : (1 : ℝ) ≤ (((n + 2) * 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ (n + 2) * 1)
        nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) n]
      exact one_div_le_one_div_of_le (pow_pos (two_pos : (0 : ℝ) < 2) n) hmul)

end Cslib.Crypto.AIROM.SaltedThresholdOPRF
