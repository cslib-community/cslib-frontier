/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedDVS.BFROM
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete, Pure-ROM, and Asymptotic `AI-ROM` Reduction Steps for Salted SDVS

This module lifts the concrete `(P, T)`-`BF-ROM` third-party EUF-CMA unforgeability and strong DVS
pseudorandomness reductions from `CslibFrontier.Crypto.Models.AIROM.SaltedDVS.BFROM` to
`(S, T)`-`AI-ROM` adversaries via `Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`,
`Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le`,
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le`, and `AIROM.PolyLift`.

Every concrete presampling bound with `/ (P : Real)` requires `hP : 1 <= P` and
`hslack : 0 < slack`; separate junk-free `S = 0` pure-ROM corollaries omit `P` and `slack` entirely.

These conditional `AI-ROM` and asymptotic theorems are reduction steps rather than standalone
computational CDH security theorems: `AIROMAdversary` is computationally unbounded (query-bounded
only, without an adversary efficiency class or reduction efficiency certificate), and each
conditional theorem assumes a uniform `(O, sigma)` bound (`hHit` / `hCdh`) directly on the
proof-built hitting or extraction experiment (`saltedDvsHitExperiment`,
`saltedDvsExtractCDHExperiment`, or `saltedDvsPrfHitExperiment`). Standalone computational CDH
security for salted SDVS in `AI-ROM` remains open (tracked in #25914). Moreover, for general
adaptive `T >= 1` (`q >= 1`) online adversaries, a non-trivial `hHit` / `hCdh` premise requires
`P < |G|` (when `P >= |G|` and `|Tag| >= qMod`, a bit-fixing oracle `O` can encode a discrete-log
table on an auxiliary salt).

## Main results

* `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_of_injective_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_two_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_two_of_injective_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_of_injective_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_le_two_of_injective_of_cdh_le`: concrete
  `(S, T)`-`AI-ROM` adaptive third-party EUF-CMA reduction steps.
* `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_zero_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsEuf_zero_le_cdh`: junk-free `S = 0` pure-ROM
  EUF-CMA corollaries.
* `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsPrf_le_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsPrf_le_of_injective_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.airom_saltedDvsPrf_zero_le`: concrete `(S, T)`-`AI-ROM`
  reduction steps and `S = 0` pure-ROM adaptive strong DVS pseudorandomness corollary.
* `Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsEuf_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsEuf_of_injective_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsEuf_of_injective_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsPrf_of_hit_le`,
  `Cslib.Crypto.AIROM.SaltedDVS.negligible_airom_saltedDvsPrf_of_injective_of_hit_le`: sharp
  `Filter.Eventually` asymptotic `Negligible` reduction steps.
-/

namespace Cslib.Crypto.AIROM.SaltedDVS

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `(S, T)`-`AI-ROM` EUF-CMA and Pure-ROM Corollaries -/

section ConcreteAIROM

variable {Salt G M Tag State : Type} {qMod : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod qMod) G] [NeZero qMod]
  [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag]

/-- Conditional reduction step (not a standalone security theorem): after `bfrom_saltedDvsEuf_le`,
lifts the `(P, T)`-`BF-ROM` EUF-CMA reduction through bit-fixing presampling (`1 <= P`,
`0 < slack`) assuming `hHit` directly on the proof-built hitting experiment
`saltedDvsHitExperiment` (no adversary efficiency class or reduction efficiency certificate).
Standalone computational CDH security in `AI-ROM` remains open (#25914); for general adaptive
`T >= 1` (`q >= 1`) online adversaries, `hHit` requires `P < |G|` (when `P >= |G|` and
`|Tag| >= qMod`, `O` can encode a discrete-log table on an auxiliary salt). -/
public theorem airom_saltedDvsEuf_le_of_hit_le [DecidableEq Tag] {S q T P : ℕ} (g : G)
    (A : SaltedDvsAdversary Salt G M Tag State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card Tag : ℝ) + ε) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedDvsEufExperiment qMod g q)
    (fun _ hB => isQueryBounded_saltedDvsEufExperiment g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedDvsEuf_le g O (A.online σ)).trans (add_le_add le_rfl (hHit O σ))

/-- Conditional reduction step (not a standalone security theorem): after
`bfrom_saltedDvsEuf_le_of_injective`, lifts the injective `(P, T)`-`BF-ROM` EUF-CMA reduction
through bit-fixing presampling (`1 <= P`, `0 < slack`) assuming `hHit` directly on the proof-built
`saltedDvsHitExperiment` (no adversary efficiency class or reduction efficiency certificate).
Standalone computational CDH security in `AI-ROM` remains open (#25914); for general adaptive
`T >= 1` (`q >= 1`) online adversaries, `hHit` requires `P < |G|`. -/
public theorem airom_saltedDvsEuf_le_of_injective_of_hit_le [DecidableEq Tag] {S q T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (A : SaltedDvsAdversary Salt G M Tag State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
            1 / (Fintype.card Tag : ℝ) + ε) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedDvsEufExperiment qMod g q)
    (fun _ hB => isQueryBounded_saltedDvsEufExperiment g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedDvsEuf_le_of_injective g hg O (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- Conditional reduction step (not a standalone security theorem): after `bfrom_saltedDvsEuf_le`
and `airom_to_bfrom_search_two_of_le`, proves the factor-2 `AI-ROM` EUF-CMA bound under
`((S : Real) + slack) * ((q + 1) * (T + 1)) <= P`, assuming `hHit` directly on the proof-built
`saltedDvsHitExperiment` (no adversary efficiency class or reduction efficiency certificate).
Standalone computational CDH security in `AI-ROM` remains open (#25914); for general adaptive
`T >= 1` (`q >= 1`) online adversaries, `hHit` requires `P < |G|`. -/
public theorem airom_saltedDvsEuf_le_two_of_hit_le [DecidableEq Tag] {S q T P : ℕ} (g : G)
    (A : SaltedDvsAdversary Salt G M Tag State S) (hA : A.IsQueryBounded T)
    {slack ε : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hHit : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card Tag : ℝ) + ε) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedDvsEufExperiment qMod g q)
    (fun _ hB => isQueryBounded_saltedDvsEufExperiment g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedDvsEuf_le g O (A.online σ)).trans (add_le_add le_rfl (hHit O σ))

/-- Conditional reduction step (not a standalone security theorem): after
`bfrom_saltedDvsEuf_le_of_injective` and `airom_to_bfrom_search_two_of_le`, proves the factor-2
injective `AI-ROM` EUF-CMA bound under `((S : Real) + slack) * ((q + 1) * (T + 1)) <= P`, assuming
`hHit` directly on the proof-built `saltedDvsHitExperiment` (no adversary efficiency class or
reduction efficiency certificate). Standalone computational CDH security in `AI-ROM` remains
open (#25914); for general adaptive `T >= 1` (`q >= 1`) online adversaries, `hHit` requires
`P < |G|`. -/
public theorem airom_saltedDvsEuf_le_two_of_injective_of_hit_le [DecidableEq Tag] {S q T P : ℕ}
    (g : G) (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (A : SaltedDvsAdversary Salt G M Tag State S) (hA : A.IsQueryBounded T)
    {slack ε : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hHit : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
            1 / (Fintype.card Tag : ℝ) + ε) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedDvsEufExperiment qMod g q)
    (fun _ hB => isQueryBounded_saltedDvsEufExperiment g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedDvsEuf_le_of_injective g hg O (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- Conditional reduction step (not a standalone security theorem): after
`airom_saltedDvsEuf_le_of_injective_of_hit_le` and `bfrom_saltedDvsHit_le_extractCDH`, assumes
`hCdh` directly on the proof-built query-extraction experiment `saltedDvsExtractCDHExperiment`
(no adversary efficiency class or reduction efficiency certificate). Standalone computational CDH
security in `AI-ROM` remains open (#25914); for general adaptive `T >= 1` (`q >= 1`) online
adversaries, `hCdh` requires `P < |G|` (at `P >= |G|` with `|Tag| >= qMod`, `O` can encode a
discrete-log table on an auxiliary salt). -/
public theorem airom_saltedDvsEuf_le_of_injective_of_cdh_le [DecidableEq Tag] {S q T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (A : SaltedDvsAdversary Salt G M Tag State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hCdh : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedDvsExtractCDHExperiment qMod g q T) (A.online σ)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
            1 / (Fintype.card Tag : ℝ) + (((q + 1) * T : ℕ) : ℝ) * ε) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedDvsEuf_le_of_injective_of_hit_le g hg A hA hP hslack fun O σ =>
    (bfrom_saltedDvsHit_le_extractCDH g O (A.online σ) (hA.online_bounded σ)).trans
      (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity))

/-- Conditional reduction step (not a standalone security theorem): after
`airom_saltedDvsEuf_le_two_of_injective_of_hit_le` and `bfrom_saltedDvsHit_le_extractCDH`, assumes
`hCdh` directly on the proof-built `saltedDvsExtractCDHExperiment` under
`((S : Real) + slack) * ((q + 1) * (T + 1)) <= P` (no adversary efficiency class or reduction
efficiency certificate). Standalone computational CDH security in `AI-ROM` remains open (#25914);
for general adaptive `T >= 1` (`q >= 1`) online adversaries, `hCdh` requires `P < |G|`. -/
public theorem airom_saltedDvsEuf_le_two_of_injective_of_cdh_le [DecidableEq Tag] {S q T P : ℕ}
    (g : G) (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (A : SaltedDvsAdversary Salt G M Tag State S) (hA : A.IsQueryBounded T)
    {slack ε : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hCdh : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      (Game.succProbability
        (bfromGame O (saltedDvsExtractCDHExperiment qMod g q T) (A.online σ)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) +
            1 / (Fintype.card Tag : ℝ) + (((q + 1) * T : ℕ) : ℝ) * ε) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedDvsEuf_le_two_of_injective_of_hit_le g hg A hA hslack hregime fun O σ =>
    (bfrom_saltedDvsHit_le_extractCDH g O (A.online σ) (hA.online_bounded σ)).trans
      (mul_le_mul_of_nonneg_left (hCdh O σ) (by positivity))

/-- **Pure-ROM (`S = 0`) Salted SDVS EUF-CMA Corollary (DH-slice hitting form).**
Junk-free specialization with no presampling budget `P` or failure `slack`. -/
public theorem airom_saltedDvsEuf_zero_le [DecidableEq Tag] {q : ℕ} (g : G)
    (A : SaltedDvsAdversary Salt G M Tag State 0) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      1 / (Fintype.card Tag : ℝ) +
        (Game.succProbability (saltedDvsHitGame qMod g q A) : ℝ) := by
  let v₀ : SaltedDVSDomain Salt G M → Tag := fun _ => Classical.choice ‹Nonempty Tag›
  rw [saltedDvsEufGame, saltedDvsHitGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedDvsEuf_le (P := 0) g ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)

/-- **Pure-ROM (`S = 0`) Salted SDVS EUF-CMA Corollary (CDH extraction form).**
Junk-free specialization with no presampling budget `P` or failure `slack`. -/
public theorem airom_saltedDvsEuf_zero_le_cdh [DecidableEq Tag] {q T : ℕ} (g : G)
    (A : SaltedDvsAdversary Salt G M Tag State 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      1 / (Fintype.card Tag : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) *
          (Game.succProbability (saltedDvsExtractCDHGame qMod g q T A) : ℝ) := by
  let v₀ : SaltedDVSDomain Salt G M → Tag := fun _ => Classical.choice ‹Nonempty Tag›
  rw [saltedDvsEufGame, saltedDvsExtractCDHGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedDvsEuf_le_cdh (P := 0) g ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)
      (hA.online_bounded Fin.elim0)

/-! ### Concrete `(S, T)`-`AI-ROM` Strong DVS Pseudorandomness Bounds -/

/-- Conditional reduction step (not a standalone security theorem): after `bfrom_saltedDvsPrf_le`,
lifts the `(P, T)`-`BF-ROM` strong DVS pseudorandomness reduction through bit-fixing presampling
(`1 <= P`, `0 < slack`) assuming `hHit` directly on the proof-built hitting experiment
`saltedDvsPrfHitExperiment` (no adversary efficiency class or reduction efficiency certificate).
Standalone computational CDH security in `AI-ROM` remains open (#25914); for general adaptive
`T >= 1` (`q >= 1`) online adversaries, `hHit` requires `P < |G|` (at `P >= |G|` with
`|Tag| >= qMod`, `O` can encode a discrete-log table on an auxiliary salt). -/
public theorem airom_saltedDvsPrf_le_of_hit_le {S q T P : ℕ} (g : G)
    (A : SaltedDvsPrfAdversary Salt G M Tag State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment qMod g q) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedDvsPrfRealGame qMod g q A)
      (saltedDvsPrfIdealGame qMod g q A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedDvsPrfRealExperiment qMod g q)
    (saltedDvsPrfIdealExperiment qMod g q)
    (fun _ hB => isQueryBounded_saltedDvsPrfRealExperiment g hB)
    (fun _ hB => (isQueryBounded_saltedDvsPrfIdealExperiment g hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedDvsPrf_le g O (A.online σ)).trans (add_le_add le_rfl (hHit O σ))

/-- Conditional reduction step (not a standalone security theorem): after
`bfrom_saltedDvsPrf_le_of_injective`, lifts the injective `(P, T)`-`BF-ROM` strong DVS
pseudorandomness reduction through bit-fixing presampling (`1 <= P`, `0 < slack`) assuming `hHit`
directly on the proof-built `saltedDvsPrfHitExperiment` (no adversary efficiency class or reduction
efficiency certificate). Standalone computational CDH security in `AI-ROM` remains open (#25914);
for general adaptive `T >= 1` (`q >= 1`) online adversaries, `hHit` requires `P < |G|`. -/
public theorem airom_saltedDvsPrf_le_of_injective_of_hit_le {S q T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod qMod => k • g))
    (A : SaltedDvsPrfAdversary Salt G M Tag State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      (Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment qMod g q) (A.online σ)) : ℝ) ≤
        ε) :
    (Game.advantage (saltedDvsPrfRealGame qMod g q A)
      (saltedDvsPrfIdealGame qMod g q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (qMod : ℝ) ^ 2) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * T + q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedDvsPrfRealExperiment qMod g q)
    (saltedDvsPrfIdealExperiment qMod g q)
    (fun _ hB => isQueryBounded_saltedDvsPrfRealExperiment g hB)
    (fun _ hB => (isQueryBounded_saltedDvsPrfIdealExperiment g hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedDvsPrf_le_of_injective g hg O (A.online σ)).trans
        (add_le_add le_rfl (hHit O σ))

/-- **Pure-ROM (`S = 0`) Salted SDVS Adaptive Strong Pseudorandomness Corollary.**
Junk-free specialization with no presampling budget `P` or failure `slack`. -/
public theorem airom_saltedDvsPrf_zero_le {q : ℕ} (g : G)
    (A : SaltedDvsPrfAdversary Salt G M Tag State 0) :
    (Game.advantage (saltedDvsPrfRealGame qMod g q A)
      (saltedDvsPrfIdealGame qMod g q A) : ℝ) ≤
      (Game.succProbability (saltedDvsPrfHitGame qMod g q A) : ℝ) := by
  let v₀ : SaltedDVSDomain Salt G M → Tag := fun _ => Classical.choice ‹Nonempty Tag›
  rw [saltedDvsPrfRealGame, saltedDvsPrfIdealGame, saltedDvsPrfHitGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedDvsPrf_le (P := 0) g ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)

end ConcreteAIROM

/-! ### Sharp `Filter.Eventually` Asymptotic `Negligible` Lifts -/

section Asymptotic

private theorem euf_zero_advice_le {Salt G M Tag State : Type} {qMod S q P : ℕ} {ε : ℝ≥0}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod qMod) G] [NeZero qMod]
    [Fintype M] [DecidableEq M] [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
    (g : G) (A : SaltedDvsAdversary Salt G M Tag State S)
    (hHit : ∀ (O : BitFixingOracle (SaltedDVSDomain Salt G M) Tag P) (σ : BitString S),
      Game.succProbability (bfromGame O (saltedDvsHitExperiment qMod g q) (A.online σ)) ≤ ε)
    (hS : S = 0) :
    (Game.succProbability (saltedDvsEufGame qMod g q A) : ℝ) ≤
      (((1 : ℝ≥0) / (Fintype.card Tag : ℝ≥0) : ℝ≥0) : ℝ) + (ε : ℝ) := by
  subst hS
  let v₀ : SaltedDVSDomain Salt G M → Tag := fun _ => Classical.arbitrary Tag
  have hbf := bfrom_saltedDvsEuf_le (qMod := qMod) (q := q) (P := 0) g ⟨∅, le_rfl, v₀⟩
    (A.online fun _ => false)
  have hh := hHit ⟨∅, Nat.zero_le P, v₀⟩ (fun _ => false)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0) _ A v₀ (fun _ => false)] at hbf
  rw [← airomGame_zero_advice_eq_bfromGame (P := P) _ A v₀ (fun _ => false)] at hh
  simp only [Nat.cast_zero, zero_div, zero_add, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_natCast] at hbf ⊢
  exact hbf.trans (add_le_add le_rfl (NNReal.coe_le_coe.mpr hh))

private theorem negligible_of_airom_euf_split {S T_exp : ℕ → ℕ} {denom tagInv ε : ℕ → ℝ≥0}
    {g : ℕ → Game} (hT : PolynomiallyBounded T_exp)
    (hSD : Negligible fun n => (S n : ℝ≥0) / denom n) (hTag : Negligible tagInv)
    (hε : Negligible ε)
    (hzero : ∀ᶠ n in Filter.atTop, S n = 0 →
      (Game.succProbability (g n) : ℝ) ≤ (tagInv n : ℝ) + (ε n : ℝ))
    (hpos : ∀ᶠ n in Filter.atTop, 1 ≤ S n →
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * T_exp n : ℕ) : ℝ) / (denom n : ℝ) +
          (tagInv n : ℝ) + (ε n : ℝ)) + (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible fun n => Game.succProbability (g n) := by
  let poly : ℕ → ℕ := fun n => 2 * ((n + 2) * T_exp n)
  have hpoly : PolynomiallyBounded poly := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        (poly n : ℝ) * ((S n : ℝ) / (denom n : ℝ)) +
          2 * (tagInv n : ℝ) + 2 * (ε n : ℝ) + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hzero, hpos] with n hz hp
    by_cases hS : S n = 0
    · have h0 := hz hS
      have hnn1 : 0 ≤ (poly n : ℝ) * ((S n : ℝ) / (denom n : ℝ)) := by positivity
      have hnn2 : 0 ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
      linarith [NNReal.coe_nonneg (tagInv n), NNReal.coe_nonneg (ε n)]
    · have h1 := hp (Nat.one_le_iff_ne_zero.mpr hS)
      have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hS
      have hnum : (((S n + (n + 1)) * T_exp n : ℕ) : ℝ) ≤
          (((n + 2) * T_exp n : ℕ) : ℝ) * (S n : ℝ) := by
        push_cast
        have hsn : (S n : ℝ) + ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (T_exp n)]
      have hdiv : (((S n + (n + 1)) * T_exp n : ℕ) : ℝ) / (denom n : ℝ) ≤
          (((n + 2) * T_exp n : ℕ) : ℝ) * ((S n : ℝ) / (denom n : ℝ)) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hnum (NNReal.coe_nonneg _)
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h1
      have hpoly_eq : (poly n : ℝ) = 2 * (((n + 2) * T_exp n : ℕ) : ℝ) := by
        simp only [poly, Nat.cast_mul, Nat.cast_ofNat]
      rw [hpoly_eq]
      linarith
  negligible eventually hle

variable {Salt G M Tag State : ℕ → Type} {qMod S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Module (ZMod (qMod n)) (G n)] [∀ n, NeZero (qMod n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]

/-- Conditional reduction step (not a standalone security theorem): after
`airom_saltedDvsEuf_le_two_of_hit_le`, deduces negligible EUF-CMA forgery probability from
`PolynomiallyBounded q`, `PolynomiallyBounded T`, `Negligible (S n / |Salt n|)`,
`Negligible (1 / |Tag n|)`, `Negligible eps`, eventually `(A n).IsQueryBounded (T n)`, and
eventually `BF-ROM` hitting probability `<= eps n` assumed directly on the proof-built
`saltedDvsHitExperiment` at `P n = (S n + n + 1) * ((q n + 1) * (T n + 1))` (no adversary
efficiency class or reduction efficiency certificate). Standalone computational CDH security in
`AI-ROM` remains open (#25914); for general adaptive `T n >= 1` (`q n >= 1`) online adversaries,
`hHit` requires `P n < |G n|`. -/
public theorem negligible_airom_saltedDvsEuf_of_hit_le [∀ n, DecidableEq (Tag n)]
    (g : ∀ n, G n) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hTag : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Tag n) : ℝ≥0))
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedDvsAdversary (Salt n) (G n) (M n) (Tag n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedDVSDomain (Salt n) (G n) (M n)) (Tag n)
          ((S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedDvsHitExperiment (qMod n) (g n) (q n))
          ((A n).online σ)) ≤ ε n) :
    Negligible fun n => Game.succProbability (saltedDvsEufGame (qMod n) (g n) (q n) (A n)) := by
  refine negligible_of_airom_euf_split (T_exp := fun n => (q n + 1) * (T n + 1))
    (by fun_prop) hSalt hTag hε ?_ ?_
  · filter_upwards [hHit] with n hHitn hS0
    exact euf_zero_advice_le (g n) (A n) hHitn hS0
  · filter_upwards [hA, hHit] with n hAn hHitn _
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using
      airom_saltedDvsEuf_le_two_of_hit_le (g n) (A n) hAn (slack := ((n + 1 : ℕ) : ℝ))
        (by positivity) (by norm_cast) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- Conditional reduction step (not a standalone security theorem): after
`airom_saltedDvsEuf_le_two_of_injective_of_hit_le`, deduces negligible EUF-CMA forgery probability
from eventually injective `k -> k smul g n`, `PolynomiallyBounded q`, `PolynomiallyBounded T`,
`Negligible (S n / (|Salt n| * qMod n ^ 2))`, `Negligible (1 / |Tag n|)`, `Negligible eps`,
eventually `(A n).IsQueryBounded (T n)`, and eventually `BF-ROM` hitting probability `<= eps n`
assumed directly on the proof-built `saltedDvsHitExperiment` at
`P n = (S n + n + 1) * ((q n + 1) * (T n + 1))` (no adversary efficiency class or reduction
efficiency certificate). Standalone computational CDH security in `AI-ROM` remains open (#25914);
for general adaptive `T n >= 1` (`q n >= 1`) online adversaries, `hHit` requires `P n < |G n|`. -/
public theorem negligible_airom_saltedDvsEuf_of_injective_of_hit_le [∀ n, DecidableEq (Tag n)]
    (g : ∀ n, G n)
    (hinj : ∀ᶠ n in Filter.atTop, Function.Injective (fun k : ZMod (qMod n) => k • g n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltQ : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (qMod n : ℝ≥0) ^ 2))
    (hTag : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Tag n) : ℝ≥0))
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedDvsAdversary (Salt n) (G n) (M n) (Tag n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedDVSDomain (Salt n) (G n) (M n)) (Tag n)
          ((S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedDvsHitExperiment (qMod n) (g n) (q n))
          ((A n).online σ)) ≤ ε n) :
    Negligible fun n => Game.succProbability (saltedDvsEufGame (qMod n) (g n) (q n) (A n)) := by
  refine negligible_of_airom_euf_split (T_exp := fun n => (q n + 1) * (T n + 1))
    (by fun_prop) hSaltQ hTag hε ?_ ?_
  · filter_upwards [hHit] with n hHitn hS0
    exact euf_zero_advice_le (g n) (A n) hHitn hS0
  · filter_upwards [hinj, hA, hHit] with n hinjn hAn hHitn _
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_natCast] using
      airom_saltedDvsEuf_le_two_of_injective_of_hit_le (g n) hinjn (A n) hAn
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (by norm_cast)
        fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)

/-- Conditional reduction step (not a standalone security theorem): after
`negligible_airom_saltedDvsEuf_of_injective_of_hit_le` and `bfrom_saltedDvsHit_le_extractCDH`,
assumes `hCdh` directly on the proof-built `saltedDvsExtractCDHExperiment` at
`P n = (S n + n + 1) * ((q n + 1) * (T n + 1))` (no adversary efficiency class or reduction
efficiency certificate). Standalone computational CDH security in `AI-ROM` remains open (#25914);
for general adaptive `T n >= 1` (`q n >= 1`) online adversaries, `hCdh` requires `P n < |G n|`. -/
public theorem negligible_airom_saltedDvsEuf_of_injective_of_cdh_le [∀ n, DecidableEq (Tag n)]
    (g : ∀ n, G n)
    (hinj : ∀ᶠ n in Filter.atTop, Function.Injective (fun k : ZMod (qMod n) => k • g n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltQ : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (qMod n : ℝ≥0) ^ 2))
    (hTag : Negligible fun n => (1 : ℝ≥0) / (Fintype.card (Tag n) : ℝ≥0))
    {ε : ℕ → ℝ≥0} (hε : Negligible ε)
    (A : ∀ n, SaltedDvsAdversary (Salt n) (G n) (M n) (Tag n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hCdh : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedDVSDomain (Salt n) (G n) (M n)) (Tag n)
          ((S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O
          (saltedDvsExtractCDHExperiment (qMod n) (g n) (q n) (T n)) ((A n).online σ)) ≤ ε n) :
    Negligible fun n => Game.succProbability (saltedDvsEufGame (qMod n) (g n) (q n) (A n)) := by
  have hqT : PolynomiallyBounded (fun n => (q n + 1) * T n) := by fun_prop
  refine negligible_airom_saltedDvsEuf_of_injective_of_hit_le g hinj hq hT hSaltQ hTag
    (ε := fun n => (((q n + 1) * T n : ℕ) : ℝ≥0) * ε n) (hε.polynomiallyBounded_mul hqT) A hA ?_
  filter_upwards [hA, hCdh] with n hAn hCdhn O σ
  refine NNReal.coe_le_coe.mp ?_
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
    (bfrom_saltedDvsHit_le_extractCDH (g n) O ((A n).online σ) (hAn.online_bounded σ)).trans
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hCdhn O σ)) (by positivity))

/-- Conditional reduction step (not a standalone security theorem): after
`airom_saltedDvsPrf_le_of_hit_le` and `Cslib.Crypto.AIROM.negligible_of_airom_poly`, assumes `hHit`
directly on the proof-built `saltedDvsPrfHitExperiment` along
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1))` (no adversary efficiency
class or reduction efficiency certificate). Standalone computational CDH security in `AI-ROM`
remains open (#25914); for general adaptive `T n >= 1` (`q n >= 1`) online adversaries, `hHit`
requires `P_d(n) < |G n|`. -/
public theorem negligible_airom_saltedDvsPrf_of_hit_le
    (g : ∀ n, G n) (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedDvsPrfAdversary (Salt n) (G n) (M n) (Tag n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedDVSDomain (Salt n) (G n) (M n)) (Tag n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment (qMod n) (g n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedDvsPrfRealGame (qMod n) (g n) (q n) (A n))
        (saltedDvsPrfIdealGame (qMod n) (g n) (q n) (A n)) := by
  refine negligible_of_airom_poly (T_exp := fun n => (q n + 1) * (T n + 1)) (c := 1)
    (by fun_prop) (fun _ => by positivity) hSalt hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn
    exact advantage_airomGame_le_of_advice_eq_zero (fun O B => by
      simpa using bfrom_saltedDvsPrf_le (g n) O B) (A n) hHitn
  · filter_upwards [hA, hHit d] with n hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1)) :=
      Nat.succ_le_of_lt (by positivity)
    have hqle : (((q n + 1) * T n + q n : ℕ) : ℝ) ≤ (((q n + 1) * (T n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show (q n + 1) * T n + q n ≤ (q n + 1) * (T n + 1) by nlinarith)
    have hb := airom_saltedDvsPrf_le_of_hit_le (g n) (A n) hAn hP (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmono : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (((q n + 1) * T n + q n : ℕ) : ℝ) /
        (((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (((q n + 1) * (T n + 1) : ℕ) : ℝ) /
        (((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) := by gcongr
    simp only [NNReal.coe_one, one_mul, NNReal.coe_natCast]
    linarith

/-- Conditional reduction step (not a standalone security theorem): after
`airom_saltedDvsPrf_le_of_injective_of_hit_le` and `Cslib.Crypto.AIROM.negligible_of_airom_poly`,
assumes `hHit` directly on the proof-built `saltedDvsPrfHitExperiment` along
`P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1))` (no adversary efficiency
class or reduction efficiency certificate). Standalone computational CDH security in `AI-ROM`
remains open (#25914); for general adaptive `T n >= 1` (`q n >= 1`) online adversaries, `hHit`
requires `P_d(n) < |G n|`. -/
public theorem negligible_airom_saltedDvsPrf_of_injective_of_hit_le
    (g : ∀ n, G n)
    (hinj : ∀ᶠ n in Filter.atTop, Function.Injective (fun k : ZMod (qMod n) => k • g n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltQ : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (qMod n : ℝ≥0) ^ 2))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, SaltedDvsPrfAdversary (Salt n) (G n) (M n) (Tag n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedDVSDomain (Salt n) (G n) (M n)) (Tag n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        Game.succProbability (bfromGame O (saltedDvsPrfHitExperiment (qMod n) (g n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (saltedDvsPrfRealGame (qMod n) (g n) (q n) (A n))
        (saltedDvsPrfIdealGame (qMod n) (g n) (q n) (A n)) := by
  refine negligible_of_airom_poly (T_exp := fun n => (q n + 1) * (T n + 1)) (c := 1)
    (by fun_prop) (fun _ => by positivity) hSaltQ hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hHit d] with n hHitn
    exact advantage_airomGame_le_of_advice_eq_zero (fun O B => by
      simpa using bfrom_saltedDvsPrf_le (g n) O B) (A n) hHitn
  · filter_upwards [hinj, hA, hHit d] with n hinjn hAn hHitn _
    have hP : 1 ≤ (n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1)) :=
      Nat.succ_le_of_lt (by positivity)
    have hqle : (((q n + 1) * T n + q n : ℕ) : ℝ) ≤ (((q n + 1) * (T n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show (q n + 1) * T n + q n ≤ (q n + 1) * (T n + 1) by nlinarith)
    have hb := airom_saltedDvsPrf_le_of_injective_of_hit_le (g n) hinjn (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHitn O σ)
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hmono : 2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (((q n + 1) * T n + q n : ℕ) : ℝ) /
        (((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) ≤
        2 * Real.log 2 * ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) *
        (((q n + 1) * (T n + 1) : ℕ) : ℝ) /
        (((n + 1) ^ (d + 1) * (S n + n + 1) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ) := by gcongr
    simp only [NNReal.coe_one, one_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
    linarith

end Asymptotic

end Cslib.Crypto.AIROM.SaltedDVS
