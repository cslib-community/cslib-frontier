/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.HitOWF
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.QueryBounds
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Bounds for Salted Key-Insulated PKE

This module lifts the concrete `(P, T)`-`BF-ROM` bounds of
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.{BFROM,HitOWF}` to `(S, T)`-`AI-ROM`
adversaries via `airom_to_bfrom_distinguish_of_le`, proving:

* General `(P, slack)` bounds (`airom_kiRealIdeal_le`, `airom_kiRealUniform_le`, `airom_kiLR_le`,
  `airom_kiRealIdeal_le_owf`, `airom_kiLR_le_owf`) with total experiment query count
  `T_exp = |Period| + q + 1 + (q + 2) * T`.
* Balanced square-root `T = 0` bound `airom_kiRealIdeal_zero_sqrt_le` at a single optimized
  presampling budget `P*` via `airom_sqrt_of_exp_le`, and unconditional `T = 0` `(P, slack)` bounds
  `airom_kiRealIdeal_zero_le` and `airom_kiLR_zero_le`.
* Junk-free `S = 0` pure-ROM corollaries (no `P`, no `slack`, via
  `airomGame_zero_advice_eq_bfromGame`).
* Sharp `Filter.Eventually` `Negligible` lifts via `PolyLift.negligible_of_airom_poly` over the
  polynomially bounded budget family `P_d(n) := (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n`.

**Scope disclosure (#25914):** For `T = 0`, the bounds (`airom_kiRealIdeal_zero_le`,
`airom_kiLR_zero_le`, `airom_kiRealIdeal_zero_sqrt_le`, and the `T = 0` specialization of the
`S = 0` corollaries) are completely unconditional. For `T >= 1`, the hitting and single-period OWF
bounds quantify hypotheses (`hHit` / `hOWF`) directly over a `BitFixingOracle` and computationally
unbounded `AIROMAdversary` without an adversary efficiency class or reduction efficiency
certificate; standalone computational OWF security of salted key-insulated PKE remains open.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

private theorem div_mul_add_le_div_half_min {a b c p : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 ≤ p) : p / (a * b) + p / (a * c) ≤ p / (a * min b c / 2) := by
  have hm : 0 < min b c := lt_min hb hc
  have h1 : p / (a * b) ≤ p / (a * min b c) :=
    div_le_div_of_nonneg_left hp (mul_pos ha hm) (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
  have h2 : p / (a * c) ≤ p / (a * min b c) :=
    div_le_div_of_nonneg_left hp (mul_pos ha hm)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
  calc p / (a * b) + p / (a * c) ≤ p / (a * min b c) + p / (a * min b c) := add_le_add h1 h2
    _ = p / (a * min b c / 2) := by ring

/-! ### Concrete `(S, T)`-`AI-ROM`, Balanced Square-Root, and Pure-ROM (`S = 0`) Bounds -/

section ConcreteAIROM

variable {Salt K Period PKt R C State : Type} {kLen mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype Period] [DecidableEq Period]
  [Fintype PKt] [DecidableEq PKt]
  [Fintype R] [Nonempty R] [DecidableEq R]

/-- **AI-ROM Real-vs-Ideal Bound** (general `(P, slack)`; for `T >= 1` see #25914 scope note). -/
public theorem airom_kiRealIdeal_le {S q T P : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen) kLen mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (kiRealGame derivePK f hm q A) (kiIdealGame derivePK f q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) *
          ((Fintype.card Period + q + 1 + (q + 2) * T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (kiRealExp derivePK f hm q) (kiIdealExp derivePK f q)
    (fun _ hB => isQueryBounded_kiRealExp derivePK f hm q hB)
    (fun _ hB => (isQueryBounded_kiIdealExp derivePK f q hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_kiRealIdeal_le O derivePK f hm q (hA.online_bounded σ)).trans
        (add_le_add_right (hHit O σ) _)

/-- **AI-ROM IND$-CPA Bound** (real vs. uniform ciphertext) for bijective `f (derivePK s)`
(for `T >= 1` see #25914 scope note). -/
public theorem airom_kiRealUniform_le [Fintype C] [Nonempty C] {S q T P : ℕ}
    (derivePK : BitString kLen → PKt) {f : PKt → R → C}
    (hbij : ∀ s : BitString kLen, Function.Bijective (f (derivePK s))) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen) kLen mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (kiRealGame derivePK f hm q A) (kiUniformGame derivePK q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + ε +
        2 * Real.log 2 * ((S : ℝ) + slack) *
          ((Fintype.card Period + q + 1 + (q + 2) * T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (kiRealExp derivePK f hm q) (kiUniformExp derivePK q)
    (fun _ hB => isQueryBounded_kiRealExp derivePK f hm q hB)
    (fun _ hB => (isQueryBounded_kiUniformExp derivePK q hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_kiRealUniform_le O derivePK hbij hm q (hA.online_bounded σ)).trans
        (add_le_add_right (hHit O σ) _)

/-- **AI-ROM Adaptive Left-vs-Right IND-CPA Bound** (for `T >= 1` see #25914 scope note). -/
public theorem airom_kiLR_le {S q T P : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hHit : ∀ (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (kiSeedHitExp derivePK f q) (A.online σ)) : ℝ) ≤ ε) :
    (Game.advantage (kiLRGame derivePK f hm false q A) (kiLRGame derivePK f hm true q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * ((((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) + 2 * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) *
          ((Fintype.card Period + q + 1 + (q + 2) * T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (kiLRExp derivePK f hm false q) (kiLRExp derivePK f hm true q)
    (fun _ hB => isQueryBounded_kiLRExp derivePK f hm false q hB)
    (fun _ hB => isQueryBounded_kiLRExp derivePK f hm true q hB)
    A hA hP hslack fun O σ =>
      (bfrom_kiLR_le O derivePK f hm q (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hHit O σ) zero_le_two) _)

/-- **AI-ROM Real-vs-Ideal Single-Period OWF Bound** (conditioned directly on the trapdoor-free
`kiSinglePeriodOWFExp` in `BF-ROM`; see #25914 scope note). -/
public theorem airom_kiRealIdeal_le_owf [Nonempty Period] [DecidableEq C] {S q T P : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen) kLen mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_owf : ℝ} (hslack : 0 < slack)
    (hOWF : ∀ (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (kiSinglePeriodOWFExp derivePK f q) (A.online σ)) : ℝ) ≤
        eps_owf) :
    (Game.advantage (kiRealGame derivePK f hm q A) (kiIdealGame derivePK f q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card R : ℝ) +
        (Fintype.card Period : ℝ) * eps_owf +
        2 * Real.log 2 * ((S : ℝ) + slack) *
          ((Fintype.card Period + q + 1 + (q + 2) * T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (kiRealExp derivePK f hm q) (kiIdealExp derivePK f q)
    (fun _ hB => isQueryBounded_kiRealExp derivePK f hm q hB)
    (fun _ hB => (isQueryBounded_kiIdealExp derivePK f q hB).mono (by omega))
    A hA hP hslack fun O σ =>
      (bfrom_kiRealIdeal_le_owf O derivePK f hm q (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hOWF O σ) (Nat.cast_nonneg _)) _)

/-- **AI-ROM Left-vs-Right Single-Period OWF Bound** (see #25914 scope note). -/
public theorem airom_kiLR_le_owf [Nonempty Period] [DecidableEq C] {S q T P : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack eps_owf : ℝ} (hslack : 0 < slack)
    (hOWF : ∀ (O : BitFixingOracle (KIDomain Salt K Period PKt R) (BitString kLen) P)
      (σ : BitString S),
      (Game.succProbability (bfromGame O (kiSinglePeriodOWFExp derivePK f q) (A.online σ)) : ℝ) ≤
        eps_owf) :
    (Game.advantage (kiLRGame derivePK f hm false q A) (kiLRGame derivePK f hm true q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * ((((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) +
        2 * ((((q + 1) * T : ℕ) : ℝ) / (Fintype.card R : ℝ)) +
        2 * (Fintype.card Period : ℝ) * eps_owf +
        2 * Real.log 2 * ((S : ℝ) + slack) *
          ((Fintype.card Period + q + 1 + (q + 2) * T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (kiLRExp derivePK f hm false q) (kiLRExp derivePK f hm true q)
    (fun _ hB => isQueryBounded_kiLRExp derivePK f hm false q hB)
    (fun _ hB => isQueryBounded_kiLRExp derivePK f hm true q hB)
    A hA hP hslack fun O σ =>
      (bfrom_kiLR_le_owf O derivePK f hm q (hA.online_bounded σ)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left (hOWF O σ) (by positivity)) _)

/-- **Unconditional Zero-Query `AI-ROM` Real-vs-Ideal Bound.** At `T = 0`, no hitting or OWF
assumption is needed. -/
public theorem airom_kiRealIdeal_zero_le {S q P : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen) kLen mLen S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (kiRealGame derivePK f hm q A) (kiIdealGame derivePK f q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) *
          ((Fintype.card Period + q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  simpa using airom_kiRealIdeal_le (T := 0) (ε := 0) derivePK f hm A hA hP hslack fun O σ => by
    rw [succProbability_kiSeedHit_eq_zero_of_zero_queries O derivePK f q (hA.online_bounded σ)]
    simp

/-- **Unconditional Zero-Query `AI-ROM` Left-vs-Right IND-CPA Bound.** -/
public theorem airom_kiLR_zero_le {S q P : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen S)
    (hA : A.IsQueryBounded 0) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (kiLRGame derivePK f hm false q A) (kiLRGame derivePK f hm true q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card R : ℝ)) +
        2 * Real.log 2 * ((S : ℝ) + slack) *
          ((Fintype.card Period + q + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  simpa using airom_kiLR_le (T := 0) (ε := 0) derivePK f hm A hA hP hslack fun O σ => by
    rw [succProbability_kiSeedHit_eq_zero_of_zero_queries O derivePK f q (hA.online_bounded σ)]
    simp

/-- **Balanced Square-Root `AI-ROM` Real-vs-Ideal Bound** (eliminating `P` via
`airom_sqrt_of_exp_le`, valid unconditionally at `T = 0`). -/
public theorem airom_kiRealIdeal_zero_sqrt_le {S q : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen) kLen mLen S)
    (hA : A.IsQueryBounded 0) {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := (Fintype.card Salt : ℝ) *
      min (Fintype.card K : ℝ) (Fintype.card R : ℝ) / 2
    let num : ℝ := ((S : ℝ) + slack) * ((Fintype.card Period + q + 1 : ℕ) : ℝ)
    (Game.advantage (kiRealGame derivePK f hm q A) (kiIdealGame derivePK f q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (num / SK) + 1 / SK + (2 : ℝ) ^ (-slack) := by
  have hS : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  intro SK num
  have hSK : 0 < SK := by
    dsimp [SK]
    positivity
  have hnum : 0 ≤ num := by
    dsimp [num]
    positivity
  simpa only [add_zero] using airom_sqrt_of_exp_le (rest := 0) (slack := slack) hSK hnum
    fun P hP => by
      have hdiv := div_mul_add_le_div_half_min hS hK hR (Nat.cast_nonneg P)
      have hraw := airom_to_bfrom_distinguish_exp_of_le (kiRealExp derivePK f hm q)
        (kiIdealExp derivePK f q)
        (fun _ hB => isQueryBounded_kiRealExp derivePK f hm q hB)
        (fun _ hB => (isQueryBounded_kiIdealExp derivePK f q hB).mono (by omega))
        A hA hP hslack fun O σ => bfrom_kiRealIdeal_zero_le O derivePK f hm q (hA.online_bounded σ)
      have harg : Real.log 2 * ((S : ℝ) + slack) *
          ((Fintype.card Period + q + 1 + (q + 2) * 0 : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * num / (P : ℝ) := by
        dsimp [num]
        ring
      rw [harg] at hraw
      dsimp only [kiRealGame, kiIdealGame, SK] at hraw ⊢
      linarith

/-- **Junk-free `S = 0` Pure-ROM Real-vs-Ideal Corollary** (no `P`, no `slack`; for `T >= 1` see
#25914 scope note). -/
public theorem airom_kiRealIdeal_zero_advice_le {q T : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen) kLen mLen 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hHit : (Game.succProbability (bfromGame
      ⟨∅, Nat.zero_le 0, fun _ _ => false⟩ (kiSeedHitExp derivePK f q) (A.online Fin.elim0)) :
        ℝ) ≤ ε) :
    (Game.advantage (kiRealGame derivePK f hm q A) (kiIdealGame derivePK f q A) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + ε := by
  rw [kiRealGame, kiIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0]
  have h := bfrom_kiRealIdeal_le (P := 0) ⟨∅, le_rfl, fun _ _ => false⟩ derivePK f hm q
    (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  linarith

/-- **Junk-free `S = 0` Pure-ROM IND$-CPA Corollary** for bijective `f (derivePK s)` (for `T >= 1`
see #25914 scope note). -/
public theorem airom_kiRealUniform_zero_advice_le [Fintype C] [Nonempty C] {q T : ℕ}
    (derivePK : BitString kLen → PKt) {f : PKt → R → C}
    (hbij : ∀ s : BitString kLen, Function.Bijective (f (derivePK s))) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen) kLen mLen 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hHit : (Game.succProbability (bfromGame
      ⟨∅, Nat.zero_le 0, fun _ _ => false⟩ (kiSeedHitExp derivePK f q) (A.online Fin.elim0)) :
        ℝ) ≤ ε) :
    (Game.advantage (kiRealGame derivePK f hm q A) (kiUniformGame derivePK q A) : ℝ) ≤
      (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + ε := by
  rw [kiRealGame, kiUniformGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0]
  have h := bfrom_kiRealUniform_le (P := 0) ⟨∅, le_rfl, fun _ _ => false⟩ derivePK hbij hm q
    (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  linarith

/-- **Junk-free `S = 0` Pure-ROM Left-vs-Right Corollary** (no `P`, no `slack`; for `T >= 1` see
#25914 scope note). -/
public theorem airom_kiLR_zero_advice_le {q T : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hHit : (Game.succProbability (bfromGame
      ⟨∅, Nat.zero_le 0, fun _ _ => false⟩ (kiSeedHitExp derivePK f q) (A.online Fin.elim0)) :
        ℝ) ≤ ε) :
    (Game.advantage (kiLRGame derivePK f hm false q A) (kiLRGame derivePK f hm true q A) : ℝ) ≤
      2 * ((((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ)) + 2 * ε := by
  rw [kiLRGame, kiLRGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ _ => false) Fin.elim0]
  have h := bfrom_kiLR_le (P := 0) ⟨∅, le_rfl, fun _ _ => false⟩ derivePK f hm q
    (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  linarith

end ConcreteAIROM

/-! ### Sharp Asymptotic `Filter.Eventually` `Negligible` Lifts -/

private theorem negligible_s_div_half_min {Salt K R : ℕ → Type} {S : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (K n)] [∀ n, Fintype (R n)]
    (hSKR : Negligible fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0))) :
    Negligible fun n => (S n : ℝ≥0) /
      (((Fintype.card (Salt n) : ℝ≥0) *
        (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0)) / 2) := by
  have hle : ∀ n, (S n : ℝ≥0) /
      (((Fintype.card (Salt n) : ℝ≥0) *
        (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0)) / 2) ≤
      2 * ((S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) *
        (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0))) := fun n => by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
  negligible using hle

private theorem negligible_key_term {K : ℕ → Type} {q T : ℕ → ℕ} [∀ n, Fintype (K n)]
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n)) :
    Negligible fun n => (((q n + 2) * T n : ℕ) : ℝ≥0) / (Fintype.card (K n) : ℝ≥0) := by
  have hle : ∀ᶠ n in Filter.atTop,
      (((q n + 2) * T n : ℕ) : ℝ≥0) / (Fintype.card (K n) : ℝ≥0) ≤
      (((q n + 2) * T n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n :=
    hK.mono fun n hn => div_le_div_of_nonneg_left zero_le (by positivity) (by exact_mod_cast hn)
  have hp : PolynomiallyBounded fun n => (q n + 2) * T n := by fun_prop
  negligible eventually hle

private theorem negligible_seed_owf_bound {Salt K Period PKt R C State : ℕ → Type}
    {kLen mLen S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (Period n)] [∀ n, Nonempty (Period n)] [∀ n, DecidableEq (Period n)]
    [∀ n, Fintype (PKt n)] [∀ n, DecidableEq (PKt n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    [∀ n, DecidableEq (C n)]
    {Req : ℕ → Type}
    (derivePK : ∀ n, BitString (kLen n) → PKt n) (f : ∀ n, PKt n → R n → C n)
    (hPer : PolynomiallyBounded fun n => Fintype.card (Period n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    {eps_owf : ℕ → ℕ → ℝ≥0} (howf : ∀ d, Negligible (eps_owf d))
    (A : ∀ n, KIAdversary (Salt n) (K n) (Period n) (PKt n) (R n) (C n) (State n)
      (Req n) (kLen n) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOWF : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P := (n + 1) ^ (d + 1) * (S n + n + 1) *
        (Fintype.card (Period n) + q n + 1 + (q n + 2) * T n)
      ∀ (O : BitFixingOracle (KIDomain (Salt n) (K n) (Period n) (PKt n) (R n))
          (BitString (kLen n)) P) (σ : BitString (S n)),
        Game.succProbability (bfromGame O (kiSinglePeriodOWFExp (derivePK n) (f n) (q n))
          ((A n).online σ)) ≤ eps_owf d n) :
    let ε : ℕ → ℕ → ℝ≥0 := fun d n =>
      (((q n + 1) * T n : ℕ) : ℝ≥0) / (Fintype.card (R n) : ℝ≥0) +
        (Fintype.card (Period n) : ℝ≥0) * eps_owf d n
    (∀ d, Negligible (ε d)) ∧
    (∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P := (n + 1) ^ (d + 1) * (S n + n + 1) *
        (Fintype.card (Period n) + q n + 1 + (q n + 2) * T n)
      ∀ (O : BitFixingOracle (KIDomain (Salt n) (K n) (Period n) (PKt n) (R n))
          (BitString (kLen n)) P) (σ : BitString (S n)),
        Game.succProbability (bfromGame O (kiSeedHitExp (derivePK n) (f n) (q n))
          ((A n).online σ)) ≤ ε d n) := by
  intro ε
  refine ⟨fun d => ?_, fun d => ?_⟩
  · have hpre : Negligible fun n =>
        (((q n + 1) * T n : ℕ) : ℝ≥0) / (Fintype.card (R n) : ℝ≥0) := by
      have hle : ∀ᶠ n in Filter.atTop,
          (((q n + 1) * T n : ℕ) : ℝ≥0) / (Fintype.card (R n) : ℝ≥0) ≤
          (((q n + 1) * T n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n :=
        hR.mono fun n hn => div_le_div_of_nonneg_left zero_le (by positivity) (by exact_mod_cast hn)
      have hp : PolynomiallyBounded fun n => (q n + 1) * T n := by fun_prop
      negligible eventually hle
    exact hpre.add ((howf d).polynomiallyBounded_mul hPer)
  · filter_upwards [hA, hOWF d] with n hAn hOn
    intro P O σ
    have hs := succProbability_kiSeedHit_le_post O (derivePK n) (f n) (q n) (hAn.online_bounded σ)
    have hi := NNReal.coe_le_coe.mpr (succProbability_kiPostHit_le_invert O (derivePK n) (f n)
      (q n) ((A n).online σ))
    have ho := succProbability_kiPostInvert_eq_card_mul_owf O (derivePK n) (f n) (q n)
      ((A n).online σ)
    have hb := NNReal.coe_le_coe.mpr (hOn O σ)
    have hmul := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card (Period n)))
    exact NNReal.coe_le_coe.mp (by
      dsimp only [ε]
      push_cast [Game.coe_succProbability] at hs hi ho hb hmul ⊢
      linarith)

private theorem zero_advice_realIdeal_step {Salt K Period PKt R C State : ℕ → Type}
    {kLen mLen q T : ℕ → ℕ} {S0 P : ℕ} (hS0 : S0 = 0)
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (Period n)] [∀ n, DecidableEq (Period n)]
    [∀ n, Fintype (PKt n)] [∀ n, DecidableEq (PKt n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    (derivePK : ∀ n, BitString (kLen n) → PKt n) (f : ∀ n, PKt n → R n → C n)
    (hm : ∀ n, mLen n ≤ kLen n) (n : ℕ) {εn : ℝ≥0}
    (A : KIAdversary (Salt n) (K n) (Period n) (PKt n) (R n) (C n) (State n)
      (BitString (mLen n)) (kLen n) (mLen n) S0)
    (hAn : A.IsQueryBounded (T n))
    (hHn : ∀ (O : BitFixingOracle (KIDomain (Salt n) (K n) (Period n) (PKt n) (R n))
        (BitString (kLen n)) P) (σ : BitString S0),
      Game.succProbability (bfromGame O (kiSeedHitExp (derivePK n) (f n) (q n))
        (A.online σ)) ≤ εn) :
    (Game.advantage (kiRealGame (derivePK n) (f n) (hm n) (q n) A)
      (kiIdealGame (derivePK n) (f n) (q n) A) : ℝ) ≤
      (((q n + 2) * T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) + (εn : ℝ) := by
  subst hS0
  have hm_eq := airomGame_zero_advice_eq_bfromGame (P := P)
    (kiSeedHitExp (derivePK n) (f n) (q n)) A (fun _ _ => false) Fin.elim0
  have hm_eq0 := airomGame_zero_advice_eq_bfromGame (P := 0)
    (kiSeedHitExp (derivePK n) (f n) (q n)) A (fun _ _ => false) Fin.elim0
  exact airom_kiRealIdeal_zero_advice_le (derivePK n) (f n) (hm n) A hAn (by
    rw [← hm_eq0, hm_eq]
    exact NNReal.coe_le_coe.mpr (hHn _ Fin.elim0))

private theorem zero_advice_lr_step {Salt K Period PKt R C State : ℕ → Type}
    {kLen mLen q T : ℕ → ℕ} {S0 P : ℕ} (hS0 : S0 = 0)
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (Period n)] [∀ n, DecidableEq (Period n)]
    [∀ n, Fintype (PKt n)] [∀ n, DecidableEq (PKt n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    (derivePK : ∀ n, BitString (kLen n) → PKt n) (f : ∀ n, PKt n → R n → C n)
    (hm : ∀ n, mLen n ≤ kLen n) (n : ℕ) {εn : ℝ≥0}
    (A : KIAdversary (Salt n) (K n) (Period n) (PKt n) (R n) (C n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (kLen n) (mLen n) S0)
    (hAn : A.IsQueryBounded (T n))
    (hHn : ∀ (O : BitFixingOracle (KIDomain (Salt n) (K n) (Period n) (PKt n) (R n))
        (BitString (kLen n)) P) (σ : BitString S0),
      Game.succProbability (bfromGame O (kiSeedHitExp (derivePK n) (f n) (q n))
        (A.online σ)) ≤ εn) :
    (Game.advantage (kiLRGame (derivePK n) (f n) (hm n) false (q n) A)
      (kiLRGame (derivePK n) (f n) (hm n) true (q n) A) : ℝ) ≤
      2 * ((((q n + 2) * T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) + (εn : ℝ)) := by
  subst hS0
  have hm_eq := airomGame_zero_advice_eq_bfromGame (P := P)
    (kiSeedHitExp (derivePK n) (f n) (q n)) A (fun _ _ => false) Fin.elim0
  have hm_eq0 := airomGame_zero_advice_eq_bfromGame (P := 0)
    (kiSeedHitExp (derivePK n) (f n) (q n)) A (fun _ _ => false) Fin.elim0
  have h := airom_kiLR_zero_advice_le (ε := (εn : ℝ)) (derivePK n) (f n) (hm n) A hAn (by
    rw [← hm_eq0, hm_eq]
    exact NNReal.coe_le_coe.mpr (hHn _ Fin.elim0))
  linarith

section Asymptotic

variable {Salt K Period PKt R C State : ℕ → Type} {kLen mLen S q T : ℕ → ℕ}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (Period n)] [∀ n, DecidableEq (Period n)]
  [∀ n, Fintype (PKt n)] [∀ n, DecidableEq (PKt n)]
  [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]

/-- **Asymptotic `AI-ROM` Real-vs-Ideal Security** (sharp `Filter.Eventually` lift; for `T n >= 1`
see #25914 scope note). -/
public theorem negligible_airom_kiRealIdeal
    (derivePK : ∀ n, BitString (kLen n) → PKt n) (f : ∀ n, PKt n → R n → C n)
    (hm : ∀ n, mLen n ≤ kLen n)
    (hPer : PolynomiallyBounded fun n => Fintype.card (Period n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSKR : Negligible fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0)))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, KIAdversary (Salt n) (K n) (Period n) (PKt n) (R n) (C n) (State n)
      (BitString (mLen n)) (kLen n) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P := (n + 1) ^ (d + 1) * (S n + n + 1) *
        (Fintype.card (Period n) + q n + 1 + (q n + 2) * T n)
      ∀ (O : BitFixingOracle (KIDomain (Salt n) (K n) (Period n) (PKt n) (R n))
          (BitString (kLen n)) P) (σ : BitString (S n)),
        Game.succProbability (bfromGame O (kiSeedHitExp (derivePK n) (f n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (kiRealGame (derivePK n) (f n) (hm n) (q n) (A n))
        (kiIdealGame (derivePK n) (f n) (q n) (A n)) := by
  let Texp : ℕ → ℕ := fun n => Fintype.card (Period n) + q n + 1 + (q n + 2) * T n
  let ε' : ℕ → ℕ → ℝ≥0 := fun d n =>
    (((q n + 2) * T n : ℕ) : ℝ≥0) / (Fintype.card (K n) : ℝ≥0) + ε d n
  have hε' : ∀ d, Negligible (ε' d) := fun d => (negligible_key_term hq hT hK).add (hε d)
  refine negligible_of_airom_poly (T_exp := Texp) (c := 1)
    (denom := fun n => ((Fintype.card (Salt n) : ℝ≥0) *
      (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0)) / 2)
    (by
      dsimp [Texp]
      fun_prop)
    (fun _ => by
      dsimp [Texp]
      omega)
    (negligible_s_div_half_min hSKR) hε' (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hHit d] with n hAn hHn hS0
    have h := zero_advice_realIdeal_step hS0 derivePK f hm n (A n) hAn hHn
    dsimp only [ε', Game.advantage] at h ⊢
    push_cast at h ⊢
    linarith
  · filter_upwards [hA, hHit d] with n hAn hHn _
    have hS : (0 : ℝ) < Fintype.card (Salt n) := by exact_mod_cast Fintype.card_pos (α := Salt n)
    have hKn : (0 : ℝ) < Fintype.card (K n) := by exact_mod_cast Fintype.card_pos (α := K n)
    have hRn : (0 : ℝ) < Fintype.card (R n) := by exact_mod_cast Fintype.card_pos (α := R n)
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n
    have hP : 1 ≤ P := Nat.succ_le_of_lt (by
      dsimp [P, Texp]
      positivity)
    have hb := airom_kiRealIdeal_le (derivePK n) (f n) (hm n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHn O σ)
    have hdiv := div_mul_add_le_div_half_min hS hKn hRn (Nat.cast_nonneg P)
    dsimp only [ε', Texp] at hb hdiv ⊢
    push_cast at hb hdiv ⊢
    linarith

/-- **Asymptotic `AI-ROM` Left-vs-Right IND-CPA Security** (sharp `Filter.Eventually` lift; for
`T n >= 1` see #25914 scope note). -/
public theorem negligible_airom_kiLR
    (derivePK : ∀ n, BitString (kLen n) → PKt n) (f : ∀ n, PKt n → R n → C n)
    (hm : ∀ n, mLen n ≤ kLen n)
    (hPer : PolynomiallyBounded fun n => Fintype.card (Period n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSKR : Negligible fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0)))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    {ε : ℕ → ℕ → ℝ≥0} (hε : ∀ d, Negligible (ε d))
    (A : ∀ n, KIAdversary (Salt n) (K n) (Period n) (PKt n) (R n) (C n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (kLen n) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hHit : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P := (n + 1) ^ (d + 1) * (S n + n + 1) *
        (Fintype.card (Period n) + q n + 1 + (q n + 2) * T n)
      ∀ (O : BitFixingOracle (KIDomain (Salt n) (K n) (Period n) (PKt n) (R n))
          (BitString (kLen n)) P) (σ : BitString (S n)),
        Game.succProbability (bfromGame O (kiSeedHitExp (derivePK n) (f n) (q n))
          ((A n).online σ)) ≤ ε d n) :
    Negligible fun n =>
      Game.advantage (kiLRGame (derivePK n) (f n) (hm n) false (q n) (A n))
        (kiLRGame (derivePK n) (f n) (hm n) true (q n) (A n)) := by
  let Texp : ℕ → ℕ := fun n => Fintype.card (Period n) + q n + 1 + (q n + 2) * T n
  let ε' : ℕ → ℕ → ℝ≥0 := fun d n =>
    (((q n + 2) * T n : ℕ) : ℝ≥0) / (Fintype.card (K n) : ℝ≥0) + ε d n
  have hε' : ∀ d, Negligible (ε' d) := fun d => (negligible_key_term hq hT hK).add (hε d)
  refine negligible_of_airom_poly (T_exp := Texp) (c := 2)
    (denom := fun n => ((Fintype.card (Salt n) : ℝ≥0) *
      (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0)) / 2)
    (by
      dsimp [Texp]
      fun_prop)
    (fun _ => by
      dsimp [Texp]
      omega)
    (negligible_s_div_half_min hSKR) hε' (fun d => ?_) (fun d => ?_)
  · filter_upwards [hA, hHit d] with n hAn hHn hS0
    have h := zero_advice_lr_step hS0 derivePK f hm n (A n) hAn hHn
    dsimp only [ε', Game.advantage] at h ⊢
    push_cast at h ⊢
    linarith
  · filter_upwards [hA, hHit d] with n hAn hHn _
    have hS : (0 : ℝ) < Fintype.card (Salt n) := by exact_mod_cast Fintype.card_pos (α := Salt n)
    have hKn : (0 : ℝ) < Fintype.card (K n) := by exact_mod_cast Fintype.card_pos (α := K n)
    have hRn : (0 : ℝ) < Fintype.card (R n) := by exact_mod_cast Fintype.card_pos (α := R n)
    set P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * Texp n
    have hP : 1 ≤ P := Nat.succ_le_of_lt (by
      dsimp [P, Texp]
      positivity)
    have hb := airom_kiLR_le (derivePK n) (f n) (hm n) (A n) hAn hP
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) fun O σ => NNReal.coe_le_coe.mpr (hHn O σ)
    have hdiv := div_mul_add_le_div_half_min hS hKn hRn (Nat.cast_nonneg P)
    dsimp only [ε', Texp] at hb hdiv ⊢
    push_cast at hb hdiv ⊢
    linarith

/-- **Asymptotic `AI-ROM` Real-vs-Ideal Security from Single-Period OWF** (see #25914 scope note).
-/
public theorem negligible_airom_kiRealIdeal_of_owf
    [∀ n, Nonempty (Period n)] [∀ n, DecidableEq (C n)]
    (derivePK : ∀ n, BitString (kLen n) → PKt n) (f : ∀ n, PKt n → R n → C n)
    (hm : ∀ n, mLen n ≤ kLen n)
    (hPer : PolynomiallyBounded fun n => Fintype.card (Period n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSKR : Negligible fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0)))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    {eps_owf : ℕ → ℕ → ℝ≥0} (howf : ∀ d, Negligible (eps_owf d))
    (A : ∀ n, KIAdversary (Salt n) (K n) (Period n) (PKt n) (R n) (C n) (State n)
      (BitString (mLen n)) (kLen n) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOWF : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P := (n + 1) ^ (d + 1) * (S n + n + 1) *
        (Fintype.card (Period n) + q n + 1 + (q n + 2) * T n)
      ∀ (O : BitFixingOracle (KIDomain (Salt n) (K n) (Period n) (PKt n) (R n))
          (BitString (kLen n)) P) (σ : BitString (S n)),
        Game.succProbability (bfromGame O (kiSinglePeriodOWFExp (derivePK n) (f n) (q n))
          ((A n).online σ)) ≤ eps_owf d n) :
    Negligible fun n =>
      Game.advantage (kiRealGame (derivePK n) (f n) (hm n) (q n) (A n))
        (kiIdealGame (derivePK n) (f n) (q n) (A n)) := by
  obtain ⟨hε, hHit⟩ := negligible_seed_owf_bound derivePK f hPer hq hT hR howf A hA hOWF
  exact negligible_airom_kiRealIdeal derivePK f hm hPer hq hT hSKR hK hε A hA hHit

/-- **Asymptotic `AI-ROM` Left-vs-Right IND-CPA Security from Single-Period OWF** (see #25914
scope note). -/
public theorem negligible_airom_kiLR_of_owf
    [∀ n, Nonempty (Period n)] [∀ n, DecidableEq (C n)]
    (derivePK : ∀ n, BitString (kLen n) → PKt n) (f : ∀ n, PKt n → R n → C n)
    (hm : ∀ n, mLen n ≤ kLen n)
    (hPer : PolynomiallyBounded fun n => Fintype.card (Period n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSKR : Negligible fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (min (Fintype.card (K n)) (Fintype.card (R n)) : ℝ≥0)))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hR : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (R n))
    {eps_owf : ℕ → ℕ → ℝ≥0} (howf : ∀ d, Negligible (eps_owf d))
    (A : ∀ n, KIAdversary (Salt n) (K n) (Period n) (PKt n) (R n) (C n) (State n)
      (BitString (mLen n) × BitString (mLen n)) (kLen n) (mLen n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hOWF : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      let P := (n + 1) ^ (d + 1) * (S n + n + 1) *
        (Fintype.card (Period n) + q n + 1 + (q n + 2) * T n)
      ∀ (O : BitFixingOracle (KIDomain (Salt n) (K n) (Period n) (PKt n) (R n))
          (BitString (kLen n)) P) (σ : BitString (S n)),
        Game.succProbability (bfromGame O (kiSinglePeriodOWFExp (derivePK n) (f n) (q n))
          ((A n).online σ)) ≤ eps_owf d n) :
    Negligible fun n =>
      Game.advantage (kiLRGame (derivePK n) (f n) (hm n) false (q n) (A n))
        (kiLRGame (derivePK n) (f n) (hm n) true (q n) (A n)) := by
  obtain ⟨hε, hHit⟩ := negligible_seed_owf_bound derivePK f hPer hq hT hR howf A hA hOWF
  exact negligible_airom_kiLR derivePK f hm hPer hq hT hSKR hK hε A hA hHit

end Asymptotic

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
