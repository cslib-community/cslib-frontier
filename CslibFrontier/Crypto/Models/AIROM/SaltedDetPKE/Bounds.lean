/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.BFROM

/-!
# Concrete `(S, T)`-`AI-ROM` and Pure-ROM Bounds for Salted Encrypt-with-Hash

Lifts the `(P, T)`-`BF-ROM` security bounds from
`CslibFrontier.Crypto.Models.AIROM.SaltedDetPKE.BFROM` through
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le` to:

* Unconditional `T = 0` `(S, 0)`-`AI-ROM` real-vs-rand bounds (`airom_saltedEwH_real_rand_zero_le`,
  `airom_saltedEwH_priv1_real_rand_zero_le`).
* Concrete `(S, T, P, slack)`-`AI-ROM` real-vs-rand, multi-message distinct-tuple `PRIV-CDA`, and
  single-message `PRIV1-CDA` reduction steps (`hP : 1 <= P`, `0 < slack`).
* Junk-free `S = 0` pure-ROM corollaries (no `P` or `slack`, routed directly through
  `airomGame_zero_advice_eq_bfromGame`).

**Scope disclosure (tracking issue #25914):** Every conditional `*_of_pke_le` theorem assumes an
upper bound `epsPke` directly on `basePkeMultiIndCpaGame` instantiated with the proof-built
reductions `ewhHitAdv` and `ewhFwdAdv` (no adversary efficiency class or reduction efficiency
certificate). Standalone computational `IND-CPA` -> `PRIV-CDA` security remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_real_rand_zero_le`,
  `airom_saltedEwH_priv1_real_rand_zero_le`: unconditional `T = 0` `AI-ROM` real-vs-rand bounds.
* `Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_real_rand_le_of_pke_le`,
  `airom_saltedEwH_priv_le_of_pke_le`, `airom_saltedEwH_priv1_real_rand_le_of_pke_le`,
  `airom_saltedEwH_priv1_le_of_pke_le`: concrete `(S, T)`-`AI-ROM` reduction steps.
* `Cslib.Crypto.AIROM.SaltedDetPKE.airom_saltedEwH_real_rand_pure_le_of_pke_le`,
  `airom_saltedEwH_priv_pure_le_of_pke_le`, `airom_saltedEwH_priv1_pure_le_of_pke_le`: junk-free
  `S = 0` pure-ROM corollaries.
-/

namespace Cslib.Crypto.AIROM.SaltedDetPKE

open Cslib.Probability

section ConcreteAIROM

variable {Salt PK SK M R C : Type} {q S T P : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK]
  [Fintype M] [DecidableEq M]
  [Fintype R] [Nonempty R]

/-- **Unconditional `T = 0` `AI-ROM` Real-vs-Rand Bound.** Valid for all `1 <= P` and `0 < slack`,
with no assumption on the underlying PKE `E`. -/
public theorem airom_saltedEwH_real_rand_zero_le
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu slack : ℝ}
    (huniq : IsDistinctTupleSampler msgSamp) (hmax : HasMaxMarginalProb msgSamp mu)
    (A : SaltedEwHAdversary Salt PK M R C q S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) (hslack : 0 < slack) :
    (Game.advantage (saltedEwHPrivGame E msgSamp A) (saltedEwHRandGame E msgSamp A) : ℝ) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (q : ℝ) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  simpa only [saltedEwHPrivGame, saltedEwHRandGame, zero_add] using
    airom_to_bfrom_distinguish_of_le (saltedEwHPrivExp E msgSamp) (saltedEwHRandExp E msgSamp)
      (fun _ hB => by simpa using isQueryBounded_saltedEwHPrivExp E msgSamp hB)
      (fun _ hB => (isQueryBounded_saltedEwHRandExp E msgSamp hB).mono (Nat.zero_le q))
      A hA hP hslack fun O σ =>
        bfrom_saltedEwH_real_rand_zero_le O E msgSamp huniq hmax (hA.online_bounded σ)

/-- **Unconditional `T = 0` `AI-ROM` `PRIV1-CDA` Real-vs-Rand Bound.** -/
public theorem airom_saltedEwH_priv1_real_rand_zero_le
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M) {mu slack : ℝ}
    (hmax : ∀ m : M, (ProbComp.eval msgSamp m).toReal ≤ mu)
    (A : SaltedEwH1Adversary Salt PK M R C S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) (hslack : 0 < slack) :
    (Game.advantage (saltedEwHPriv1Game E msgSamp A) (saltedEwHRand1Game E msgSamp A) : ℝ) ≤
      (P : ℝ) * mu / (Fintype.card Salt : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  simpa [saltedEwHPriv1Game, saltedEwHRand1Game, saltedEwHPriv1Exp, saltedEwHRand1Exp,
    saltedEwHPrivGame, saltedEwHRandGame, lift1Adv, airomGame] using
    airom_saltedEwH_real_rand_zero_le E (lift1Msg msgSamp) (isDistinctTupleSampler_fin_one _)
      (hasMaxMarginalProb_of_maxProb msgSamp hmax) (lift1Adv A) (isQueryBounded_lift1Adv hA)
      hP hslack

/-- Conditional `(S, T)`-`AI-ROM` real-vs-rand bound (tracking issue #25914; no adversary
efficiency class or reduction efficiency certificate). -/
public theorem airom_saltedEwH_real_rand_le_of_pke_le
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu epsPke slack : ℝ}
    (huniq : IsDistinctTupleSampler msgSamp) (hmax : HasMaxMarginalProb msgSamp mu)
    (A : SaltedEwHAdversary Salt PK M R C q S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) (hslack : 0 < slack)
    (hPke : ∀ (O : BitFixingOracle (EwHDomain Salt PK M) R P) (σ : BitString S),
      (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp (A.online σ)) false)
        (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp (A.online σ)) true) : ℝ) ≤ epsPke) :
    (Game.advantage (saltedEwHPrivGame E msgSamp A) (saltedEwHRandGame E msgSamp A) : ℝ) ≤
      (q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) + (q : ℝ) * (T : ℝ) * mu + epsPke +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedEwHPrivExp E msgSamp) (saltedEwHRandExp E msgSamp)
    (fun _ hB => isQueryBounded_saltedEwHPrivExp E msgSamp hB)
    (fun _ hB => (isQueryBounded_saltedEwHRandExp E msgSamp hB).mono (Nat.le_add_right T q))
    A hA hP hslack fun O σ =>
      bfrom_saltedEwH_real_rand_le_of_pke_le O E msgSamp huniq hmax (hA.online_bounded σ) (hPke O σ)

/-- Conditional `(S, T)`-`AI-ROM` multi-message distinct-tuple `PRIV-CDA` bound (tracking issue
#25914; no adversary efficiency class or reduction efficiency certificate). -/
public theorem airom_saltedEwH_priv_le_of_pke_le
    (E : BasePKE PK SK M R C) (msgSamp₀ msgSamp₁ : ProbComp (Fin q → M)) {mu epsPke slack : ℝ}
    (huniq₀ : IsDistinctTupleSampler msgSamp₀) (huniq₁ : IsDistinctTupleSampler msgSamp₁)
    (hmax₀ : HasMaxMarginalProb msgSamp₀ mu) (hmax₁ : HasMaxMarginalProb msgSamp₁ mu)
    (A : SaltedEwHAdversary Salt PK M R C q S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) (hslack : 0 < slack)
    (hHit₀ : ∀ (O : BitFixingOracle (EwHDomain Salt PK M) R P) (σ : BitString S),
      (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₀ (A.online σ)) false)
        (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₀ (A.online σ)) true) : ℝ) ≤ epsPke)
    (hFwd : ∀ (O : BitFixingOracle (EwHDomain Salt PK M) R P) (σ : BitString S),
      (Game.advantage (basePkeMultiIndCpaGame E
          (ewhFwdAdv O msgSamp₀ msgSamp₁ (A.online σ)) false)
        (basePkeMultiIndCpaGame E
          (ewhFwdAdv O msgSamp₀ msgSamp₁ (A.online σ)) true) : ℝ) ≤ epsPke)
    (hHit₁ : ∀ (O : BitFixingOracle (EwHDomain Salt PK M) R P) (σ : BitString S),
      (Game.advantage (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₁ (A.online σ)) false)
        (basePkeMultiIndCpaGame E (ewhHitAdv O msgSamp₁ (A.online σ)) true) : ℝ) ≤ epsPke) :
    (Game.advantage (saltedEwHPrivGame E msgSamp₀ A) (saltedEwHPrivGame E msgSamp₁ A) : ℝ) ≤
      2 * ((q : ℝ) * (P : ℝ) * mu / (Fintype.card Salt : ℝ) + (q : ℝ) * (T : ℝ) * mu) +
        3 * epsPke +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + q : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedEwHPrivExp E msgSamp₀) (saltedEwHPrivExp E msgSamp₁)
    (fun _ hB => isQueryBounded_saltedEwHPrivExp E msgSamp₀ hB)
    (fun _ hB => isQueryBounded_saltedEwHPrivExp E msgSamp₁ hB)
    A hA hP hslack fun O σ =>
      bfrom_saltedEwH_priv_le_of_pke_le O E msgSamp₀ msgSamp₁ huniq₀ huniq₁ hmax₀ hmax₁
        (hA.online_bounded σ) (hHit₀ O σ) (hFwd O σ) (hHit₁ O σ)

/-- Conditional `(S, T)`-`AI-ROM` `PRIV1-CDA` real-vs-rand bound (tracking issue #25914; no
adversary efficiency class or reduction efficiency certificate). -/
public theorem airom_saltedEwH_priv1_real_rand_le_of_pke_le
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M) {mu epsPke slack : ℝ}
    (hmax : ∀ m : M, (ProbComp.eval msgSamp m).toReal ≤ mu)
    (A : SaltedEwH1Adversary Salt PK M R C S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) (hslack : 0 < slack)
    (hPke : ∀ (O : BitFixingOracle (EwHDomain Salt PK M) R P) (σ : BitString S),
      (Game.advantage (basePkeIndCpaGame E
          (ewhHitAdv O (lift1Msg msgSamp) (lift1Online (A.online σ))) false)
        (basePkeIndCpaGame E
          (ewhHitAdv O (lift1Msg msgSamp) (lift1Online (A.online σ))) true) : ℝ) ≤ epsPke) :
    (Game.advantage (saltedEwHPriv1Game E msgSamp A) (saltedEwHRand1Game E msgSamp A) : ℝ) ≤
      (P : ℝ) * mu / (Fintype.card Salt : ℝ) + (T : ℝ) * mu + epsPke +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  simpa [saltedEwHPriv1Game, saltedEwHRand1Game, saltedEwHPriv1Exp, saltedEwHRand1Exp,
    saltedEwHPrivGame, saltedEwHRandGame, lift1Adv, airomGame] using
    airom_saltedEwH_real_rand_le_of_pke_le E (lift1Msg msgSamp) (isDistinctTupleSampler_fin_one _)
      (hasMaxMarginalProb_of_maxProb msgSamp hmax) (lift1Adv A) (isQueryBounded_lift1Adv hA)
      hP hslack hPke

/-- Conditional `(S, T)`-`AI-ROM` `PRIV1-CDA` left-vs-right bound (tracking issue #25914; no
adversary efficiency class or reduction efficiency certificate). -/
public theorem airom_saltedEwH_priv1_le_of_pke_le
    (E : BasePKE PK SK M R C) (msgSamp₀ msgSamp₁ : ProbComp M) {mu epsPke slack : ℝ}
    (hmax₀ : ∀ m : M, (ProbComp.eval msgSamp₀ m).toReal ≤ mu)
    (hmax₁ : ∀ m : M, (ProbComp.eval msgSamp₁ m).toReal ≤ mu)
    (A : SaltedEwH1Adversary Salt PK M R C S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) (hslack : 0 < slack)
    (hHit₀ : ∀ (O : BitFixingOracle (EwHDomain Salt PK M) R P) (σ : BitString S),
      (Game.advantage (basePkeIndCpaGame E
          (ewhHitAdv O (lift1Msg msgSamp₀) (lift1Online (A.online σ))) false)
        (basePkeIndCpaGame E
          (ewhHitAdv O (lift1Msg msgSamp₀) (lift1Online (A.online σ))) true) : ℝ) ≤ epsPke)
    (hFwd : ∀ (O : BitFixingOracle (EwHDomain Salt PK M) R P) (σ : BitString S),
      (Game.advantage (basePkeIndCpaGame E
          (ewhFwdAdv O (lift1Msg msgSamp₀) (lift1Msg msgSamp₁) (lift1Online (A.online σ))) false)
        (basePkeIndCpaGame E
          (ewhFwdAdv O (lift1Msg msgSamp₀) (lift1Msg msgSamp₁) (lift1Online (A.online σ))) true) :
          ℝ) ≤ epsPke)
    (hHit₁ : ∀ (O : BitFixingOracle (EwHDomain Salt PK M) R P) (σ : BitString S),
      (Game.advantage (basePkeIndCpaGame E
          (ewhHitAdv O (lift1Msg msgSamp₁) (lift1Online (A.online σ))) false)
        (basePkeIndCpaGame E
          (ewhHitAdv O (lift1Msg msgSamp₁) (lift1Online (A.online σ))) true) : ℝ) ≤ epsPke) :
    (Game.advantage (saltedEwHPriv1Game E msgSamp₀ A) (saltedEwHPriv1Game E msgSamp₁ A) : ℝ) ≤
      2 * ((P : ℝ) * mu / (Fintype.card Salt : ℝ) + (T : ℝ) * mu) + 3 * epsPke +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  simpa [saltedEwHPriv1Game, saltedEwHPriv1Exp, saltedEwHPrivGame, lift1Adv, airomGame] using
    airom_saltedEwH_priv_le_of_pke_le E (lift1Msg msgSamp₀) (lift1Msg msgSamp₁)
      (isDistinctTupleSampler_fin_one _) (isDistinctTupleSampler_fin_one _)
      (hasMaxMarginalProb_of_maxProb msgSamp₀ hmax₀) (hasMaxMarginalProb_of_maxProb msgSamp₁ hmax₁)
      (lift1Adv A) (isQueryBounded_lift1Adv hA) hP hslack hHit₀ hFwd hHit₁

/-- Junk-free `S = 0` pure-ROM real-vs-rand bound (no `P` or `slack`; tracking issue #25914; no
adversary efficiency class or reduction efficiency certificate). -/
public theorem airom_saltedEwH_real_rand_pure_le_of_pke_le
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M)) {mu epsPke : ℝ}
    (huniq : IsDistinctTupleSampler msgSamp) (hmax : HasMaxMarginalProb msgSamp mu)
    (A : SaltedEwHAdversary Salt PK M R C q 0) (hA : A.IsQueryBounded T)
    (hPke : (Game.advantage
        (basePkeMultiIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) msgSamp (A.online Fin.elim0)) false)
        (basePkeMultiIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) msgSamp (A.online Fin.elim0)) true) :
        ℝ) ≤ epsPke) :
    (Game.advantage (saltedEwHPrivGame E msgSamp A) (saltedEwHRandGame E msgSamp A) : ℝ) ≤
      (q : ℝ) * (T : ℝ) * mu + epsPke := by
  let v0 : EwHDomain Salt PK M → R := fun _ => Classical.arbitrary R
  rw [saltedEwHPrivGame, saltedEwHRandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v0 Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v0 Fin.elim0]
  simpa using bfrom_saltedEwH_real_rand_le_of_pke_le (⟨∅, le_rfl, v0⟩ :
    BitFixingOracle (EwHDomain Salt PK M) R 0) E msgSamp huniq hmax
    (hA.online_bounded Fin.elim0) hPke

/-- Junk-free `S = 0` pure-ROM multi-message `PRIV-CDA` bound (no `P` or `slack`; tracking issue
#25914; no adversary efficiency class or reduction efficiency certificate). -/
public theorem airom_saltedEwH_priv_pure_le_of_pke_le
    (E : BasePKE PK SK M R C) (msgSamp₀ msgSamp₁ : ProbComp (Fin q → M)) {mu epsPke : ℝ}
    (huniq₀ : IsDistinctTupleSampler msgSamp₀) (huniq₁ : IsDistinctTupleSampler msgSamp₁)
    (hmax₀ : HasMaxMarginalProb msgSamp₀ mu) (hmax₁ : HasMaxMarginalProb msgSamp₁ mu)
    (A : SaltedEwHAdversary Salt PK M R C q 0) (hA : A.IsQueryBounded T)
    (hHit₀ : (Game.advantage
        (basePkeMultiIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) msgSamp₀ (A.online Fin.elim0)) false)
        (basePkeMultiIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) msgSamp₀ (A.online Fin.elim0)) true) :
        ℝ) ≤ epsPke)
    (hFwd : (Game.advantage
        (basePkeMultiIndCpaGame E
          (ewhFwdAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) msgSamp₀ msgSamp₁ (A.online Fin.elim0))
          false)
        (basePkeMultiIndCpaGame E
          (ewhFwdAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) msgSamp₀ msgSamp₁ (A.online Fin.elim0))
          true) : ℝ) ≤ epsPke)
    (hHit₁ : (Game.advantage
        (basePkeMultiIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) msgSamp₁ (A.online Fin.elim0)) false)
        (basePkeMultiIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) msgSamp₁ (A.online Fin.elim0)) true) :
        ℝ) ≤ epsPke) :
    (Game.advantage (saltedEwHPrivGame E msgSamp₀ A) (saltedEwHPrivGame E msgSamp₁ A) : ℝ) ≤
      2 * ((q : ℝ) * (T : ℝ) * mu) + 3 * epsPke := by
  let v0 : EwHDomain Salt PK M → R := fun _ => Classical.arbitrary R
  rw [saltedEwHPrivGame, saltedEwHPrivGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v0 Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v0 Fin.elim0]
  simpa using bfrom_saltedEwH_priv_le_of_pke_le (⟨∅, le_rfl, v0⟩ :
    BitFixingOracle (EwHDomain Salt PK M) R 0) E msgSamp₀ msgSamp₁ huniq₀ huniq₁ hmax₀ hmax₁
    (hA.online_bounded Fin.elim0) hHit₀ hFwd hHit₁

/-- Junk-free `S = 0` pure-ROM `PRIV1-CDA` bound (no `P` or `slack`; tracking issue #25914; no
adversary efficiency class or reduction efficiency certificate). -/
public theorem airom_saltedEwH_priv1_pure_le_of_pke_le
    (E : BasePKE PK SK M R C) (msgSamp₀ msgSamp₁ : ProbComp M) {mu epsPke : ℝ}
    (hmax₀ : ∀ m : M, (ProbComp.eval msgSamp₀ m).toReal ≤ mu)
    (hmax₁ : ∀ m : M, (ProbComp.eval msgSamp₁ m).toReal ≤ mu)
    (A : SaltedEwH1Adversary Salt PK M R C 0) (hA : A.IsQueryBounded T)
    (hHit₀ : (Game.advantage
        (basePkeIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) (lift1Msg msgSamp₀)
            (lift1Online (A.online Fin.elim0))) false)
        (basePkeIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) (lift1Msg msgSamp₀)
            (lift1Online (A.online Fin.elim0))) true) : ℝ) ≤ epsPke)
    (hFwd : (Game.advantage
        (basePkeIndCpaGame E
          (ewhFwdAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) (lift1Msg msgSamp₀) (lift1Msg msgSamp₁)
            (lift1Online (A.online Fin.elim0))) false)
        (basePkeIndCpaGame E
          (ewhFwdAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) (lift1Msg msgSamp₀) (lift1Msg msgSamp₁)
            (lift1Online (A.online Fin.elim0))) true) : ℝ) ≤ epsPke)
    (hHit₁ : (Game.advantage
        (basePkeIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) (lift1Msg msgSamp₁)
            (lift1Online (A.online Fin.elim0))) false)
        (basePkeIndCpaGame E
          (ewhHitAdv (⟨∅, le_rfl, fun _ => Classical.arbitrary R⟩ :
            BitFixingOracle (EwHDomain Salt PK M) R 0) (lift1Msg msgSamp₁)
            (lift1Online (A.online Fin.elim0))) true) : ℝ) ≤ epsPke) :
    (Game.advantage (saltedEwHPriv1Game E msgSamp₀ A) (saltedEwHPriv1Game E msgSamp₁ A) : ℝ) ≤
      2 * ((T : ℝ) * mu) + 3 * epsPke := by
  simpa [saltedEwHPriv1Game, saltedEwHPriv1Exp, saltedEwHPrivGame, lift1Adv, airomGame] using
    airom_saltedEwH_priv_pure_le_of_pke_le E (lift1Msg msgSamp₀) (lift1Msg msgSamp₁)
      (isDistinctTupleSampler_fin_one _) (isDistinctTupleSampler_fin_one _)
      (hasMaxMarginalProb_of_maxProb msgSamp₀ hmax₀) (hasMaxMarginalProb_of_maxProb msgSamp₁ hmax₁)
      (lift1Adv A) (isQueryBounded_lift1Adv hA) hHit₀ hFwd hHit₁

end ConcreteAIROM

end Cslib.Crypto.AIROM.SaltedDetPKE
