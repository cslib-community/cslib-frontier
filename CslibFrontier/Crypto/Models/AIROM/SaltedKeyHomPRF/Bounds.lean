/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.RelatedKey
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.MultiKey
public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound
import Mathlib.Tactic.Positivity

/-!
# Concrete `AI-ROM` and Pure-ROM Bounds for Salted Key-Homomorphic PRFs

Lifts the `(P, T)`-`BF-ROM` DDH and CDH reductions in
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.DDH`,
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.RelatedKey`,
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.MultiKey`, and
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedBound` through
`Cslib.Crypto.AIROM.airom_to_bfrom_distinguish_of_le` to concrete `(S, T)`-`AI-ROM` reduction steps,
junk-free `S = 0` pure-ROM corollaries, and unconditional `T = 0` bounds.

**Scope disclosure (intermediate reduction steps, issue `#25914`):** The DDH- and CDH-conditioned
theorems below assume bounds directly on the proof-built target games (`saltedKhPrfDDHRealGame`,
`saltedKhPrfDDHRandGame`, `saltedKhPrfCDHGame`) for a computationally unbounded `AIROMAdversary`,
without an adversary efficiency class or reduction efficiency certificate. Standalone computational
DDH/CDH security of salted key-homomorphic PRFs remains open and is tracked in `#25914`. For
`T >= 1`, the target-game hypotheses require `P < |G|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_le_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_le_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_ro_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrf_zero_ro_zero_advice_le`: single-key
  concrete `AI-ROM`, pure-ROM (`S = 0`), and unconditional `T = 0` bounds.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfRk_le_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfRk_zero_le_of_ddh_le`: related-key bounds.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfMk_le_of_ddh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfMk_zero_le_of_ddh_le`: shared-salt
  multi-key bounds.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_zero_le_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.airom_saltedKhPrfHashed_zero_ro_zero_advice_le`:
  hashed-output `CDH`-to-`PRF` bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Crypto

section Concrete

variable {q nKeys : ℕ} {Salt X G State : Type}
  [Fact q.Prime] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Intermediate reduction step (`#25914`): concrete `(S, T)`-`AI-ROM` single-key PRF bound
conditioned on `saltedKhPrfDDHRealGame` vs `saltedKhPrfDDHRandGame`. Requires `1 <= P` and
`0 < slack`; for `T >= 1`, `hDDH` requires `P < |G|`. -/
public theorem airom_saltedKhPrf_le_of_ddh_le {S m T P : ℕ} {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (A : SaltedKhPrfAdversary Salt X G State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_ddh : ℝ} (hslack : 0 < slack)
    (hDDH : ∀ (O : BitFixingOracle (Salt × X) G P) (σ : BitString S),
      (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O (A.online σ))
        (saltedKhPrfDDHRandGame (q := q) g m O (A.online σ)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedKhPrfRealGame (q := q) m A) (saltedKhPrfIdealGame m A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) + ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((m + 1) * T + m : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_distinguish_of_le (saltedKhPrfRealExperiment (q := q) m)
    (saltedKhPrfIdealExperiment m)
    (fun _ hB => isQueryBounded_saltedKhPrfRealExperiment hB)
    (fun _ hB => (isQueryBounded_saltedKhPrfIdealExperiment hB).mono
      (Nat.le_add_right _ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedKhPrf_le hg O (A.online σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDDH O σ) (by positivity)))

/-- Intermediate reduction step (`#25914`): junk-free pure-ROM (`S = 0`) single-key PRF bound
with no presampling budget `P` or `slack`. -/
public theorem airom_saltedKhPrf_zero_le_of_ddh_le {m : ℕ} {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (A : SaltedKhPrfAdversary Salt X G State 0) {eps_ddh : ℝ}
    (hDDH : (Game.advantage
      (saltedKhPrfDDHRealGame (q := q) g m ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0))
      (saltedKhPrfDDHRandGame (q := q) g m ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤
      eps_ddh) :
    (Game.advantage (saltedKhPrfRealGame (q := q) m A) (saltedKhPrfIdealGame m A) : ℝ) ≤
      ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh := by
  classical
  rw [saltedKhPrfRealGame, saltedKhPrfIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedKhPrf_le (P := 0) (m := m) hg ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)
  simp only [Nat.cast_zero, zero_div, mul_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left hDDH (by positivity))

/-- Unconditional zero-RO-query (`T = 0`) `(S, 0)`-`AI-ROM` single-key PRF bound. -/
public theorem airom_saltedKhPrf_zero_ro_le {S m P : ℕ}
    (A : SaltedKhPrfAdversary Salt X G State S) (hA : A.IsQueryBounded 0)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedKhPrfRealGame (q := q) m A) (saltedKhPrfIdealGame m A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (q : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (m : ℝ) / (P : ℝ) + (2 : ℝ) ^ (-slack) := by
  rw [saltedKhPrfRealGame, saltedKhPrfIdealGame]
  simpa only [mul_zero, zero_add] using
    airom_to_bfrom_distinguish_of_le (saltedKhPrfRealExperiment (q := q) m)
      (saltedKhPrfIdealExperiment m)
      (fun _ hB => by simpa using isQueryBounded_saltedKhPrfRealExperiment (q := q) (m := m) hB)
      (fun _ hB => (isQueryBounded_saltedKhPrfIdealExperiment (m := m) hB).mono
        (by omega))
      A hA hP hslack fun O σ => bfrom_saltedKhPrf_zero_le O (hA.online_bounded σ)

/-- Unconditional pure-ROM zero-RO-query (`S = 0, T = 0`) single-key PRF bound: `1 / q`. -/
public theorem airom_saltedKhPrf_zero_ro_zero_advice_le {m : ℕ}
    (A : SaltedKhPrfAdversary Salt X G State 0) (hA : A.IsQueryBounded 0) :
    (Game.advantage (saltedKhPrfRealGame (q := q) m A) (saltedKhPrfIdealGame m A) : ℝ) ≤
      1 / (q : ℝ) := by
  rw [saltedKhPrfRealGame, saltedKhPrfIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, zero_add] using
    bfrom_saltedKhPrf_zero_le (q := q) (P := 0) ⟨∅, le_rfl, fun _ => 0⟩
      (hA.online_bounded Fin.elim0)

/-- Intermediate reduction step (`#25914`): concrete `(S, T)`-`AI-ROM` related-key PRF bound
conditioned on `saltedKhPrfDDHRealGame` vs `saltedKhPrfDDHRandGame` for `rkToSingle`. -/
public theorem airom_saltedKhPrfRk_le_of_ddh_le {S m T P : ℕ} {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (A : SaltedKhPrfRkAdversary q Salt X G State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_ddh : ℝ} (hslack : 0 < slack)
    (hDDH : ∀ (O : BitFixingOracle (Salt × X) G P) (σ : BitString S),
      (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O (rkToSingle (A.online σ)))
        (saltedKhPrfDDHRandGame (q := q) g m O (rkToSingle (A.online σ))) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedKhPrfRkRealGame m A) (saltedKhPrfRkIdealGame m A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) + ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((m + 1) * T + m : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_distinguish_of_le (saltedKhPrfRkRealExperiment m)
    (saltedKhPrfRkIdealExperiment m)
    (fun _ hB => isQueryBounded_saltedKhPrfRkRealExperiment hB)
    (fun _ hB => isQueryBounded_saltedKhPrfRkIdealExperiment hB)
    A hA hP hslack fun O σ =>
      (bfrom_saltedKhPrfRk_le hg O (A.online σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDDH O σ) (by positivity)))

/-- Intermediate reduction step (`#25914`): junk-free pure-ROM (`S = 0`) related-key PRF bound. -/
public theorem airom_saltedKhPrfRk_zero_le_of_ddh_le {m : ℕ} {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (A : SaltedKhPrfRkAdversary q Salt X G State 0) {eps_ddh : ℝ}
    (hDDH : (Game.advantage
      (saltedKhPrfDDHRealGame (q := q) g m ⟨∅, le_rfl, fun _ => 0⟩
        (rkToSingle (A.online Fin.elim0)))
      (saltedKhPrfDDHRandGame (q := q) g m ⟨∅, le_rfl, fun _ => 0⟩
        (rkToSingle (A.online Fin.elim0)))
      : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedKhPrfRkRealGame m A) (saltedKhPrfRkIdealGame m A) : ℝ) ≤
      ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh := by
  classical
  rw [saltedKhPrfRkRealGame, saltedKhPrfRkIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedKhPrfRk_le (P := 0) (m := m) hg ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)
  simp only [Nat.cast_zero, zero_div, mul_zero, zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left hDDH (by positivity))

/-- Intermediate reduction step (`#25914`): concrete `(S, T)`-`AI-ROM` shared-salt `nKeys`-key
PRF bound conditioned on DDH for `mkToSingle`. -/
public theorem airom_saltedKhPrfMk_le_of_ddh_le {S m T P : ℕ} {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (A : SaltedKhPrfMkAdversary nKeys Salt X G State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_ddh : ℝ} (hslack : 0 < slack)
    (hDDH : ∀ (O : BitFixingOracle (Salt × X) G P) (σ : BitString S)
      (j : Fin nKeys) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G),
      (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O (mkToSingle m j.val k f (A.online σ)))
        (saltedKhPrfDDHRandGame (q := q) g m O (mkToSingle m j.val k f (A.online σ))) : ℝ) ≤
      eps_ddh) :
    (Game.advantage (saltedKhPrfMkRealGame (q := q) m A)
      (saltedKhPrfMkIdealGame (q := q) m A) : ℝ) ≤
      (nKeys : ℝ) * (2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((m + 1) * T + m : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  classical
  exact airom_to_bfrom_distinguish_of_le (saltedKhPrfMkRealExperiment (q := q) m)
    (saltedKhPrfMkIdealExperiment (q := q) m)
    (fun _ hB => isQueryBounded_saltedKhPrfMkRealExperiment hB)
    (fun _ hB => isQueryBounded_saltedKhPrfMkIdealExperiment hB)
    A hA hP hslack fun O σ => bfrom_saltedKhPrfMk_le hg O (A.online σ) (hDDH O σ)

/-- Intermediate reduction step (`#25914`): junk-free pure-ROM (`S = 0`) shared-salt multi-key
PRF bound. -/
public theorem airom_saltedKhPrfMk_zero_le_of_ddh_le {m : ℕ} {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (A : SaltedKhPrfMkAdversary nKeys Salt X G State 0) {eps_ddh : ℝ}
    (hDDH : ∀ (j : Fin nKeys) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G),
      (Game.advantage
        (saltedKhPrfDDHRealGame (q := q) g m ⟨∅, le_rfl, fun _ => 0⟩
          (mkToSingle m j.val k f (A.online Fin.elim0)))
        (saltedKhPrfDDHRandGame (q := q) g m ⟨∅, le_rfl, fun _ => 0⟩
          (mkToSingle m j.val k f (A.online Fin.elim0))) : ℝ) ≤ eps_ddh) :
    (Game.advantage (saltedKhPrfMkRealGame (q := q) m A)
      (saltedKhPrfMkIdealGame (q := q) m A) : ℝ) ≤
      (nKeys : ℝ) * (((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh) := by
  classical
  rw [saltedKhPrfMkRealGame, saltedKhPrfMkIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  simpa only [Nat.cast_zero, zero_div, mul_zero, zero_add] using
    bfrom_saltedKhPrfMk_le (P := 0) hg ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0) hDDH

/-- Intermediate reduction step (`#25914`): concrete `(S, T)`-`AI-ROM` hashed-output
`CDH`-to-`PRF` bound conditioned on `saltedKhPrfCDHGame`. -/
public theorem airom_saltedKhPrfHashed_le_of_cdh_le [DecidableEq G] {S m T P : ℕ} {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (A : SaltedKhPrfHashedAdversary Salt X G State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_cdh : ℝ} (hslack : 0 < slack)
    (hCDH : ∀ (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P) (σ : BitString S),
      (Game.succProbability (saltedKhPrfCDHGame (q := q) g m T O (A.online σ)) : ℝ) ≤ eps_cdh) :
    (Game.advantage (saltedKhPrfHashedRealGame (q := q) m A)
      (saltedKhPrfHashedIdealGame m A) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((m + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) * eps_cdh +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((m + 1) * T + 2 * m : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedKhPrfHashedRealExperiment (q := q) m)
    (saltedKhPrfHashedIdealExperiment m)
    (fun _ hB => isQueryBounded_saltedKhPrfHashedRealExperiment hB)
    (fun _ hB => (isQueryBounded_saltedKhPrfHashedIdealExperiment hB).mono (Nat.le_add_right _ _))
    A hA hP hslack fun O σ =>
      (bfrom_saltedKhPrfHashed_le hg O (hA.online_bounded σ)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCDH O σ) (by positivity)))

/-- Intermediate reduction step (`#25914`): junk-free pure-ROM (`S = 0`) hashed-output
`CDH`-to-`PRF` bound. -/
public theorem airom_saltedKhPrfHashed_zero_le_of_cdh_le [DecidableEq G] {m T : ℕ} {g : G}
    (hg : Function.Bijective fun k : ZMod q => k • g)
    (A : SaltedKhPrfHashedAdversary Salt X G State 0) (hA : A.IsQueryBounded T) {eps_cdh : ℝ}
    (hCDH : (Game.succProbability
      (saltedKhPrfCDHGame (q := q) g m T ⟨∅, le_rfl, fun _ => 0⟩ (A.online Fin.elim0)) : ℝ) ≤
      eps_cdh) :
    (Game.advantage (saltedKhPrfHashedRealGame (q := q) m A)
      (saltedKhPrfHashedIdealGame m A) : ℝ) ≤
      (((m + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) * eps_cdh := by
  rw [saltedKhPrfHashedRealGame, saltedKhPrfHashedIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedKhPrfHashed_le (P := 0) (m := m) hg ⟨∅, le_rfl, fun _ => 0⟩
    (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCDH (by positivity)))

/-- Unconditional pure-ROM zero-RO-query (`S = 0, T = 0`) hashed-output PRF bound: exact `0`. -/
public theorem airom_saltedKhPrfHashed_zero_ro_zero_advice_le [DecidableEq G] {m : ℕ}
    (A : SaltedKhPrfHashedAdversary Salt X G State 0) (hA : A.IsQueryBounded 0) :
    Game.advantage (saltedKhPrfHashedRealGame (q := q) m A)
      (saltedKhPrfHashedIdealGame m A) = 0 := by
  apply NNReal.eq
  have h : (Game.advantage (saltedKhPrfHashedRealGame (q := q) m A)
      (saltedKhPrfHashedIdealGame m A) : ℝ) ≤ 0 := by
    rw [saltedKhPrfHashedRealGame, saltedKhPrfHashedIdealGame,
      airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
      airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
    simpa only [Nat.cast_zero, zero_div] using
      bfrom_saltedKhPrfHashed_zero_le (q := q) (P := 0) ⟨∅, le_rfl, fun _ => 0⟩
        (hA.online_bounded Fin.elim0)
  exact le_antisymm h (NNReal.coe_nonneg _)

end Concrete

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
