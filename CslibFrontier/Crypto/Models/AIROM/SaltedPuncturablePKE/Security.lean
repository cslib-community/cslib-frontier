/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Reduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` and `AI-ROM` Security Bounds for Salted Tag-Puncturable PKE

Reduces adaptive forward-secret `PUN-IND$-CPA` and left-vs-right `PUN-IND-CPA` for salted
tag-puncturable hashed-ElGamal PKE directly to `SaltedECIES.bfrom_saltedECIESRealRand_le` and
`SaltedECIES.bfrom_saltedECIESLR_le` over the reindexed salt space `Salt x Tag` via the internal
module `CslibFrontier.Crypto.Models.AIROM.SaltedPuncturablePKE.Reduction`, canceling `|Tag|` in
the bit-fixing term `P / (|Salt| * q ^ 2)`.

**Scope disclosure (intermediate reduction steps, cf. #25914):** The `(S, T)`-`AI-ROM` and
pure-ROM (`S = 0`) theorems below are intermediate reduction steps, not standalone computational
security theorems. Each assumes a bound (`hcdh`) directly on the proof-built query-extraction game
`saltedPunPKEExtractCDHExperiment` (wrapping `SaltedECIES.saltedECIESExtractCDHExperiment`) for a
computationally unbounded `AIROMAdversary` without an adversary efficiency class or reduction
efficiency certificate. Moreover, for `T >= 1`, `hcdh` requires `P < q`.

## Main results

* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.bfrom_saltedPunPKERealRand_le`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.bfrom_saltedPunPKELR_le`: concrete `(P, T)`-`BF-ROM`
  bounds.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.airom_saltedPunPKERealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.airom_saltedPunPKELR_of_cdh_le`: concrete `(S, T)`-
  `AI-ROM` reduction steps.
* `Cslib.Crypto.AIROM.SaltedPuncturablePKE.airom_saltedPunPKERealRand_zero_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedPuncturablePKE.airom_saltedPunPKELR_zero_of_cdh_le`: junk-free
  `S = 0` pure-ROM corollaries.
-/

namespace Cslib.Crypto.AIROM.SaltedPuncturablePKE

open Cslib.Probability

section ConcreteBounds

variable {Salt Tag G State : Type} {q mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Tag] [Nonempty Tag] [DecidableEq Tag]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

private theorem eval_extract_eq_map {P T : ℕ} {Req : Type} (g : G)
    (O : BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) P)
    (B : SaltedPunPKEOnline Salt Tag G State Req q mLen) :
    evalAgainstOracle (mapBitFixingOracle (punDomainEquiv Salt Tag G).symm O).toPMF
      (SaltedECIES.saltedECIESExtractCDHExperiment (Salt := Salt × Tag) q g T
        (wrapPunToECIES g B)) =
      evalAgainstOracle O.toPMF (saltedPunPKEExtractCDHExperiment q g T B) := by
  have hcancel : mapBitFixingOracle (punDomainEquiv Salt Tag G)
      (mapBitFixingOracle (punDomainEquiv Salt Tag G).symm O) = O := by
    cases O with
    | mk fixed card_le vals =>
      simp only [mapBitFixingOracle, Finset.map_map]
      congr 1
      ext x
      simp
  have h := evalAgainstOracle_reindex (punDomainEquiv Salt Tag G)
    (mapBitFixingOracle (punDomainEquiv Salt Tag G).symm O)
    (SaltedECIES.saltedECIESExtractCDHExperiment (Salt := Salt × Tag) q g T
      (wrapPunToECIES g B))
  rwa [hcancel] at h

private theorem bfrom_pun_le_of_ecies {P T : ℕ} {Req : Type} (c : ℝ) (g : G)
    (O : BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) P)
    (B : SaltedPunPKEOnline Salt Tag G State Req q mLen)
    (expE₀ expE₁ :
      SaltedECIES.SaltedECIESOnline (Salt × Tag) G (WrapPunState Tag G State q) Req mLen →
      ProbOracleComp (fun _ : SaltedECIES.SaltedECIESDomain (Salt × Tag) G => BitString mLen) Bool)
    (expP₀ expP₁ :
      SaltedPunPKEOnline Salt Tag G State Req q mLen →
      ProbOracleComp (fun _ : SaltedPunPKEDomain Salt Tag G => BitString mLen) Bool)
    (hdiff : ∀ (H : SaltedPunPKEDomain Salt Tag G → BitString mLen),
      Pr[ProbComp.eval ((expE₀ (wrapPunToECIES g B)).run fun d =>
          pure (H (punDomainEquiv Salt Tag G d)))] -
      Pr[ProbComp.eval ((expE₁ (wrapPunToECIES g B)).run fun d =>
          pure (H (punDomainEquiv Salt Tag G d)))] =
      (Fintype.card Tag : ℝ)⁻¹ *
        (Pr[ProbComp.eval ((expP₀ B).run fun d => pure (H d))] -
         Pr[ProbComp.eval ((expP₁ B).run fun d => pure (H d))]))
    (hbd : (Game.advantage
      (bfromGame (mapBitFixingOracle (punDomainEquiv Salt Tag G).symm O)
        expE₀ (wrapPunToECIES g B))
      (bfromGame (mapBitFixingOracle (punDomainEquiv Salt Tag G).symm O)
        expE₁ (wrapPunToECIES g B)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card (Salt × Tag) : ℝ) * (q : ℝ) ^ 2) +
        c * (T : ℝ) * (Game.succProbability
          (evalAgainstOracle (mapBitFixingOracle (punDomainEquiv Salt Tag G).symm O).toPMF
            (SaltedECIES.saltedECIESExtractCDHExperiment (Salt := Salt × Tag) q g T
              (wrapPunToECIES g B))) : ℝ)) :
    (Game.advantage (bfromGame O expP₀ B) (bfromGame O expP₁ B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        c * (Fintype.card Tag : ℝ) * (T : ℝ) *
          (Game.succProbability
            (evalAgainstOracle O.toPMF (saltedPunPKEExtractCDHExperiment q g T B)) : ℝ) := by
  have hTpos : (0 : ℝ) < Fintype.card Tag := Nat.cast_pos.mpr Fintype.card_pos
  have heq := bfrom_pun_adv_eq_mul_card g O B expE₀ expE₁ (expP₀ B) (expP₁ B) hdiff
  rw [eval_extract_eq_map g O B, Fintype.card_prod, Nat.cast_mul] at hbd
  rw [bfromGame_eq, bfromGame_eq, heq]
  have hm := mul_le_mul_of_nonneg_left hbd hTpos.le
  calc (Fintype.card Tag : ℝ) * _
      ≤ (Fintype.card Tag : ℝ) *
          ((P : ℝ) / (((Fintype.card Salt : ℝ) * (Fintype.card Tag : ℝ)) * (q : ℝ) ^ 2) +
            c * (T : ℝ) * (Game.succProbability
              (evalAgainstOracle O.toPMF (saltedPunPKEExtractCDHExperiment q g T B)) : ℝ)) := hm
    _ = (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
          c * (Fintype.card Tag : ℝ) * (T : ℝ) * (Game.succProbability
            (evalAgainstOracle O.toPMF (saltedPunPKEExtractCDHExperiment q g T B)) : ℝ) := by
        field_simp [hTpos.ne']

/-- **BF-ROM Salted Tag-Puncturable PKE `PUN-IND$-CPA` Bound.**
Obtained by a tag-guessing reduction to `SaltedECIES.bfrom_saltedECIESRealRand_le` over
`Salt x Tag`, canceling `|Tag|` in the bit-fixing term `P / (|Salt| * q ^ 2)` and incurring a
`|Tag|` factor on the CDH extraction term. -/
public theorem bfrom_saltedPunPKERealRand_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) P)
    (B : SaltedPunPKEOnline Salt Tag G State (BitString mLen) q mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedPunPKERealExp q g id) B)
      (bfromGame O (saltedPunPKERandExp q g) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (Fintype.card Tag : ℝ) * (T : ℝ) *
        (Game.succProbability
          (evalAgainstOracle O.toPMF (saltedPunPKEExtractCDHExperiment q g T B)) : ℝ) :=
  bfrom_pun_le_of_ecies 2 g O B
    (SaltedECIES.saltedECIESRealExp (Salt := Salt × Tag) q g id)
    (SaltedECIES.saltedECIESRandExp (Salt := Salt × Tag) q g)
    (saltedPunPKERealExp q g id) (saltedPunPKERandExp q g)
    (pun_real_rand_diff_eq g id B)
    (SaltedECIES.bfrom_saltedECIESRealRand_le g hg
      (mapBitFixingOracle (punDomainEquiv Salt Tag G).symm O) (wrapPunToECIES g B)
      (isQueryBounded_wrapPunToECIES g hB))

/-- **BF-ROM Salted Tag-Puncturable PKE Left-vs-Right `PUN-IND-CPA` Bound.**
Obtained by a tag-guessing reduction to `SaltedECIES.bfrom_saltedECIESLR_le` over `Salt x Tag`,
charging fixed challenge coordinates once (`P / (|Salt| * q ^ 2)`, with `|Tag|` canceled) and
incurring a `|Tag|` factor on the CDH extraction term. -/
public theorem bfrom_saltedPunPKELR_le {P T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) P)
    (B : SaltedPunPKEOnline Salt Tag G State (BitString mLen × BitString mLen) q mLen)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (bfromGame O (saltedPunPKELRExp q g false) B)
      (bfromGame O (saltedPunPKELRExp q g true) B) : ℝ) ≤
    (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      4 * (Fintype.card Tag : ℝ) * (T : ℝ) *
        (Game.succProbability
          (evalAgainstOracle O.toPMF (saltedPunPKEExtractCDHExperiment q g T B)) : ℝ) :=
  bfrom_pun_le_of_ecies 4 g O B
    (SaltedECIES.saltedECIESLRExp (Salt := Salt × Tag) q g false)
    (SaltedECIES.saltedECIESLRExp (Salt := Salt × Tag) q g true)
    (saltedPunPKELRExp q g false) (saltedPunPKELRExp q g true)
    (pun_lr_diff_eq g B)
    (SaltedECIES.bfrom_saltedECIESLR_le g hg
      (mapBitFixingOracle (punDomainEquiv Salt Tag G).symm O) (wrapPunToECIES g B)
      (isQueryBounded_wrapPunToECIES g hB))

/-- **AI-ROM Salted Tag-Puncturable PKE `PUN-IND$-CPA` Reduction Step.**
Intermediate reduction step (not a standalone computational security theorem): `hcdh` directly
bounds `saltedPunPKEExtractCDHExperiment q g T (A.online σ)` for a computationally unbounded
`AIROMAdversary` with no efficiency class or reduction efficiency certificate; for `T >= 1`, `hcdh`
requires `P < q`. -/
public theorem airom_saltedPunPKERealRand_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedPunPKEAdversary Salt Tag G State (BitString mLen) q mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability
        (evalAgainstOracle O.toPMF
          (saltedPunPKEExtractCDHExperiment q g T (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (saltedPunPKERealGame q g A) (saltedPunPKERandGame q g A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        2 * (Fintype.card Tag : ℝ) * (T : ℝ) * ε) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedPunPKERealExp q g id) (saltedPunPKERandExp q g)
    (fun _ hB => isQueryBounded_saltedPunPKERealExp g id hB)
    (fun _ hB => (isQueryBounded_saltedPunPKERandExp g hB).mono (Nat.le_succ _))
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedPunPKERealRand_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ)
        (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card Tag : ℝ) * (T : ℝ))
      linarith

/-- **AI-ROM Salted Tag-Puncturable PKE Left-vs-Right `PUN-IND-CPA` Reduction Step.**
Intermediate reduction step (not a standalone computational security theorem): `hcdh` directly
bounds `saltedPunPKEExtractCDHExperiment q g T (A.online σ)` for a computationally unbounded
`AIROMAdversary` with no efficiency class or reduction efficiency certificate; for `T >= 1`, `hcdh`
requires `P < q`. -/
public theorem airom_saltedPunPKELR_of_cdh_le {S T P : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedPunPKEAdversary Salt Tag G State (BitString mLen × BitString mLen) q mLen S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack ε : ℝ} (hslack : 0 < slack)
    (hcdh : ∀ (O : BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) P)
      (σ : BitString S),
      (Game.succProbability
        (evalAgainstOracle O.toPMF
          (saltedPunPKEExtractCDHExperiment q g T (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (saltedPunPKELRGame q g false A) (saltedPunPKELRGame q g true A) : ℝ) ≤
      ((P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
        4 * (Fintype.card Tag : ℝ) * (T : ℝ) * ε) +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedPunPKELRExp q g false) (saltedPunPKELRExp q g true)
    (fun _ hB => isQueryBounded_saltedPunPKELRExp g false hB)
    (fun _ hB => isQueryBounded_saltedPunPKELRExp g true hB)
    A hA hP hslack fun O σ => by
      have h := bfrom_saltedPunPKELR_le g hg O (A.online σ) (hA.online_bounded σ)
      have hm := mul_le_mul_of_nonneg_left (hcdh O σ)
        (by positivity : (0 : ℝ) ≤ 4 * (Fintype.card Tag : ℝ) * (T : ℝ))
      linarith

/-- Junk-free pure-ROM (`S = 0`) `PUN-IND$-CPA` reduction step with no presampling budget `P` or
failure `slack`, routed directly through `airomGame_zero_advice_eq_bfromGame`. Intermediate
reduction step (not a standalone computational security theorem, cf. #25914): `hcdh` directly
bounds `saltedPunPKEExtractCDHExperiment q g T (A.online Fin.elim0)` for a computationally unbounded
`AIROMAdversary` with no efficiency class or reduction efficiency certificate. -/
public theorem airom_saltedPunPKERealRand_zero_of_cdh_le {T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedPunPKEAdversary Salt Tag G State (BitString mLen) q mLen 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hcdh : (Game.succProbability (evalAgainstOracle
      (⟨∅, le_rfl, fun _ => 0⟩ :
        BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) 0).toPMF
      (saltedPunPKEExtractCDHExperiment q g T (A.online Fin.elim0))) : ℝ) ≤ ε) :
    (Game.advantage (saltedPunPKERealGame q g A) (saltedPunPKERandGame q g A) : ℝ) ≤
      2 * (Fintype.card Tag : ℝ) * (T : ℝ) * ε := by
  rw [saltedPunPKERealGame, saltedPunPKERandGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedPunPKERealRand_le g hg (⟨∅, le_rfl, fun _ => 0⟩ :
      BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) 0)
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hm := mul_le_mul_of_nonneg_left hcdh
    (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card Tag : ℝ) * (T : ℝ))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans hm

/-- Junk-free pure-ROM (`S = 0`) left-vs-right `PUN-IND-CPA` reduction step with no presampling
budget `P` or failure `slack`, routed directly through `airomGame_zero_advice_eq_bfromGame`.
Intermediate reduction step (not a standalone computational security theorem, cf. #25914): `hcdh`
directly bounds `saltedPunPKEExtractCDHExperiment q g T (A.online Fin.elim0)` for a computationally
unbounded `AIROMAdversary` with no efficiency class or reduction efficiency certificate. -/
public theorem airom_saltedPunPKELR_zero_of_cdh_le {T : ℕ} (g : G)
    (hg : Function.Injective (fun k : ZMod q => k • g))
    (A : SaltedPunPKEAdversary Salt Tag G State (BitString mLen × BitString mLen) q mLen 0)
    (hA : A.IsQueryBounded T) {ε : ℝ}
    (hcdh : (Game.succProbability (evalAgainstOracle
      (⟨∅, le_rfl, fun _ => 0⟩ :
        BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) 0).toPMF
      (saltedPunPKEExtractCDHExperiment q g T (A.online Fin.elim0))) : ℝ) ≤ ε) :
    (Game.advantage (saltedPunPKELRGame q g false A) (saltedPunPKELRGame q g true A) : ℝ) ≤
      4 * (Fintype.card Tag : ℝ) * (T : ℝ) * ε := by
  rw [saltedPunPKELRGame, saltedPunPKELRGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  have h := bfrom_saltedPunPKELR_le g hg (⟨∅, le_rfl, fun _ => 0⟩ :
      BitFixingOracle (SaltedPunPKEDomain Salt Tag G) (BitString mLen) 0)
    (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  have hm := mul_le_mul_of_nonneg_left hcdh
    (by positivity : (0 : ℝ) ≤ 4 * (Fintype.card Tag : ℝ) * (T : ℝ))
  simp only [Nat.cast_zero, zero_div, zero_add] at h
  exact h.trans hm

end ConcreteBounds

end Cslib.Crypto.AIROM.SaltedPuncturablePKE
