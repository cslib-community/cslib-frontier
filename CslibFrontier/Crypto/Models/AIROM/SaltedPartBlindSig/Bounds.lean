/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.OmInv
import CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete, Pure-ROM, and Asymptotic `AI-ROM` Bounds for Salted Partially Blind Signatures

Lifts the tight `(P, T)`-`BF-ROM` tag-isolated one-more unforgeability (`OMUF`) and key-only
(`KOA`) reductions from `CslibFrontier.Crypto.Models.AIROM.SaltedPartBlindSig.Reduction` through
bit-fixing presampling (`Cslib.Crypto.AIROM.airom_to_bfrom_search_of_le`) to concrete
`(S, T)`-`AI-ROM` bounds, junk-free `S = 0` pure-ROM corollaries, an unconditional `T = 0`
square-root `AI-ROM` bound, and sharp `Filter.Eventually` `Negligible` lifts without spurious
`(d : Nat)` budget inflation.

The `T >= 1` theorems below are reduction steps rather than standalone computational security
theorems: each assumes a bound (`hInv` / `hInvBound`) directly on the proof-built lazy
one-more-inversion game (`saltedPbsOmInvGame` / `saltedPbsZeroSignInvGame`), without an adversary
efficiency class or inverter efficiency witness. Standalone computational one-more-inversion
security remains open. For `T >= 1`, `hInvBound` requires `P n < |G n|` (when `P n >= |G n|` and
`PK = Unit`, a bit-fixing oracle can encode inverses on an auxiliary salt `a0 != a`).

## Main results

* `Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsOmuf_le_of_omInv_le`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsOmuf_le_two_of_omInv_le`: concrete
  `(S, T)`-`AI-ROM` tag-isolated OMUF reduction steps.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsOmuf_zero_queries_sqrt_le`: unconditional
  `T = 0` square-root `AI-ROM` tag-isolated OMUF bound.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsKoa_le_of_inv_le`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsKoa_le_two_of_inv_le`: concrete
  `(S, T)`-`AI-ROM` KOA reduction steps.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsOmuf_zero_advice_le`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.airom_saltedPbsKoa_zero_advice_le`: junk-free `S = 0`
  pure-ROM corollaries against `saltedPbsPureRomOmInvGame` / `saltedPbsPureRomZeroSignInvGame`.
* `Cslib.Crypto.AIROM.SaltedPartBlindSig.negligible_airom_saltedPbsOmuf_of_omInv_le`,
  `Cslib.Crypto.AIROM.SaltedPartBlindSig.negligible_airom_saltedPbsKoa_of_inv_le`: sharp
  asymptotic `Negligible` reduction steps with `Filter.Eventually` hypotheses and single linear
  presampling budget.
-/

namespace Cslib.Crypto.AIROM.SaltedPartBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Pure-ROM Bounds -/

section ConcreteBounds

variable {PK Salt Info M G State : Type}
  [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Info] [DecidableEq Info] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem exp_log_two_le_two {S T_exp P : ℕ} {slack : ℝ} (hslack : 0 < slack)
    (hT : 0 < T_exp) (hregime : ((S : ℝ) + slack) * (T_exp : ℝ) ≤ (P : ℝ)) :
    1 ≤ P ∧ Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ)) ≤ 2 := by
  have hT_pos : (0 : ℝ) < (T_exp : ℝ) := by exact_mod_cast hT
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨hP, ?_⟩
  calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (T_exp : ℝ) / (P : ℝ))
      ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
    _ = 2 := Real.exp_log two_pos

/-- Reduction step (not a standalone computational security theorem): lifts the tight
`(P, T)`-`BF-ROM` tag-isolated OMUF reduction `bfrom_saltedPbsOmuf_le` through bit-fixing
presampling assuming `hInv` directly on the proof-built lazy one-more-inversion game
`saltedPbsOmInvGame` (no adversary efficiency class or inverter efficiency witness). Standalone
computational OM-INV security remains open; for `T >= 1`, `hInv` requires `P < |G|`. -/
public theorem airom_saltedPbsOmuf_le_of_omInv_le {S q T P : ℕ}
    (f : PK → Info → (G ≃+ G))
    (A : SaltedPBSAdversary PK Salt Info M G State S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P) (σ : BitString S),
      (Game.succProbability (saltedPbsOmInvGame (fun p i x => f p i x)
        (fun p i x => (f p i).symm x) q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (saltedPbsOmufGame f q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ) + eps_inv) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedPbsOmufExperiment f q)
    (fun _ hB => isQueryBounded_saltedPbsOmufExperiment f hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedPbsOmuf_le f O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (hInv O σ) _)

/-- Reduction step (not a standalone computational security theorem): specializes
`airom_saltedPbsOmuf_le_of_omInv_le` to the standard presampling regime
`(S + slack) * ((q + 1) * (T + 1)) <= P`, giving multiplicative factor `2`. Assumes `hInv`
directly on `saltedPbsOmInvGame`; standalone computational OM-INV security remains open. -/
public theorem airom_saltedPbsOmuf_le_two_of_omInv_le {S q T P : ℕ}
    (f : PK → Info → (G ≃+ G))
    (A : SaltedPBSAdversary PK Salt Info M G State S) (hA : A.IsQueryBounded T)
    {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P) (σ : BitString S),
      (Game.succProbability (saltedPbsOmInvGame (fun p i x => f p i x)
        (fun p i x => (f p i).symm x) q T O (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (saltedPbsOmufGame f q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ) + eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.mul_pos (Nat.succ_pos q) (Nat.succ_pos T))
    hregime
  have hε : 0 ≤ eps_inv := le_trans (NNReal.coe_nonneg _)
    (hInv ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_saltedPbsOmuf_le_of_omInv_le f A hA hP hslack hInv).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Unconditional Zero-Query `AI-ROM` Square-Root OMUF Bound.** For every `(S, 0)`-`AI-ROM`
adversary making zero online random-oracle queries (and arbitrarily many `q` adaptive blind
signing queries), tag-isolated OMUF probability is unconditionally bounded by
`2 * (sqrt(((S + slack) * (q + 1)) / |Salt|) + 1 / |Salt| + 1 / |G|) + 2 ^ (-slack)` with no
computational assumption on `f`. -/
public theorem airom_saltedPbsOmuf_zero_queries_sqrt_le {S q : ℕ}
    (f : PK → Info → (G ≃+ G))
    (A : SaltedPBSAdversary PK Salt Info M G State S) (hA : A.IsQueryBounded 0)
    {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedPbsOmufGame f q A) : ℝ) ≤
      2 * (Real.sqrt ((((S : ℝ) + slack) * ((q + 1 : ℕ) : ℝ)) / (Fintype.card Salt : ℝ)) +
          1 / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hSalt_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Salt)
  refine airom_sqrt_of_two_mul_le hSalt_pos (by positivity)
    (NNReal.coe_le_one.mpr (Game.succProbability_le_one _)) (by positivity) fun P _ hnum => ?_
  have hbd := airom_saltedPbsOmuf_le_two_of_omInv_le (T := 0) (P := P) (eps_inv := 0) f A hA
    hslack (by simpa only [Nat.zero_add, mul_one] using hnum) fun O σ => by
      simp [Game.succProbability]
  simpa only [add_zero] using hbd

/-- Reduction step (not a standalone computational security theorem): lifts the tight
`(P, T)`-`BF-ROM` key-only (`KOA`) reduction `bfrom_saltedPbsKoa_le` through bit-fixing presampling
assuming `hInv` directly on the proof-built forward-only game `saltedPbsZeroSignInvGame`. -/
public theorem airom_saltedPbsKoa_le_of_inv_le {S T P : ℕ}
    (f : PK → Info → (G ≃+ G))
    (A : SaltedPBSKoaAdversary PK Salt Info M G S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hInv : ∀ (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P) (σ : BitString S),
      (Game.succProbability (saltedPbsZeroSignInvGame (fun p i x => f p i x) T O
        (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (saltedPbsKoaGame f A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ) + eps_inv) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedPbsKoaExperiment f)
    (fun _ hB => isQueryBounded_saltedPbsKoaExperiment f hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedPbsKoa_le f O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add_right (hInv O σ) _)

/-- Reduction step (not a standalone computational security theorem): specializes
`airom_saltedPbsKoa_le_of_inv_le` to `(S + slack) * (T + 1) <= P`, giving factor `2`. -/
public theorem airom_saltedPbsKoa_le_two_of_inv_le {S T P : ℕ}
    (f : PK → Info → (G ≃+ G))
    (A : SaltedPBSKoaAdversary PK Salt Info M G S) (hA : A.IsQueryBounded T)
    {slack eps_inv : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hInv : ∀ (O : BitFixingOracle (SaltedPBSDomain Salt Info M) G P) (σ : BitString S),
      (Game.succProbability (saltedPbsZeroSignInvGame (fun p i x => f p i x) T O
        (A.online σ)) : ℝ) ≤ eps_inv) :
    (Game.succProbability (saltedPbsKoaGame f A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G : ℝ) + eps_inv) +
        (2 : ℝ) ^ (-slack) := by
  have ⟨hP, hexp⟩ := exp_log_two_le_two hslack (Nat.succ_pos T) hregime
  have hε : 0 ≤ eps_inv := le_trans (NNReal.coe_nonneg _)
    (hInv ⟨∅, Nat.zero_le P, fun _ => 0⟩ (fun _ => false))
  exact (airom_saltedPbsKoa_le_of_inv_le f A hA hP hslack hInv).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp (by positivity)) le_rfl)

/-- **Pure-ROM (`S = 0`) Tight Tag-Isolated OMUF Reduction.** With zero offline advice (`S = 0`),
there is no presampling loss (`P = 0`, no `slack`, no `BitFixingOracle`):
`Pr[OMUF] <= 1 / |G| + Pr[saltedPbsPureRomOmInvGame]`. -/
public theorem airom_saltedPbsOmuf_zero_advice_le {q T : ℕ}
    (f : PK → Info → (G ≃+ G))
    (A : SaltedPBSAdversary PK Salt Info M G State 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedPbsOmufGame f q A) : ℝ) ≤
      1 / (Fintype.card G : ℝ) +
        (Game.succProbability (saltedPbsPureRomOmInvGame (fun p i x => f p i x)
          (fun p i x => (f p i).symm x) q T A) : ℝ) := by
  let O₀ : BitFixingOracle (SaltedPBSDomain Salt Info M) G 0 := ⟨∅, le_rfl, fun _ => 0⟩
  have heq : saltedPbsOmufGame f q A =
      bfromGame O₀ (saltedPbsOmufExperiment f q) (A.online fun _ => false) :=
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedPbsOmufExperiment f q) A (fun _ => 0) _
  have hinv := saltedPbsOmInvGame_empty_eq_pureRom (P := 0) (fun p i x => f p i x)
    (fun p i x => (f p i).symm x) q T (fun _ => 0) A
  have hbf := bfrom_saltedPbsOmuf_le (q := q) f O₀ (A.online fun _ => false) (hA.online_bounded _)
  rw [heq, ← hinv]
  simpa using hbf

/-- **Pure-ROM (`S = 0`) Tight Key-Only (`KOA`) Reduction.** With zero offline advice (`S = 0`),
there is no presampling loss: `Pr[KOA] <= 1 / |G| + Pr[saltedPbsPureRomZeroSignInvGame]`. -/
public theorem airom_saltedPbsKoa_zero_advice_le {T : ℕ}
    (f : PK → Info → (G ≃+ G))
    (A : SaltedPBSKoaAdversary PK Salt Info M G 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedPbsKoaGame f A) : ℝ) ≤
      1 / (Fintype.card G : ℝ) +
        (Game.succProbability
          (saltedPbsPureRomZeroSignInvGame (fun p i x => f p i x) T A) : ℝ) := by
  let O₀ : BitFixingOracle (SaltedPBSDomain Salt Info M) G 0 := ⟨∅, le_rfl, fun _ => 0⟩
  have heq : saltedPbsKoaGame f A =
      bfromGame O₀ (saltedPbsKoaExperiment f) (A.online fun _ => false) :=
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedPbsKoaExperiment f) A (fun _ => 0) _
  have hinv := saltedPbsZeroSignInvGame_empty_eq_pureRom (P := 0) (fun p i x => f p i x)
    T (fun _ => 0) A
  have hbf := bfrom_saltedPbsKoa_le f O₀ (A.online fun _ => false) (hA.online_bounded _)
  rw [heq, ← hinv]
  simpa using hbf

end ConcreteBounds

/-! ### Sharp Asymptotic `AI-ROM` Lifts -/

section Asymptotic

private theorem negligible_of_airom_pbs_bound {Salt G : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Fintype (G n)]
    {S polyQ : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0} {g : ℕ → Game}
    (hpolyQ : PolynomiallyBounded polyQ)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hG : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G n))
    (hInv : Negligible eps_inv)
    (hbound : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) +
          1 / (Fintype.card (G n) : ℝ) + (eps_inv n : ℝ)) +
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) :
    Negligible (fun n => Game.succProbability (g n)) := by
  let polyD : ℕ → ℕ := fun n => (n + 1) * polyQ n + 1
  have hpolyD : PolynomiallyBounded polyD :=
    ((PolynomiallyBounded.id.add (.const 1)).mul hpolyQ).add (.const 1)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (g n) : ℝ) ≤
        2 * ((polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyD n : ℝ) / (2 : ℝ) ^ n + (eps_inv n : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hSalt, hG, hbound] with n hSaltn hGn hb
    have hS' : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast hSaltn
    have hG' : (2 : ℝ) ^ n ≤ (Fintype.card (G n) : ℝ) := by exact_mod_cast hGn
    have hPeq : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) =
        (polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) := by
      push_cast
      ring
    have hPsplit : (((S n + (n + 1)) * polyQ n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ) ≤
        (polyQ n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (((n + 1) * polyQ n : ℕ) : ℝ) / (2 : ℝ) ^ n := hPeq ▸ by gcongr
    have ht2 : 1 / (Fintype.card (G n) : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hD : (((n + 1) * polyQ n : ℕ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n =
        (polyD n : ℝ) / (2 : ℝ) ^ n := by
      simp only [polyD, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    linarith
  negligible eventually hle

variable {PK Salt Info M G State : ℕ → Type}
  [∀ n, Fintype (PK n)] [∀ n, Nonempty (PK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]

/-- Reduction step (not a standalone computational security theorem): sharp asymptotic `AI-ROM`
tag-isolated OMUF lift using a single linear presampling budget
`P n = (S n + n + 1) * ((q n + 1) * (T n + 1))` (no `(d : Nat)` inflation) and `Filter.Eventually`
hypotheses on `saltedPbsOmInvGame`. Standalone computational OM-INV security remains open; for
`T n >= 1`, `hInvBound` requires `P n < |G n|`. -/
public theorem negligible_airom_saltedPbsOmuf_of_omInv_le {S q T : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hG : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G n))
    (hInv : Negligible eps_inv)
    (f : ∀ n, PK n → Info n → (G n ≃+ G n))
    (A : ∀ n, SaltedPBSAdversary (PK n) (Salt n) (Info n) (M n) (G n) (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPBSDomain (Salt n) (Info n) (M n)) (G n)
          ((S n + (n + 1)) * ((q n + 1) * (T n + 1))))
        (σ : BitString (S n)),
        (Game.succProbability (saltedPbsOmInvGame (fun p i x => f n p i x)
          (fun p i x => (f n p i).symm x) (q n) (T n) O ((A n).online σ)) : ℝ) ≤
          (eps_inv n : ℝ)) :
    Negligible (fun n => Game.succProbability (saltedPbsOmufGame (f n) (q n) (A n))) := by
  refine negligible_of_airom_pbs_bound (Salt := Salt) (G := G) (S := S)
    (polyQ := fun n => (q n + 1) * (T n + 1)) ((hq.add (.const 1)).mul (hT.add (.const 1)))
    hSaltS hSalt hG hInv ?_
  filter_upwards [hInvBound] with n hInvn
  exact airom_saltedPbsOmuf_le_two_of_omInv_le (f n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * ((q n + 1) * (T n + 1)) : ℕ) : ℝ)) hInvn

/-- Reduction step (not a standalone computational security theorem): sharp asymptotic `AI-ROM`
key-only (`KOA`) lift using `P n = (S n + n + 1) * (T n + 1)` and `Filter.Eventually` hypotheses on
`saltedPbsZeroSignInvGame`. Standalone computational inversion security remains open. -/
public theorem negligible_airom_saltedPbsKoa_of_inv_le {S T : ℕ → ℕ} {eps_inv : ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hSalt : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (Salt n))
    (hG : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (G n))
    (hInv : Negligible eps_inv)
    (f : ∀ n, PK n → Info n → (G n ≃+ G n))
    (A : ∀ n, SaltedPBSKoaAdversary (PK n) (Salt n) (Info n) (M n) (G n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded (T n))
    (hInvBound : ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (SaltedPBSDomain (Salt n) (Info n) (M n)) (G n)
          ((S n + (n + 1)) * (T n + 1)))
        (σ : BitString (S n)),
        (Game.succProbability (saltedPbsZeroSignInvGame (fun p i x => f n p i x) (T n) O
          ((A n).online σ)) : ℝ) ≤ (eps_inv n : ℝ)) :
    Negligible (fun n => Game.succProbability (saltedPbsKoaGame (f n) (A n))) := by
  refine negligible_of_airom_pbs_bound (Salt := Salt) (G := G) (S := S)
    (polyQ := fun n => T n + 1) (hT.add (.const 1)) hSaltS hSalt hG hInv ?_
  filter_upwards [hInvBound] with n hInvn
  exact airom_saltedPbsKoa_le_two_of_inv_le (f n) (A n) (hA n)
    (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
    (by cast_linarith : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + 1 : ℕ) : ℝ) ≤
      (((S n + (n + 1)) * (T n + 1) : ℕ) : ℝ)) hInvn

/-! ### Closed Non-Vacuity Witnesses -/

/-- Canonical `n`-bit OMUF non-vacuity witness at `T n = 0` (`Salt n = G n = BitString n`,
`S n = n`, `q n = n`, `eps_inv = 0`). -/
private example {PK Info M State : ℕ → Type}
    [∀ n, Fintype (PK n)] [∀ n, Nonempty (PK n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    (f : ∀ n, PK n → Info n → (BitString n ≃+ BitString n))
    (A : ∀ n, SaltedPBSAdversary (PK n) (BitString n) (Info n) (M n) (BitString n) (State n) n)
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n => Game.succProbability (saltedPbsOmufGame (f n) n (A n))) := by
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  refine negligible_airom_saltedPbsOmuf_of_omInv_le (eps_inv := fun _ => 0)
    (by fun_prop) (by fun_prop) hSaltS
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString])
    (by simp) f A hA (.of_forall fun n O σ => by simp [Game.succProbability])

/-- Large-advice `S n <= 2 ^ n` OMUF non-vacuity witness (`Salt n = BitString (2 * n)`,
`G n = BitString n`, `T n = 0`). -/
private example {PK Info M State : ℕ → Type}
    [∀ n, Fintype (PK n)] [∀ n, Nonempty (PK n)]
    [∀ n, Fintype (Info n)] [∀ n, DecidableEq (Info n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {S : ℕ → ℕ} (hS : ∀ n, S n ≤ 2 ^ n)
    (f : ∀ n, PK n → Info n → (BitString n ≃+ BitString n))
    (A : ∀ n, SaltedPBSAdversary (PK n) (BitString (2 * n)) (Info n) (M n) (BitString n)
      (State n) (S n))
    (hA : ∀ n, (A n).IsQueryBounded 0) :
    Negligible (fun n => Game.succProbability (saltedPbsOmufGame (f n) 1 (A n))) := by
  have hSaltS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (BitString (2 * n)) : ℝ≥0)) := by
    have hle : ∀ n, (S n : ℝ≥0) / (Fintype.card (BitString (2 * n)) : ℝ≥0) ≤
        (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by
      have hcard : (Fintype.card (BitString (2 * n)) : ℝ≥0) = (2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ n := by
        simp [BitString, two_mul, pow_add]
      rw [hcard, ← div_div, div_le_div_iff_of_pos_right (by positivity)]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hS n)
    negligible using hle
  refine negligible_airom_saltedPbsOmuf_of_omInv_le (eps_inv := fun _ => 0)
    (by fun_prop) (by fun_prop) hSaltS
    (.of_forall fun n => by
      simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
    (.of_forall fun n => by simp [BitString]) (by simp) f A hA
    (.of_forall fun n O σ => by simp [Game.succProbability])

/-- Closed `T = 1` concrete `AI-ROM` witness via genuine 1-RO-query `oneQueryConstOnline`
(`Salt = BitString 16`, `G = BitString 8`, `S = 4`, `q = 1`, `T = 1`, `P = 32 < 256 = |G|`,
`slack = 4`, `eps_inv = 1 / 256`, bound `81 / 1024 < 1`). -/
private example :
    let f : Unit → Bool → (BitString 8 ≃+ BitString 8) := fun _ _ => AddEquiv.refl _
    let A : SaltedPBSAdversary Unit (BitString 16) Bool (BitString 4) (BitString 8) Unit 4 :=
      { preprocess := fun _ _ => false
        online := fun _ => oneQueryConstOnline false (fun _ => false) (fun _ => false) }
    (Game.succProbability (saltedPbsOmufGame f 1 A) : ℝ) ≤ 81 / 1024 := by
  intro f A
  have h := airom_saltedPbsOmuf_le_two_of_omInv_le (q := 1) (T := 1) (P := 32)
    (slack := 4) (eps_inv := 1 / 256) f A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c => isQueryBounded_oneQueryConstOnline _ _ _ c)
    (by norm_num) (by norm_num) fun O σ => by
      refine (succProbability_saltedPbsOmInvGame_oneQueryConst (hT := Nat.one_pos)
        (fun p i x => f p i x) (fun p i x => (f p i).symm x) O false (fun _ => false)
        (fun _ => false)).le.trans_eq ?_
      simp [BitString]
  have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
  have hG : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hG, h2pow] at h
  exact le_trans h (by norm_num)

/-- Closed `T = 1` asymptotic `Negligible` witness via `oneQueryConstOnline`
(`Salt n = G n = BitString n`, `S n = n`, `q n = n`, `T n = 1`, `eps_inv n = 1 / 2 ^ n`). -/
private example (f : ∀ n, Unit → Bool → (BitString n ≃+ BitString n)) :
    let A (n : ℕ) : SaltedPBSAdversary Unit (BitString n) Bool Unit (BitString n) Unit n :=
      { preprocess := fun _ _ => false
        online := fun _ => oneQueryConstOnline false () (fun _ => false) }
    Negligible (fun n => Game.succProbability (saltedPbsOmufGame (f n) n (A n))) := by
  intro A
  have hSaltS : Negligible (fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0)) := by
    have hle : ∀ n : ℕ, (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) ≤
        (n : ℝ≥0) / (2 : ℝ≥0) ^ n := fun n => by simp [BitString]
    negligible using hle
  have hInv : Negligible (fun n : ℕ => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
    have hle : ∀ n : ℕ, (1 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := fun _ => le_rfl
    negligible using hle
  refine negligible_airom_saltedPbsOmuf_of_omInv_le
    (eps_inv := fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n) (by fun_prop) (by fun_prop) hSaltS
    (.of_forall fun n => by simp [BitString]) (.of_forall fun n => by simp [BitString]) hInv f A
    (fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ c =>
      isQueryBounded_oneQueryConstOnline _ _ _ c)
    (.of_forall fun n O σ => (succProbability_saltedPbsOmInvGame_oneQueryConst
      (hT := Nat.one_pos) (fun p i x => f n p i x) (fun p i x => (f n p i).symm x)
      O false () (fun _ => false)).le.trans_eq (by simp [BitString]))

/-- Closed `S = 0` pure-ROM witness at `T = 1` via `oneQueryConstOnline` (`<= 1 / 128`). -/
private example :
    let f : Unit → Bool → (BitString 8 ≃+ BitString 8) := fun _ _ => AddEquiv.refl _
    let A : SaltedPBSAdversary Unit (BitString 8) Bool Unit (BitString 8) Unit 0 :=
      { preprocess := fun _ _ => false
        online := fun _ => oneQueryConstOnline false () (fun _ => false) }
    (Game.succProbability (saltedPbsOmufGame f 2 A) : ℝ) ≤ 1 / 128 := by
  intro f A
  have h := airom_saltedPbsOmuf_zero_advice_le (q := 2) (T := 1) f A
    (AIROMAdversary.isQueryBounded_of_forall fun _ c => isQueryBounded_oneQueryConstOnline _ _ _ c)
  rw [← saltedPbsOmInvGame_empty_eq_pureRom (P := 0) (fun p i x => f p i x)
    (fun p i x => (f p i).symm x) 2 1 (fun _ => 0) A,
    succProbability_saltedPbsOmInvGame_oneQueryConst (hT := Nat.one_pos)] at h
  have hG : Fintype.card (BitString 8) = 2 ^ 8 := by simp [BitString]
  rw [hG] at h
  exact le_trans h (by norm_num)

/-- Closed `BF-ROM` witness (`Salt = G = BitString 8`, `P = 4`, `q = 2`, `T = 0`, `<= 5 / 256`). -/
private example :
    let O : BitFixingOracle (SaltedPBSDomain (BitString 8) Bool (BitString 4)) (BitString 8) 4 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let f : Unit → Bool → (BitString 8 ≃+ BitString 8) := fun _ _ => AddEquiv.refl _
    let B : SaltedPBSOnline Unit (BitString 8) Bool (BitString 4) (BitString 8) Unit :=
      fun c => pure (.forge false [⟨fun _ => false, ⟨c.salt, false, 0⟩⟩])
    (Game.succProbability (bfromGame O (saltedPbsOmufExperiment f 2) B) : ℝ) ≤ 5 / 256 := by
  intro O f B
  refine (bfrom_saltedPbsOmuf_le (q := 2) (T := 0) f O B fun _ => .pure _ 0).trans_eq ?_
  simp [BitString]
  norm_num

end Asymptotic

end Cslib.Crypto.AIROM.SaltedPartBlindSig
