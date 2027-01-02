/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Crypto.Models.AIROM.SaltedSessionResump.ResumpHybrid
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Session Resumption Key IND$ Security in BF-ROM and AI-ROM

Combines the two game hops `bfrom_resump_real_to_mid_le` and `bfrom_resump_mid_to_ideal_le` into
end-to-end `BF-ROM`, pure-ROM (`P = 0`), zero-advice (`S = 0`), `(S, T)`-`AI-ROM` (exponential,
linear, and balanced square-root), and asymptotic `Negligible` cross-session resumption key `IND$`
bounds.

## Main results

* `Cslib.Crypto.AIROM.SaltedSessionResump.bfrom_resump_le`: concrete `(P, T)`-`BF-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedSessionResump.rom_resump_le`: junk-free `P = 0` pure-ROM corollary.
* `Cslib.Crypto.AIROM.SaltedSessionResump.airom_resump_zero_advice_le`: junk-free `S = 0`
  `AI-ROM` corollary.
* `Cslib.Crypto.AIROM.SaltedSessionResump.airom_resump_le_exp`: sharp exponential `AI-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedSessionResump.airom_resump_le`: linearized `AI-ROM` bound.
* `Cslib.Crypto.AIROM.SaltedSessionResump.airom_resump_sqrt_le`: balanced square-root `AI-ROM`
  bound.
* `Cslib.Crypto.AIROM.SaltedSessionResump.negligible_airom_resump`: asymptotic `AI-ROM` security.
-/

namespace Cslib.Crypto.AIROM.SaltedSessionResump

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### `BF-ROM` and Pure-ROM Cross-Session `IND$` Bounds -/

section BFROM

variable {Salt K N RNonce State : Type} {n q P T : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype N] [Nonempty N] [DecidableEq N]
  [Fintype RNonce] [Nonempty RNonce] [DecidableEq RNonce]

/-- **`BF-ROM` Cross-Session Resumption Key `IND$` Bound.** -/
public theorem bfrom_resump_le
    (O : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) P)
    (B : ResumpOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (resumpRealExp q) B)
      (bfromGame O (resumpIdealExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q : ℝ) * (P : ℝ)) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        ((q * q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) := by
  have htri : (Game.advantage (bfromGame O (resumpRealExp q) B)
      (bfromGame O (resumpIdealExp q) B) : ℝ) ≤
      (Game.advantage (bfromGame O (resumpRealExp q) B) (bfromGame O (resumpMidExp q) B) : ℝ) +
        (Game.advantage (bfromGame O (resumpMidExp q) B)
          (bfromGame O (resumpIdealExp q) B) : ℝ) := by
    exact_mod_cast Game.advantage_triangle _ (bfromGame O (resumpMidExp q) B) _
  have h1 := bfrom_resump_real_to_mid_le (q := q) O B hB
  have h2 := bfrom_resump_mid_to_ideal_le (q := q) O B hB
  have h2n : (q : ℝ) / (2 ^ n : ℝ) + ((2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) =
      ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) := by
    push_cast
    ring
  linarith

/-- **Pure-ROM (`P = 0`) Cross-Session Resumption Key `IND$` Corollary.** -/
public theorem rom_resump_le
    (B : ResumpOnline Salt K N RNonce State n) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage
      (evalAgainstOracle (uniformOracle (ResumpDomain Salt K N RNonce n) (BitString n))
        (resumpRealExp q B))
      (evalAgainstOracle (uniformOracle (ResumpDomain Salt K N RNonce n) (BitString n))
        (resumpIdealExp q B)) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        ((q * q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) := by
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  have hb := bfrom_resump_le O0 (q := q) B hB
  rw [bfromGame_eq, bfromGame_eq, BitFixingOracle.toPMF_empty_eq_uniformOracle] at hb
  simpa using hb

end BFROM

/-! ### `AI-ROM` Cross-Session `IND$` Bounds -/

section AIROM

variable {Salt K N RNonce State : Type} {n q P T : ℕ}
  [Fintype Salt] [Nonempty Salt]
  [Fintype K] [Nonempty K]
  [Fintype N] [Nonempty N]
  [Fintype RNonce] [Nonempty RNonce]

/-- **Zero-Advice (`S = 0`) `AI-ROM` Cross-Session Resumption Key `IND$` Corollary.** -/
public theorem airom_resump_zero_advice_le
    (A : ResumpAdversary Salt K N RNonce State n 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (resumpRealGame q A) (resumpIdealGame q A) : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        ((q * q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) := by
  classical
  let O0 : BitFixingOracle (ResumpDomain Salt K N RNonce n) (BitString n) 0 :=
    ⟨∅, le_rfl, fun _ => 0⟩
  have h := bfrom_resump_le O0 (q := q) (A.online fun _ => false) (hA.online_bounded _)
  rw [← airomGame_zero_advice_eq_bfromGame (P := 0) (resumpRealExp q) A
      (fun _ => 0) (fun _ => false),
    ← airomGame_zero_advice_eq_bfromGame (P := 0) (resumpIdealExp q) A
      (fun _ => 0) (fun _ => false)] at h
  unfold resumpRealGame resumpIdealGame
  refine (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage ?_ ?_))).trans
    (by simpa using h)
  · exact airomGame_congr_decEq _ _ _ _
  · exact airomGame_congr_decEq _ _ _ _

/-- **Exponential `AI-ROM` Cross-Session Resumption Key `IND$` Bound.** -/
public theorem airom_resump_le_exp {S : ℕ}
    (A : ResumpAdversary Salt K N RNonce State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (resumpRealGame q A) (resumpIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q : ℝ) * (P : ℝ)) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        ((q * q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) *
          (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) := by
  classical
  have h := airom_to_bfrom_distinguish_exp_of_le (resumpRealExp q) (resumpIdealExp q)
    (fun _ hB => isQueryBounded_resumpRealExp hB)
    (fun _ hB => isQueryBounded_resumpIdealExp hB)
    A hA hP hslack (fun O σ => bfrom_resump_le O (A.online σ) (hA.online_bounded σ))
  unfold resumpRealGame resumpIdealGame
  refine (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage ?_ ?_))).trans h
  · exact airomGame_congr_decEq _ _ _ _
  · exact airomGame_congr_decEq _ _ _ _

/-- **Linearized `AI-ROM` Cross-Session Resumption Key `IND$` Bound.** -/
public theorem airom_resump_le {S : ℕ}
    (A : ResumpAdversary Salt K N RNonce State n S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (resumpRealGame q A) (resumpIdealGame q A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        ((q : ℝ) * (P : ℝ)) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        ((q * q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have h1 := airom_resump_le_exp (q := q) (P := P) A hA hP hslack
  have h2 := Real.add_one_le_exp
    (-(Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ)))
  have h3 : 2 * (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ)) =
      2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ) := by ring
  linarith

/-- **Balanced Square-Root `AI-ROM` Cross-Session Resumption Key `IND$` Bound.** -/
public theorem airom_resump_sqrt_le {S : ℕ}
    (A : ResumpAdversary Salt K N RNonce State n S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (resumpRealGame q A) (resumpIdealGame q A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt ((((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ)) *
          (1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (q : ℝ) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ)))) +
        (1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (q : ℝ) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ))) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
        ((q * q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  let coeff : ℝ := 1 / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
    (q : ℝ) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ))
  have hcoeff_pos : 0 < coeff := add_pos_of_pos_of_nonneg
    (by
      have hSalt_pos : (0 : ℝ) < Fintype.card Salt := by
        exact_mod_cast Fintype.card_pos (α := Salt)
      have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
      positivity)
    (by positivity)
  have h := airom_sqrt_of_exp_le
    (adv := (Game.advantage (resumpRealGame q A) (resumpIdealGame q A) : ℝ))
    (SK := coeff⁻¹)
    (num := ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ))
    (rest := (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
      ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ n : ℝ) +
      ((q.choose 2 : ℕ) : ℝ) / (Fintype.card N : ℝ) +
      ((q * q.choose 2 : ℕ) : ℝ) / (Fintype.card RNonce : ℝ))
    (slack := slack) (inv_pos.mpr hcoeff_pos) (by positivity) fun P hP => by
      have hp := airom_resump_le_exp (q := q) (P := P) A hA hP hslack
      have h1 : (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          ((q : ℝ) * (P : ℝ)) / ((Fintype.card Salt : ℝ) * (2 ^ n : ℝ)) =
          (P : ℝ) / coeff⁻¹ := by
        dsimp [coeff]
        rw [div_inv_eq_mul]
        ring
      have h2 : Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ) / (P : ℝ) =
          Real.log 2 * (((S : ℝ) + slack) * (((q + 1) * (T + 3) : ℕ) : ℝ)) / (P : ℝ) := by ring
      rw [h1, h2] at hp
      exact hp.trans_eq (by ring)
  dsimp only [coeff] at h
  simpa only [div_inv_eq_mul, one_mul, add_assoc] using h

end AIROM

/-! ### Asymptotic `AI-ROM` Cross-Session Resumption Key `IND$` Security -/

section Asymptotic

variable {Salt K N RNonce State : ℕ → Type} {len S q T : ℕ → ℕ}
  [∀ lam, Fintype (Salt lam)] [∀ lam, Nonempty (Salt lam)]
  [∀ lam, Fintype (K lam)] [∀ lam, Nonempty (K lam)]
  [∀ lam, Fintype (N lam)] [∀ lam, Nonempty (N lam)]
  [∀ lam, Fintype (RNonce lam)] [∀ lam, Nonempty (RNonce lam)]

private theorem resump_err_le (q T KCard NCard RCard len lam : ℕ)
    (hKn : 2 ^ lam ≤ KCard) (hNn : 2 ^ lam ≤ NCard) (hRn : 2 ^ lam ≤ RCard)
    (hLenn : lam ≤ len) :
    (((q + 1) * T : ℕ) : ℝ) / (KCard : ℝ) +
        ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ len : ℝ) +
        ((q.choose 2 : ℕ) : ℝ) / (NCard : ℝ) +
        ((q * q.choose 2 : ℕ) : ℝ) / (RCard : ℝ) ≤
      (((q + 1) * T + (q + 2 * q * (q + 1) * (T + 1)) + q * q + q * (q * q) : ℕ) : ℝ) /
        (2 : ℝ) ^ lam := by
  have hch : q.choose 2 ≤ q * q := Nat.choose_two_right q ▸
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have ht1 : (((q + 1) * T : ℕ) : ℝ) / (KCard : ℝ) ≤
      (((q + 1) * T : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hKn)
  have ht2 : ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 ^ len : ℝ) ≤
      ((q + 2 * q * (q + 1) * (T + 1) : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right two_pos hLenn)
  have ht3 : ((q.choose 2 : ℕ) : ℝ) / (NCard : ℝ) ≤ ((q * q : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hch) (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hNn))
  have ht4 : ((q * q.choose 2 : ℕ) : ℝ) / (RCard : ℝ) ≤
      ((q * (q * q) : ℕ) : ℝ) / (2 : ℝ) ^ lam :=
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left q hch)
      (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hRn))
  exact (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4).trans_eq (by
    push_cast
    simp only [add_div])

/-- **Asymptotic `AI-ROM` Cross-Session Resumption Key `IND$` Security.** Uses
`PolyLift.negligible_of_airom_poly` with sharp `Filter.Eventually` hypotheses. -/
public theorem negligible_airom_resump
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible fun lam =>
      (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)))
    (hSaltLen : Negligible fun lam =>
      ((S lam * q lam : ℕ) : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (2 ^ len lam : ℝ≥0)))
    (hK : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (K lam))
    (hN : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (N lam))
    (hRNonce : ∀ᶠ lam in Filter.atTop, 2 ^ lam ≤ Fintype.card (RNonce lam))
    (hLen : ∀ᶠ lam in Filter.atTop, lam ≤ len lam)
    (A : ∀ lam, ResumpAdversary (Salt lam) (K lam) (N lam) (RNonce lam) (State lam)
      (len lam) (S lam))
    (hA : ∀ᶠ lam in Filter.atTop, (A lam).IsQueryBounded (T lam)) :
    Negligible (fun lam =>
      Game.advantage (resumpRealGame (q lam) (A lam)) (resumpIdealGame (q lam) (A lam))) := by
  let polyErr : ℕ → ℕ := fun lam => (q lam + 1) * T lam +
    (q lam + 2 * q lam * (q lam + 1) * (T lam + 1)) + q lam * q lam + q lam * (q lam * q lam)
  have hpolyErr : PolynomiallyBounded polyErr := by fun_prop
  let ε : ℕ → ℕ → ℝ≥0 := fun _ lam => (polyErr lam : ℝ≥0) / (2 : ℝ≥0) ^ lam
  have hε : ∀ d, Negligible (ε d) := fun _ => by
    simp only [ε, polyErr]
    negligible
  let denom : ℕ → ℝ≥0 := fun lam =>
    (1 / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)) +
      (q lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (2 ^ len lam : ℝ≥0)))⁻¹
  have hSD : Negligible fun lam => (S lam : ℝ≥0) / denom lam := by
    have heq : (fun lam => (S lam : ℝ≥0) / denom lam) = fun lam =>
        (S lam : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (Fintype.card (K lam) : ℝ≥0)) +
          ((S lam * q lam : ℕ) : ℝ≥0) / ((Fintype.card (Salt lam) : ℝ≥0) * (2 ^ len lam : ℝ≥0)) :=
      funext fun lam => by
        dsimp [denom]
        rw [div_inv_eq_mul, mul_add]
        push_cast
        ring
    rw [heq]
    exact hSK.add hSaltLen
  refine negligible_of_airom_poly (T_exp := fun lam => (q lam + 1) * (T lam + 3))
    (denom := denom) (ε := ε) (c := 1) (by fun_prop)
    (fun lam => Nat.mul_pos (Nat.succ_pos _) (by omega)) hSD hε (fun d => ?_) (fun d => ?_)
  · filter_upwards [hK, hN, hRNonce, hLen, hA] with lam hKn hNn hRn hLenn hAn hS0
    have hstep {s : ℕ} (hs : s = 0)
        (An : ResumpAdversary (Salt lam) (K lam) (N lam) (RNonce lam) (State lam) (len lam) s)
        (hAn' : An.IsQueryBounded (T lam)) :
        (Game.advantage (resumpRealGame (q lam) An) (resumpIdealGame (q lam) An) : ℝ) ≤
          ((1 : ℝ≥0) : ℝ) * (ε d lam : ℝ) := by
      subst hs
      rw [NNReal.coe_one, one_mul]
      have h0 := airom_resump_zero_advice_le (q := q lam) An hAn'
      have herr := resump_err_le (q lam) (T lam) (Fintype.card (K lam))
        (Fintype.card (N lam)) (Fintype.card (RNonce lam)) (len lam) lam hKn hNn hRn hLenn
      simp only [ε, polyErr, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
      push_cast at h0 herr ⊢
      linarith
    exact hstep hS0 (A lam) hAn
  · filter_upwards [hK, hN, hRNonce, hLen, hA] with lam hKn hNn hRn hLenn hAn _
    set P : ℕ := (lam + 1) ^ (d + 1) * (S lam + lam + 1) * ((q lam + 1) * (T lam + 3))
    have hP : 1 ≤ P := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.mul_pos (Nat.succ_pos _) (by omega))
    have hb := airom_resump_le (q := q lam) (P := P) (A lam) hAn hP
      (slack := ((lam + 1 : ℕ) : ℝ)) (by positivity)
    have herr := resump_err_le (q lam) (T lam) (Fintype.card (K lam))
      (Fintype.card (N lam)) (Fintype.card (RNonce lam)) (len lam) lam hKn hNn hRn hLenn
    have hden : (P : ℝ) / ((Fintype.card (Salt lam) : ℝ) * (Fintype.card (K lam) : ℝ)) +
        ((q lam : ℝ) * (P : ℝ)) / ((Fintype.card (Salt lam) : ℝ) * (2 ^ len lam : ℝ)) =
        (P : ℝ) / (denom lam : ℝ) := by
      dsimp [denom]
      push_cast [div_inv_eq_mul]
      ring
    dsimp only [P] at hb hden ⊢
    simp only [ε, polyErr, NNReal.coe_one, one_mul, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat]
    push_cast at hb herr hden ⊢
    linarith

end Asymptotic

end Cslib.Crypto.AIROM.SaltedSessionResump
