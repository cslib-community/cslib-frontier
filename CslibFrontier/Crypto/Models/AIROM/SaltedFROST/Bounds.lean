/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.TargetGames
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedFROST.Reduction
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Concrete and Asymptotic `AI-ROM` Reduction Steps for Salted FROST

Lifts the `(P, T)`-`BF-ROM` bounds `bfrom_frost_le` / `bfrom_frostKoa_le` through the search
presampling theorem `Cslib.Crypto.AIROM.airom_to_bfrom_search_two_of_le` to concrete
`(S, T)`-`AI-ROM` bounds, proves pure-ROM (`S = 0`) corollaries stated against the pure-ROM DLog
target games `frostRomDLogGame` / `frostKoaRomDLogGame`, and lifts both to `Filter.Eventually`
`Negligible` statements along the polynomial-factor bit-fixing budget family
`P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n` of
`Cslib.Crypto.AIROM.negligible_of_airom_poly`.

## Scope

All `T >= 1` statements here are intermediate reduction steps, not standalone computational
discrete-log security theorems. They are conditioned on the success probability of the proof-built
trapdoor-free Bellare-Rogaway forking DLog target games `frostDLogGame` / `frostKoaDLogGame` (and
their pure-ROM versions), which run the simulator `frostSimProg` / `frostKoaSimProg` around a
computationally unbounded adversary; no efficiency class or reduction-efficiency certificate is
attached (see issue #25914). In particular, a bit-fixing oracle can embed a discrete-log table: an
online adversary making `T >= 2` queries (one table read, one challenge query) against an oracle
with about `|F| - 1` fixed points wins the target game with high probability, so a small bound on
the target game needs the presampling ratio `P / |F|` to be small. A bound such as `P < |G|` alone
is not sufficient. The `T = 0` case is unconditional (no DLog term).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.frostRomDLogGame`,
  `Cslib.Crypto.AIROM.SaltedFROST.frostKoaRomDLogGame`: pure-ROM DLog target games of zero-advice
  adversaries.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.airom_frost_le_two_of_dlog_le`,
  `Cslib.Crypto.AIROM.SaltedFROST.airom_frostKoa_le_two_of_dlog_le`: concrete `(S, T)`-`AI-ROM`
  adaptive `EUF-CMA` and key-only `EUF-KOA` bounds.
* `Cslib.Crypto.AIROM.SaltedFROST.airom_frost_zero_le`,
  `Cslib.Crypto.AIROM.SaltedFROST.airom_frostKoa_zero_le`: pure-ROM (`S = 0`) bounds.
* `Cslib.Crypto.AIROM.SaltedFROST.negligible_airom_frost_of_dlog_le`,
  `Cslib.Crypto.AIROM.SaltedFROST.negligible_airom_frostKoa_of_dlog_le`: asymptotic lifts.
-/

namespace Cslib.Crypto.AIROM.SaltedFROST

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing
open scoped NNReal Probability

/-! ### Real-Arithmetic Helpers -/

private theorem tail_mono {T : ℕ} {a b Q x y : ℝ} (hQ : 0 ≤ Q) (hxy : x ≤ y) :
    (if T = 0 then a else b + Real.sqrt (Q * x)) ≤
      (if T = 0 then a else b + Real.sqrt (Q * y)) := by
  split_ifs
  · exact le_rfl
  · exact add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxy hQ))

private theorem frost_tail_le (q T c k : ℕ) (e : ℝ≥0) :
    (if T = 0 then 1 / (k : ℝ)
      else ((q * (q * (T + c + 1))) : ℝ) / (k : ℝ) + (((q + 1) * T + 1 : ℕ) : ℝ) / (k : ℝ) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * (e : ℝ))) ≤
      ((((q * (q * (T + c + 1)) + ((q + 1) * T + 1) : ℕ) : ℝ≥0) * ((k : ℝ≥0))⁻¹ +
        NNReal.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ≥0) * e) : ℝ≥0) : ℝ) := by
  have hk : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
  have hb : (0 : ℝ) ≤ (q : ℝ) * ((q : ℝ) * ((T : ℝ) + (c : ℝ) + 1)) := by positivity
  have hQ : (0 : ℝ) ≤ ((q : ℝ) + 1) * (T : ℝ) := by positivity
  have hs := Real.sqrt_nonneg ((((q : ℝ) + 1) * (T : ℝ) + 1) * (e : ℝ))
  push_cast
  split_ifs
  · rw [one_div]
    nlinarith [mul_nonneg (add_nonneg hb hQ) hk]
  · exact le_of_eq (by ring)

private theorem frostKoa_tail_le (T k : ℕ) (e : ℝ≥0) :
    (if T = 0 then 1 / (k : ℝ)
      else ((T + 1 : ℕ) : ℝ) / (k : ℝ) + Real.sqrt (((T + 1 : ℕ) : ℝ) * (e : ℝ))) ≤
      ((((T + 1 : ℕ) : ℝ≥0) * ((k : ℝ≥0))⁻¹ +
        NNReal.sqrt (((T + 1 : ℕ) : ℝ≥0) * e) : ℝ≥0) : ℝ) := by
  have hk : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
  have hs := Real.sqrt_nonneg (((T : ℝ) + 1) * (e : ℝ))
  push_cast
  split_ifs
  · rw [one_div]
    nlinarith [mul_nonneg (Nat.cast_nonneg T : (0 : ℝ) ≤ T) hk]
  · exact le_of_eq (by ring)

private theorem le_of_two_mul_le {adv P s tail E L r : ℝ}
    (h : adv ≤ 2 * (P / s + tail) + r) (ht : tail ≤ E) (hL : 0 ≤ L) :
    adv ≤ P / (s / 2) + 2 * E + L + r := by
  have hs : P / (s / 2) = 2 * (P / s) := by ring
  linarith

private theorem cast_regime_le (S n d X : ℕ) :
    ((S : ℝ) + ((n + 1 : ℕ) : ℝ)) * (X : ℝ) ≤ (((n + 1) ^ (d + 1) * (S + n + 1) * X : ℕ) : ℝ) := by
  have h1 : 1 ≤ (n + 1) ^ (d + 1) := Nat.one_le_pow _ _ n.succ_pos
  have h2 : (S + (n + 1)) * X ≤ (n + 1) ^ (d + 1) * (S + n + 1) * X :=
    calc (S + (n + 1)) * X = 1 * ((S + n + 1) * X) := by ring
      _ ≤ (n + 1) ^ (d + 1) * ((S + n + 1) * X) := Nat.mul_le_mul_right _ h1
      _ = (n + 1) ^ (d + 1) * (S + n + 1) * X := by ring
  exact_mod_cast h2

private theorem negligible_div_half {S N : ℕ → ℕ}
    (h : Negligible fun n => (S n : ℝ≥0) / (N n : ℝ≥0)) :
    Negligible fun n => (S n : ℝ≥0) / ((N n : ℝ≥0) / 2) := by
  refine (h.const_mul 2).congr' (Filter.Eventually.of_forall fun n => ?_)
  dsimp only
  rw [div_div_eq_mul_div, mul_comm (S n : ℝ≥0) 2, mul_div_assoc]

/-! ### Pure-ROM DLog Target Games -/

section ConcreteAIROM

variable {F Party G Salt M State : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [Fintype Party] [DecidableEq Party]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- Pure-ROM trapdoor-free forking DLog target game of a zero-advice (`S = 0`) adaptive `EUF-CMA`
adversary `A`: the game `frostDLogGame` run against the uniform random oracle (a bit-fixing oracle
without fixed points) and the online stage of `A` on its unique empty advice string. -/
@[expose] public noncomputable def frostRomDLogGame (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (g : G) (q T : ℕ)
    (A : SaltedFrostAdversary F Party G Salt M State params I 0) : Game :=
  frostDLogGame params I J hIJ g q T
    (⟨∅, Nat.zero_le 0, fun _ => 0⟩ : BitFixingOracle (Salt × FrostROInput Party G M) F 0)
    (A.online Fin.elim0)

/-- Pure-ROM trapdoor-free forking DLog target game of a zero-advice (`S = 0`) key-only `EUF-KOA`
adversary `A`: the game `frostKoaDLogGame` run against the uniform random oracle and the online
stage of `A` on its unique empty advice string. -/
@[expose] public noncomputable def frostKoaRomDLogGame (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (g : G) (T : ℕ)
    (A : SaltedFrostKoaAdversary F Party G Salt M params I 0) : Game :=
  frostKoaDLogGame params I J hIJ g T
    (⟨∅, Nat.zero_le 0, fun _ => 0⟩ : BitFixingOracle (Salt × FrostROInput Party G M) F 0)
    (A.online Fin.elim0)

private theorem frostDLogGame_empty_eq {P P' q T : ℕ} (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (B : SaltedFrostOnline F Party G Salt M State params I) :
    frostDLogGame params I J hIJ g q T
        (⟨∅, Nat.zero_le P, fun _ => 0⟩ : BitFixingOracle (Salt × FrostROInput Party G M) F P) B =
      frostDLogGame params I J hIJ g q T
        (⟨∅, Nat.zero_le P', fun _ => 0⟩ : BitFixingOracle (Salt × FrostROInput Party G M) F P')
        B := by
  simp only [frostDLogGame, BitFixingOracle.toPMF_empty_eq_uniformOracle]

private theorem frostKoaDLogGame_empty_eq {P P' T : ℕ} (params : Shamir.Params F Party)
    (I J : Finset Party) (hIJ : I ⊆ J) (g : G)
    (B : SaltedFrostKoaOnline F Party G Salt M params I) :
    frostKoaDLogGame params I J hIJ g T
        (⟨∅, Nat.zero_le P, fun _ => 0⟩ : BitFixingOracle (Salt × FrostROInput Party G M) F P) B =
      frostKoaDLogGame params I J hIJ g T
        (⟨∅, Nat.zero_le P', fun _ => 0⟩ : BitFixingOracle (Salt × FrostROInput Party G M) F P')
        B := by
  simp only [frostKoaDLogGame, BitFixingOracle.toPMF_empty_eq_uniformOracle]

/-! ### Negative Witnesses for the DLog Target Games -/

/-- The `T = 1` guessing adversary wins `frostDLogGame` with positive probability. -/
private example {P q : ℕ} (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    {g : G} (hg : g ≠ 0) (O : BitFixingOracle (Salt × FrostROInput Party G M) F P) (m0 : M) :
    0 < (Game.succProbability (frostDLogGame params I J hIJ g q 1 O
      (frostGuessAdv (State := State) m0 params I)) : ℝ) := by
  rw [succProbability_frostDLogGame_guess Nat.one_pos params I J hIJ hg O m0]
  positivity

/-- The `T = 1` guessing adversary wins `frostKoaDLogGame` with positive probability. -/
private example {P : ℕ} (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    {g : G} (hg : g ≠ 0) (O : BitFixingOracle (Salt × FrostROInput Party G M) F P) (m0 : M) :
    0 < (Game.succProbability (frostKoaDLogGame params I J hIJ g 1 O
      (frostKoaGuessAdv m0 params I)) : ℝ) := by
  rw [succProbability_frostKoaDLogGame_guess Nat.one_pos params I J hIJ hg O m0]
  positivity

/-- The zero-advice `T = 1` guessing adversary wins `frostRomDLogGame` with positive probability. -/
private example {q : ℕ} (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    {g : G} (hg : g ≠ 0) (m0 : M) :
    0 < (Game.succProbability (frostRomDLogGame params I J hIJ g q 1
      ({ preprocess := fun _ _ => false, online := fun _ => frostGuessAdv m0 params I } :
        SaltedFrostAdversary F Party G Salt M State params I 0)) : ℝ) := by
  rw [frostRomDLogGame, succProbability_frostDLogGame_guess Nat.one_pos params I J hIJ hg _ m0]
  positivity

/-- The zero-advice `T = 1` guessing adversary wins `frostKoaRomDLogGame` with positive
probability. -/
private example (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    {g : G} (hg : g ≠ 0) (m0 : M) :
    0 < (Game.succProbability (frostKoaRomDLogGame params I J hIJ g 1
      ({ preprocess := fun _ _ => false, online := fun _ => frostKoaGuessAdv m0 params I } :
        SaltedFrostKoaAdversary F Party G Salt M params I 0)) : ℝ) := by
  rw [frostKoaRomDLogGame, succProbability_frostKoaDLogGame_guess Nat.one_pos params I J hIJ hg _
    m0]
  positivity

/-! ### Concrete `AI-ROM` and Pure-ROM Reduction Steps -/

/-- **Concrete `(S, T)`-`AI-ROM` adaptive `EUF-CMA` reduction step for salted FROST.** Lifts
`bfrom_frost_le` through `airom_to_bfrom_search_two_of_le` whenever
`(S + slack) * ((q + 1) * T + q * (|Party| + 1) + 1) <= P`. For `T = 0` no DLog term appears; for
`T >= 1` the bound is conditioned on `hDLog`, a bound on the DLog target game `frostDLogGame` for
every `P`-bit-fixing oracle and advice string (see the module docstring for why this needs
`P / |F|` small). -/
public theorem airom_frost_le_two_of_dlog_le {S q T P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (A : SaltedFrostAdversary F Party G Salt M State params I S)
    (hA : A.IsQueryBounded T) {slack eps : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) *
      (((q + 1) * T + q * (Fintype.card Party + 1) + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hDLog : ∀ (O : BitFixingOracle (Salt × FrostROInput Party G M) F P) (σ : BitString S),
      (Game.succProbability (frostDLogGame params I J hIJ g q T O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (frostGame params I g q A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
        if T = 0 then 1 / (Fintype.card F : ℝ)
        else ((q * (q * (T + Fintype.card Party + 1))) : ℝ) / (Fintype.card F : ℝ) +
          (((q + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
          Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * eps)) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (frostExp params I g q)
    (fun _ hB => isQueryBounded_frostExp params I g hB) A hA hslack hregime fun O σ =>
      (bfrom_frost_le params I J hIJ hJ hg O (hA.online_bounded σ)).trans
        (add_le_add le_rfl (tail_mono (Nat.cast_nonneg _) (hDLog O σ)))

/-- **Concrete `(S, T)`-`AI-ROM` key-only `EUF-KOA` reduction step for salted FROST.** Lifts
`bfrom_frostKoa_le` through `airom_to_bfrom_search_two_of_le` whenever `(S + slack) * (T + 1) <= P`.
For `T = 0` no DLog term appears; for `T >= 1` the bound is conditioned on `hDLog`, a bound on the
DLog target game `frostKoaDLogGame` for every `P`-bit-fixing oracle and advice string. -/
public theorem airom_frostKoa_le_two_of_dlog_le {S T P : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (A : SaltedFrostKoaAdversary F Party G Salt M params I S)
    (hA : A.IsQueryBounded T) {slack eps : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ))
    (hDLog : ∀ (O : BitFixingOracle (Salt × FrostROInput Party G M) F P) (σ : BitString S),
      (Game.succProbability (frostKoaDLogGame params I J hIJ g T O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (frostKoaGame params I g A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
        if T = 0 then 1 / (Fintype.card F : ℝ)
        else ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
          Real.sqrt (((T + 1 : ℕ) : ℝ) * eps)) +
      (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (frostKoaExp params I g)
    (fun _ hB => isQueryBounded_frostKoaExp params I g hB) A hA hslack hregime fun O σ =>
      (bfrom_frostKoa_le params I J hIJ hJ hg O (hA.online_bounded σ)).trans
        (add_le_add le_rfl (tail_mono (Nat.cast_nonneg _) (hDLog O σ)))

/-- **Pure-ROM (`S = 0`) adaptive `EUF-CMA` reduction step for salted FROST.** A zero-advice
adversary against the uniform random oracle incurs no presampling or salt loss: its forging
probability is bounded by `1 / |F|` for `T = 0`, and for `T >= 1` by the signing-simulation and
forking terms plus `sqrt(Q * Pr[frostRomDLogGame])` with `Q = (q + 1) * T + 1`. -/
public theorem airom_frost_zero_le {q T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (A : SaltedFrostAdversary F Party G Salt M State params I 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (frostGame params I g q A) : ℝ) ≤
      if T = 0 then 1 / (Fintype.card F : ℝ)
      else ((q * (q * (T + Fintype.card Party + 1))) : ℝ) / (Fintype.card F : ℝ) +
        (((q + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) *
          (Game.succProbability (frostRomDLogGame params I J hIJ g q T A) : ℝ)) := by
  have h := bfrom_frost_le (q := q) (T := T) params I J hIJ hJ hg
    (⟨∅, Nat.zero_le 0, fun _ => 0⟩ : BitFixingOracle (Salt × FrostROInput Party G M) F 0)
    (hA.online_bounded Fin.elim0)
  rw [Nat.cast_zero, zero_div, zero_add] at h
  rw [frostGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  exact h

/-- **Pure-ROM (`S = 0`) key-only `EUF-KOA` reduction step for salted FROST.** The forging
probability of a zero-advice adversary is bounded by `1 / |F|` for `T = 0`, and for `T >= 1` by
`(T + 1) / |F| + sqrt((T + 1) * Pr[frostKoaRomDLogGame])`. -/
public theorem airom_frostKoa_zero_le {T : ℕ}
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (A : SaltedFrostKoaAdversary F Party G Salt M params I 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (frostKoaGame params I g A) : ℝ) ≤
      if T = 0 then 1 / (Fintype.card F : ℝ)
      else ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        Real.sqrt (((T + 1 : ℕ) : ℝ) *
          (Game.succProbability (frostKoaRomDLogGame params I J hIJ g T A) : ℝ)) := by
  have h := bfrom_frostKoa_le (T := T) params I J hIJ hJ hg
    (⟨∅, Nat.zero_le 0, fun _ => 0⟩ : BitFixingOracle (Salt × FrostROInput Party G M) F 0)
    (hA.online_bounded Fin.elim0)
  rw [Nat.cast_zero, zero_div, zero_add] at h
  rw [frostKoaGame, airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => 0) Fin.elim0]
  exact h

private theorem frostGame_le_of_advice_eq_zero {S P q T : ℕ} (hS : S = 0)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (A : SaltedFrostAdversary F Party G Salt M State params I S) (hA : A.IsQueryBounded T)
    {eps : ℝ}
    (hDLog : ∀ (O : BitFixingOracle (Salt × FrostROInput Party G M) F P) (σ : BitString S),
      (Game.succProbability (frostDLogGame params I J hIJ g q T O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (frostGame params I g q A) : ℝ) ≤
      if T = 0 then 1 / (Fintype.card F : ℝ)
      else ((q * (q * (T + Fintype.card Party + 1))) : ℝ) / (Fintype.card F : ℝ) +
        (((q + 1) * T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        Real.sqrt ((((q + 1) * T + 1 : ℕ) : ℝ) * eps) := by
  subst hS
  refine (airom_frost_zero_le params I J hIJ hJ hg A hA).trans
    (tail_mono (Nat.cast_nonneg _) ?_)
  rw [frostRomDLogGame, frostDLogGame_empty_eq (P' := P)]
  exact hDLog _ _

private theorem frostKoaGame_le_of_advice_eq_zero {S P T : ℕ} (hS : S = 0)
    (params : Shamir.Params F Party) (I J : Finset Party) (hIJ : I ⊆ J)
    (hJ : J.card = params.threshold) {g : G} (hg : g ≠ 0)
    (A : SaltedFrostKoaAdversary F Party G Salt M params I S) (hA : A.IsQueryBounded T)
    {eps : ℝ}
    (hDLog : ∀ (O : BitFixingOracle (Salt × FrostROInput Party G M) F P) (σ : BitString S),
      (Game.succProbability (frostKoaDLogGame params I J hIJ g T O (A.online σ)) : ℝ) ≤ eps) :
    (Game.succProbability (frostKoaGame params I g A) : ℝ) ≤
      if T = 0 then 1 / (Fintype.card F : ℝ)
      else ((T + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) +
        Real.sqrt (((T + 1 : ℕ) : ℝ) * eps) := by
  subst hS
  refine (airom_frostKoa_zero_le params I J hIJ hJ hg A hA).trans
    (tail_mono (Nat.cast_nonneg _) ?_)
  rw [frostKoaRomDLogGame, frostKoaDLogGame_empty_eq (P' := P)]
  exact hDLog _ _

end ConcreteAIROM

/-! ### Asymptotic `Filter.Eventually` `Negligible` Lifts -/

section Asymptotic

variable {F Party G Salt M State : ℕ → Type}
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, Fintype (Party n)] [∀ n, DecidableEq (Party n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Module (F n) (G n)]
  [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- **Asymptotic `AI-ROM` adaptive `EUF-CMA` reduction step for salted FROST.** Along the
polynomial-factor budget family `P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * T_exp n` with
`T_exp n = (q n + 1) * T n + q n * (|Party n| + 1) + 1`, if every DLog target game
`frostDLogGame` at budget `P_d(n)` is eventually bounded by `eps d n` with each `eps d` negligible,
then the forging probability is negligible. Zero-advice indices use the pure-ROM bound, so no
lower bound on `|Salt n|` beyond `S n / |Salt n|` negligible is needed; `|F n|` enters only through
`1 / |F n|` negligible. This is an intermediate reduction step conditioned on the DLog target game,
not standalone computational DLog security (see the module docstring). -/
public theorem negligible_airom_frost_of_dlog_le {S q T : ℕ → ℕ} {eps : ℕ → ℕ → ℝ≥0}
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hParty : PolynomiallyBounded fun n => Fintype.card (Party n))
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => ((Fintype.card (F n) : ℝ≥0))⁻¹)
    (heps : ∀ d, Negligible (eps d))
    (params : ∀ n, Shamir.Params (F n) (Party n))
    (I J : ∀ n, Finset (Party n)) (hIJ : ∀ n, I n ⊆ J n)
    (hJ : ∀ n, (J n).card = (params n).threshold) (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0)
    (A : ∀ n, SaltedFrostAdversary (F n) (Party n) (G n) (Salt n) (M n) (State n)
      (params n) (I n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hDLog : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × FrostROInput (Party n) (G n) (M n)) (F n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) *
            ((q n + 1) * T n + q n * (Fintype.card (Party n) + 1) + 1)))
        (σ : BitString (S n)),
        Game.succProbability (frostDLogGame (params n) (I n) (J n) (hIJ n) (g n) (q n) (T n) O
          ((A n).online σ)) ≤ eps d n) :
    Negligible fun n => Game.succProbability (frostGame (params n) (I n) (g n) (q n) (A n)) := by
  refine negligible_of_airom_poly (S := S)
    (T_exp := fun n => (q n + 1) * T n + q n * (Fintype.card (Party n) + 1) + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) / 2) (c := 2)
    (ε := fun d n => ((q n * (q n * (T n + Fintype.card (Party n) + 1)) +
        ((q n + 1) * T n + 1) : ℕ) : ℝ≥0) * ((Fintype.card (F n) : ℝ≥0))⁻¹ +
      NNReal.sqrt ((((q n + 1) * T n + 1 : ℕ) : ℝ≥0) * eps d n))
    (by fun_prop) (fun _ => Nat.succ_pos _) (negligible_div_half hSalt) (fun d => ?_)
    (fun d => ?_) (fun d => ?_)
  · exact Negligible.add_fun (hF.polynomiallyBounded_mul (by fun_prop))
      ((heps d).polynomiallyBounded_mul (by fun_prop)).sqrt
  · filter_upwards [hA, hDLog d] with n hAn hDn hS0
    have h := frostGame_le_of_advice_eq_zero hS0 (params n) (I n) (J n) (hIJ n) (hJ n) (hg n)
      (A n) hAn fun O σ => NNReal.coe_le_coe.mpr (hDn O σ)
    have ht := frost_tail_le (q n) (T n) (Fintype.card (Party n)) (Fintype.card (F n)) (eps d n)
    rw [NNReal.coe_ofNat]
    linarith [NNReal.coe_nonneg (((q n * (q n * (T n + Fintype.card (Party n) + 1)) +
        ((q n + 1) * T n + 1) : ℕ) : ℝ≥0) * ((Fintype.card (F n) : ℝ≥0))⁻¹ +
      NNReal.sqrt ((((q n + 1) * T n + 1 : ℕ) : ℝ≥0) * eps d n))]
  · filter_upwards [hA, hDLog d] with n hAn hDn _
    have h := airom_frost_le_two_of_dlog_le (params n) (I n) (J n) (hIJ n) (hJ n) (hg n) (A n)
      hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (cast_regime_le _ _ d _)
      fun O σ => NNReal.coe_le_coe.mpr (hDn O σ)
    dsimp only
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat]
    exact le_of_two_mul_le h (frost_tail_le _ _ _ _ _) (by positivity)

/-- **Asymptotic `AI-ROM` key-only `EUF-KOA` reduction step for salted FROST.** Along the
polynomial-factor budget family `P_d(n) = (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)`, if every
DLog target game `frostKoaDLogGame` at budget `P_d(n)` is eventually bounded by `eps d n` with each
`eps d` negligible, then the forging probability is negligible. Needs no size assumption on
`Party n` and no lower bound on `|Salt n|` beyond `S n / |Salt n|` negligible. This is an
intermediate reduction step conditioned on the DLog target game, not standalone computational DLog
security (see the module docstring). -/
public theorem negligible_airom_frostKoa_of_dlog_le {S T : ℕ → ℕ} {eps : ℕ → ℕ → ℝ≥0}
    (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0))
    (hF : Negligible fun n => ((Fintype.card (F n) : ℝ≥0))⁻¹)
    (heps : ∀ d, Negligible (eps d))
    (params : ∀ n, Shamir.Params (F n) (Party n))
    (I J : ∀ n, Finset (Party n)) (hIJ : ∀ n, I n ⊆ J n)
    (hJ : ∀ n, (J n).card = (params n).threshold) (g : ∀ n, G n) (hg : ∀ n, g n ≠ 0)
    (A : ∀ n, SaltedFrostKoaAdversary (F n) (Party n) (G n) (Salt n) (M n)
      (params n) (I n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n))
    (hDLog : ∀ d : ℕ, ∀ᶠ n in Filter.atTop,
      ∀ (O : BitFixingOracle (Salt n × FrostROInput (Party n) (G n) (M n)) (F n)
          ((n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)))
        (σ : BitString (S n)),
        Game.succProbability (frostKoaDLogGame (params n) (I n) (J n) (hIJ n) (g n) (T n) O
          ((A n).online σ)) ≤ eps d n) :
    Negligible fun n => Game.succProbability (frostKoaGame (params n) (I n) (g n) (A n)) := by
  refine negligible_of_airom_poly (S := S) (T_exp := fun n => T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) / 2) (c := 2)
    (ε := fun d n => ((T n + 1 : ℕ) : ℝ≥0) * ((Fintype.card (F n) : ℝ≥0))⁻¹ +
      NNReal.sqrt (((T n + 1 : ℕ) : ℝ≥0) * eps d n))
    (by fun_prop) (fun _ => Nat.succ_pos _) (negligible_div_half hSalt) (fun d => ?_)
    (fun d => ?_) (fun d => ?_)
  · exact Negligible.add_fun (hF.polynomiallyBounded_mul (by fun_prop))
      ((heps d).polynomiallyBounded_mul (by fun_prop)).sqrt
  · filter_upwards [hA, hDLog d] with n hAn hDn hS0
    have h := frostKoaGame_le_of_advice_eq_zero hS0 (params n) (I n) (J n) (hIJ n) (hJ n) (hg n)
      (A n) hAn fun O σ => NNReal.coe_le_coe.mpr (hDn O σ)
    have ht := frostKoa_tail_le (T n) (Fintype.card (F n)) (eps d n)
    rw [NNReal.coe_ofNat]
    linarith [NNReal.coe_nonneg (((T n + 1 : ℕ) : ℝ≥0) * ((Fintype.card (F n) : ℝ≥0))⁻¹ +
      NNReal.sqrt (((T n + 1 : ℕ) : ℝ≥0) * eps d n))]
  · filter_upwards [hA, hDLog d] with n hAn hDn _
    have h := airom_frostKoa_le_two_of_dlog_le (params n) (I n) (J n) (hIJ n) (hJ n) (hg n)
      (A n) hAn (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (cast_regime_le _ _ d _)
      fun O σ => NNReal.coe_le_coe.mpr (hDn O σ)
    dsimp only
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat]
    exact le_of_two_mul_le h (frostKoa_tail_le _ _ _) (by positivity)

end Asymptotic

/-! ### Closed `T = 1` Non-Vacuity Witnesses -/

private instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- Threshold-`1` Shamir parameters for three parties over `ZMod 257`. -/
private def wParams : Shamir.Params (ZMod 257) (Fin 3) :=
  Shamir.zmodShamirParams (t := 1) (k := 3) (p := 257) (by decide) (by decide)

/-- The `T = 1` guessing adversary with constant advice against `wParams`. -/
private def wAdv (S : ℕ) :
    SaltedFrostAdversary (ZMod 257) (Fin 3) (ZMod 257) (BitString 16) Unit Unit wParams {0} S :=
  { preprocess := fun _ _ => false, online := fun _ => frostGuessAdv () wParams {0} }

/-- The `T = 1` key-only guessing adversary with constant advice against `wParams`. -/
private def wKoaAdv (S : ℕ) :
    SaltedFrostKoaAdversary (ZMod 257) (Fin 3) (ZMod 257) (BitString 16) Unit wParams {0} S :=
  { preprocess := fun _ _ => false, online := fun _ => frostKoaGuessAdv () wParams {0} }

private theorem isQueryBounded_wAdv (S : ℕ) : (wAdv S).IsQueryBounded 1 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem isQueryBounded_wKoaAdv (S : ℕ) : (wKoaAdv S).IsQueryBounded 1 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
    (IsQueryBounded.query _).bind fun _ => .pure _ 0

private theorem sqrt_div_257_lt {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 3) :
    Real.sqrt a / Real.sqrt 257 < 1 / 8 := by
  rw [← Real.sqrt_div ha0, Real.sqrt_lt' (by norm_num)]
  linarith

private theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]

/-- Closed `T = 1` concrete `BF-ROM` witness (`P = 4`, `q = 1`) via `bfrom_frost_le`. -/
private example :
    (Game.succProbability (bfromGame
      (⟨∅, Nat.zero_le 4, fun _ => 0⟩ :
        BitFixingOracle (BitString 16 × FrostROInput (Fin 3) (ZMod 257) Unit) (ZMod 257) 4)
      (frostExp wParams {0} (1 : ZMod 257) 1) ((wAdv 0).online Fin.elim0)) : ℝ) < 1 / 4 := by
  have h := bfrom_frost_le (q := 1) wParams {0} {0} (Finset.Subset.refl _) rfl
    (one_ne_zero : (1 : ZMod 257) ≠ 0)
    (⟨∅, Nat.zero_le 4, fun _ => 0⟩ :
      BitFixingOracle (BitString 16 × FrostROInput (Fin 3) (ZMod 257) Unit) (ZMod 257) 4)
    ((isQueryBounded_wAdv 0).online_bounded Fin.elim0)
  have hg := succProbability_frostDLogGame_guess (State := Unit) (q := 1) Nat.one_pos wParams
    {0} {0} (Finset.Subset.refl _) (one_ne_zero : (1 : ZMod 257) ≠ 0)
    (⟨∅, Nat.zero_le 4, fun _ => 0⟩ :
      BitFixingOracle (BitString 16 × FrostROInput (Fin 3) (ZMod 257) Unit) (ZMod 257) 4) ()
  simp only [one_ne_zero, ↓reduceIte] at h
  rw [show ((wAdv 0).online Fin.elim0) = frostGuessAdv () wParams {0} from rfl, hg,
    card_bitString, ZMod.card, Fintype.card_fin] at h
  norm_num at h
  exact h.trans_lt (by linarith [sqrt_div_257_lt (by norm_num : (0 : ℝ) ≤ 3) le_rfl])

/-- Closed `T = 1` pure-ROM witness (`S = 0`, `q = 1`) via `airom_frost_zero_le`. -/
private example :
    (Game.succProbability (frostGame wParams {0} (1 : ZMod 257) 1 (wAdv 0)) : ℝ) < 1 / 4 := by
  have h := airom_frost_zero_le (q := 1) wParams {0} {0} (Finset.Subset.refl _) rfl
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (wAdv 0) (isQueryBounded_wAdv 0)
  have hg : (Game.succProbability (frostRomDLogGame wParams {0} {0} (Finset.Subset.refl _)
      (1 : ZMod 257) 1 1 (wAdv 0)) : ℝ) = 1 / (Fintype.card (ZMod 257) : ℝ) :=
    succProbability_frostDLogGame_guess Nat.one_pos wParams {0} {0} (Finset.Subset.refl _)
      one_ne_zero _ ()
  simp only [one_ne_zero, ↓reduceIte] at h
  rw [hg, ZMod.card, Fintype.card_fin] at h
  norm_num at h
  exact h.trans_lt (by linarith [sqrt_div_257_lt (by norm_num : (0 : ℝ) ≤ 3) le_rfl])

/-- Closed `T = 1` concrete `AI-ROM` witness (`S = 4`, `q = 1`, `P = 56`, `slack = 4`) via
`airom_frost_le_two_of_dlog_le`. -/
private example :
    (Game.succProbability (frostGame wParams {0} (1 : ZMod 257) 1 (wAdv 4)) : ℝ) < 1 / 2 := by
  have h := airom_frost_le_two_of_dlog_le (q := 1) (T := 1) (P := 56) (slack := 4)
    (eps := 1 / 257) wParams {0} {0} (Finset.Subset.refl _) rfl
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (wAdv 4)
    (isQueryBounded_wAdv 4) (by norm_num) (by norm_num [Fintype.card_fin]) fun O _ =>
      (succProbability_frostDLogGame_guess Nat.one_pos wParams {0} {0} (Finset.Subset.refl _)
        one_ne_zero O ()).le.trans_eq (by norm_num [ZMod.card])
  have h2 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [one_ne_zero, ↓reduceIte] at h
  rw [h2, card_bitString, ZMod.card, Fintype.card_fin] at h
  norm_num at h
  exact h.trans_lt (by linarith [sqrt_div_257_lt (by norm_num : (0 : ℝ) ≤ 3) le_rfl])

/-- Closed `T = 1` pure-ROM key-only witness (`S = 0`) via `airom_frostKoa_zero_le`. -/
private example :
    (Game.succProbability (frostKoaGame wParams {0} (1 : ZMod 257) (wKoaAdv 0)) : ℝ) < 1 / 4 := by
  have h := airom_frostKoa_zero_le wParams {0} {0} (Finset.Subset.refl _) rfl
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (wKoaAdv 0) (isQueryBounded_wKoaAdv 0)
  have hg : (Game.succProbability (frostKoaRomDLogGame wParams {0} {0} (Finset.Subset.refl _)
      (1 : ZMod 257) 1 (wKoaAdv 0)) : ℝ) = 1 / (Fintype.card (ZMod 257) : ℝ) :=
    succProbability_frostKoaDLogGame_guess Nat.one_pos wParams {0} {0} (Finset.Subset.refl _)
      one_ne_zero _ ()
  simp only [one_ne_zero, ↓reduceIte] at h
  rw [hg, ZMod.card] at h
  norm_num at h
  exact h.trans_lt (by linarith [sqrt_div_257_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)])

/-- Closed `T = 1` concrete key-only `AI-ROM` witness (`S = 4`, `P = 16`, `slack = 4`) via
`airom_frostKoa_le_two_of_dlog_le`. -/
private example :
    (Game.succProbability (frostKoaGame wParams {0} (1 : ZMod 257) (wKoaAdv 4)) : ℝ) < 1 / 2 := by
  have h := airom_frostKoa_le_two_of_dlog_le (T := 1) (P := 16) (slack := 4)
    (eps := 1 / 257) wParams {0} {0} (Finset.Subset.refl _) rfl
    (one_ne_zero : (1 : ZMod 257) ≠ 0) (wKoaAdv 4)
    (isQueryBounded_wKoaAdv 4) (by norm_num) (by norm_num) fun O _ =>
      (succProbability_frostKoaDLogGame_guess Nat.one_pos wParams {0} {0}
        (Finset.Subset.refl _) one_ne_zero O ()).le.trans_eq (by norm_num [ZMod.card])
  have h2 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  simp only [one_ne_zero, ↓reduceIte] at h
  rw [h2, card_bitString, ZMod.card] at h
  norm_num at h
  exact h.trans_lt (by linarith [sqrt_div_257_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)])

/-- A prime `p n >= 2 ^ n + 4`, used as the field size of the asymptotic witness family. -/
private noncomputable def wPrime (n : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (2 ^ n + 4))

private theorem wPrime_spec (n : ℕ) : 2 ^ n + 4 ≤ wPrime n ∧ (wPrime n).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n + 4))

private instance (n : ℕ) : Fact (wPrime n).Prime := ⟨(wPrime_spec n).2⟩

/-- Threshold-`1` Shamir parameters for three parties over `ZMod (wPrime n)`. -/
private noncomputable def wParamsFam (n : ℕ) : Shamir.Params (ZMod (wPrime n)) (Fin 3) :=
  Shamir.zmodShamirParams (t := 1) (k := 3) (p := wPrime n) (by decide)
    (((by norm_num : 3 < 4).trans_le (Nat.le_add_left 4 _)).trans_le (wPrime_spec n).1)

/-- The `T = 1` guessing adversary family with `n` constant advice bits. -/
private noncomputable def wAdvFam (n : ℕ) :
    SaltedFrostAdversary (ZMod (wPrime n)) (Fin 3) (ZMod (wPrime n)) (BitString n) Unit Unit
      (wParamsFam n) {0} n :=
  { preprocess := fun _ _ => false, online := fun _ => frostGuessAdv () (wParamsFam n) {0} }

/-- The `T = 1` key-only guessing adversary family with `n` constant advice bits. -/
private noncomputable def wKoaAdvFam (n : ℕ) :
    SaltedFrostKoaAdversary (ZMod (wPrime n)) (Fin 3) (ZMod (wPrime n)) (BitString n) Unit
      (wParamsFam n) {0} n :=
  { preprocess := fun _ _ => false, online := fun _ => frostKoaGuessAdv () (wParamsFam n) {0} }

private theorem negligible_inv_card_wPrime :
    Negligible fun n => ((Fintype.card (ZMod (wPrime n)) : ℝ≥0))⁻¹ :=
  negligible_of_le negligible_inv_two_pow fun n => by
    rw [ZMod.card]
    exact inv_anti₀ (by positivity)
      (by exact_mod_cast (Nat.le_add_right (2 ^ n) 4).trans (wPrime_spec n).1)

private theorem negligible_div_card_bitString :
    Negligible fun n => (n : ℝ≥0) / (Fintype.card (BitString n) : ℝ≥0) := by
  simpa only [card_bitString, Nat.cast_pow, Nat.cast_ofNat] using
    PolynomiallyBounded.id.negligible_div_two_pow

/-- Closed `T = 1` asymptotic witness (`S n = n`, `q n = 1`) via
`negligible_airom_frost_of_dlog_le`. -/
private example :
    Negligible fun n =>
      Game.succProbability (frostGame (wParamsFam n) {0} (1 : ZMod (wPrime n)) 1 (wAdvFam n)) :=
  negligible_airom_frost_of_dlog_le (q := fun _ => 1) (T := fun _ => 1)
    (eps := fun _ n => ((Fintype.card (ZMod (wPrime n)) : ℝ≥0))⁻¹)
    (.const 1) (.const 1) (.const _) negligible_div_card_bitString negligible_inv_card_wPrime
    (fun _ => negligible_inv_card_wPrime) wParamsFam (fun _ => {0}) (fun _ => {0})
    (fun _ => Finset.Subset.refl _) (fun _ => rfl) (fun _ => 1) (fun _ => one_ne_zero) wAdvFam
    (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
    fun _ => .of_forall fun n O _ => NNReal.coe_le_coe.mp
      ((succProbability_frostDLogGame_guess Nat.one_pos (wParamsFam n) {0} {0}
        (Finset.Subset.refl _) one_ne_zero O ()).le.trans_eq
        (by rw [one_div, NNReal.coe_inv, NNReal.coe_natCast]))

/-- Closed `T = 1` asymptotic key-only witness (`S n = n`) via
`negligible_airom_frostKoa_of_dlog_le`. -/
private example :
    Negligible fun n =>
      Game.succProbability (frostKoaGame (wParamsFam n) {0} (1 : ZMod (wPrime n)) (wKoaAdvFam n)) :=
  negligible_airom_frostKoa_of_dlog_le (T := fun _ => 1)
    (eps := fun _ n => ((Fintype.card (ZMod (wPrime n)) : ℝ≥0))⁻¹)
    (.const 1) negligible_div_card_bitString negligible_inv_card_wPrime
    (fun _ => negligible_inv_card_wPrime) wParamsFam (fun _ => {0}) (fun _ => {0})
    (fun _ => Finset.Subset.refl _) (fun _ => rfl) (fun _ => 1) (fun _ => one_ne_zero)
    wKoaAdvFam (.of_forall fun _ => AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0)
    fun _ => .of_forall fun n O _ => NNReal.coe_le_coe.mp
      ((succProbability_frostKoaDLogGame_guess Nat.one_pos (wParamsFam n) {0} {0}
        (Finset.Subset.refl _) one_ne_zero O ()).le.trans_eq
        (by rw [one_div, NNReal.coe_inv, NNReal.coe_natCast]))

end Cslib.Crypto.AIROM.SaltedFROST
