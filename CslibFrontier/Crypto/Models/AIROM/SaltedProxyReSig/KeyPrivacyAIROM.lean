/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedProxyReSig.KeyPrivacy
import CslibFrontier.Crypto.Models.AIROM.PolyLift
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.BitString.Basic -- shake: keep
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `AI-ROM`, Pure-ROM, Named-Mode, and Asymptotic Unknown-PK Re-Signing Key Privacy

Lifts the `(P, T)`-`BF-ROM` unknown-PK re-signing key pseudorandomness (key-anonymity) bound
`bfrom_keyPriv_le` through bit-fixing presampling to unconditional `(S, T)`-`AI-ROM`, balanced
square-root, junk-free `S = 0` pure-ROM, named delegatee/delegator/proxy corollaries, and sharp
`Filter.Eventually` asymptotic `Negligible` bounds.

As in `KeyPrivacy`, in every mode below the distinguisher receives only `(a, v, rk)` and the
hidden party's entire keypair `(sk, G.pkOf sk)` (including its public key) is unrevealed.

## Main results

* `Cslib.Crypto.AIROM.SaltedProxyReSig.airom_keyPriv_exp_le`, `.airom_keyPriv_le`,
  `.airom_keyPriv_sqrt_le`: concrete `(S, T)`-`AI-ROM` bounds (`hP : 1 <= P`, `0 < slack`, and
  balanced square-root form).
* `Cslib.Crypto.AIROM.SaltedProxyReSig.rom_keyPriv_le`: junk-free zero-advice (`S = 0`) pure-ROM
  bound `T / |Hidden|`.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.bfrom_delegateeKeyPriv_le`, `.bfrom_delegatorKeyPriv_le`,
  `.bfrom_proxyKeyPriv_le`: named `BF-ROM` mode corollaries.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.negligible_airom_keyPriv`: sharp asymptotic `Negligible`
  lift via `negligible_of_airom_poly`, plus a closed `T = 1` non-vacuity witness.
-/

namespace Cslib.Crypto.AIROM.SaltedProxyReSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Concrete `AI-ROM` and Junk-Free Pure-ROM Key-Privacy Bounds -/

section ConcreteAIROM

variable {PK Salt M X View Hidden : Type}
  [Fintype PK] [DecidableEq PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X]
  [Fintype View] [Nonempty View] [Fintype Hidden] [Nonempty Hidden]

/-- **Concrete `(S, T)`-`AI-ROM` Key-Privacy Bound (exponential presampling form).** Valid for all
`P >= 1` and `slack > 0`. -/
public theorem airom_keyPriv_exp_le {S T P : ℕ}
    (spec : KeyPrivSpec PK M X View Hidden)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (Salt × View × X) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (keyPrivRealGame spec A) (keyPrivIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Hidden : ℝ)) +
        (T : ℝ) / (Fintype.card Hidden : ℝ) +
        2 * (1 - Real.exp (-(Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (keyPrivRealExp spec) keyPrivIdealExp
    (fun _ hB => isQueryBounded_keyPrivRealExp spec hB)
    (fun _ hB => isQueryBounded_keyPrivIdealExp hB)
    A hA hP hslack fun O σ => bfrom_keyPriv_le O spec (A.online σ) (hA.online_bounded σ)

/-- **Concrete `(S, T)`-`AI-ROM` Key-Privacy Bound (linear presampling form).** Valid for all
`P >= 1` and `slack > 0`. -/
public theorem airom_keyPriv_le {S T P : ℕ}
    (spec : KeyPrivSpec PK M X View Hidden)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (Salt × View × X) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (keyPrivRealGame spec A) (keyPrivIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card Hidden : ℝ)) +
        (T : ℝ) / (Fintype.card Hidden : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (keyPrivRealExp spec) keyPrivIdealExp
    (fun _ hB => isQueryBounded_keyPrivRealExp spec hB)
    (fun _ hB => isQueryBounded_keyPrivIdealExp hB)
    A hA hP hslack fun O σ => bfrom_keyPriv_le O spec (A.online σ) (hA.online_bounded σ)

/-- **Balanced Square-Root `AI-ROM` Key-Privacy Bound.** Optimizes `P` via
`airom_sqrt_of_exp_le` for every `slack > 0`. -/
public theorem airom_keyPriv_sqrt_le {S T : ℕ}
    (spec : KeyPrivSpec PK M X View Hidden)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (Salt × View × X) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (keyPrivRealGame spec A) (keyPrivIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) *
          Real.sqrt ((((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ)) /
            ((Fintype.card Salt : ℝ) * (Fintype.card Hidden : ℝ))) +
        1 / ((Fintype.card Salt : ℝ) * (Fintype.card Hidden : ℝ)) +
        (T : ℝ) / (Fintype.card Hidden : ℝ) + (2 : ℝ) ^ (-slack) := by
  have hSalt : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hHid : (0 : ℝ) < Fintype.card Hidden := by exact_mod_cast Fintype.card_pos (α := Hidden)
  refine airom_sqrt_of_exp_le (mul_pos hSalt hHid) (by positivity) fun P hP => ?_
  simpa only [mul_assoc] using airom_keyPriv_exp_le spec A hA hP hslack

/-- **Pure-ROM Re-Signing Key-Privacy Bound (zero advice).** For `S = 0`, every `T`-query
distinguisher achieves advantage at most `T / |Hidden|` with no `P` or `slack`. -/
public theorem rom_keyPriv_le {T : ℕ}
    (spec : KeyPrivSpec PK M X View Hidden)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X 0 (Salt × View × X) Bool)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (keyPrivRealGame spec A) (keyPrivIdealGame A) : ℝ) ≤
      (T : ℝ) / (Fintype.card Hidden : ℝ) := by
  let v : ReSigDomain Salt PK M → X := fun _ => Classical.arbitrary X
  let σ : BitString 0 := fun _ => false
  rw [keyPrivRealGame, keyPrivIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v σ,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A v σ]
  have h := bfrom_keyPriv_le (P := 0) ⟨∅, le_rfl, v⟩ spec (A.online σ) (hA.online_bounded σ)
  simpa using h

private theorem rom_keyPriv_le_of_eq_zero {S T : ℕ} (hS : S = 0)
    (spec : KeyPrivSpec PK M X View Hidden)
    (A : AIROMAdversary (ReSigDomain Salt PK M) X S (Salt × View × X) Bool)
    (hA : A.IsQueryBounded T) :
    (Game.advantage (keyPrivRealGame spec A) (keyPrivIdealGame A) : ℝ) ≤
      (T : ℝ) / (Fintype.card Hidden : ℝ) := by
  subst hS
  exact rom_keyPriv_le spec A hA

end ConcreteAIROM

/-! ### Named Mode Corollaries -/

section NamedModes

variable {SK PK Salt M X GT : Type} [AddCommGroup X] [AddCommGroup GT]
  [Fintype SK] [Nonempty SK] [Fintype PK] [DecidableEq PK]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype X] [Nonempty X]

/-- **BF-ROM Unknown-PK Delegatee Key-Privacy.** Adversary seeing `(a, skB, rk)` (from which
`pkB = G.pkOf skB` is computable, while `(skA, G.pkOf skA)` is unrevealed) has advantage at most
`P / (|Salt| * |SK|) + T / |SK|`. -/
public theorem bfrom_delegateeKeyPriv_le {P T : ℕ}
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf)
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : Salt × SK × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (keyPrivRealExp (delegateeKeyPrivSpec G hpk)) B)
      (bfromGame O keyPrivIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) +
        (T : ℝ) / (Fintype.card SK : ℝ) :=
  bfrom_keyPriv_le O (delegateeKeyPrivSpec G hpk) B hB

/-- **BF-ROM Unknown-PK Delegator Key-Privacy.** Adversary seeing `(a, skA, rk)` (from which
`pkA = G.pkOf skA` is computable, while `(skB, G.pkOf skB)` is unrevealed) has advantage at most
`P / (|Salt| * |SK|) + T / |SK|`. -/
public theorem bfrom_delegatorKeyPriv_le {P T : ℕ}
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf)
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : Salt × SK × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (keyPrivRealExp (delegatorKeyPrivSpec G hpk)) B)
      (bfromGame O keyPrivIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ)) +
        (T : ℝ) / (Fintype.card SK : ℝ) :=
  bfrom_keyPriv_le O (delegatorKeyPrivSpec G hpk) B hB

/-- **BF-ROM Unknown-PK Two-Party Proxy Key-Privacy.** An eavesdropping proxy seeing `(a, (), rk)`
(with both `(skA, G.pkOf skA)` and `(skB, G.pkOf skB)` unrevealed) has advantage at most
`P / (|Salt| * |SK|^2) + T / |SK|^2`. -/
public theorem bfrom_proxyKeyPriv_le {P T : ℕ}
    (G : PrsPairing SK PK X GT) (hpk : Function.Injective G.pkOf)
    (O : BitFixingOracle (ReSigDomain Salt PK M) X P)
    (B : Salt × Unit × X → ProbOracleComp (fun _ : ReSigDomain Salt PK M => X) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (keyPrivRealExp (proxyKeyPrivSpec G hpk)) B)
      (bfromGame O keyPrivIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card SK : ℝ) ^ 2) +
        (T : ℝ) / (Fintype.card SK : ℝ) ^ 2 := by
  have h := bfrom_keyPriv_le O (proxyKeyPrivSpec G hpk) B hB
  simpa only [Fintype.card_prod, Nat.cast_mul, sq] using h

end NamedModes

/-! ### Sharp Asymptotic `AI-ROM` Key-Privacy Lift -/

section AsymptoticKeyPriv

variable {PK Salt M X View Hidden : ℕ → Type}
  [∀ n, Fintype (PK n)] [∀ n, DecidableEq (PK n)]
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]
  [∀ n, Fintype (View n)] [∀ n, Nonempty (View n)]
  [∀ n, Fintype (Hidden n)] [∀ n, Nonempty (Hidden n)]

/-- **Asymptotic `AI-ROM` Key-Privacy.** Whenever `T` is polynomially bounded,
`S n / (|Salt n| * |Hidden n|)` is negligible, and `T n / |Hidden n|` is negligible, the
`AI-ROM` key-privacy advantage is negligible. -/
public theorem negligible_airom_keyPriv {S T : ℕ → ℕ}
    (hT : PolynomiallyBounded T)
    (hSD : Negligible fun n =>
      (S n : ℝ≥0) / ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Hidden n) : ℝ≥0)))
    (hTH : Negligible fun n => (T n : ℝ≥0) / (Fintype.card (Hidden n) : ℝ≥0))
    (spec : ∀ n, KeyPrivSpec (PK n) (M n) (X n) (View n) (Hidden n))
    (A : ∀ n, AIROMAdversary (ReSigDomain (Salt n) (PK n) (M n)) (X n) (S n)
      (Salt n × View n × X n) Bool)
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible fun n =>
      Game.advantage (keyPrivRealGame (spec n) (A n)) (keyPrivIdealGame (A n)) := by
  refine negligible_of_airom_poly
    (S := S) (T_exp := fun n => T n + 1)
    (denom := fun n => (Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (Hidden n) : ℝ≥0))
    (ε := fun _ n => (T n : ℝ≥0) / (Fintype.card (Hidden n) : ℝ≥0)) (c := 1)
    (hT.add (.const 1)) (fun n => Nat.succ_pos (T n)) hSD (fun _ => hTH)
    (fun _ => Filter.Eventually.of_forall fun n hS => by
      simpa using rom_keyPriv_le_of_eq_zero hS (spec n) (A n) (hA n))
    (fun d => Filter.Eventually.of_forall fun n _ => by
      let P : ℕ := (n + 1) ^ (d + 1) * (S n + n + 1) * (T n + 1)
      have hP : 1 ≤ P :=
        Nat.mul_pos (Nat.mul_pos (pow_pos (Nat.succ_pos n) _) (Nat.succ_pos _)) (Nat.succ_pos _)
      have h := airom_keyPriv_le (spec n) (A n) (hA n) hP
        (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
      simpa [P] using h)

end AsymptoticKeyPriv

/-! ### Closed `T = 1` Non-Vacuity Witness -/

/-- Closed `T = 1` concrete `AI-ROM` key-privacy witness over `PrsPairing.constKeys`
(`|SK| = 256`, `Salt = BitString 16`, `X = BitString 8`, `S = 4`, `T = 1`, `P = 128`,
`slack = 4`). -/
private example :
    let G := PrsPairing.constKeys (Fin 256) (BitString 8)
    let spec := delegateeKeyPrivSpec (M := Unit) G
      (pkOf_injective_constKeys (Fin 256) (BitString 8))
    let A : AIROMAdversary (ReSigDomain (BitString 16) (Fin 256) Unit) (BitString 8) 4
        (BitString 16 × Fin 256 × BitString 8) Bool :=
      { preprocess := fun _ _ => false
        online := fun _ (a, skB, _) => do
          let _ ← ProbOracleComp.query (a, tagDeleg (skB, skB))
          return true }
    (Game.advantage (keyPrivRealGame spec A) (keyPrivIdealGame A) : ℝ) ≤ 1 / 2 := by
  intro G spec A
  have hA : A.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ (a, skB, _) =>
      OracleComp.IsCostBounded.bind (IsQueryBounded.query (a, tagDeleg (skB, skB))) fun _ =>
        .pure true 0
  have h := airom_keyPriv_le spec A hA (P := 128) (by norm_num) (slack := 4) (by norm_num)
  have hSalt : (Fintype.card (BitString 16) : ℝ) = 65536 := by simp [BitString]
  have hSK : (Fintype.card (Fin 256) : ℝ) = 256 := by norm_num
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [hSalt, hSK, h2pow] at h
  have hterm :
      2 * Real.log 2 * ((4 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / (128 : ℝ) ≤ 1 / 4 := by
    have : 2 * Real.log 2 * ((4 : ℝ) + 4) * ((1 + 1 : ℕ) : ℝ) / (128 : ℝ) =
        Real.log 2 / 4 := by
      norm_num
      ring
    linarith
  linarith

end Cslib.Crypto.AIROM.SaltedProxyReSig
