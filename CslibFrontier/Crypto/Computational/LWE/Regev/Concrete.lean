/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Concrete
public import CslibFrontier.Crypto.Computational.LWE.Regev.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete halting-time bounds and conditional reduction steps for Regev encryption

Exports explicit halting-time certificates (`ComputesInTime`, `ComputesInTimeOn`) for
`Regev.encryptSerialized`, `Regev.lweDistinguisher`, and constant-query
`Regev.lorLweDistinguisher`, paired with caller-parameterized conditional
`Game.IndistinguishableWithin` transfer helpers.

## Model and scope (`#4088`, `#5285`, `#11120`)

* `Regev.indCPAWithin_of_reduction_within` and `Regev.lorIndCPAWithin_of_reduction_within` are
  **conditional algebraic reduction steps—not standalone concrete computational security theorems**,
  with no encoded TM/Word-RAM running-time or `#5285` description-size certificate (`#4088`,
  `#5285`, `#5293`, `#11120`).
* Instantiating `WithinA` / `WithinLWE` with unbounded-description computational classes (such as
  `IsPPT`, `IsOraclePPT`, `Game.WithinTime`, `Game.WithinOracleTime`, `Game.WithinTimeUpTo`, or
  `Game.WithinTimeAndQueries`) collapses computational security under pointwise
  `Game.IndistinguishableWithin`.
* For uniform asymptotic `INDCPA` and `LoRINDCPA` security, see `Regev.indCPA_of_decisionLWE` and
  `Regev.lorIndCPA_of_decisionLWE` in `CslibFrontier.Crypto.Computational.LWE.Regev.Security`.

## Main results

* `Regev.exists_computesInTimeOn_encryptSerialized`: explicit halting time bound for
  `encryptSerialized`.
* `Regev.exists_computesInTime_lweDistinguisher`: explicit halting time bound for
  `lweDistinguisher` via `Encryption.exists_computesInTime_wordDistinguisher`.
* `Regev.indCPAWithin_of_reduction_within`: caller-parameterized conditional IND-CPA transfer
  step under caller-supplied reduction admissibility `hwithin`.
* `Regev.exists_computesInTime_lorLweDistinguisherConst`: explicit halting time bound for
  `lorLweDistinguisher` at constant query count `q` via
  `Encryption.exists_computesInTime_lorKeyDistinguisherConst`.
* `Regev.lorIndCPAWithin_of_reduction_within`: caller-parameterized conditional LoR-CPA transfer
  step under caller-supplied reduction admissibility `hwithin`.

## References

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and Cryptography*,
  Section 5][Regev2009]
-/

public section

namespace Cslib.Crypto.Regev

open Cslib Probability BitString Turing.MultiTapeTM Encryption
open scoped BigOperators NNReal

/-- **Concrete halting time bound for `Regev.encryptSerialized`** on keyed inputs
`(κ, pk, msg)`. -/
theorem exists_computesInTimeOn_encryptSerialized {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ c d : ℕ, ComputesInTimeOn (encKeyedInput encBool) encBits
      (fun ⟨κ, pk, _⟩ => c * (κ + pk.length + 2) ^ d)
      (fun ⟨κ, pk, msg⟩ => encryptSerialized (n κ) (m κ) (w κ) pk msg) := by
  have hppt : IsPPTOn (encKeyedInput encBool) encBits
      (fun p : ℕ × List Bool × Bool =>
        encryptSerialized (n p.1) (m p.1) (w p.1) p.2.1 p.2.2) :=
    isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  obtain ⟨t, ht_pb, ht⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hppt
  obtain ⟨c, d, hc⟩ := ht_pb.exists_le
  refine ⟨c * 2 ^ d, d, ht.mono fun p => ?_⟩
  have hlen : (encKeyedInput encBool p).length + 1 ≤ 2 * (p.1 + p.2.1.length + 2) := by
    enc_len [encKeyedInput]
  calc t p ≤ c * ((encKeyedInput encBool p).length + 1) ^ d := hc p
    _ ≤ c * (2 * (p.1 + p.2.1.length + 2)) ^ d :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
    _ = c * 2 ^ d * (p.1 + p.2.1.length + 2) ^ d := by rw [Nat.mul_pow, mul_assoc]

/-! ### Single-challenge concrete IND-CPA reduction -/

/-- Explicit halting-time reduction bound for `Regev.lweDistinguisher`. The outer constants `C, D`
depend only on `(n, m, w)`—never on `adversary`, `TC`, or `TG`. -/
theorem exists_computesInTime_lweDistinguisher {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ C D : ℕ, ∀ (adversary : Encryption.Adversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBool) TC adversary.choose →
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ wordLen
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + (n κ + 1) * w κ + 4))
        (lweDistinguisher n m w adversary) := by
  have hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encBool)) encBits
      (fun q => encryptSerialized (n q.1.1) (m q.1.1) (w q.1.1) q.2.1 q.2.2) :=
    isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  obtain ⟨C, D, hword⟩ := exists_computesInTime_wordDistinguisher (encMsg := encBool)
    (valid := fun _ _ _ _ => true) (pkOf := fun _ pk => pk)
    (ctOf := fun κ _ pk msg => encryptSerialized (n κ) (m κ) (w κ) pk msg)
    (fun _ wordLen => wordLen) (fun κ _ => (n κ + 1) * w κ)
    (ComputableInPolyTime.const true) (by fun_prop) hct (fun _ _ => le_rfl)
    fun _ _ _ _ ct hc => (length_of_mem_support_encryptSerialized hc).le
  refine ⟨C, D, fun adversary TC TG hTC hTG => ?_⟩
  exact (hword none adversary TC TG hTC hTG).congr fun _ _ => by
    rw [wordDistinguisher_keyDistinguisherOn]; rfl

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`, `#11120`): lifts
concrete `LWE` indistinguishability within `WithinLWE` to Regev single-challenge IND-CPA
indistinguishability within `WithinA` given caller-supplied reduction admissibility `hwithin`.
Instantiating `WithinA` / `WithinLWE` with unbounded-description computational classes (`IsPPT`,
`IsOraclePPT`, `Game.WithinTime`, `Game.WithinOracleTime`, `Game.WithinTimeUpTo`,
`Game.WithinTimeAndQueries`) collapses computational security under pointwise
`Game.IndistinguishableWithin`. -/
theorem indCPAWithin_of_reduction_within {ResourceA ResourceL : Type*} {n m w η : ℕ → ℕ}
    {WithinA : ℕ → ResourceA → Encryption.Adversary → Prop}
    {WithinL : ℕ → ResourceL → Distinguisher → Prop}
    (mapRes : ℕ → ResourceA → ResourceL) {ε_lwe : ℕ → ResourceL → ℝ≥0}
    (hwithin : ∀ κ r adversary, WithinA κ r adversary →
      WithinL κ (mapRes κ r) (lweDistinguisher n m w adversary))
    (hlwe : Game.IndistinguishableWithin
      (fun d κ => distinguishingGame
        (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) κ) (d κ))
      (fun d κ => distinguishingGame (LWE.uniformEnsemble n m w κ) (d κ))
      WithinL ε_lwe) :
    Game.IndistinguishableWithin
      (fun adversary κ => ProbComp.eval
        (Encryption.game (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary false κ))
      (fun adversary κ => ProbComp.eval
        (Encryption.game (fun k => LWE.keyGenSerialized (n k) (m k) (w k) (η k))
          (fun k => encryptSerialized (n k) (m k) (w k)) adversary true κ))
      WithinA (fun κ r => 2 * ε_lwe κ (mapRes κ r) + hidingError (n κ) (m κ) (w κ)) := by
  intro κ r adversary hw
  exact (advantage_game_le n m w η adversary κ).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (hlwe κ (mapRes κ r) (lweDistinguisher n m w adversary) (hwithin κ r adversary hw))
      (by norm_num)) le_rfl)

/-! ### Adaptive left-or-right concrete reduction -/

/-- Explicit halting-time reduction bound for `Regev.lorLweDistinguisher` with constant query count
`q`. The outer constants `C, D` depend only on `(n, m, w)`—never on `q`, `adversary`, `TS`, `TQ`,
`TG`, or `stGrow`. -/
theorem exists_computesInTime_lorLweDistinguisherConst {n m w : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    ∃ C D : ℕ, ∀ (q : ℕ) (adversary : Encryption.LoRAdversary) (TS : ℕ → ℕ → ℕ)
      (TQ TG stGrow : ℕ → ℕ),
      ComputesInTime encBits TS adversary.start →
      ComputesInTimeOn encLoRStageInput (encChoiceOut encBool)
        (fun p => TQ (encLoRStageInput p).length) (fun ⟨κ, st, tr⟩ => adversary.query κ st tr) →
      ComputesInTimeOn encLoRStageInput encBool
        (fun p => TG (encLoRStageInput p).length) (fun ⟨κ, st, ct⟩ => adversary.guess κ st ct) →
      (∀ κ st tr ch, ch ∈ (ProbComp.eval (adversary.query κ st tr)).support →
        (ChoiceOut.state ch).length ≤ st.length + stGrow κ) →
      ComputesInTime encBool
        (fun κ pkLen =>
          let S := mono2D TS κ pkLen
          let stage := 2 * κ + 2 * (S + q * stGrow κ) + q * (2 * ((n κ + 1) * w κ) + 1) + 4
          let Q := mono2D (fun _ => TQ) 0 stage
          let G := mono2D (fun _ => TG) 0 stage
          let B := κ + pkLen + S + q * stGrow κ + q * (2 * ((n κ + 1) * w κ) + 1) + Q + 1
          2 ^ (q + 1) * (C * B ^ D + 4 * Q) + 2 * G)
        (lorLweDistinguisher n m w (fun _ => q) adversary) := by
  have henc : IsPPTOn (encKeyedInput encBool) encBits
      (fun ⟨κ, pk, msg⟩ => encryptSerialized (n κ) (m κ) (w κ) pk msg) :=
    isPPTOn_encryptSerialized (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  exact exists_computesInTime_lorKeyDistinguisherConst (encMsg := encBool)
    (encrypt := fun κ => encryptSerialized (n κ) (m κ) (w κ))
    (fun κ _ => (n κ + 1) * w κ) henc
    fun κ _ _ ct hc => (length_of_mem_support_encryptSerialized hc).le

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`, `#11120`): lifts
concrete `LWE` indistinguishability within `WithinL` to Regev `Q`-query adaptive left-or-right
IND-CPA indistinguishability within `WithinA` given caller-supplied reduction admissibility
`hwithin`. Instantiating `WithinA` / `WithinL` with unbounded-description computational classes
(`IsPPT`, `IsOraclePPT`, `Game.WithinTime`, `Game.WithinOracleTime`, `Game.WithinTimeUpTo`,
`Game.WithinTimeAndQueries`) collapses computational security under pointwise
`Game.IndistinguishableWithin`. -/
theorem lorIndCPAWithin_of_reduction_within {ResourceA ResourceL : Type*} {n m w η Q : ℕ → ℕ}
    {WithinA : ℕ → ResourceA → Encryption.LoRAdversary → Prop}
    {WithinL : ℕ → ResourceL → Distinguisher → Prop}
    (mapRes : ℕ → ResourceA → ResourceL) {ε_lwe : ℕ → ResourceL → ℝ≥0}
    (hwithin : ∀ κ r adversary, WithinA κ r adversary →
      WithinL κ (mapRes κ r) (lorLweDistinguisher n m w Q adversary))
    (hlwe : Game.IndistinguishableWithin
      (fun d κ => distinguishingGame
        (LWE.realEnsemble n m w (fun k => LWE.noiseLaw (w k) (η k)) κ) (d κ))
      (fun d κ => distinguishingGame (LWE.uniformEnsemble n m w κ) (d κ))
      WithinL ε_lwe) :
    Game.IndistinguishableWithin
      (fun adversary κ => ProbComp.eval (lorGameSerialized n m w η Q adversary false κ))
      (fun adversary κ => ProbComp.eval (lorGameSerialized n m w η Q adversary true κ))
      WithinA (fun κ r => 2 * ε_lwe κ (mapRes κ r) + Q κ * hidingError (n κ) (m κ) (w κ)) := by
  intro κ r adversary hw
  exact (lorGameSerialized_advantage_le_two_mul n m w η Q adversary κ).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (hlwe κ (mapRes κ r) (lorLweDistinguisher n m w Q adversary) (hwithin κ r adversary hw))
      (by norm_num)) le_rfl)

end Cslib.Crypto.Regev
