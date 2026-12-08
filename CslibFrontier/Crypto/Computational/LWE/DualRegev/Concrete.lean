/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Concrete
public import CslibFrontier.Crypto.Computational.LWE.DualRegev.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete halting-time bounds and conditional reduction steps for dual-Regev

Exports exact bit-length identities for extracted dual-Regev keys and challenge ciphertexts,
explicit halting-time certificates (`ComputesInTime`) for `DualRegev.lweDistinguisher`, and a
caller-parameterized conditional `Game.IndistinguishableWithin` transfer helper.

## Model and scope (`#4088`, `#5285`, `#11120`)

* `DualRegev.indCPAWithin_of_reduction_within` is a **conditional algebraic reduction step—not a
  standalone concrete computational security theorem**, with no encoded TM/Word-RAM running-time
  or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`, `#11120`).
* Instantiating `WithinA` / `WithinL` with unbounded-description computational classes (such as
  `IsPPT`, `IsOraclePPT`, `Game.WithinTime`, `Game.WithinOracleTime`, `Game.WithinTimeUpTo`, or
  `Game.WithinTimeAndQueries`) collapses computational security under pointwise
  `Game.IndistinguishableWithin`.
* For uniform asymptotic `INDCPA` security, see `DualRegev.indCPA_of_decisionLWE` in
  `CslibFrontier.Crypto.Computational.LWE.DualRegev.Security`.

## Main results

* `DualRegev.length_lweExtractPublicKey`, `DualRegev.length_lweExtractChallenge`: exact bit
  lengths of extracted public keys and challenge ciphertexts.
* `DualRegev.exists_computesInTime_lweDistinguisher`: explicit halting time bound for
  `DualRegev.lweDistinguisher` via `Encryption.exists_computesInTime_wordDistinguisher`.
* `DualRegev.indCPAWithin_of_reduction_within`: caller-parameterized conditional IND-CPA transfer
  step under caller-supplied reduction admissibility `hwithin`.

## References

* [C. Gentry, C. Peikert, V. Vaikuntanathan, *Trapdoors for Hard Lattices and New Cryptographic
  Constructions*, Section 7][GentryPeikertVaikuntanathan2008]
-/

public section

namespace Cslib.Crypto.DualRegev

open Cslib Probability BitString Turing.MultiTapeTM Encryption
open scoped BigOperators NNReal

/-- Exact bit length of the dual-Regev public-key word extracted by `lweExtractPublicKey`. -/
@[simp] theorem length_lweExtractPublicKey (n m w : ℕ) (lweWord : List Bool) :
    (lweExtractPublicKey n m w lweWord).length = (m + 1) * n * w := by
  unfold lweExtractPublicKey
  simp only [List.length_flatMap, lowBits_eq_ofFn, List.length_ofFn, List.map_const',
    List.sum_replicate, smul_eq_mul, List.length_range]
  ring

/-- Exact bit length of the dual-Regev challenge-ciphertext word extracted by
`lweExtractChallenge`. -/
@[simp] theorem length_lweExtractChallenge (m n w : ℕ) (lweWord : List Bool) (msg : Bool) :
    (lweExtractChallenge m n w lweWord msg).length = (m + 1) * w := by
  unfold lweExtractChallenge
  simp only [List.length_append, List.length_flatMap, lowBits_eq_ofFn, List.length_ofFn,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  ring

/-! ### Concrete runtime and conditional IND-CPA transfer for `DualRegev.lweDistinguisher` -/

/-- Explicit halting-time reduction bound for `DualRegev.lweDistinguisher`. The outer constants
`C, D` depend only on `(n, m, w)`—never on `adversary`, `TC`, or `TG`. -/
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
          let M := mono2D TC κ ((m κ + 1) * n κ * w κ)
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + (m κ + 1) * w κ + 4))
        (lweDistinguisher n m w adversary) := by
  let pkOf : ℕ → List Bool → List Bool := fun κ lweWord =>
    lweExtractPublicKey (n κ) (m κ) (w κ) lweWord
  let ctOf : ℕ → List Bool → List Bool → Bool → ProbComp (List Bool) := fun κ lweWord _ msg =>
    pure (lweExtractChallenge (m κ) (n κ) (w κ) lweWord msg)
  have hpk : ComputableInPolyTime (fun p : ℕ × List Bool => pkOf p.1 p.2)
      (encProd encUnary encBits) encBits :=
    computableInPolyTime_lweExtractPublicKey (hn.comp (by fun_prop)) (hm.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop)
  have hctPoly : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool × Bool =>
        lweExtractChallenge (m q.1.1) (n q.1.1) (w q.1.1) q.1.2 q.2.2)
      (encProd (encProd encUnary encBits) (encProd encBits encBool)) encBits :=
    computableInPolyTime_lweExtractChallenge (hm.comp (by fun_prop)) (hn.comp (by fun_prop))
      (hw.comp (by fun_prop)) (by fun_prop) (by fun_prop)
  obtain ⟨C, D, hword⟩ := exists_computesInTime_wordDistinguisher (encMsg := encBool)
    (valid := fun _ _ _ _ => true) (pkOf := pkOf) (ctOf := ctOf)
    (fun κ _ => (m κ + 1) * n κ * w κ) (fun κ _ => (m κ + 1) * w κ)
    (ComputableInPolyTime.const true) hpk hctPoly.isPPTOn
    (fun κ word => (length_lweExtractPublicKey (n κ) (m κ) (w κ) word).le)
    fun κ word _ msg ct hc => by
      simp only [ctOf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
      simp [hc]
  refine ⟨C, D, fun adversary TC TG hTC hTG => ?_⟩
  refine (hword none adversary TC TG hTC hTG).congr fun _ _ => ?_
  simp only [wordDistinguisher, lweDistinguisher, pkOf, ctOf, ite_true, ProbComp.eval_bind,
    ProbComp.eval_pure, pure_bind]

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`, `#11120`): lifts
concrete `(m + 1)`-sample `LWE` indistinguishability within `WithinL` to dual-Regev IND-CPA
indistinguishability within `WithinA` given caller-supplied reduction admissibility `hwithin`.
Instantiating `WithinA` / `WithinL` with unbounded-description computational classes (`IsPPT`,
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
        (LWE.realEnsemble n (fun k => m k + 1) w (fun k => LWE.noiseLaw (w k) (η k)) κ) (d κ))
      (fun d κ => distinguishingGame (LWE.uniformEnsemble n (fun k => m k + 1) w κ) (d κ))
      WithinL ε_lwe) :
    Game.IndistinguishableWithin
      (fun adversary κ => ProbComp.eval
        (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
          (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary false κ))
      (fun adversary κ => ProbComp.eval
        (Encryption.game (fun k => keyGenSerialized (n k) (m k) (w k))
          (fun k => encryptSerialized (n k) (m k) (w k) (η k)) adversary true κ))
      WithinA (fun κ r => 2 * ε_lwe κ (mapRes κ r) + hidingError (n κ) (m κ) (w κ)) := by
  intro κ r adversary hw
  exact (advantage_game_le n m w η adversary κ).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      (hlwe κ (mapRes κ r) (lweDistinguisher n m w adversary) (hwithin κ r adversary hw))
      (by norm_num)) le_rfl)

end Cslib.Crypto.DualRegev
