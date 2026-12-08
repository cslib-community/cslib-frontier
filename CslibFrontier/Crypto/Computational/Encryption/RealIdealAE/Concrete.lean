/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.RealIdealAE
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Tactic.GameHop

/-!
# Query-bounded concrete security of real-or-ideal authenticated encryption

Query-bounded concrete counterparts of the equivalence between real-or-ideal authenticated
encryption (`aeRealGame` vs `aeIdealGame`) and chosen-ciphertext security (`ccaGame`) plus
ciphertext integrity (`ciGame`) in `CslibFrontier.Crypto.Computational.Encryption.RealIdealAE`.

Every transfer is stated over explicit encryption/decryption query budgets (`AEWithinQueries`,
`Game.WithinQueries`). The per-channel query counts of the reductions live next to the reductions
in `CslibFrontier.Crypto.Computational.Encryption.RealIdealAE`; they are bundled here into
`AEWithinQueries` budgets, so no statement takes a hypothesis about a constructed reduction.
The bounds are information-theoretic transfers: they are meaningful whenever the source bounds
are, e.g. for one-time or query-bounded constructions.

## Main definitions

* `Cslib.Crypto.AEWithinQueries`: separate encryption (`r.1`) and decryption (`r.2`) query
  budgets for `CCAAdversary`.

## Main results

* `Cslib.Crypto.aeWithinQueries_aeToCCAAdversary`,
  `Cslib.Crypto.aeWithinQueries_cpaToAEAdversary`,
  `Cslib.Crypto.aeWithinQueries_ciToAEAdversary`: query budgets of the three reductions.
* `Cslib.Crypto.realIdealAE_indistinguishableWithin_queries`,
  `Cslib.Crypto.realIdealAE_indistinguishableWithin_queries_le_one`: `INDCCA` and
  `CiphertextIntegrity` bounds give real/ideal bounds.
* `Cslib.Crypto.cpa_indistinguishableWithin_queries`, `Cslib.Crypto.ci_succWithin_queries`,
  `Cslib.Crypto.cca_indistinguishableWithin_queries`,
  `Cslib.Crypto.cca_indistinguishableWithin_queries_le_one`: real/ideal bounds give `INDCPA`,
  `CiphertextIntegrity`, and `INDCCA` bounds.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], §5.2.1
  (Definitions 5.2–5.4 and Theorem 5.5, pp. 151–153).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 9.1 and 9.2.2–9.2.3 (printed pp. 357–365).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- Separate encryption-query (`r.1`) and decryption-query (`r.2`) budgets for a `CCAAdversary` on
empty auxiliary input at security parameter `n`. -/
@[expose] def AEWithinQueries (n : ℕ) (r : ℕ × ℕ) (adversary : CCAAdversary) : Prop :=
  SymmetricCipher.IsEncryptionQueryBounded (adversary n []) r.1 ∧
    SymmetricCipher.IsDecryptionQueryBounded (adversary n []) r.2

/-! ### Query budgets of the reductions -/

/-- `aeToCCAAdversary` preserves `AEWithinQueries`. -/
theorem aeWithinQueries_aeToCCAAdversary (ctBound : ℕ → ℕ) (decBound : ℕ → List Bool → ℕ)
    {adversary : CCAAdversary} {n : ℕ} {r : ℕ × ℕ}
    (h : AEWithinQueries n r adversary) :
    AEWithinQueries n r (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.1,
    SymmetricCipher.isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] h.2⟩

/-- `cpaToAEAdversary` satisfies `AEWithinQueries n (Qe, 0)` whenever `adversary` makes at most
`Qe` CPA queries. -/
theorem aeWithinQueries_cpaToAEAdversary (ctBound : ℕ → ℕ) (bit : Bool)
    {adversary : OracleDistinguisher} {n Qe : ℕ} (hq : (adversary n []).IsQueryBounded Qe) :
    AEWithinQueries n (Qe, 0) (SymmetricCipher.cpaToAEAdversary ctBound bit adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_cpaToAEAdversary ctBound bit [] hq,
    SymmetricCipher.isDecryptionQueryBounded_cpaToAEAdversary ctBound bit adversary n []⟩

/-- `ciToAEAdversary` satisfies `AEWithinQueries n (Qe, 1)` whenever `adversary` makes at most `Qe`
CI encryption queries. -/
theorem aeWithinQueries_ciToAEAdversary (ctBound : ℕ → ℕ)
    {adversary : CIAdversary} {n Qe : ℕ} (hq : (adversary n []).IsQueryBounded Qe) :
    AEWithinQueries n (Qe, 1) (SymmetricCipher.ciToAEAdversary ctBound adversary) :=
  ⟨SymmetricCipher.isEncryptionQueryBounded_ciToAEAdversary ctBound [] hq,
    SymmetricCipher.isDecryptionQueryBounded_ciToAEAdversary ctBound adversary n []⟩

/-! ### Transfers -/

/-- Concrete `(Qe, Qd)` forward transfer from `INDCCA` and `CiphertextIntegrity` to `RealIdealAE`.
A `(Qe, Qd)` real/ideal adversary reduces to a `(Qe, Qd)` CCA adversary and a `Qe`-query CI
adversary with factor `dyadicSize (Qd - 1)` on the CI error. -/
theorem realIdealAE_indistinguishableWithin_queries
    (E : SymmetricCipher) {εCCA : ℕ → ℕ × ℕ → ℝ≥0} {εCI : ℕ → ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinQueries εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries (fun n r => εCCA n r + dyadicSize (r.2 - 1) * εCI n r.1) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdecBound⟩ := E.exists_decryption_length_bound
  intro n r adversary hadv
  have hle := E.advantage_aeRealGame_aeIdealGame_le ctBound (fun _ => r.2) decBound adversary n
    (SymmetricCipher.isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2)
    (hctBound n) (hdecBound n)
  have hcca := hCCA n r _ (aeWithinQueries_aeToCCAAdversary ctBound decBound hadv)
  have hci := hCI n r.1 _
    (SymmetricCipher.isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded ctBound
      (fun _ => r.2) true (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) n []
      (SymmetricCipher.isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.1))
  have hmul := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hci)
    (Nat.cast_nonneg (α := ℝ) (dyadicSize (r.2 - 1)))
  exact_mod_cast hle.trans (add_le_add (NNReal.coe_le_coe.mpr hcca) hmul)

/-- Lossless `Qd ≤ 1` specialization of `realIdealAE_indistinguishableWithin_queries` without the
`dyadicSize 0 = 2` overhead. -/
theorem realIdealAE_indistinguishableWithin_queries_le_one
    (E : SymmetricCipher) {εCCA : ℕ → ℕ × ℕ → ℝ≥0} {εCI : ℕ → ℕ → ℝ≥0}
    (hCCA : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinQueries εCCA)
    (hCI : Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      Game.WithinQueries εCI) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      (fun n q adversary => AEWithinQueries n (q, 1) adversary)
      (fun n q => εCCA n (q, 1) + εCI n q) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨decBound, _, hdecBound⟩ := E.exists_decryption_length_bound
  intro n q adversary hadv
  have hle := E.advantage_aeRealGame_aeIdealGame_le_of_le_one ctBound decBound adversary n
    (SymmetricCipher.isDecryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.2)
    (hctBound n) (hdecBound n)
  have hcca := hCCA n (q, 1) _ (aeWithinQueries_aeToCCAAdversary ctBound decBound hadv)
  have hci := hCI n q _
    (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded ctBound
      0 true (SymmetricCipher.aeToCCAAdversary ctBound decBound adversary) n []
      (SymmetricCipher.isEncryptionQueryBounded_aeToCCAAdversary ctBound decBound [] hadv.1))
  exact_mod_cast hle.trans (add_le_add (NNReal.coe_le_coe.mpr hcca) (NNReal.coe_le_coe.mpr hci))

/-- Concrete query-bounded `RealIdealAE → INDCPA` transfer (`(q, 0)` AE queries, `2 * εAE` loss). -/
theorem cpa_indistinguishableWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.cpaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.cpaGame adversary true n))
      Game.WithinQueries (fun n q => 2 * εAE n (q, 0)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n q adversary hq
  have hAE' := fun bit => hAE n (q, 0) _ (aeWithinQueries_cpaToAEAdversary ctBound bit hq)
  exact (E.advantage_cpaGame_le_aeRealGame_aeIdealGame ctBound adversary n (hctBound n)).trans
    ((add_le_add (hAE' false) (hAE' true)).trans_eq (two_mul _).symm)

/-- Concrete query-bounded `RealIdealAE → CiphertextIntegrity` transfer (`(q, 1)` AE queries). -/
theorem ci_succWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.SuccWithin (fun adversary n => ProbComp.eval (E.ciGame adversary n))
      Game.WithinQueries (fun n q => εAE n (q, 1)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n q adversary hq
  rw [E.succProbability_ciGame_eq_advantage_aeRealGame_aeIdealGame ctBound adversary n (hctBound n)]
  exact hAE n (q, 1) _ (aeWithinQueries_ciToAEAdversary ctBound hq)

/-- Concrete query-bounded `RealIdealAE → INDCCA` transfer. -/
theorem cca_indistinguishableWithin_queries
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      AEWithinQueries
      (fun n r => 2 * εAE n (r.1, 0) + 2 * dyadicSize (r.2 - 1) * εAE n (r.1, 1)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n r adversary hadv
  have hle := E.advantage_ccaGame_le ctBound (fun _ => r.2) adversary n hadv.2 (hctBound n)
  have hcpa := cpa_indistinguishableWithin_queries E hAE n r.1
    (SymmetricCipher.ccaToCPAAdversary ctBound adversary)
    (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound
      adversary n [] hadv.1)
  have hmul := fun bit => mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr
    (ci_succWithin_queries E hAE n r.1
      (SymmetricCipher.ccaToCIAdversary ctBound (fun _ => r.2) bit adversary)
      (SymmetricCipher.isQueryBounded_ccaToCIAdversary_of_isEncryptionQueryBounded ctBound
        (fun _ => r.2) bit adversary n [] hadv.1)))
    (Nat.cast_nonneg (α := ℝ) (dyadicSize (r.2 - 1)))
  have htotal := hle.trans
    (add_le_add (add_le_add (hmul false) (NNReal.coe_le_coe.mpr hcpa)) (hmul true))
  have hfin : (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
      (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      ((2 * εAE n (r.1, 0) + 2 * dyadicSize (r.2 - 1) * εAE n (r.1, 1) : ℝ≥0) : ℝ) := by
    refine htotal.trans_eq ?_
    push_cast
    ring
  exact_mod_cast hfin

/-- Lossless `Qd ≤ 1` specialization of `cca_indistinguishableWithin_queries` without the
`dyadicSize 0 = 2` factor on the CI advantage. -/
theorem cca_indistinguishableWithin_queries_le_one
    (E : SymmetricCipher) {εAE : ℕ → ℕ × ℕ → ℝ≥0}
    (hAE : Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.aeRealGame adversary n))
      (fun adversary n => ProbComp.eval (E.aeIdealGame adversary n))
      AEWithinQueries εAE) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.ccaGame adversary false n))
      (fun adversary n => ProbComp.eval (E.ccaGame adversary true n))
      (fun n q adversary => AEWithinQueries n (q, 1) adversary)
      (fun n q => 2 * εAE n (q, 0) + 2 * εAE n (q, 1)) := by
  obtain ⟨ctBound, _, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  intro n q adversary hadv
  have hfalse := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => 1)
    adversary false n hadv.2 (hctBound n)
  have htrue := E.advantage_ccaGame_ccaRejectGame_le_sum ctBound (fun _ => 1)
    adversary true n hadv.2 (hctBound n)
  simp only [Finset.range_one, Finset.sum_singleton] at hfalse htrue
  have hcpaEq := fun bit => E.eval_cpaGame_ccaToCPAAdversary ctBound adversary bit n (hctBound n)
  have hcpa := cpa_indistinguishableWithin_queries E hAE n q
    (SymmetricCipher.ccaToCPAAdversary ctBound adversary)
    (SymmetricCipher.isQueryBounded_ccaToCPAAdversary_of_isEncryptionQueryBounded ctBound
      adversary n [] hadv.1)
  have hci := fun bit => ci_succWithin_queries E hAE n q
    (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 bit adversary)
    (SymmetricCipher.isQueryBounded_ccaToCIAtIndexAdversary_of_isEncryptionQueryBounded ctBound
      0 bit adversary n [] hadv.1)
  have htri : (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
      (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      (Game.succProbability (ProbComp.eval (E.ciGame
        (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 false adversary) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) false n))
        (ProbComp.eval (E.cpaGame (SymmetricCipher.ccaToCPAAdversary ctBound adversary) true n)) :
        ℝ) +
      (Game.succProbability (ProbComp.eval (E.ciGame
        (SymmetricCipher.ccaToCIAtIndexAdversary ctBound 0 true adversary) n)) : ℝ) := by
    game_trans
      [ProbComp.eval (E.ccaRejectGame adversary false n),
       ProbComp.eval (E.ccaRejectGame adversary true n)]
      using [hfalse, by rw [← hcpaEq false, ← hcpaEq true], htrue]
  have hfin : (Game.advantage (ProbComp.eval (E.ccaGame adversary false n))
      (ProbComp.eval (E.ccaGame adversary true n)) : ℝ) ≤
      ((2 * εAE n (q, 0) + 2 * εAE n (q, 1) : ℝ≥0) : ℝ) := by
    refine htri.trans ((add_le_add (add_le_add (NNReal.coe_le_coe.mpr (hci false))
      (NNReal.coe_le_coe.mpr hcpa)) (NNReal.coe_le_coe.mpr (hci true))).trans_eq ?_)
    push_cast
    ring
  exact_mod_cast hfin

end Cslib.Crypto
