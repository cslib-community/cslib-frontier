/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.KEMFromPKE.CCA
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Finite-Control Security, Query Bounds, and Tightness for `KEMFromPKE`

Concrete counterparts, `< 1` non-triviality regimes, asymptotic recoveries, and exact sharpness
refutations for the encrypted-key KEM construction `Cslib.Crypto.Encryption.encryptKeyEncaps`
(`CslibFrontier/Crypto/Computational/Encryption/KEMFromPKE.lean` and
`CslibFrontier/Crypto/Computational/Encryption/KEMFromPKE/CCA.lean`, [BonehShoup2023],
Exercises 11.9(e) and 12.5(f)).

## Main definitions

* `Cslib.Crypto.Encryption.kemFromPKEControlProfile`,
  `Cslib.Crypto.Encryption.kemFromPKEChooseBudget`,
  `Cslib.Crypto.Encryption.kemFromPKEControlBudgets`: adversary-independent finite-control
  `StageControlProfile` and scalar `StageControlBudgets` lifts across `kemToPKEAdversary`.
* `Cslib.Crypto.Encryption.WithinCCA2Queries`: per-stage `(q.1, q.2)` adaptive decryption query
  budget for `CCA2AdversaryOf Msg` at security parameter `n`.
* `Cslib.Crypto.Encryption.plainKeyEncrypt`, `Cslib.Crypto.Encryption.keyMatchDistinguisher`,
  `Cslib.Crypto.Encryption.keyMatchOracleDistinguisher`: `0`-query witness achieving exact
  CPA and CCA distinguishing advantage `1 - (2 ^ keyLen n)⁻¹`.
* `Cslib.Crypto.Encryption.tagAppendEncrypt`, `Cslib.Crypto.Encryption.tagStripDecrypt`,
  `Cslib.Crypto.Encryption.properTagSpace`, `Cslib.Crypto.Encryption.tagFlipDistinguisher`:
  CPA-preserving malleable-tag PKE wrapper and `1`-query KEM-CCA2 distinguisher achieving exact
  advantage `1 - (2 ^ keyLen n)⁻¹` when `ctSpace` admits `true :: _` and `0` under
  `properTagSpace`.

## Main results

* `Cslib.Crypto.Encryption.exists_withinStageControl_kemToPKEAdversary`: unified finite-control
  (`ControlProfile` and scalar `UpTo`) transfer across `kemToPKEAdversary` with fixed overheads.
* `Cslib.Crypto.Encryption.kemINDCPA_controlWithin_encryptKeyEncaps`,
  `Cslib.Crypto.Encryption.kemINDCPA_controlWithinUpTo_encryptKeyEncaps`,
  `Cslib.Crypto.Encryption.kemINDCPA_of_controlWithin_encryptKeyEncaps`: concrete finite-control
  IND-CPA transfers (`WithinStageControl` → `WithinDistinguisherControl`, both profile and `UpTo`)
  and asymptotic `KEMINDCPA` recovery.
* `Cslib.Crypto.Encryption.withinCCA2Queries_kemToCCAAdversary`,
  `Cslib.Crypto.Encryption.kemCCA_withinAllQueries_encryptKeyEncaps`,
  `Cslib.Crypto.Encryption.kemCCA_of_withinCCA2Queries`: non-vacuous `Game.WithinAllQueries`
  KEM-CCA2 transfer from `WithinCCA2Queries` and asymptotic query-bounded recovery.
* `Cslib.Crypto.Encryption.advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le`:
  unconditional `≤ 1 - (2 ^ keyLen n)⁻¹` upper bound (`< 1` at every parameter `n`, and `= 0`
  whenever `keyLen n = 0`) against arbitrary unbounded distinguishers.
* `Cslib.Crypto.Encryption.not_kemCPA_controlWithin_plainKeyEncrypt`,
  `Cslib.Crypto.Encryption.not_kemCCA_withinAllQueries_plainKeyEncrypt`,
  `Cslib.Crypto.Encryption.not_kemCCA_withinAllQueries_tagAppendEncrypt`,
  `Cslib.Crypto.Encryption.not_kemCCA_of_tagAppendEncrypt`: exact `1 - (2 ^ keyLen n)⁻¹`
  sharpness refutations via `Game.IndistinguishableWithin.not_of_lt`, together with finite-control
  IND-CPA preservation (`kemINDCPA_controlWithin_tagAppendEncrypt`) and `properTagSpace`
  rejection (`advantage_kemCCARealGame_properTagSpace_tagFlip_zero`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 11.9(e) (p. 461) and Exercise 12.5(f) (p. 514).
-/

public section

namespace Cslib.Crypto.Encryption

open Filter Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Finite-control IND-CPA transfers and asymptotic recovery -/

section ConcreteCPA

/-- Finite-control `StageControlProfile` lifted across `kemToPKEAdversary`: Stage 1 uses the
fixed `kemToPKEChoose` profile `bChoose`, and Stage 2 wraps the KEM distinguisher with deterministic
preparation overheads `(kGlue, sGlue, c, d)`. -/
@[expose] def kemFromPKEControlProfile (bChoose : ControlProfile)
    (kGlue sGlue c d : ℕ) (B : ControlProfile) : StageControlProfile where
  choose := bChoose
  guess := prepareControlProfile kGlue sGlue c d B

/-- Scalar `StageControlBudget` for `kemToPKEChoose` up to input length cap `chooseLen n`. -/
@[expose] def kemFromPKEChooseBudget (bChoose : ControlProfile) (chooseLen : ℕ → ℕ)
    (n : ℕ) : StageControlBudget where
  tapes := bChoose.tapes
  states := bChoose.states
  steps := stepEnvelope bChoose.profile (chooseLen n)

/-- Scalar `StageControlBudgets` lifted across `kemToPKEAdversary` up to `(chooseLen, guessLen)`.
-/
@[expose] def kemFromPKEControlBudgets (bChoose : ControlProfile) (kGlue sGlue c d : ℕ)
    (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (b : StageControlBudget)
    (n : ℕ) : StageControlBudgets where
  choose := kemFromPKEChooseBudget bChoose chooseLen n
  guess := prepareControlBudget kGlue sGlue c d
    (fun k => guessLen k (stepEnvelope bChoose.profile (chooseLen k))) b n

/-- `kemFromPKEChooseBudget` is polynomial whenever `bChoose.profile` and `chooseLen` are
polynomially bounded. -/
theorem polynomiallyBounded_kemFromPKEChooseBudget {bChoose : ControlProfile}
    {chooseLen : ℕ → ℕ} (hb : PolynomiallyBounded bChoose.profile)
    (hlen : PolynomiallyBounded chooseLen) :
    StageControlBudget.IsPolynomial (kemFromPKEChooseBudget bChoose chooseLen) :=
  ⟨fun _ => rfl, fun _ => rfl, (polynomiallyBounded_stepEnvelope hb).comp hlen⟩

private noncomputable def kemToPKEGuessPrep (p : ℕ × List Bool × List Bool) :
    ℕ × List Bool :=
  (p.1, encKEMChallenge (undelimit p.2.1, (dropDelimited p.2.1, p.2.2)))

private theorem kemToPKEGuessPrep_polytime :
    ComputableInPolyTime kemToPKEGuessPrep encGuessInput (encProd encUnary encBits) := by
  unfold kemToPKEGuessPrep
  realize_ppt

/-- **Unified finite-control transfer across `kemToPKEAdversary`** (covering both `ControlProfile`
and length-capped scalar `StageControlBudgets`): given `ComputableInPolyTime keyLen`, fixed
overheads `(bChoose, kGlue, sGlue, c, d)` independent of the distinguisher and `n` lift
`WithinDistinguisherControl` to `WithinStageControl encBits` and `WithinDistinguisherControlUpTo`
to `WithinStageControlUpTo encBits`. -/
theorem exists_withinStageControl_kemToPKEAdversary {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ (bChoose : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded bChoose.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
        (∀ (n : ℕ) (B : ControlProfile) (distinguisher : Distinguisher),
          WithinDistinguisherControl n B distinguisher →
          WithinStageControl encBits n
            (kemFromPKEControlProfile bChoose kGlue sGlue c d B)
            (kemToPKEAdversary keyLen distinguisher)) ∧
        (∀ (chooseLen : ℕ → ℕ) (guessLen : ℕ → ℕ → ℕ) (n : ℕ)
          (b : StageControlBudget) (distinguisher : Distinguisher),
          WithinDistinguisherControlUpTo
            (fun k => gluePoly c d (guessLen k (stepEnvelope bChoose.profile (chooseLen k))))
            n b distinguisher →
          WithinStageControlUpTo encBits chooseLen guessLen n
            (kemFromPKEControlBudgets bChoose kGlue sGlue c d chooseLen guessLen b n)
            (kemToPKEAdversary keyLen distinguisher)) := by
  obtain ⟨bChoose, hbChoose, hchoose⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPTOn_kemToPKEChoose hkeyLen)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprof, hup⟩ :=
    exists_withinControlProfile_prepare_upTo (output := encBool) kemToPKEGuessPrep_polytime
  refine ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, ?_, ?_⟩
  · intro n B D hD
    exact ⟨hchoose n,
      (hprof n B (fun x => D x.1 x.2) hD).congr fun _ => rfl⟩
  · intro chooseLen guessLen n b D hD
    refine ⟨⟨bChoose.profile, fun m hm => le_stepEnvelope bChoose.profile hm, hchoose n⟩, ?_⟩
    obtain ⟨T, hT, hctrl⟩ := hup
      (fun k => guessLen k (stepEnvelope bChoose.profile (chooseLen k))) n b
      (fun x => D x.1 x.2) hD
    exact ⟨T, hT, hctrl.congr fun _ => rfl⟩

/-- **Finite-control concrete IND-CPA transfer for `encryptKeyEncaps` (`ControlProfile`):**
lifts concrete `WithinStageControl encBits` equal-length PKE security at error `ε` to concrete
`WithinDistinguisherControl` KEM-CPA security with exact error
`ε n (kemFromPKEControlProfile bChoose kGlue sGlue c d B)`. -/
theorem kemINDCPA_controlWithin_encryptKeyEncaps {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A true n))
      (WithinStageControl encBits) ε)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ (bChoose : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded bChoose.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
        Game.IndistinguishableWithin
          (fun D n => ProbComp.eval (kemRealGame keyGen (encryptKeyEncaps keyLen encrypt) D n))
          (fun D n =>
            ProbComp.eval (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen encrypt) D n))
          WithinDistinguisherControl
          (fun n B => ε n (kemFromPKEControlProfile bChoose kGlue sGlue c d B)) := by
  obtain ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, hctrl, -⟩ :=
    exists_withinStageControl_kemToPKEAdversary hkeyLen
  refine ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, fun n B D hD => ?_⟩
  rw [advantage_encryptKeyEncaps_eq]
  exact hPKE n _ _ (hctrl n B D hD)

/-- **Scalar length-capped finite-control IND-CPA transfer (`WithinStageControlUpTo` →
`WithinDistinguisherControlUpTo`):** lifts scalar budget PKE security into KEM-CPA security
with exact budget `kemFromPKEControlBudgets`. -/
theorem kemINDCPA_controlWithinUpTo_encryptKeyEncaps {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {chooseLen : ℕ → ℕ} {guessLen : ℕ → ℕ → ℕ} {ε : ℕ → StageControlBudgets → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A true n))
      (WithinStageControlUpTo encBits chooseLen guessLen) ε)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ∃ (bChoose : ControlProfile) (kGlue sGlue c d : ℕ),
      PolynomiallyBounded bChoose.profile ∧ 1 ≤ c ∧ 1 ≤ d ∧
        Game.IndistinguishableWithin
          (fun D n => ProbComp.eval (kemRealGame keyGen (encryptKeyEncaps keyLen encrypt) D n))
          (fun D n =>
            ProbComp.eval (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen encrypt) D n))
          (fun n b D => WithinDistinguisherControlUpTo
            (fun k => gluePoly c d (guessLen k (stepEnvelope bChoose.profile (chooseLen k))))
            n b D)
          (fun n b => ε n
            (kemFromPKEControlBudgets bChoose kGlue sGlue c d chooseLen guessLen b n)) := by
  obtain ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, -, hup⟩ :=
    exists_withinStageControl_kemToPKEAdversary hkeyLen
  refine ⟨bChoose, kGlue, sGlue, c, d, hbChoose, hc, hd, fun n b D hD => ?_⟩
  rw [advantage_encryptKeyEncaps_eq]
  exact hPKE n _ _ (hup chooseLen guessLen n b D hD)

/-- **Asymptotic `KEMINDCPA` recovery from finite-control PKE security:** whenever the PKE scheme
satisfies `WithinStageControl encBits` concrete IND-CPA with error negligible on every pair of
polynomially bounded stage profiles, `encryptKeyEncaps keyLen encrypt` satisfies `KEMINDCPA`. -/
theorem kemINDCPA_of_controlWithin_encryptKeyEncaps {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A true n))
      (WithinStageControl encBits) ε)
    (hneg : ∀ B : StageControlProfile,
      PolynomiallyBounded B.choose.profile → PolynomiallyBounded B.guess.profile →
        Negligible fun n => ε n B)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    KEMINDCPA keyLen keyGen (encryptKeyEncaps keyLen encrypt) := by
  obtain ⟨bChoose, kGlue, sGlue, c, d, hbChoose, -, -, hconc⟩ :=
    kemINDCPA_controlWithin_encryptKeyEncaps hPKE hkeyLen
  intro D hD
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn hD
  have _ := hneg (kemFromPKEControlProfile bChoose kGlue sGlue c d B) hbChoose
    (polynomiallyBounded_prepareSteps hB)
  negligible using fun n => hconc n B D (hwB n)

end ConcreteCPA

/-! ### Query-bounded CCA2 transfers, unconditional `1 - 2^(-keyLen n)` ceiling, and `< 1` regime -/

section ConcreteCCAAndInformationTheoretic

/-- Per-stage adaptive decryption query budget at security parameter `n` for `CCA2AdversaryOf Msg`:
`q.1` Phase-1 queries on every public key and `q.2` Phase-2 queries on every saved state and
challenge ciphertext. -/
@[expose] def WithinCCA2Queries {Msg : Type} (n : ℕ) (q : ℕ × ℕ)
    (adversary : CCA2AdversaryOf Msg) : Prop :=
  (∀ pk, (adversary.choose n pk).IsQueryBounded q.1) ∧
    (∀ state ct, (adversary.guess n state ct).IsQueryBounded q.2)

/-- Input-uniform `q`-query KEM distinguishers lift to `(0, q)`-query `WithinCCA2Queries`
adversaries under `kemToCCAAdversary`. -/
theorem withinCCA2Queries_kemToCCAAdversary (keyLen : ℕ → ℕ)
    {distinguisher : OracleDistinguisher} {n q : ℕ}
    (hq : Game.WithinAllQueries n q distinguisher) :
    WithinCCA2Queries n (0, q) (kemToCCAAdversary keyLen distinguisher) :=
  ⟨kemToCCAAdversary_choose_isQueryBounded keyLen distinguisher n, fun _ _ => hq _⟩

/-- **Non-vacuous query-bounded concrete KEM-CCA2 transfer:** `WithinCCA2Queries` security of
the equal-length PKE scheme restricted to `ctSpace` transfers directly to `Game.WithinAllQueries`
security of `kemCCARealGame` vs `kemCCAIdealGame` with bound `fun n q => ε n (0, q)`. -/
theorem kemCCA_withinAllQueries_encryptKeyEncaps {ctSpace : ℕ → List Bool → Bool}
    {keyLen : ℕ → ℕ} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits
        keyGen encrypt (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none) A false n))
      (fun A n => ProbComp.eval (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits
        keyGen encrypt (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none) A true n))
      WithinCCA2Queries ε) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval
        (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt D n))
      (fun D n => ProbComp.eval
        (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt D n))
      Game.WithinAllQueries (fun n q => ε n (0, q)) := by
  intro n q D hq
  rw [advantage_encryptKeyEncaps_cca_eq]
  exact hPKE n (0, q) _ (withinCCA2Queries_kemToCCAAdversary keyLen hq)

/-- **Asymptotic query-bounded KEM-CCA2 recovery:** if `WithinCCA2Queries` PKE error `ε n (0, q n)`
is negligible along every polynomially bounded `q : ℕ → ℕ`, then every `OracleDistinguisher`
admitting a polynomial `Game.WithinAllQueries` schedule has negligible KEM-CCA2 advantage. (For
input-length-dependent `IsOraclePPT` adversaries under `WordINDCCA2`, see
`WordINDCCA2.indistinguishable_encryptKeyEncaps`.) -/
theorem kemCCA_of_withinCCA2Queries {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits
        keyGen encrypt (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none) A false n))
      (fun A n => ProbComp.eval (cca2GameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits
        keyGen encrypt (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none) A true n))
      WithinCCA2Queries ε)
    (hneg : ∀ q : ℕ → ℕ, PolynomiallyBounded q → Negligible fun n => ε n (0, q n)) :
    Game.Indistinguishable
      (fun D n => ProbComp.eval
        (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt D n))
      (fun D n => ProbComp.eval
        (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt D n))
      (fun D => ∃ q : ℕ → ℕ, PolynomiallyBounded q ∧ ∀ n, Game.WithinAllQueries n (q n) D) := by
  refine Game.IndistinguishableWithin.indistinguishable PolynomiallyBounded
    (kemCCA_withinAllQueries_encryptKeyEncaps hPKE) (fun D hD => ?_) hneg
  obtain ⟨q, hpoly, hq⟩ := hD
  exact ⟨q, hpoly, Filter.Eventually.of_forall hq⟩

/-- **Eventual `< δ` concrete regime from asymptotic `WordINDCCA2`:** for every uniform strict
oracle PPT distinguisher `D` and every positive threshold `0 < δ` (in particular `δ = 1`),
`WordINDCCA2` guarantees `Game.advantage ... < δ` for all sufficiently large `n`. -/
theorem WordINDCCA2.eventually_advantage_encryptKeyEncaps_lt
    {ctSpace : ℕ → List Bool → Bool} {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hsecure : WordINDCCA2 keyGen encrypt
      (fun n sk ct => if ctSpace n ct then decrypt n sk ct else none))
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {D : OracleDistinguisher} (hD : IsOraclePPT encBool D) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ n in Filter.atTop,
      Game.advantage
        (ProbComp.eval
          (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt D n))
        (ProbComp.eval
          (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt D n)) <
        δ := by
  have h := (hsecure.indistinguishable_encryptKeyEncaps hkeyLen D hD 0).eventually_lt_const
    (by exact_mod_cast hδ)
  exact h.mono fun n hn => by
    dsimp only at hn
    rw [pow_zero, one_mul] at hn
    exact NNReal.coe_lt_coe.mp hn

private theorem uniformList_bind_split_single (m : ℕ) (k : List Bool)
    (hk : k ∈ (BitString.uniformList m).support) (g : List Bool → ENNReal)
    (hg : ∀ x, g x ≤ 1) :
    ((2 : ENNReal) ^ m)⁻¹ * g k ≤ ∑' x, BitString.uniformList m x * g x ∧
      ∑' x, BitString.uniformList m x * g x ≤
        ((2 : ENNReal) ^ m)⁻¹ * g k + (1 - ((2 : ENNReal) ^ m)⁻¹) := by
  have hu : BitString.uniformList m k = ((2 : ENNReal) ^ m)⁻¹ := by
    simp [BitString.uniformList_apply, BitString.length_of_mem_support_uniformList hk]
  refine ⟨by rw [← hu]; exact le_tsum (fun x => BitString.uniformList m x * g x) k, ?_⟩
  have h1 := (tsum_eq_add_tsum_ite (f := BitString.uniformList m) k).symm
  rw [PMF.tsum_coe, hu] at h1
  rw [tsum_eq_add_tsum_ite (f := fun x => BitString.uniformList m x * g x) k, hu,
    ← h1, ENNReal.add_sub_cancel_left (ENNReal.inv_ne_top.mpr (by positivity))]
  exact add_le_add le_rfl (tsum_le_tsum fun x => by
    split_ifs <;> simp [mul_le_of_le_one_right' (hg x)])

private theorem real_abs_sub_le_of_mul_bounds {p r i : ℝ}
    (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hlow : p * r ≤ i) (hhi : i ≤ p * r + (1 - p)) :
    |r - i| ≤ 1 - p := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : (1 - p) * r ≤ 1 - p := mul_le_of_le_one_right (by linarith) hr1
    linarith
  · have h2 : (1 - p) * (1 - r) ≤ 1 - p := by nlinarith
    linarith

private theorem kemRealIdealWith_mul_bounds (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (next : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool) (n : ℕ) :
    let p : ENNReal := ((2 : ENNReal) ^ keyLen n)⁻¹
    let r : ENNReal :=
      ProbComp.eval (kemRealGameWith keyGen (encryptKeyEncaps keyLen encrypt) next n) true
    let i : ENNReal :=
      ProbComp.eval (kemIdealGameWith keyLen keyGen (encryptKeyEncaps keyLen encrypt) next n) true
    p * r ≤ i ∧ i ≤ p * r + (1 - p) := by
  let p : ENNReal := ((2 : ENNReal) ^ keyLen n)⁻¹
  let dOuter : PMF (List Bool × List Bool × List Bool × List Bool) :=
    (ProbComp.eval (keyGen n)).bind fun keys => (BitString.uniformList (keyLen n)).bind fun k =>
      (ProbComp.eval (encrypt n keys.1 k)).bind fun ct => PMF.pure (keys.2, keys.1, k, ct)
  have hk (q) (hq : q ∈ dOuter.support) := by
    have hmem : q.2.2.1 ∈ (BitString.uniformList (keyLen n)).support := by
      supp_cases hq [dOuter] with ⟨_, -, _, hk, _, -, rfl⟩; exact hk
    simpa [PMF.bind_apply] using uniformList_bind_split_single (keyLen n) q.2.2.1 hmem
      (fun kIdeal => ProbComp.eval (next n q.1 q.2.1 kIdeal q.2.2.2) true)
      fun _ => PMF.coe_le_one _ _
  have hreal : ProbComp.eval (kemRealGameWith keyGen (encryptKeyEncaps keyLen encrypt) next n) =
      dOuter.bind fun q => ProbComp.eval (next n q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    simp [dOuter, kemRealGameWith, encryptKeyEncaps, ProbComp.eval_bind, BitString.eval_sampleList]
  have hideal : ProbComp.eval
        (kemIdealGameWith keyLen keyGen (encryptKeyEncaps keyLen encrypt) next n) =
      dOuter.bind fun q => (BitString.uniformList (keyLen n)).bind fun kIdeal =>
        ProbComp.eval (next n q.1 q.2.1 kIdeal q.2.2.2) := by
    simp [dOuter, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps, ProbComp.eval_bind,
      BitString.eval_sampleList]
  dsimp only
  rw [hreal, hideal, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine ⟨tsum_le_tsum fun q => ?_, ?_⟩
  · by_cases hq : q ∈ dOuter.support
    · rw [← mul_assoc, mul_comm ((2 : ENNReal) ^ keyLen n)⁻¹ (dOuter q), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hk q hq).1 zero_le
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hq]
  · have hconst : ∑' q : List Bool × List Bool × List Bool × List Bool, dOuter q * (1 - p) =
        1 - p := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    conv_rhs => rw [← hconst, ← tsum_add]
    refine tsum_le_tsum fun q => ?_
    by_cases hq : q ∈ dOuter.support
    · exact (mul_le_mul_of_nonneg_left (hk q hq).2 zero_le).trans_eq (by ring)
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hq]

/-- **Unconditional `1 - 2^(-keyLen n)` information-theoretic upper bound** for any continuation
`next` and arbitrary unbounded KEM algorithms: because `kIdeal = k` occurs with probability
`2^(-keyLen n)` in the ideal experiment, no continuation can separate `kemRealGameWith` from
`kemIdealGameWith` by more than `1 - (2 ^ keyLen n)⁻¹`. -/
theorem advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (next : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemRealGameWith keyGen (encryptKeyEncaps keyLen encrypt) next n))
        (ProbComp.eval
          (kemIdealGameWith keyLen keyGen (encryptKeyEncaps keyLen encrypt) next n)) ≤
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  obtain ⟨hlow, hhi⟩ := kemRealIdealWith_mul_bounds keyLen keyGen encrypt next n
  have hp_le : ((2 : ENNReal) ^ keyLen n)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (one_le_pow₀ (by norm_num))
  have hr_le : ProbComp.eval (kemRealGameWith keyGen
      (encryptKeyEncaps keyLen encrypt) next n) true ≤ 1 := PMF.coe_le_one _ _
  ennreal_to_real at hlow hhi
  ennreal_to_real at hp_le hr_le
  have habs := real_abs_sub_le_of_mul_bounds hp_le ENNReal.toReal_nonneg hr_le hlow hhi
  have hp_nn : ((2 : ℝ≥0) ^ keyLen n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  refine NNReal.coe_le_coe.mp ?_
  rw [Game.advantage, Game.succProbability, Game.succProbability, coe_nnDist, NNReal.dist_eq,
    NNReal.coe_sub hp_nn, NNReal.coe_one, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_ofNat]
  simpa using habs

/-- **Unconditional `1 - 2^(-keyLen n)` CPA ceiling** for `encryptKeyEncaps` against arbitrary
unbounded distinguishers. -/
theorem advantage_kemRealGame_encryptKeyEncaps_le (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (distinguisher : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemRealGame keyGen (encryptKeyEncaps keyLen encrypt) distinguisher n))
        (ProbComp.eval
          (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen encrypt) distinguisher n)) ≤
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ :=
  advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le keyLen keyGen encrypt _ n

/-- **Unconditional `1 - 2^(-keyLen n)` CCA2 ceiling** for `encryptKeyEncaps` against arbitrary
unbounded oracle distinguishers. -/
theorem advantage_kemCCARealGame_encryptKeyEncaps_le (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval
          (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt distinguisher n))
        (ProbComp.eval
          (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt
            distinguisher n)) ≤
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ :=
  advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le keyLen keyGen encrypt _ n

/-- **Unconditional `< 1` regime for `encryptKeyEncaps` (IND-CPA):** because `2^(-keyLen n) > 0`,
no unbounded distinguisher can reach advantage `1` at any parameter `n`. -/
theorem advantage_kemRealGame_encryptKeyEncaps_lt_one (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (distinguisher : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemRealGame keyGen (encryptKeyEncaps keyLen encrypt) distinguisher n))
        (ProbComp.eval
          (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen encrypt) distinguisher n)) < 1 := by
  have hpos : (0 : ℝ≥0) < (2 ^ keyLen n : ℝ≥0)⁻¹ := by positivity
  exact (advantage_kemRealGame_encryptKeyEncaps_le keyLen keyGen encrypt distinguisher n).trans_lt
    (tsub_lt_self zero_lt_one hpos)

/-- **Unconditional `< 1` regime for `encryptKeyEncaps` (KEM-CCA2):** because `2^(-keyLen n) > 0`,
no unbounded oracle distinguisher can reach advantage `1` at any parameter `n`. -/
theorem advantage_kemCCARealGame_encryptKeyEncaps_lt_one (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval
          (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt distinguisher n))
        (ProbComp.eval
          (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt
            distinguisher n)) < 1 := by
  have hpos : (0 : ℝ≥0) < (2 ^ keyLen n : ℝ≥0)⁻¹ := by positivity
  exact (advantage_kemCCARealGame_encryptKeyEncaps_le ctSpace keyLen keyGen encrypt decrypt
    distinguisher n).trans_lt (tsub_lt_self zero_lt_one hpos)

/-- Whenever `keyLen n = 0`, the real and ideal KEM-CPA experiments have identical distributions
and `0` advantage for every distinguisher. -/
theorem eval_kemRealGame_eq_kemIdealGame_of_keyLen_zero {keyLen : ℕ → ℕ} {n : ℕ}
    (hzero : keyLen n = 0) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (distinguisher : Distinguisher) :
    ProbComp.eval (kemRealGame keyGen (encryptKeyEncaps keyLen encrypt) distinguisher n) =
      ProbComp.eval
        (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen encrypt) distinguisher n) := by
  simp [kemRealGame, kemIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
    BitString.eval_sampleList, hzero, BitString.uniformList_zero]

/-- Whenever `keyLen n = 0`, the real and ideal KEM-CCA2 experiments have identical distributions
and `0` advantage for every adaptive oracle distinguisher. -/
theorem eval_kemCCARealGame_eq_kemCCAIdealGame_of_keyLen_zero (ctSpace : ℕ → List Bool → Bool)
    {keyLen : ℕ → ℕ} {n : ℕ} (hzero : keyLen n = 0)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (distinguisher : OracleDistinguisher) :
    ProbComp.eval
        (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt distinguisher n) =
      ProbComp.eval
        (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt
          distinguisher n) := by
  simp [kemCCARealGame, kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
    BitString.eval_sampleList, hzero, BitString.uniformList_zero]

/-- Concrete `0`-advantage KEM-CPA whenever the resource predicate enforces `keyLen n = 0`. -/
theorem kemCPA_zeroKeyLen_indistinguishableWithin {Resource : Type*} (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (Within : ℕ → Resource → Distinguisher → Prop)
    (hzero : ∀ n r D, Within n r D → keyLen n = 0) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (kemRealGame keyGen (encryptKeyEncaps keyLen encrypt) D n))
      (fun D n =>
        ProbComp.eval (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen encrypt) D n))
      Within (fun _ _ => 0) := by
  intro n r D hD
  simp [eval_kemRealGame_eq_kemIdealGame_of_keyLen_zero (hzero n r D hD)]

/-- Concrete `0`-advantage KEM-CCA2 whenever the resource predicate enforces `keyLen n = 0`. -/
theorem kemCCA_zeroKeyLen_indistinguishableWithin {Resource : Type*}
    (ctSpace : ℕ → List Bool → Bool) (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (Within : ℕ → Resource → OracleDistinguisher → Prop)
    (hzero : ∀ n r D, Within n r D → keyLen n = 0) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval
        (kemCCARealGame ctSpace keyGen (encryptKeyEncaps keyLen encrypt) decrypt D n))
      (fun D n => ProbComp.eval
        (kemCCAIdealGame ctSpace keyLen keyGen (encryptKeyEncaps keyLen encrypt) decrypt D n))
      Within (fun _ _ => 0) := by
  intro n r D hD
  simp [eval_kemCCARealGame_eq_kemCCAIdealGame_of_keyLen_zero ctSpace (hzero n r D hD)]

end ConcreteCCAAndInformationTheoretic

/-! ### Sharpness and concrete break refutations -/

section SharpnessAndBreaks

/-- Plaintext-revealing encryption `plainKeyEncrypt _ _ m = pure m`: satisfies uniform strict PPT
and correctness (`decrypt _ _ c = some c`), while achieving the exact `1 - 2^(-keyLen n)` ceiling
with `0` queries. -/
@[expose] def plainKeyEncrypt (_ : ℕ) (_ : List Bool) (m : List Bool) : ProbComp (List Bool) :=
  pure m

/-- `plainKeyEncrypt` is uniformly strict PPT. -/
@[fun_prop] theorem isPPTOn_plainKeyEncrypt :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun p => plainKeyEncrypt p.1 p.2.1 p.2.2) := by
  unfold plainKeyEncrypt
  ppt

/-- `0`-query closed distinguisher checking whether the KEM ciphertext equals the shown key. -/
@[expose] def keyMatchDistinguisher : Distinguisher := fun _ input =>
  let key := undelimit (dropDelimited input)
  let ct := dropDelimited (dropDelimited input)
  pure (key == ct)

/-- Oracle-level lift of `keyMatchDistinguisher` making `0` decapsulation queries on all inputs. -/
@[expose] def keyMatchOracleDistinguisher : OracleDistinguisher := fun n input =>
  ProbOracleComp.sample (keyMatchDistinguisher n input)

/-- `keyMatchDistinguisher` runs within a single fixed polynomially bounded `ControlProfile`. -/
theorem exists_withinControlProfile_keyMatchDistinguisher :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B keyMatchDistinguisher := by
  have hppt : IsPPT encBool keyMatchDistinguisher := by
    unfold keyMatchDistinguisher
    ppt
  exact exists_withinControlProfile_of_isPPTOn hppt

/-- `keyMatchOracleDistinguisher` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_keyMatchOracleDistinguisher :
    IsOraclePPT encBool keyMatchOracleDistinguisher := by
  have hppt : IsPPT encBool keyMatchDistinguisher := by
    unfold keyMatchDistinguisher
    ppt
  exact hppt.isOraclePPTOn.isOraclePPT

/-- `keyMatchOracleDistinguisher` makes `0` external queries on every input. -/
theorem withinAllQueries_keyMatchOracleDistinguisher (n : ℕ) :
    Game.WithinAllQueries n 0 keyMatchOracleDistinguisher :=
  fun _ => ProbOracleComp.IsQueryBounded.sample _

private theorem uniformList_bind_decide_eq_true (m : ℕ) (k : List Bool)
    (hk : k.length = m) :
    ((BitString.uniformList m).bind fun shown => PMF.pure (decide (shown = k))) true =
      ((2 : ENNReal) ^ m)⁻¹ := by
  rw [PMF.bind_apply, tsum_eq_single k]
  · simp [BitString.uniformList_apply, hk]
  · intro x hx
    simp [hx]

/-- Against `plainKeyEncrypt`, `keyMatchDistinguisher` achieves exact KEM-CPA advantage
`1 - (2 ^ keyLen n)⁻¹`, matching `advantage_kemRealGame_encryptKeyEncaps_le`. -/
theorem advantage_kemRealGame_plainKeyEncrypt_eq (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (n : ℕ) :
    Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen (encryptKeyEncaps keyLen plainKeyEncrypt)
            keyMatchDistinguisher n))
        (ProbComp.eval
          (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen plainKeyEncrypt)
            keyMatchDistinguisher n)) =
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval
      (kemRealGame keyGen (encryptKeyEncaps keyLen plainKeyEncrypt) keyMatchDistinguisher n) =
      PMF.pure true := by
    simp [kemRealGame, kemRealGameWith, encryptKeyEncaps, plainKeyEncrypt,
      keyMatchDistinguisher, ProbComp.eval_bind, encKEMChallenge, encProd_apply, encBits_apply,
      PMF.map, Function.comp_def, PMF.bind_const]
  have hideal : ProbComp.eval
      (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen plainKeyEncrypt)
        keyMatchDistinguisher n) =
      (BitString.uniformList (keyLen n)).bind fun k =>
        (BitString.uniformList (keyLen n)).bind fun shown =>
          PMF.pure (decide (shown = k)) := by
    simp [kemIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps, plainKeyEncrypt,
      keyMatchDistinguisher, ProbComp.eval_bind, BitString.eval_sampleList, encKEMChallenge,
      encProd_apply, encBits_apply, PMF.bind_const, PMF.map, Function.comp_def,
      Bool.beq_eq_decide_eq]
  have hidealTrue : ProbComp.eval
      (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen plainKeyEncrypt)
        keyMatchDistinguisher n) true =
      ((2 : ENNReal) ^ keyLen n)⁻¹ := by
    rw [hideal, PMF.bind_apply]
    calc _ = ∑' k, BitString.uniformList (keyLen n) k * ((2 : ENNReal) ^ keyLen n)⁻¹ := by
          refine tsum_congr fun k => ?_
          by_cases hk : k ∈ (BitString.uniformList (keyLen n)).support
          · rw [uniformList_bind_decide_eq_true (keyLen n) k
              (BitString.length_of_mem_support_uniformList hk)]
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hk]
      _ = ((2 : ENNReal) ^ keyLen n)⁻¹ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hle : ((2 : ℝ≥0) ^ keyLen n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [Game.advantage, Game.succProbability, Game.succProbability, hreal, hidealTrue,
    PMF.pure_apply_self]
  ennreal_to_nnreal
  rw [NNReal.nnDist_eq, tsub_eq_zero_of_le hle, max_eq_left zero_le]

/-- Against `plainKeyEncrypt`, `keyMatchOracleDistinguisher` achieves the same exact KEM-CCA2
advantage `1 - (2 ^ keyLen n)⁻¹` with `0` decapsulation queries. -/
theorem advantage_kemCCARealGame_plainKeyEncrypt_eq (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCARealGame ctSpace keyGen
          (encryptKeyEncaps keyLen plainKeyEncrypt) decrypt keyMatchOracleDistinguisher n))
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
          (encryptKeyEncaps keyLen plainKeyEncrypt) decrypt keyMatchOracleDistinguisher n)) =
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  unfold keyMatchOracleDistinguisher
  rw [eval_kemCCARealGame_sample, eval_kemCCAIdealGame_sample]
  exact advantage_kemRealGame_plainKeyEncrypt_eq keyLen keyGen n

/-- **Concrete CPA sharpness refutation (`Game.IndistinguishableWithin.not_of_lt`):**
there exists a fixed polynomial `ControlProfile` `B` refuting any concrete finite-control KEM-CPA
bound `ε` with `ε n B < 1 - (2 ^ keyLen n)⁻¹` on `plainKeyEncrypt` (for instance `ε n B < 1/2`
whenever `1 ≤ keyLen n`). -/
theorem not_kemCPA_controlWithin_plainKeyEncrypt (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ},
        ε n B < 1 - (2 ^ keyLen n : ℝ≥0)⁻¹ →
        ¬ Game.IndistinguishableWithin
          (fun D n => ProbComp.eval
            (kemRealGame keyGen (encryptKeyEncaps keyLen plainKeyEncrypt) D n))
          (fun D n => ProbComp.eval
            (kemIdealGame keyLen keyGen (encryptKeyEncaps keyLen plainKeyEncrypt) D n))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_keyMatchDistinguisher
  refine ⟨B, hB, fun {ε} {n} hlt => Game.IndistinguishableWithin.not_of_lt n B
    keyMatchDistinguisher (hwB n) ?_⟩
  simpa [advantage_kemRealGame_plainKeyEncrypt_eq] using hlt

/-- **Concrete `0`-query CCA2 sharpness refutation (`Game.IndistinguishableWithin.not_of_lt`):**
any `Game.WithinAllQueries` KEM-CCA2 bound `ε` on `plainKeyEncrypt` with
`ε n 0 < 1 - (2 ^ keyLen n)⁻¹` is false. -/
theorem not_kemCCA_withinAllQueries_plainKeyEncrypt (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    {ε : ℕ → ℕ → ℝ≥0} {n : ℕ} (hlt : ε n 0 < 1 - (2 ^ keyLen n : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps keyLen plainKeyEncrypt) decrypt D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen plainKeyEncrypt) decrypt D n))
      Game.WithinAllQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n 0 keyMatchOracleDistinguisher
    (withinAllQueries_keyMatchOracleDistinguisher n)
    (by simpa [advantage_kemCCARealGame_plainKeyEncrypt_eq] using hlt)

/-- Malleable tag-prepending encryption wrapper `(false :: ·) <$> encrypt n pk m`
([BonehShoup2023], Exercise 12.5(f)): preserves correctness and finite-control IND-CPA security,
while allowing a single flipped-tag decapsulation query to recover the encapsulated key when
`ctSpace` accepts `true :: _`. -/
@[expose] def tagAppendEncrypt
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (n : ℕ) (pk m : List Bool) : ProbComp (List Bool) :=
  (false :: ·) <$> encrypt n pk m

/-- Companion tag-stripping decryptor for `tagAppendEncrypt`: rejects `[]` and forwards `ct.tail`
to `decrypt`. -/
@[expose] def tagStripDecrypt
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  if ct.isEmpty then none else decrypt n sk ct.tail

/-- Canonical ciphertext space `properTagSpace` for `tagAppendEncrypt`: nonempty ciphertexts with
leading `false` tag bit. -/
@[expose] def properTagSpace (_ : ℕ) (ct : List Bool) : Bool :=
  !ct.isEmpty && !ct.headD true

/-- Uniform strict-PPT closure for `tagAppendEncrypt`. -/
@[fun_prop] theorem isPPTOn_tagAppendEncrypt
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encBits) encBits
      (fun p => encrypt p.1 p.2.1 p.2.2)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun p => tagAppendEncrypt encrypt p.1 p.2.1 p.2.2) := by
  unfold tagAppendEncrypt
  ppt

/-- Polynomial-time closure for `tagStripDecrypt`. -/
@[fun_prop] theorem computableInPolyTime_tagStripDecrypt
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hdecrypt : ComputableInPolyTime (fun p => decrypt p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits)) :
    ComputableInPolyTime (fun p => tagStripDecrypt decrypt p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  unfold tagStripDecrypt
  fun_prop

/-- `tagStripDecrypt decrypt` preserves decryption correctness on `encryptKeyEncaps` outputs. -/
theorem decrypt_tagAppendEncrypt {keyLen : ℕ → ℕ}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    {n : ℕ} {pk sk k ct : List Bool}
    (hcorrect : ∀ m c, m.length = keyLen n →
      c ∈ (ProbComp.eval (encrypt n pk m)).support → decrypt n sk c = some m)
    (h : (k, ct) ∈
      (ProbComp.eval (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt) n pk)).support) :
    tagStripDecrypt decrypt n sk ct = some k := by
  apply decrypt_encryptKeyEncaps_some (tagStripDecrypt decrypt) ?_ h
  intro m c hm hc
  supp_cases hc [tagAppendEncrypt] with ⟨c₀, hc₀, rfl⟩
  simpa [tagStripDecrypt] using hcorrect m c₀ hm hc₀

private theorem tagPrependGuess_polytime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, false :: p.2.2))
      encGuessInput encGuessInput := by
  realize_ppt

/-- **`tagAppendEncrypt` preserves finite-control IND-CPA** (and hence KEM-CPA security via
`kemINDCPA_controlWithin_encryptKeyEncaps`) whenever `encrypt` is concretely IND-CPA secure. -/
theorem indcpaControlWithin_tagAppendEncrypt
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {ε : ℕ → StageControlProfile → ℝ≥0}
    (hPKE : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A false n))
      (fun A n => ProbComp.eval
        (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen encrypt A true n))
      (WithinStageControl encBits) ε) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun A n => ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
          (tagAppendEncrypt encrypt) A false n))
        (fun A n => ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
          (tagAppendEncrypt encrypt) A true n))
        (WithinStageControl encBits)
        (fun n B => ε n ⟨B.choose, prepareControlProfile kGlue sGlue c d B.guess⟩) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprof, -⟩ :=
    exists_withinControlProfile_prepare_upTo (output := encBool) tagPrependGuess_polytime
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A ⟨hC, hG⟩ => ?_⟩
  let A' : WordAdversary :=
    { choose := A.choose
      guess := fun k st ct => A.guess k st (false :: ct) }
  have heval (bit : Bool) :
      ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
        (tagAppendEncrypt encrypt) A bit n) =
      ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
        encrypt A' bit n) := by
    simp only [gameOn, tagAppendEncrypt, A', ProbComp.eval_bind, ProbComp.eval_map,
      apply_ite ProbComp.eval]
    congr 1 with keys : 1
    congr 1 with ch : 1
    split_ifs <;> simp [PMF.bind_map, Function.comp_def]
  dsimp only
  rw [heval false, heval true]
  have hG' : WithinControlProfile encGuessInput encBool n
      (prepareControlProfile kGlue sGlue c d B.guess)
      (fun ⟨k, state, ct⟩ => A'.guess k state ct) :=
    (hprof n B.guess (fun ⟨k, st, ct⟩ => A.guess k st ct) hG).congr fun _ => rfl
  exact hPKE n ⟨B.choose, prepareControlProfile kGlue sGlue c d B.guess⟩ A' ⟨hC, hG'⟩

/-- `1`-query adaptive KEM-CCA2 distinguisher querying the flipped-tag ciphertext `true :: ct.tail`
and comparing the bounded decapsulation reply to `true :: key`. -/
@[expose] def tagFlipDistinguisher : OracleDistinguisher := fun _ input => do
  let key := undelimit (dropDelimited input)
  let ct := dropDelimited (dropDelimited input)
  let reply ← List.take (key.length + 1) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), true :: ct.tail)
  return reply == true :: key

/-- `tagFlipDistinguisher` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_tagFlipDistinguisher : IsOraclePPT encBool tagFlipDistinguisher := by
  have hquery : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take ((undelimit (dropDelimited p.2)).length + 1) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), true :: (dropDelimited (dropDelimited p.2)).tail)) :=
    IsOraclePPTOn.query_take () (by fun_prop) (by fun_prop)
  exact (hquery.map_with (f := fun p reply => reply == true :: undelimit (dropDelimited p.2))
    (by fun_prop)).isOraclePPT

/-- `tagFlipDistinguisher` makes at most `1` external query on every input
(`Game.WithinAllQueries`). -/
theorem withinAllQueries_tagFlipDistinguisher (n q : ℕ) (hq : 1 ≤ q) :
    Game.WithinAllQueries n q tagFlipDistinguisher := fun _ =>
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)).bind_pure
    |>.mono hq

private theorem eval_kemCCAContinuation_tagFlip (ctSpace : ℕ → List Bool → Bool)
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ)
    (sk pk k shown c₀ : List Bool) (hlen : k.length = shown.length)
    (hct : ctSpace n (true :: c₀) = true) (hdec : decrypt n sk c₀ = some k) :
    ProbComp.eval (kemCCAContinuation ctSpace (tagStripDecrypt decrypt) tagFlipDistinguisher
      n sk pk shown (false :: c₀)) = PMF.pure (decide (shown = k)) := by
  simp only [kemCCAContinuation, tagFlipDistinguisher, encProd_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, List.tail_cons,
    ProbComp.eval_bind, ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
    OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure,
    StateT.run_map]
  simp [StateT.run, cca2Phase2Oracle, hct, tagStripDecrypt, hdec, encSilentOption, ← hlen,
    Bool.beq_eq_decide_eq, eq_comm]

private theorem eval_kemCCAIdeal_tagFlip_true (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) {n : ℕ}
    (hctSpace : ∀ ct, ctSpace n (true :: ct) = true)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        decrypt n keys.2 c = some m) :
    ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
      (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
      (tagStripDecrypt decrypt) tagFlipDistinguisher n) true =
      ((2 : ENNReal) ^ keyLen n)⁻¹ := by
  have hlaw : ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
      (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
      (tagStripDecrypt decrypt) tagFlipDistinguisher n) =
      (ProbComp.eval (keyGen n)).bind fun _ =>
        (BitString.uniformList (keyLen n)).bind fun k =>
          (BitString.uniformList (keyLen n)).bind fun shown =>
            PMF.pure (decide (shown = k)) := by
    simp only [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
      tagAppendEncrypt, pmf_norm, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    rw [← PMF.bind_const (ProbComp.eval (encrypt n keys.1 k))
      ((BitString.uniformList (keyLen n)).bind fun shown => PMF.pure (decide (shown = k)))]
    refine PMF.bind_congr_on_support _ _ _ fun c₀ hc₀ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun shown hshown => ?_
    exact eval_kemCCAContinuation_tagFlip ctSpace decrypt n keys.2 keys.1 k shown c₀
      ((BitString.length_of_mem_support_uniformList hk).trans
        (BitString.length_of_mem_support_uniformList hshown).symm)
      (hctSpace c₀)
      (hcorrect keys hkeys k c₀ (BitString.length_of_mem_support_uniformList hk) hc₀)
  rw [hlaw, PMF.bind_const, PMF.bind_apply]
  calc _ = ∑' k, BitString.uniformList (keyLen n) k * ((2 : ENNReal) ^ keyLen n)⁻¹ := by
        refine tsum_congr fun k => ?_
        by_cases hk : k ∈ (BitString.uniformList (keyLen n)).support
        · rw [uniformList_bind_decide_eq_true (keyLen n) k
            (BitString.length_of_mem_support_uniformList hk)]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hk]
    _ = ((2 : ENNReal) ^ keyLen n)⁻¹ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Exact `1 - 2^(-keyLen n)` malleability break for `tagAppendEncrypt`:** whenever `(keyGen,
encrypt, decrypt)` is correct on `keyLen n`-bit keys and `ctSpace n` accepts `true :: _`,
`tagFlipDistinguisher` breaks KEM-CCA2 of `(keyGen, tagAppendEncrypt encrypt, tagStripDecrypt
decrypt)` with exact advantage `1 - (2 ^ keyLen n)⁻¹` using `1` query. -/
theorem advantage_kemCCARealGame_tagAppendEncrypt_eq {ctSpace : ℕ → List Bool → Bool}
    (keyLen : ℕ → ℕ) {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)} {n : ℕ}
    (hctSpace : ∀ ct, ctSpace n (true :: ct) = true)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        decrypt n keys.2 c = some m) :
    Game.advantage
        (ProbComp.eval (kemCCARealGame ctSpace keyGen
          (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
          (tagStripDecrypt decrypt) tagFlipDistinguisher n))
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
          (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
          (tagStripDecrypt decrypt) tagFlipDistinguisher n)) =
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (kemCCARealGame ctSpace keyGen
      (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
      (tagStripDecrypt decrypt) tagFlipDistinguisher n) = PMF.pure true := by
    simp only [kemCCARealGame, kemRealGameWith, encryptKeyEncaps, tagAppendEncrypt,
      pmf_norm, BitString.eval_sampleList]
    rw [← PMF.bind_const (ProbComp.eval (keyGen n)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rw [← PMF.bind_const (BitString.uniformList (keyLen n)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    rw [← PMF.bind_const (ProbComp.eval (encrypt n keys.1 k)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun c₀ hc₀ => ?_
    simp [eval_kemCCAContinuation_tagFlip ctSpace decrypt n keys.2 keys.1 k k c₀ rfl
      (hctSpace c₀)
      (hcorrect keys hkeys k c₀ (BitString.length_of_mem_support_uniformList hk) hc₀)]
  have hideal := eval_kemCCAIdeal_tagFlip_true ctSpace keyLen keyGen encrypt decrypt
    hctSpace hcorrect
  have hle : ((2 : ℝ≥0) ^ keyLen n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [Game.advantage, Game.succProbability, Game.succProbability, hreal, hideal,
    PMF.pure_apply_self]
  ennreal_to_nnreal
  rw [NNReal.nnDist_eq, tsub_eq_zero_of_le hle, max_eq_left zero_le]

/-- **Concrete `1`-query KEM-CCA2 sharpness refutation for `tagAppendEncrypt`:** any
`Game.WithinAllQueries` bound `ε` on `(keyGen, tagAppendEncrypt encrypt, tagStripDecrypt decrypt)`
with `ε n q < 1 - (2 ^ keyLen n)⁻¹` at some `(n, q)` with `1 ≤ q` is false when `ctSpace`
accepts `true :: _`. -/
theorem not_kemCCA_withinAllQueries_tagAppendEncrypt {ctSpace : ℕ → List Bool → Bool}
    (keyLen : ℕ → ℕ) {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ} (hq : 1 ≤ q)
    (hlt : ε n q < 1 - (2 ^ keyLen n : ℝ≥0)⁻¹)
    (hctSpace : ∀ ct, ctSpace n (true :: ct) = true)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        decrypt n keys.2 c = some m) :
    ¬ Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
        (tagStripDecrypt decrypt) D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
        (tagStripDecrypt decrypt) D n))
      Game.WithinAllQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n q tagFlipDistinguisher
    (withinAllQueries_tagFlipDistinguisher n q hq)
    (by simpa [advantage_kemCCARealGame_tagAppendEncrypt_eq keyLen hctSpace hcorrect] using hlt)

/-- **Asymptotic KEM-CCA2 refutation for `tagAppendEncrypt`:** whenever `1 ≤ keyLen n` holds
frequently, `(keyGen, tagAppendEncrypt encrypt, tagStripDecrypt decrypt)` fails asymptotic
`IsOraclePPT` KEM-CCA2 security whenever `ctSpace` accepts `true :: _`. -/
theorem not_kemCCA_of_tagAppendEncrypt {ctSpace : ℕ → List Bool → Bool}
    (keyLen : ℕ → ℕ) {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hfreq : ∃ᶠ n in Filter.atTop, 1 ≤ keyLen n)
    (hctSpace : ∀ n ct, ctSpace n (true :: ct) = true)
    (hcorrect : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        decrypt n keys.2 c = some m) :
    ¬ Game.Indistinguishable
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
        (tagStripDecrypt decrypt) D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
        (tagStripDecrypt decrypt) D n))
      (IsOraclePPT encBool) := by
  intro hind
  have hneg := hind tagFlipDistinguisher isOraclePPT_tagFlipDistinguisher
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num) ?_ hneg
  refine hfreq.mono fun n hn => ?_
  rw [advantage_kemCCARealGame_tagAppendEncrypt_eq keyLen (hctSpace n) (hcorrect n)]
  have h2 : (2 : ℝ≥0) ≤ 2 ^ keyLen n := by
    simpa only [pow_one] using pow_le_pow_right₀ one_le_two hn
  have hinv : ((2 : ℝ≥0) ^ keyLen n)⁻¹ ≤ 1 / 2 := by
    simpa [one_div] using (inv_le_inv₀ (by positivity) (by positivity)).mpr h2
  have hle : ((2 : ℝ≥0) ^ keyLen n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  refine NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_sub hle, NNReal.coe_one, hhalf]
  linarith [NNReal.coe_le_coe.mpr hinv, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 from hhalf]

/-- **Ciphertext-space guard contrast (`properTagSpace`):** enforcing `properTagSpace` rejects the
out-of-space flipped tag `true :: _` before invoking `tagStripDecrypt`, reducing
`tagFlipDistinguisher`'s advantage to `0`. -/
theorem advantage_kemCCARealGame_properTagSpace_tagFlip_zero (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCARealGame properTagSpace keyGen
          (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
          (tagStripDecrypt decrypt) tagFlipDistinguisher n))
        (ProbComp.eval (kemCCAIdealGame properTagSpace keyLen keyGen
          (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
          (tagStripDecrypt decrypt) tagFlipDistinguisher n)) = 0 := by
  have hcont (sk pk shown c₀ : List Bool) :
      ProbComp.eval (kemCCAContinuation properTagSpace (tagStripDecrypt decrypt)
        tagFlipDistinguisher n sk pk shown (false :: c₀)) = PMF.pure false := by
    simp only [kemCCAContinuation, tagFlipDistinguisher, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, List.tail_cons,
      ProbComp.eval_bind, ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure,
      StateT.run_map]
    simp [StateT.run, cca2Phase2Oracle, properTagSpace, encSilentOption]
  have hr : ProbComp.eval (kemCCARealGame properTagSpace keyGen
      (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
      (tagStripDecrypt decrypt) tagFlipDistinguisher n) = PMF.pure false := by
    simp [kemCCARealGame, kemRealGameWith, encryptKeyEncaps, tagAppendEncrypt,
      ProbComp.eval_bind, hcont, PMF.bind_const]
  have hi : ProbComp.eval (kemCCAIdealGame properTagSpace keyLen keyGen
      (encryptKeyEncaps keyLen (tagAppendEncrypt encrypt))
      (tagStripDecrypt decrypt) tagFlipDistinguisher n) = PMF.pure false := by
    simp [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
      tagAppendEncrypt, ProbComp.eval_bind, hcont, PMF.bind_const]
  rw [hr, hi, Game.advantage_self]

end SharpnessAndBreaks

end Cslib.Crypto.Encryption
