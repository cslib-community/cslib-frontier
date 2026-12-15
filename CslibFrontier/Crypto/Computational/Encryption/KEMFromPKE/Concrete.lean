/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Encryption.CCA.Sloppy
public import CslibFrontier.Crypto.Computational.Encryption.KEMFromPKE.CCA
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Finite-Control Security, Query Bounds, and Tightness for `KEMFromPKE`

Concrete finite-control IND-CPA transfers, pointwise query-count preservation across the CCA2
reduction, unconditional `1 - 2^(-keyLen n)` information-theoretic upper bounds (collapsing to `0`
when `keyLen n = 0`), asymptotic `KEMINDCPA` recovery, and exact sharpness refutations for the
encrypted-key KEM construction `Cslib.Crypto.Encryption.encryptKeyEncaps`
(`CslibFrontier/Crypto/Computational/Encryption/KEMFromPKE.lean` and
`CslibFrontier/Crypto/Computational/Encryption/KEMFromPKE/CCA.lean`, [BonehShoup2023],
Exercises 11.9(e) and 12.5(f)).

## Scope and limitations

1. **Step toward `[BonehShoup2023]`, Exercises 11.9(e) and 12.5(f) (`#5293`):** like
   `KEMFromPKE` and `KEMFromPKE.CCA`, the PKE premises (`gameOn` / `cca2GameOn` with
   `fun _ _ m₀ m₁ => m₀.length == m₁.length`) quantify over all equal-length bit-string messages
   rather than only `keyLen n`-bit keys, and `kemRealGame` / `kemCCARealGame` supply
   `(pk, (k, ct))` to the distinguisher rather than only `(k, ct)`.
2. **Pointwise query-count preservation (`#4088`):**
   `Cslib.Crypto.Encryption.isQueryBounded_kemToCCAAdversary` transfers `Game.WithinAllQueries`
   to `CCA2AdversaryOf.IsQueryBounded (fun _ => 0) Q` without an algorithmic or circuit bound;
   query-only indistinguishability without a computation bound does not yield non-trivial
   (`ε < 1`) security for correct PKE schemes, whereas asymptotic computational CCA2 security is
   `Cslib.Crypto.Encryption.WordINDCCA2.indistinguishable_encryptKeyEncaps`.
3. **Unconditional `1 - 2^(-keyLen n)` ceiling:**
   `Cslib.Crypto.Encryption.advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le` and
   its CPA/CCA2 specializations hold for arbitrary unbounded continuations and distinguishers
   without computational or correctness assumptions, collapsing to `0` at `keyLen n = 0`
   (`eval_kemRealGame_eq_kemIdealGame_of_keyLen_zero`,
   `eval_kemCCARealGame_eq_kemCCAIdealGame_of_keyLen_zero`).

## Main definitions

* `Cslib.Crypto.Encryption.kemFromPKEControlProfile`,
  `Cslib.Crypto.Encryption.kemFromPKEChooseBudget`,
  `Cslib.Crypto.Encryption.kemFromPKEControlBudgets`: adversary-independent finite-control
  `StageControlProfile` and scalar `StageControlBudgets` lifts across `kemToPKEAdversary`.
* `Cslib.Crypto.Encryption.plainKeyEncrypt`, `Cslib.Crypto.Encryption.keyMatchDistinguisher`,
  `Cslib.Crypto.Encryption.keyMatchOracleDistinguisher`: `0`-query witness achieving exact
  CPA and CCA2 distinguishing advantage `1 - (2 ^ keyLen n)⁻¹`.
* `Cslib.Crypto.Encryption.properSloppySpace`, `Cslib.Crypto.Encryption.sloppyFlipDistinguisher`:
  canonical ciphertext space (`ct.getLast? == some false`) and `1`-query KEM-CCA2 distinguisher
  for `Cslib.Crypto.Encryption.sloppyEncrypt` / `Cslib.Crypto.Encryption.sloppyDecrypt`, achieving
  exact advantage `1 - (2 ^ keyLen n)⁻¹` when `ctSpace` admits `_ ++ [true]` and `0` under
  `properSloppySpace`.

## Main results

* `Cslib.Crypto.Encryption.exists_withinStageControl_kemToPKEAdversary`: unified finite-control
  (`ControlProfile` and scalar `UpTo`) transfer across `kemToPKEAdversary` with fixed overheads.
* `Cslib.Crypto.Encryption.kemINDCPA_controlWithin_encryptKeyEncaps`,
  `Cslib.Crypto.Encryption.kemINDCPA_controlWithinUpTo_encryptKeyEncaps`,
  `Cslib.Crypto.Encryption.kemINDCPA_of_controlWithin_encryptKeyEncaps`: concrete finite-control
  IND-CPA transfers (`WithinStageControl` → `WithinDistinguisherControl`, both profile and `UpTo`)
  and asymptotic `KEMINDCPA` recovery.
* `Cslib.Crypto.Encryption.isQueryBounded_kemToCCAAdversary`: external decapsulation query-count
  preservation (`Game.WithinAllQueries` → `CCA2AdversaryOf.IsQueryBounded (fun _ => 0) Q`)
  across `kemToCCAAdversary`.
* `Cslib.Crypto.Encryption.advantage_kemRealGameWith_kemIdealGameWith_encryptKeyEncaps_le`:
  unconditional `≤ 1 - (2 ^ keyLen n)⁻¹` upper bound (collapsing to `= 0` whenever `keyLen n = 0`)
  against arbitrary unbounded distinguishers.
* `Cslib.Crypto.Encryption.not_kemCPA_controlWithin_plainKeyEncrypt`,
  `Cslib.Crypto.Encryption.not_kemCCA_withinAllQueries_plainKeyEncrypt`,
  `Cslib.Crypto.Encryption.not_kemCCA_withinAllQueries_sloppyEncrypt`,
  `Cslib.Crypto.Encryption.not_kemCCA_of_sloppyEncrypt`: exact `1 - (2 ^ keyLen n)⁻¹`
  sharpness refutations via `Game.IndistinguishableWithin.not_of_lt`, together with finite-control
  IND-CPA preservation (`Cslib.Crypto.Encryption.indcpaControlWithin_sloppyEncrypt`) and
  `properSloppySpace` rejection
  (`Cslib.Crypto.Encryption.advantage_kemCCARealGame_properSloppySpace_sloppyFlip_zero`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 11.9(e) (p. 461), Exercise 12.2 (p. 512), and
  Exercise 12.5(f) (p. 514).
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

/-! ### Query-count preservation and unconditional `1 - 2^(-keyLen n)` ceiling -/

section ConcreteCCAAndInformationTheoretic

/-- External decapsulation query-count preservation across `kemToCCAAdversary`: when
`distinguisher` satisfies `Game.WithinAllQueries n (Q n)` at every security parameter `n`,
`kemToCCAAdversary keyLen distinguisher` satisfies `CCA2AdversaryOf.IsQueryBounded (fun _ => 0) Q`
(`0` Phase-1 queries and at most `Q n` Phase-2 queries). -/
theorem isQueryBounded_kemToCCAAdversary (keyLen : ℕ → ℕ)
    {distinguisher : OracleDistinguisher} {Q : ℕ → ℕ}
    (hq : ∀ n, Game.WithinAllQueries n (Q n) distinguisher) :
    (kemToCCAAdversary keyLen distinguisher).IsQueryBounded (fun _ => 0) Q :=
  ⟨fun n pk => kemToCCAAdversary_choose_isQueryBounded keyLen distinguisher n pk,
    fun n _ _ => hq n _⟩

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

private theorem isPPT_keyMatchDistinguisher : IsPPT encBool keyMatchDistinguisher := by
  unfold keyMatchDistinguisher
  ppt

/-- `keyMatchDistinguisher` runs within a single fixed polynomially bounded `ControlProfile`. -/
theorem exists_withinControlProfile_keyMatchDistinguisher :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B keyMatchDistinguisher :=
  exists_withinControlProfile_of_isPPTOn isPPT_keyMatchDistinguisher

/-- `keyMatchOracleDistinguisher` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_keyMatchOracleDistinguisher :
    IsOraclePPT encBool keyMatchOracleDistinguisher :=
  isPPT_keyMatchDistinguisher.isOraclePPTOn.isOraclePPT

/-- `keyMatchOracleDistinguisher` makes `0` external queries on every input. -/
theorem withinAllQueries_keyMatchOracleDistinguisher (n : ℕ) :
    Game.WithinAllQueries n 0 keyMatchOracleDistinguisher :=
  fun _ => ProbOracleComp.IsQueryBounded.sample _

private theorem uniformList_diag_true (m : ℕ) :
    ((BitString.uniformList m).bind fun k =>
      (BitString.uniformList m).bind fun shown => PMF.pure (decide (shown = k))) true =
      ((2 : ENNReal) ^ m)⁻¹ := by
  rw [PMF.bind_apply]
  calc _ = ∑' k, BitString.uniformList m k * ((2 : ENNReal) ^ m)⁻¹ := by
        refine tsum_congr fun k => ?_
        by_cases hk : k ∈ (BitString.uniformList m).support
        · rw [Probability.PMF.bind_pure_decide_eq_apply_true' (BitString.uniformList m) k]
          simp [BitString.uniformList_apply, BitString.length_of_mem_support_uniformList hk]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hk]
    _ = ((2 : ENNReal) ^ m)⁻¹ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem advantage_pure_true_of_ideal (m : ℕ) {real ideal : PMF Bool}
    (hreal : real = PMF.pure true) (hideal : ideal true = ((2 : ENNReal) ^ m)⁻¹) :
    Game.advantage real ideal = 1 - (2 ^ m : ℝ≥0)⁻¹ := by
  have hle : ((2 : ℝ≥0) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [Game.advantage, Game.succProbability, Game.succProbability, hreal, hideal,
    PMF.pure_apply_self]
  ennreal_to_nnreal
  rw [NNReal.nnDist_eq, tsub_eq_zero_of_le hle, max_eq_left zero_le]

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
  exact advantage_pure_true_of_ideal (keyLen n) hreal
    (by rw [hideal]; exact uniformList_diag_true (keyLen n))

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

/-- Canonical ciphertext space `properSloppySpace` for `sloppyEncrypt`: ciphertexts whose
trailing bit is `false` (`ct.getLast? == some false`). -/
@[expose] def properSloppySpace (_ : ℕ) (ct : List Bool) : Bool :=
  ct.getLast? == some false

/-- Uniform strict-PPT closure for `sloppyEncrypt` (reusing `eval_sloppyEncrypt`). -/
@[fun_prop] theorem isPPTOn_sloppyEncrypt
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encBits) encBits
      (fun p => encrypt p.1 p.2.1 p.2.2)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun p => sloppyEncrypt encrypt p.1 p.2.1 p.2.2) := by
  have hraw : IsPPTOn (encKeyedInput encBits) encBits
      (fun p => (· ++ [false]) <$> encrypt p.1 p.2.1 p.2.2) := by ppt
  exact hraw.congr fun p => by simp [ProbComp.eval_map]

/-- `sloppyDecrypt decrypt` preserves decryption correctness on `encryptKeyEncaps` outputs. -/
theorem decrypt_sloppyEncrypt {keyLen : ℕ → ℕ}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool))
    {n : ℕ} {pk sk k ct : List Bool}
    (hcorrect : ∀ m c, m.length = keyLen n →
      c ∈ (ProbComp.eval (encrypt n pk m)).support → decrypt n sk c = some m)
    (h : (k, ct) ∈
      (ProbComp.eval (encryptKeyEncaps keyLen (sloppyEncrypt encrypt) n pk)).support) :
    sloppyDecrypt decrypt n sk ct = some k := by
  apply decrypt_encryptKeyEncaps_some (sloppyDecrypt decrypt) ?_ h
  intro m c hm hc
  simp only [eval_sloppyEncrypt, PMF.support_map, Set.mem_image] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  simpa using hcorrect m c₀ hm hc₀

private theorem sloppyAppendGuess_polytime :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => (p.1, p.2.1, p.2.2 ++ [false]))
      encGuessInput encGuessInput := by
  realize_ppt

/-- **`sloppyEncrypt` preserves finite-control IND-CPA** (and hence KEM-CPA security via
`kemINDCPA_controlWithin_encryptKeyEncaps`) whenever `encrypt` is concretely IND-CPA secure. -/
theorem indcpaControlWithin_sloppyEncrypt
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
          (sloppyEncrypt encrypt) A false n))
        (fun A n => ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
          (sloppyEncrypt encrypt) A true n))
        (WithinStageControl encBits)
        (fun n B => ε n ⟨B.choose, prepareControlProfile kGlue sGlue c d B.guess⟩) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprof, -⟩ :=
    exists_withinControlProfile_prepare_upTo (output := encBool) sloppyAppendGuess_polytime
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B A ⟨hC, hG⟩ => ?_⟩
  let A' : WordAdversary :=
    { choose := A.choose
      guess := fun k st ct => A.guess k st (ct ++ [false]) }
  have heval (bit : Bool) :
      ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
        (sloppyEncrypt encrypt) A bit n) =
      ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
        encrypt A' bit n) := by
    simp only [gameOn, eval_sloppyEncrypt, A', ProbComp.eval_bind, apply_ite ProbComp.eval]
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

/-- `1`-query adaptive KEM-CCA2 distinguisher querying the flipped-trailing-bit ciphertext
`ct.dropLast ++ [true]` and comparing the bounded decapsulation reply to `true :: key`. -/
@[expose] def sloppyFlipDistinguisher : OracleDistinguisher := fun _ input => do
  let key := undelimit (dropDelimited input)
  let ct := dropDelimited (dropDelimited input)
  let reply ← List.take (key.length + 1) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), ct.dropLast ++ [true])
  return reply == true :: key

/-- `sloppyFlipDistinguisher` is uniform strict oracle PPT (`IsOraclePPT encBool`). -/
theorem isOraclePPT_sloppyFlipDistinguisher : IsOraclePPT encBool sloppyFlipDistinguisher := by
  have hlast : ComputableInPolyTime (fun ct : List Bool => ct.dropLast ++ [true])
      encBits encBits := by
    simpa only [List.tail_reverse, List.reverse_cons, List.reverse_reverse] using
      (by realize_ppt : ComputableInPolyTime
        (fun ct : List Bool => (true :: ct.reverse.tail).reverse) encBits encBits)
  have hquery : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take ((undelimit (dropDelimited p.2)).length + 1) <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), (dropDelimited (dropDelimited p.2)).dropLast ++ [true])) :=
    IsOraclePPTOn.query_take ()
      (hlast.comp (by fun_prop : ComputableInPolyTime
        (fun p : ℕ × List Bool => dropDelimited (dropDelimited p.2))
        (encProd encUnary encBits) encBits))
      (by fun_prop)
  exact (hquery.map_with (f := fun p reply => reply == true :: undelimit (dropDelimited p.2))
    (by fun_prop)).isOraclePPT

/-- `sloppyFlipDistinguisher` makes at most `1` external query on every input
(`Game.WithinAllQueries`). -/
theorem withinAllQueries_sloppyFlipDistinguisher (n q : ℕ) (hq : 1 ≤ q) :
    Game.WithinAllQueries n q sloppyFlipDistinguisher := fun _ =>
  ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)).bind_pure
    |>.mono hq

private theorem eval_kemCCAContinuation_sloppyFlip (ctSpace : ℕ → List Bool → Bool)
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ)
    (sk pk k shown c₀ : List Bool) (hlen : k.length = shown.length)
    (hct : ctSpace n (c₀ ++ [true]) = true) (hdec : decrypt n sk c₀ = some k) :
    ProbComp.eval (kemCCAContinuation ctSpace (sloppyDecrypt decrypt) sloppyFlipDistinguisher
      n sk pk shown (c₀ ++ [false])) = PMF.pure (decide (shown = k)) := by
  simp only [kemCCAContinuation, sloppyFlipDistinguisher, encProd_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, List.dropLast_concat,
    ProbComp.eval_bind, ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
    OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure,
    StateT.run_map]
  simp [StateT.run, cca2Phase2Oracle, hct, sloppyDecrypt_append_singleton, hdec, encSilentOption,
    ← hlen, Bool.beq_eq_decide_eq, eq_comm]

private theorem eval_kemCCAIdeal_sloppyFlip_true (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) {n : ℕ}
    (hctSpace : ∀ ct, ctSpace n (ct ++ [true]) = true)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        decrypt n keys.2 c = some m) :
    ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
      (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
      (sloppyDecrypt decrypt) sloppyFlipDistinguisher n) true =
      ((2 : ENNReal) ^ keyLen n)⁻¹ := by
  have hlaw : ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
      (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
      (sloppyDecrypt decrypt) sloppyFlipDistinguisher n) =
      (ProbComp.eval (keyGen n)).bind fun _ =>
        (BitString.uniformList (keyLen n)).bind fun k =>
          (BitString.uniformList (keyLen n)).bind fun shown =>
            PMF.pure (decide (shown = k)) := by
    simp only [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
      eval_sloppyEncrypt, pmf_norm, BitString.eval_sampleList]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    rw [← PMF.bind_const (ProbComp.eval (encrypt n keys.1 k))
      ((BitString.uniformList (keyLen n)).bind fun shown => PMF.pure (decide (shown = k)))]
    refine PMF.bind_congr_on_support _ _ _ fun c₀ hc₀ => ?_
    refine PMF.bind_congr_on_support _ _ _ fun shown hshown => ?_
    exact eval_kemCCAContinuation_sloppyFlip ctSpace decrypt n keys.2 keys.1 k shown c₀
      ((BitString.length_of_mem_support_uniformList hk).trans
        (BitString.length_of_mem_support_uniformList hshown).symm)
      (hctSpace c₀)
      (hcorrect keys hkeys k c₀ (BitString.length_of_mem_support_uniformList hk) hc₀)
  rw [hlaw, PMF.bind_const]
  exact uniformList_diag_true (keyLen n)

/-- **Exact `1 - 2^(-keyLen n)` malleability break for `sloppyEncrypt`:** whenever `(keyGen,
encrypt, decrypt)` is correct on `keyLen n`-bit keys and `ctSpace n` accepts `_ ++ [true]`,
`sloppyFlipDistinguisher` breaks KEM-CCA2 of `(keyGen, sloppyEncrypt encrypt, sloppyDecrypt
decrypt)` with exact advantage `1 - (2 ^ keyLen n)⁻¹` using `1` query. -/
theorem advantage_kemCCARealGame_sloppyEncrypt_eq {ctSpace : ℕ → List Bool → Bool}
    (keyLen : ℕ → ℕ) {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)} {n : ℕ}
    (hctSpace : ∀ ct, ctSpace n (ct ++ [true]) = true)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        decrypt n keys.2 c = some m) :
    Game.advantage
        (ProbComp.eval (kemCCARealGame ctSpace keyGen
          (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
          (sloppyDecrypt decrypt) sloppyFlipDistinguisher n))
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
          (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
          (sloppyDecrypt decrypt) sloppyFlipDistinguisher n)) =
      1 - (2 ^ keyLen n : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (kemCCARealGame ctSpace keyGen
      (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
      (sloppyDecrypt decrypt) sloppyFlipDistinguisher n) = PMF.pure true := by
    simp only [kemCCARealGame, kemRealGameWith, encryptKeyEncaps, eval_sloppyEncrypt,
      pmf_norm, BitString.eval_sampleList]
    rw [← PMF.bind_const (ProbComp.eval (keyGen n)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    rw [← PMF.bind_const (BitString.uniformList (keyLen n)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    rw [← PMF.bind_const (ProbComp.eval (encrypt n keys.1 k)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun c₀ hc₀ => ?_
    simp [eval_kemCCAContinuation_sloppyFlip ctSpace decrypt n keys.2 keys.1 k k c₀ rfl
      (hctSpace c₀)
      (hcorrect keys hkeys k c₀ (BitString.length_of_mem_support_uniformList hk) hc₀)]
  exact advantage_pure_true_of_ideal (keyLen n) hreal
    (eval_kemCCAIdeal_sloppyFlip_true ctSpace keyLen keyGen encrypt decrypt hctSpace hcorrect)

/-- **Concrete `1`-query KEM-CCA2 sharpness refutation for `sloppyEncrypt`:** any
`Game.WithinAllQueries` bound `ε` on `(keyGen, sloppyEncrypt encrypt, sloppyDecrypt decrypt)`
with `ε n q < 1 - (2 ^ keyLen n)⁻¹` at some `(n, q)` with `1 ≤ q` is false when `ctSpace`
accepts `_ ++ [true]`. -/
theorem not_kemCCA_withinAllQueries_sloppyEncrypt {ctSpace : ℕ → List Bool → Bool}
    (keyLen : ℕ → ℕ) {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ} (hq : 1 ≤ q)
    (hlt : ε n q < 1 - (2 ^ keyLen n : ℝ≥0)⁻¹)
    (hctSpace : ∀ ct, ctSpace n (ct ++ [true]) = true)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
        decrypt n keys.2 c = some m) :
    ¬ Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
        (sloppyDecrypt decrypt) D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
        (sloppyDecrypt decrypt) D n))
      Game.WithinAllQueries ε :=
  Game.IndistinguishableWithin.not_of_lt n q sloppyFlipDistinguisher
    (withinAllQueries_sloppyFlipDistinguisher n q hq)
    (by simpa [advantage_kemCCARealGame_sloppyEncrypt_eq keyLen hctSpace hcorrect] using hlt)

/-- **Asymptotic KEM-CCA2 refutation for `sloppyEncrypt`:** whenever `1 ≤ keyLen n`, `ctSpace n`
acceptance of `_ ++ [true]`, and `(keyGen n, encrypt n, decrypt n)` correctness hold frequently,
`(keyGen, sloppyEncrypt encrypt, sloppyDecrypt decrypt)` fails asymptotic `IsOraclePPT` KEM-CCA2
security. -/
theorem not_kemCCA_of_sloppyEncrypt {ctSpace : ℕ → List Bool → Bool}
    (keyLen : ℕ → ℕ) {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option (List Bool)}
    (hfreq : ∃ᶠ n in Filter.atTop, 1 ≤ keyLen n ∧
      (∀ ct, ctSpace n (ct ++ [true]) = true) ∧
      (∀ keys ∈ (ProbComp.eval (keyGen n)).support,
        ∀ m c, m.length = keyLen n → c ∈ (ProbComp.eval (encrypt n keys.1 m)).support →
          decrypt n keys.2 c = some m)) :
    ¬ Game.Indistinguishable
      (fun D n => ProbComp.eval (kemCCARealGame ctSpace keyGen
        (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
        (sloppyDecrypt decrypt) D n))
      (fun D n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen
        (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
        (sloppyDecrypt decrypt) D n))
      (IsOraclePPT encBool) := by
  intro hind
  have hneg := hind sloppyFlipDistinguisher isOraclePPT_sloppyFlipDistinguisher
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num) ?_ hneg
  refine hfreq.mono fun n ⟨hn, hctSpace, hcorrect⟩ => ?_
  rw [advantage_kemCCARealGame_sloppyEncrypt_eq keyLen hctSpace hcorrect]
  have h2 : (2 : ℝ≥0) ≤ 2 ^ keyLen n := by
    simpa only [pow_one] using pow_le_pow_right₀ one_le_two hn
  have hinv : ((2 : ℝ≥0) ^ keyLen n)⁻¹ ≤ 1 / 2 := by
    simpa [one_div] using (inv_le_inv₀ (by positivity) (by positivity)).mpr h2
  have hle : ((2 : ℝ≥0) ^ keyLen n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  refine NNReal.coe_le_coe.mp ?_
  rw [NNReal.coe_sub hle, NNReal.coe_one, hhalf]
  linarith [NNReal.coe_le_coe.mpr hinv]

/-- **Ciphertext-space guard contrast (`properSloppySpace`):** enforcing `properSloppySpace`
rejects the out-of-space flipped trailing bit `_ ++ [true]` before invoking `sloppyDecrypt`,
reducing `sloppyFlipDistinguisher`'s advantage to `0`. -/
theorem advantage_kemCCARealGame_properSloppySpace_sloppyFlip_zero (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemCCARealGame properSloppySpace keyGen
          (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
          (sloppyDecrypt decrypt) sloppyFlipDistinguisher n))
        (ProbComp.eval (kemCCAIdealGame properSloppySpace keyLen keyGen
          (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
          (sloppyDecrypt decrypt) sloppyFlipDistinguisher n)) = 0 := by
  have hcont (sk pk shown c₀ : List Bool) :
      ProbComp.eval (kemCCAContinuation properSloppySpace (sloppyDecrypt decrypt)
        sloppyFlipDistinguisher n sk pk shown (c₀ ++ [false])) = PMF.pure false := by
    simp only [kemCCAContinuation, sloppyFlipDistinguisher, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, List.dropLast_concat,
      ProbComp.eval_bind, ProbComp.eval_pure, OracleComp.interpret_bind, OracleComp.interpret_pure,
      OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_pure,
      StateT.run_map]
    simp [StateT.run, cca2Phase2Oracle, properSloppySpace, encSilentOption]
  have hr : ProbComp.eval (kemCCARealGame properSloppySpace keyGen
      (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
      (sloppyDecrypt decrypt) sloppyFlipDistinguisher n) = PMF.pure false := by
    simp [kemCCARealGame, kemRealGameWith, encryptKeyEncaps, eval_sloppyEncrypt,
      ProbComp.eval_bind, PMF.bind_map, Function.comp_def, hcont, PMF.bind_const]
  have hi : ProbComp.eval (kemCCAIdealGame properSloppySpace keyLen keyGen
      (encryptKeyEncaps keyLen (sloppyEncrypt encrypt))
      (sloppyDecrypt decrypt) sloppyFlipDistinguisher n) = PMF.pure false := by
    simp [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, encryptKeyEncaps,
      eval_sloppyEncrypt, ProbComp.eval_bind, PMF.bind_map, Function.comp_def, hcont,
      PMF.bind_const]
  rw [hr, hi, Game.advantage_self]

end SharpnessAndBreaks

end Cslib.Crypto.Encryption
