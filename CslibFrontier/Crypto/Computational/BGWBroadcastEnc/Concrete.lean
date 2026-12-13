/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete finite-control bounds, runtime certificates, and refutations for BGW broadcast encryption

Equips the asymmetric word-level Boneh–Gentry–Waters (BGW) broadcast encryption reduction of
`CslibFrontier.Crypto.Computational.BGWBroadcastEnc.Security` with concrete finite-control bounds,
polynomial-time overhead certificates, and explicit adversary refutations:

* **Concrete sampling slack and `< 1` regime:** `bgwConcreteSlack n = 9 / 2 ^ n`, strictly below `1`
  whenever `4 ≤ n` (`bgwConcreteSlack_lt_one`).
* **Finite-control Decision `ℓ`-BDHE and BGW transfers:** `WithinBDHEControl` and `WithinBGWControl`
  track `ControlTime.ControlProfile` machine dimensions and step schedules across the reduction
  `bdheAdversary P A`, yielding the concrete transfer `bgw_indistinguishableWithin_of_control`,
  explicit runtime/profile extraction (`exists_withinBDHEControl_bdheAdversary`,
  `exists_computesInTimeOn_bdheAdversary`), and asymptotic recovery
  (`decisionBDHEHard_of_controlWithin`, `staticIndCpa_of_controlWithin`).
* **Pairing discrete-log and constant-setup refutations:**
  - `bgwDLogAdversary P decodeG1Exp`: a uniform strict-PPT `StaticAdversary P` whenever
    `decodeG1Exp` is polynomial time (`isPPT_bgwDLogAdversary`), pairing `pk₁[1]` with `pk₂[ℓ]` and
    raising to `decodeG1Exp (d, hdr.c₀Word)` to achieve advantage at least `1 - (qMin⁻¹ + 2⁻ⁿ)`
    (`advantage_bgwDLogAdversary_ge`) against any setup and schedule `1 ≤ ℓ n`, refuting concrete
    `Game.IndistinguishableWithin`, `StaticINDCPA`, and `DecisionBDHEHard`.
  - `bgwIdentityTest P`: an unconditional uniform strict-PPT distinguisher (`isPPT_bgwIdentityTest`)
    breaking constant-group setups `fun _ => PMF.pure d` with advantage at least
    `(q - 1) / q ^ 2 - 3 / 2 ^ n` (`advantage_bgwIdentityTest_const`, `not_staticINDCPA_const`).

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.bgwConcreteSlack`: concrete `sampleExp` sampling slack `9 / 2 ^ n`.
* `Cslib.Crypto.BGWBroadcastEnc.WithinBDHEControl`,
  `Cslib.Crypto.BGWBroadcastEnc.WithinBGWControl`: finite-control concrete predicates on
  `BDHEAdversary P` and `StaticAdversary P`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwDLogAdversary`: uniform strict-PPT `StaticAdversary P`
  reconstructing `bgwEncapKey` from a `G₁` discrete-log decoder `decodeG1Exp`.
* `Cslib.Crypto.BGWBroadcastEnc.bgwIdentityTest`: unconditional uniform strict-PPT adversary
  detecting zero target-group keys under constant setups.

## Main results

* `Cslib.Crypto.BGWBroadcastEnc.bgwConcreteSlack_lt_one`: `bgwConcreteSlack n < 1` for `4 ≤ n`.
* `Cslib.Crypto.BGWBroadcastEnc.decisionBDHEHard_of_controlWithin`: recovers `DecisionBDHEHard` from
  finite-control `WithinBDHEControl` bounds.
* `Cslib.Crypto.BGWBroadcastEnc.bgw_indistinguishableWithin_of_control`: concrete finite-control BGW
  indistinguishability bound `εBDHE n B + bgwConcreteSlack n`.
* `Cslib.Crypto.BGWBroadcastEnc.exists_withinBDHEControl_bdheAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.exists_computesInTimeOn_bdheAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.staticIndCpa_of_controlWithin`: finite-control and polynomial-clock
  runtime certificates for `bdheAdversary P A`, and recovery of `StaticINDCPA`.
* `Cslib.Crypto.BGWBroadcastEnc.isPPT_bgwDLogAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwDLogAdversary_ge`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwDLogAdversary_ge_half`,
  `Cslib.Crypto.BGWBroadcastEnc.not_bgw_indistinguishableWithin_of_dLog`,
  `Cslib.Crypto.BGWBroadcastEnc.not_staticINDCPA_of_dLog`,
  `Cslib.Crypto.BGWBroadcastEnc.not_decisionBDHEHard_of_dLog`: pairing discrete-log concrete
  lower bound and refutations.
* `Cslib.Crypto.BGWBroadcastEnc.isPPT_bgwIdentityTest`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwIdentityTest_const`,
  `Cslib.Crypto.BGWBroadcastEnc.not_bgw_indistinguishableWithin_const`,
  `Cslib.Crypto.BGWBroadcastEnc.not_staticINDCPA_const`: unconditional constant-setup
  refutations.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete sampling slack and `< 1` regime -/

/-- Concrete `sampleExp` sampling slack `9 / 2 ^ n` in the `StaticINDCPA` to Decision `ℓ`-BDHE
reduction `advantage_bgwGame_le`. -/
@[expose] noncomputable def bgwConcreteSlack (n : ℕ) : ℝ≥0 :=
  (9 : ℝ≥0) / (2 : ℝ≥0) ^ n

/-- Concrete `< 1` regime check for `bgwConcreteSlack`: holds whenever `4 ≤ n`
(`9 < 16 ≤ 2 ^ n`). -/
theorem bgwConcreteSlack_lt_one {n : ℕ} (hn : 4 ≤ n) : bgwConcreteSlack n < 1 := by
  unfold bgwConcreteSlack
  rw [div_lt_one (by positivity)]
  have h16 : (16 : ℕ) ≤ 2 ^ n := by
    calc (16 : ℕ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast (by omega : 9 < 2 ^ n)

/-! ### Finite-control Decision `ℓ`-BDHE and BGW bounds -/

/-- Finite-control concrete predicate on Decision `ℓ`-BDHE distinguishers over
`encProd encUnary (encBDHEInput P)`. -/
abbrev WithinBDHEControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (A : BDHEAdversary P) : Prop :=
  WithinControlProfile (encProd encUnary (encBDHEInput P)) encBool n B fun input =>
    A input.1 input.2

/-- Finite-control concrete predicate on `StaticAdversary P`: holds when the reduction distinguisher
`bdheAdversary P A` executes within `WithinBDHEControl P n B`. -/
@[expose] noncomputable def WithinBGWControl (P : PairingGroupFamily) (n : ℕ) (B : ControlProfile)
    (A : StaticAdversary P) : Prop :=
  WithinBDHEControl P n B (bdheAdversary P A)

/-- Recover asymptotic `DecisionBDHEHard P setup` from concrete `WithinBDHEControl` bounds that
are negligible along every polynomially bounded user schedule `ℓ` and `ControlProfile`. -/
theorem decisionBDHEHard_of_controlWithin {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    {ε : (ℕ → ℕ) → ℕ → ControlProfile → ℝ≥0}
    (hBDHE : ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → (∀ n, 1 ≤ ℓ n) →
      Game.IndistinguishableWithin (bdheRealGame P ℓ setup) (bdheRandomGame P ℓ setup)
        (WithinBDHEControl P) (ε ℓ))
    (hneg : ∀ ℓ : ℕ → ℕ, PolynomiallyBounded ℓ → (∀ n, 1 ≤ ℓ n) →
      ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε ℓ n B) :
    DecisionBDHEHard P setup := by
  intro ℓ hpoly hℓ A hA
  obtain ⟨B, hBpoly, hw⟩ := exists_withinControlProfile_of_isPPTOn hA
  exact negligible_of_le (hneg ℓ hpoly hℓ B hBpoly) fun n => hBDHE ℓ hpoly hℓ n B A (hw n)

/-- Concrete finite-control security transfer for word-level BGW broadcast encryption: any concrete
`WithinBDHEControl` bound `εBDHE` on `bdheRealGame`/`bdheRandomGame` yields
`Game.IndistinguishableWithin` for `bgwRealGame`/`bgwRandomGame` under `WithinBGWControl` with loss
`εBDHE n B + bgwConcreteSlack n`. -/
theorem bgw_indistinguishableWithin_of_control
    (P : PairingGroupFamily) {ℓ : ℕ → ℕ} (hℓ : ∀ n, 1 ≤ ℓ n)
    {setup : ℕ → PMF P.G₀.Desc} {εBDHE : ℕ → ControlProfile → ℝ≥0}
    (hBDHE : Game.IndistinguishableWithin (bdheRealGame P ℓ setup)
      (bdheRandomGame P ℓ setup) (WithinBDHEControl P) εBDHE) :
    Game.IndistinguishableWithin (bgwRealGame P ℓ setup) (bgwRandomGame P ℓ setup)
      (WithinBGWControl P) (fun n B => εBDHE n B + bgwConcreteSlack n) := by
  intro n B A hA
  have hred := advantage_bgwGame_le P ℓ n (hℓ n) setup A
  have hbd := hBDHE n B (bdheAdversary P A) hA
  exact hred.trans (add_le_add hbd le_rfl)

/-- Every uniform strict-PPT `StaticAdversary P` admits a single polynomially bounded
`ControlProfile` witnessing `WithinBDHEControl` (and hence `WithinBGWControl`) for
`bdheAdversary P A` across all `n`. -/
theorem exists_withinBDHEControl_bdheAdversary (P : PairingGroupFamily) {A : StaticAdversary P}
    (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinBDHEControl P n B (bdheAdversary P A) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_bdheAdversary P hA)

/-- Explicit polynomial `ComputesInTimeOn` runtime overhead certificate for `bdheAdversary P A`. -/
theorem exists_computesInTimeOn_bdheAdversary (P : PairingGroupFamily) {A : StaticAdversary P}
    (hA : A.IsPPT) :
    ∃ c d : ℕ,
      ComputesInTimeOn (encProd encUnary (encBDHEInput P)) encBool
        (fun x => c * ((encProd encUnary (encBDHEInput P) x).length + 1) ^ d)
        (fun input => bdheAdversary P A input.1 input.2) := by
  obtain ⟨T, hT, hc⟩ :=
    isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp (isPPT_bdheAdversary P hA)
  obtain ⟨c, d, hle⟩ := hT.exists_le
  exact ⟨c, d, hc.mono fun x => hle _⟩

/-- **Asymptotic recovery from concrete finite-control Decision `ℓ`-BDHE:** if concrete BDHE
advantage against `WithinBDHEControl P` is negligible along every polynomially bounded
`ControlProfile`, then `bgw_indistinguishableWithin_of_control` recovers
`StaticINDCPA P ℓ setup`. -/
theorem staticIndCpa_of_controlWithin {P : PairingGroupFamily} {ℓ : ℕ → ℕ} (hℓ : ∀ n, 1 ≤ ℓ n)
    {setup : ℕ → PMF P.G₀.Desc} {εBDHE : ℕ → ControlProfile → ℝ≥0}
    (hBDHE : Game.IndistinguishableWithin (bdheRealGame P ℓ setup)
      (bdheRandomGame P ℓ setup) (WithinBDHEControl P) εBDHE)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      Negligible fun n => εBDHE n B) :
    StaticINDCPA P ℓ setup := by
  have hconc := bgw_indistinguishableWithin_of_control P hℓ hBDHE
  intro A hA
  obtain ⟨B, hBpoly, hB⟩ := exists_withinBDHEControl_bdheAdversary P hA
  have hslack : Negligible bgwConcreteSlack := by
    unfold bgwConcreteSlack
    negligible
  exact negligible_of_le ((hneg B hBpoly).add hslack) fun n => hconc n B A (hB n)

/-! ### Pairing discrete-log refutation (`bgwDLogAdversary`) -/

/-- A `StaticAdversary P` attacking word-level BGW via any `G₁`-exponent extractor
`decodeG1Exp : P.G₀.Desc × List Bool → ℕ`: it selects target bitmask `[true]`, recovers
`tNat := decodeG1Exp (d, hdr.c₀Word)`, pairs `pk₁[1] = α • g₀` with `pk₂[ℓ] = α^ℓ • g₁`, raises
the pairing base to `tNat`, and checks equality with `inp.candKey`. -/
@[expose] def bgwDLogAdversary (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) : StaticAdversary P where
  State := Unit
  encState := encUnit
  choose _ _ := pure ([true], ())
  distinguish inp :=
    let tNat := decodeG1Exp (inp.pk.desc, inp.hdr.c₀Word)
    let base := P.pairEncoded (inp.pk.desc, inp.pk.pk₁.getD 1 [],
      inp.pk.pk₂.getD inp.pk.numUsers [])
    return decide (inp.candKey = P.GT.smul (inp.pk.desc, tNat, base))

/-- `bgwDLogAdversary P decodeG1Exp` is uniform strict PPT whenever `decodeG1Exp` is computable
in polynomial time. -/
theorem isPPT_bgwDLogAdversary (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat) :
    (bgwDLogAdversary P decodeG1Exp).IsPPT := by
  constructor
  · realize_ppt [bgwDLogAdversary]
  · realize_ppt [bgwDLogAdversary]

private theorem bgwDLogAdversary_real_match (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (d : P.G₀.Desc) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (αNat γNat tNat : ℕ) :
    let q := P.G₀.order d
    let pk : PublicKey P := ⟨d, ℓ, bgwPk₁Table P d αNat ℓ, P.G₁.toFamily.powerTableWord d ℓ αNat,
      P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩
    let c₀Word := P.G₁.encode d ((tNat : ZMod q) • P.G₁.generator d)
    let key := P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ
      (αNat : ZMod q) (tNat : ZMod q))
    key = P.GT.smul (pk.desc, decodeG1Exp (pk.desc, c₀Word),
      P.pairEncoded (pk.desc, pk.pk₁.getD 1 [], pk.pk₂.getD pk.numUsers [])) := by
  intro q pk c₀Word key
  have h1le : 1 ≤ 2 * ℓ := by omega
  have h1ne : 1 ≠ ℓ + 1 := by omega
  have hpk1 : pk.pk₁.getD 1 [] = P.G₀.encode d ((αNat : ZMod q) • P.G₀.generator d) := by
    simpa only [pk, bgwPk₁Table_eq_bdheG₁Powers, pkPow, pow_one] using
      getD_bdheG₁Powers P d ℓ (αNat : ZMod q) h1le h1ne
  have hpk2 : pk.pk₂.getD pk.numUsers [] =
      P.G₁.encode d (((αNat : ZMod q) ^ ℓ) • P.G₁.generator d) := by
    simpa only [pk, P.G₁.toFamily.powerTableWord_eq_powerTable, pkPow] using
      P.G₁.toFamily.getD_powerTable d ℓ (αNat : ZMod q) (le_refl ℓ)
  dsimp only [pk, key]
  rw [hpk1, hpk2, P.pairEncoded_encode, P.GT.smul_encode, hExp d (tNat : ZMod q)]
  simp only [sessionKey, P.pair_smul_generator_smul_generator, P.pair_generator, smul_smul]
  congr 1
  congr 1
  ring

private theorem eval_bgwReal_dLogAdversary (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) (hℓ : 1 ≤ ℓ n) :
    bgwRealGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n = PMF.pure true := by
  simp only [bgwRealGame, bgwKeyGen, bgwDLogAdversary, ProbComp.eval_bind, ProbComp.eval_pure]
  dsimp only [Bind.bind]
  simp only [PMF.pure_bind, PMF.bind_bind]
  have hinner (d : P.G₀.Desc) (αNat γNat : ℕ) :
      ((ProbComp.eval (bgwEncap P n
        ⟨d, ℓ n, bgwPk₁Table P d αNat (ℓ n), P.G₁.toFamily.powerTableWord d (ℓ n) αNat,
          P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun p =>
        PMF.pure (decide (p.2 = P.GT.smul (d, decodeG1Exp (d, p.1.c₀Word),
          P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
            (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) []))))) =
        PMF.pure true := by
    have hmap := bgwEncap_map_c₀_key P n [true] (d := d) (ℓ := ℓ n) hℓ αNat γNat
    dsimp only at hmap
    have hbind :
        ((ProbComp.eval (bgwEncap P n
          ⟨d, ℓ n, bgwPk₁Table P d αNat (ℓ n), P.G₁.toFamily.powerTableWord d (ℓ n) αNat,
            P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun p =>
          PMF.pure (decide (p.2 = P.GT.smul (d, decodeG1Exp (d, p.1.c₀Word),
            P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
              (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) []))))) =
        (((ProbComp.eval (bgwEncap P n
          ⟨d, ℓ n, bgwPk₁Table P d αNat (ℓ n), P.G₁.toFamily.powerTableWord d (ℓ n) αNat,
            P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).map
            fun p => (p.1.c₀Word, p.2)).bind fun q =>
          PMF.pure (decide (q.2 = P.GT.smul (d, decodeG1Exp (d, q.1),
            P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
              (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) []))))) := by
      rw [PMF.bind_map]
      rfl
    rw [hbind, hmap, PMF.bind_map]
    have ht (tNat : ℕ) :
        PMF.pure (decide (
          P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n)
            (αNat : ZMod (P.G₀.order d)) (tNat : ZMod (P.G₀.order d))) =
          P.GT.smul (d, decodeG1Exp (d, P.G₁.encode d ((tNat : ZMod (P.G₀.order d)) •
            P.G₁.generator d)),
            P.pairEncoded (d, (bgwPk₁Table P d αNat (ℓ n)).getD 1 [],
              (P.G₁.toFamily.powerTableWord d (ℓ n) αNat).getD (ℓ n) [])))) =
          PMF.pure true := by
      have hmatch := bgwDLogAdversary_real_match P hExp d hℓ αNat γNat tNat
      dsimp only at hmatch
      rw [hmatch]
      simp
    simp only [Function.comp_def]
    simp_rw [ht, PMF.bind_const]
  simp_rw [hinner, PMF.bind_const]

private theorem prob_sampleExp_eq_word_le (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (expected : List Bool) :
    Game.succProbability ((ProbComp.eval (P.G₀.sampleExp n d)).map fun z =>
      decide (P.GT.smul (d, z, P.GT.encode d (P.GT.generator d)) = expected)) ≤
      (P.G₀.order d : ℝ≥0)⁻¹ + 1 / (2 : ℝ≥0) ^ n := by
  have hinj : Function.Injective fun x : ZMod (P.G₀.order d) =>
      P.GT.encode d (x • P.GT.generator d) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  have hsmul : ((ProbComp.eval (P.G₀.sampleExp n d)).map fun z =>
      decide (P.GT.smul (d, z, P.GT.encode d (P.GT.generator d)) = expected)) =
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun z =>
        PMF.pure
          (decide (P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d) = expected)) := by
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun z => ?_)
    simp only [Function.comp_def, P.GT.smul_encode]
  rw [hsmul]
  by_cases hex : ∃ x₀ : ZMod (P.G₀.order d), P.GT.encode d (x₀ • P.GT.generator d) = expected
  · obtain ⟨x₀, hx₀⟩ := hex
    have hne : ∀ x ≠ x₀,
        PMF.pure (decide (P.GT.encode d (x • P.GT.generator d) = expected)) = PMF.pure false := by
      intro x hx
      have hdiff : P.GT.encode d (x • P.GT.generator d) ≠ expected := by
        rw [← hx₀]
        exact fun h => hx (hinj h)
      simp [hdiff]
    have hadv := P.G₀.advantage_bind_sampleExp_of_eq_of_ne n d x₀
      (fun x => PMF.pure (decide (P.GT.encode d (x • P.GT.generator d) = expected)))
      (fun _ => PMF.pure false) hne
    simpa only [Game.advantage_pure_false, PMF.bind_const] using hadv
  · have hzero : ∀ z : ℕ,
        decide (P.GT.encode d ((z : ZMod (P.G₀.order d)) • P.GT.generator d) = expected) =
          false := by
      intro z
      rw [decide_eq_false_iff_not]
      exact fun h => hex ⟨(z : ZMod (P.G₀.order d)), h⟩
    simp only [hzero, PMF.bind_const, Game.succProbability, PMF.pure_apply]
    simp

private theorem succProb_bgwRandom_dLogAdversary_le (P : PairingGroupFamily)
    (decodeG1Exp : P.G₀.Desc × List Bool → ℕ) (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    (n : ℕ) {qMin : ℕ} (hqPos : 0 < qMin)
    (hqMin : ∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d) :
    Game.succProbability (bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) ≤
      1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n := by
  have hle : Game.advantage (bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n)
      (PMF.pure false) ≤ 1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n := by
    have hsplit : bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n =
        (setup n).bind fun d =>
          ((ProbComp.eval (bgwKeyGen P n d (ℓ n))).bind fun pksk =>
            (ProbComp.eval (bgwEncap P n pksk.1 [true])).bind fun hkey =>
              (ProbComp.eval (P.G₀.sampleExp n d)).map fun z =>
                decide (P.GT.smul (d, z, P.GT.encode d (P.GT.generator d)) =
                  P.GT.smul (pksk.1.desc, decodeG1Exp (pksk.1.desc, hkey.1.c₀Word),
                    P.pairEncoded (pksk.1.desc, pksk.1.pk₁.getD 1 [],
                      pksk.1.pk₂.getD pksk.1.numUsers [])))) := by
      simp only [bgwRandomGame, bgwDLogAdversary, ProbComp.eval_pure]
      dsimp only [Bind.bind]
      simp only [PMF.pure_bind, ← PMF.bind_pure_comp]
      rfl
    rw [hsplit]
    have hfalse : PMF.pure false = (setup n).bind fun _ => PMF.pure false :=
      (PMF.bind_const _ _).symm
    rw [hfalse]
    refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
    have hfalse2 : PMF.pure false = (ProbComp.eval (bgwKeyGen P n d (ℓ n))).bind fun _ =>
        PMF.pure false := (PMF.bind_const _ _).symm
    rw [hfalse2]
    refine Game.advantage_bind_le_nnreal _ _ _ fun pksk => ?_
    have hfalse3 : PMF.pure false = (ProbComp.eval (bgwEncap P n pksk.1 [true])).bind fun _ =>
        PMF.pure false := (PMF.bind_const _ _).symm
    rw [hfalse3]
    refine Game.advantage_bind_le_nnreal _ _ _ fun hkey => ?_
    rw [Game.advantage_pure_false]
    refine (prob_sampleExp_eq_word_le P n d _).trans ?_
    have hq : (qMin : ℝ≥0) ≤ P.G₀.order d := Nat.cast_le.mpr (hqMin d hd)
    have hq0 : (0 : ℝ≥0) < qMin := Nat.cast_pos.mpr hqPos
    rw [inv_eq_one_div]
    exact add_le_add (one_div_le_one_div_of_le hq0 hq) le_rfl
  simpa only [Game.advantage_pure_false] using hle

/-- **Pairing discrete-log concrete lower bound:** whenever `decodeG1Exp` computes `G₁` discrete
logarithms modulo `P.G₀.order d`, `1 ≤ ℓ n`, and every setup group order on `(setup n).support`
is at least `qMin > 0`, `bgwDLogAdversary P decodeG1Exp` distinguishes `bgwRealGame` from
`bgwRandomGame` with advantage at least `1 - (1 / qMin + 1 / 2 ^ n)`. -/
theorem advantage_bgwDLogAdversary_ge (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) (hℓ : 1 ≤ ℓ n)
    {qMin : ℕ} (hqPos : 0 < qMin) (hqMin : ∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d) :
    (1 : ℝ≥0) - (1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n) ≤
      Game.advantage (bgwRealGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n)
        (bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) := by
  have hreal : Game.succProbability
      (bgwRealGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) = 1 := by
    simp [eval_bgwReal_dLogAdversary P hExp ℓ setup n hℓ, Game.succProbability]
  exact Game.tsub_le_advantage_of_le hreal.ge
    (succProb_bgwRandom_dLogAdversary_le P decodeG1Exp ℓ setup n hqPos hqMin)

/-- Parameter-free corollary of `advantage_bgwDLogAdversary_ge` using `2 ≤ P.G₀.order d`:
every prime-order pairing group satisfies advantage at least `1 - (1 / 2 + 1 / 2 ^ n)`. -/
theorem advantage_bgwDLogAdversary_ge_half (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) (hℓ : 1 ≤ ℓ n) :
    (1 : ℝ≥0) - (1 / (2 : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n) ≤
      Game.advantage (bgwRealGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n)
        (bgwRandomGame P ℓ setup (bgwDLogAdversary P decodeG1Exp) n) := by
  simpa using advantage_bgwDLogAdversary_ge P hExp ℓ setup n hℓ (qMin := 2) (by norm_num)
    fun d _ => (P.G₀.prime_order d).two_le

/-- Concrete finite-control `Game.IndistinguishableWithin` refutation from a polynomial-time
`G₁` discrete-log extractor `decodeG1Exp`: constructs a polynomially bounded `ControlProfile`
witnessing `WithinBGWControl P` for `bgwDLogAdversary P decodeG1Exp` and refutes
`WithinBGWControl P` indistinguishability at any error `ε` strictly below
`1 - (1 / qMin + 1 / 2 ^ n)`. -/
theorem not_bgw_indistinguishableWithin_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (ℓ : ℕ → ℕ) (setup : ℕ → PMF P.G₀.Desc)
    {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (hℓ : 1 ≤ ℓ n)
    {qMin : ℕ} (hqPos : 0 < qMin) (hqMin : ∀ d ∈ (setup n).support, qMin ≤ P.G₀.order d)
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ε n B < 1 - (1 / (qMin : ℝ≥0) + 1 / (2 : ℝ≥0) ^ n)) :
    ¬ Game.IndistinguishableWithin (bgwRealGame P ℓ setup) (bgwRandomGame P ℓ setup)
        (WithinBGWControl P) ε := by
  obtain ⟨B, hBpoly, hB⟩ :=
    exists_withinBDHEControl_bdheAdversary P (isPPT_bgwDLogAdversary P hExpPoly)
  exact Game.IndistinguishableWithin.not_of_lt n B (bgwDLogAdversary P decodeG1Exp) (hB n)
    (lt_of_lt_of_le (hε B hBpoly) (advantage_bgwDLogAdversary_ge P hExp ℓ setup n hℓ hqPos hqMin))

/-- Asymptotic `StaticINDCPA` refutation from a polynomial-time `G₁` discrete-log extractor. -/
theorem not_staticINDCPA_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc) :
    ¬ StaticINDCPA P ℓ setup := by
  intro hsec
  have hnegl := hsec (bgwDLogAdversary P decodeG1Exp) (isPPT_bgwDLogAdversary P hExpPoly)
  have hpow : Negligible fun n => (1 : ℝ≥0) / (2 : ℝ≥0) ^ n := by negligible
  refine not_negligible_const (c := 1 / 2) (by norm_num) (negligible_of_le (hnegl.add hpow) ?_)
  intro n
  have hge := advantage_bgwDLogAdversary_ge_half P hExp ℓ setup n (hℓ n)
  change (1 : ℝ≥0) / 2 ≤ _ + _
  rw [show (1 : ℝ≥0) / 2 = 1 - 1 / 2 by
      apply NNReal.eq; rw [NNReal.coe_sub (by norm_num)]; norm_num,
    tsub_le_iff_right]
  rw [tsub_le_iff_right] at hge
  exact hge.trans_eq (by ring)

/-- Asymptotic `DecisionBDHEHard` refutation via `DecisionBDHEHard.staticIndCpa` and
`not_staticINDCPA_of_dLog`. -/
theorem not_decisionBDHEHard_of_dLog (P : PairingGroupFamily)
    {decodeG1Exp : P.G₀.Desc × List Bool → ℕ}
    (hExpPoly : ComputableInPolyTime decodeG1Exp (encProd P.G₀.encDesc encBits) encNat)
    (hExp : ∀ d (s : ZMod (P.G₀.order d)),
      (decodeG1Exp (d, P.G₁.encode d (s • P.G₁.generator d)) : ZMod (P.G₀.order d)) = s)
    (setup : ℕ → PMF P.G₀.Desc) :
    ¬ DecisionBDHEHard P setup :=
  fun hbdhe => not_staticINDCPA_of_dLog P hExpPoly hExp (fun _ => 1) (fun _ => le_rfl) setup
    (DecisionBDHEHard.staticIndCpa hbdhe (by fun_prop) (fun _ => le_rfl))

/-! ### Unconditional constant-setup identity refutation (`bgwIdentityTest`) -/

/-- Unconditional `StaticAdversary P` testing whether the candidate session key equals the
identity element `0 : P.GT.Carrier d`. -/
@[expose] def bgwIdentityTest (P : PairingGroupFamily) : StaticAdversary P where
  State := Unit
  encState := encUnit
  choose _ _ := pure ([true], ())
  distinguish inp :=
    return decide (inp.candKey = P.GT.encode inp.pk.desc (0 : P.GT.Carrier inp.pk.desc))

/-- `bgwIdentityTest P` is uniform strict PPT for every `PairingGroupFamily P`. -/
theorem isPPT_bgwIdentityTest (P : PairingGroupFamily) : (bgwIdentityTest P).IsPPT := by
  constructor
  · realize_ppt [bgwIdentityTest]
  · realize_ppt [bgwIdentityTest]

private theorem gt_encode_smul_eq_zero_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (z : ZMod (P.G₀.order d)) :
    (P.GT.encode d (z • P.GT.generator d) = P.GT.encode d (0 : P.GT.Carrier d)) ↔ z = 0 := by
  have hinj : Function.Injective fun α : ZMod (P.G₀.order d) =>
      P.GT.encode d (α • P.GT.generator d) :=
    (P.GT.encode_injective d).comp (P.GT.toFamily.smul_generator_injective d)
  rw [show (0 : P.GT.Carrier d) = (0 : ZMod (P.G₀.order d)) • P.GT.generator d by simp]
  exact hinj.eq_iff

private theorem eval_bgwReal_identityTest (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (n : ℕ) :
    bgwRealGame P (fun _ => ℓ) (fun _ => PMF.pure d) (bgwIdentityTest P) n =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun αNat =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun tNat =>
          PMF.pure (decide ((tNat : ZMod (P.G₀.order d)) = 0 ∨
            (αNat : ZMod (P.G₀.order d)) = 0))) := by
  simp only [bgwRealGame, bgwKeyGen, bgwIdentityTest, ProbComp.eval_bind, ProbComp.eval_pure]
  dsimp only [Bind.bind]
  simp only [PMF.pure_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun αNat => ?_)
  have heach (γNat : ℕ) :
      ((ProbComp.eval (bgwEncap P n ⟨d, ℓ, bgwPk₁Table P d αNat ℓ,
        P.G₁.toFamily.powerTableWord d ℓ αNat,
        P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun p =>
        PMF.pure (decide (p.2 = P.GT.encode d (0 : P.GT.Carrier d)))) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun tNat =>
        PMF.pure (decide ((tNat : ZMod (P.G₀.order d)) = 0 ∨
          (αNat : ZMod (P.G₀.order d)) = 0))) := by
    have hmap := bgwEncap_map_c₀_key P n [true] (d := d) (ℓ := ℓ) hℓ αNat γNat
    dsimp only at hmap
    have hbm : ((ProbComp.eval (bgwEncap P n ⟨d, ℓ, bgwPk₁Table P d αNat ℓ,
        P.G₁.toFamily.powerTableWord d ℓ αNat,
        P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun p =>
        PMF.pure (decide (p.2 = P.GT.encode d (0 : P.GT.Carrier d)))) =
        (((ProbComp.eval (bgwEncap P n ⟨d, ℓ, bgwPk₁Table P d αNat ℓ,
          P.G₁.toFamily.powerTableWord d ℓ αNat,
          P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).map
          fun p => (p.1.c₀Word, p.2)).bind fun q =>
          PMF.pure (decide (q.2 = P.GT.encode d (0 : P.GT.Carrier d)))) := by
      rw [PMF.bind_map]
      rfl
    rw [hbm, hmap, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun tNat =>
      congrArg PMF.pure (decide_eq_decide.mpr ?_))
    simp only [sessionKey, P.pair_generator, gt_encode_smul_eq_zero_iff, mul_eq_zero,
      pow_eq_zero_iff (by omega : ℓ + 1 ≠ 0)]
  simp_rw [heach]
  exact PMF.bind_const _ _

private theorem eval_bgwRandom_identityTest (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ) :
    bgwRandomGame P (fun _ => ℓ) (fun _ => PMF.pure d) (bgwIdentityTest P) n =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
        PMF.pure (decide (0 = (zNat : ZMod (P.G₀.order d))))) := by
  simp only [bgwRandomGame, bgwKeyGen, bgwIdentityTest, ProbComp.eval_bind, ProbComp.eval_pure]
  dsimp only [Bind.bind]
  simp only [PMF.pure_bind, PMF.bind_bind]
  have hz : ∀ αNat γNat : ℕ,
      ((ProbComp.eval (bgwEncap P n ⟨d, ℓ, bgwPk₁Table P d αNat ℓ,
        P.G₁.toFamily.powerTableWord d ℓ αNat,
        P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩ [true])).bind fun _ =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
          PMF.pure (decide (P.GT.smul (d, zNat, P.GT.encode d (P.GT.generator d)) =
            P.GT.encode d (0 : P.GT.Carrier d)))) =
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun zNat =>
        PMF.pure (decide (0 = (zNat : ZMod (P.G₀.order d))))) := by
    intro αNat γNat
    rw [PMF.bind_const]
    refine congrArg (PMF.bind _) (funext fun zNat =>
      congrArg PMF.pure (decide_eq_decide.mpr ?_))
    simp only [P.GT.smul_encode, gt_encode_smul_eq_zero_iff]
    exact eq_comm
  simp_rw [hz, PMF.bind_const]

private theorem advantage_sub_ge_sub {r s r₀ s₀ : PMF Bool} {d₀ εr εs : ℝ≥0}
    (hr : Game.advantage r r₀ ≤ εr) (hs : Game.advantage s s₀ ≤ εs)
    (hdiff : (Game.succProbability r₀ : ℝ) - (Game.succProbability s₀ : ℝ) = (d₀ : ℝ)) :
    d₀ - (εr + εs) ≤ Game.advantage r s := by
  rw [tsub_le_iff_right, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add]
  have hr' : (Game.succProbability r₀ : ℝ) - (Game.succProbability r : ℝ) ≤ εr :=
    (le_abs_self _).trans (by
      rw [abs_sub_comm, ← Game.coe_advantage]
      exact NNReal.coe_le_coe.mpr hr)
  have hs' : (Game.succProbability s : ℝ) - (Game.succProbability s₀ : ℝ) ≤ εs :=
    (le_abs_self _).trans (by
      rw [← Game.coe_advantage]
      exact NNReal.coe_le_coe.mpr hs)
  have hadv : (Game.succProbability r : ℝ) - (Game.succProbability s : ℝ) ≤
      (Game.advantage r s : ℝ) := by
    rw [Game.coe_advantage]
    exact le_abs_self _
  linarith

/-- Unconditional concrete lower bound for `bgwIdentityTest P` against constant group setup
`fun _ => PMF.pure d` whenever `1 ≤ ℓ n`:
`((q - 1) / q ^ 2) - 3 / 2 ^ n ≤ Game.advantage ...`. -/
theorem advantage_bgwIdentityTest_const (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ → ℕ}
    (n : ℕ) (hℓ : 1 ≤ ℓ n) :
    ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n ≤
      Game.advantage (bgwRealGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n)
        (bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n) := by
  let gReal0 : PMF Bool := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t => PMF.pure (decide (t = 0 ∨ α = 0))
  let gRand0 : PMF Bool := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
    PMF.pure (decide (0 = z))
  have hreal_g : Game.advantage
      (bgwRealGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n) gReal0 ≤
      2 / (2 : ℝ≥0) ^ n := by
    have hbgw : bgwRealGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n =
        bgwRealGame P (fun _ => ℓ n) (fun _ => PMF.pure d) (bgwIdentityTest P) n := rfl
    rw [hbgw, eval_bgwReal_identityTest P d hℓ n]
    exact P.G₀.advantage_bind_sampleExp_pair_le n d
      (fun α t => PMF.pure (decide (t = 0 ∨ α = 0)))
  have hrand_g : Game.advantage
      (bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n) gRand0 ≤
      1 / (2 : ℝ≥0) ^ n := by
    have hbgw : bgwRandomGame P ℓ (fun _ => PMF.pure d) (bgwIdentityTest P) n =
        bgwRandomGame P (fun _ => ℓ n) (fun _ => PMF.pure d) (bgwIdentityTest P) n := rfl
    rw [hbgw, eval_bgwRandom_identityTest P d (ℓ n) n]
    exact P.G₀.advantage_bind_sampleExp_le n d (fun z => PMF.pure (decide (0 = z)))
  have hunif_real : Game.succProbability gReal0 =
      (2 * (P.G₀.order d : ℝ≥0) - 1) / (P.G₀.order d : ℝ≥0) ^ 2 := by
    simp_rw [gReal0, or_comm]
    simpa only [Game.succProbability, ZMod.card] using
      PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal
        (0 : ZMod (P.G₀.order d)) (0 : ZMod (P.G₀.order d))
  have hunif_rand : Game.succProbability gRand0 = (P.G₀.order d : ℝ≥0)⁻¹ := by
    simp only [gRand0, Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true,
      ZMod.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  have hdiff : (Game.succProbability gReal0 : ℝ) - (Game.succProbability gRand0 : ℝ) =
      (((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 : ℝ≥0) := by
    rw [hunif_real, hunif_rand, NNReal.coe_div, NNReal.coe_div,
      NNReal.coe_sub (show (1 : ℝ≥0) ≤ 2 * P.G₀.order d by exact_mod_cast (by omega)),
      NNReal.coe_natCast, Nat.cast_sub (by omega : 1 ≤ P.G₀.order d)]
    push_cast
    have hne : (P.G₀.order d : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simpa only [show (2 : ℝ≥0) / (2 : ℝ≥0) ^ n + 1 / (2 : ℝ≥0) ^ n = 3 / (2 : ℝ≥0) ^ n by ring] using
    advantage_sub_ge_sub hreal_g hrand_g hdiff

/-- Concrete finite-control `Game.IndistinguishableWithin` refutation for constant setups
`fun _ => PMF.pure d` via `bgwIdentityTest P`. -/
theorem not_bgw_indistinguishableWithin_const (P : PairingGroupFamily) (d : P.G₀.Desc)
    {ℓ : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (hℓ : 1 ≤ ℓ n)
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ε n B < ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2 -
        3 / (2 : ℝ≥0) ^ n) :
    ¬ Game.IndistinguishableWithin (bgwRealGame P ℓ (fun _ => PMF.pure d))
        (bgwRandomGame P ℓ (fun _ => PMF.pure d)) (WithinBGWControl P) ε := by
  obtain ⟨B, hBpoly, hB⟩ := exists_withinBDHEControl_bdheAdversary P (isPPT_bgwIdentityTest P)
  exact Game.IndistinguishableWithin.not_of_lt n B (bgwIdentityTest P) (hB n)
    (lt_of_lt_of_le (hε B hBpoly) (advantage_bgwIdentityTest_const P d n hℓ))

/-- Every constant group setup `fun _ => PMF.pure d` violates `StaticINDCPA P ℓ` whenever
`∀ n, 1 ≤ ℓ n`. -/
theorem not_staticINDCPA_const (P : PairingGroupFamily) (d : P.G₀.Desc) {ℓ : ℕ → ℕ}
    (hℓ : ∀ n, 1 ≤ ℓ n) : ¬ StaticINDCPA P ℓ (fun _ => PMF.pure d) := by
  intro hsec
  have hnegl := hsec (bgwIdentityTest P) (isPPT_bgwIdentityTest P)
  have hq2 : 2 ≤ P.G₀.order d := (P.G₀.prime_order d).two_le
  let c : ℝ≥0 := ((P.G₀.order d - 1 : ℕ) : ℝ≥0) / (P.G₀.order d : ℝ≥0) ^ 2
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hnum : ((P.G₀.order d - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : (P.G₀.order d : ℝ≥0) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    exact div_ne_zero hnum hden
  have h3neg : Negligible fun n => (3 : ℝ≥0) / (2 : ℝ≥0) ^ n := by negligible
  refine not_negligible_const hc_ne (negligible_of_le (hnegl.add h3neg) fun n => ?_)
  exact tsub_le_iff_right.mp (advantage_bgwIdentityTest_const P d n (hℓ n))

end Cslib.Crypto.BGWBroadcastEnc
