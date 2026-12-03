/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Pairing.SOK
public import CslibFrontierTests.Crypto.PrimeFieldGroups
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.PPT

/-!
# SOK-NIKE over `PairingGroupFamily`: boundary and nonvacuity checks

Concrete checks for `CslibFrontier.Crypto.Computational.Pairing.SOK` using the prime-order
pairing family `primePairing` over `PrimeFieldGroups.primeFields`:

1. **`decide` algebraic and collision/degeneracy boundaries (`d₇`):** ordered `sokDeriveLeft` vs
   `sokDeriveRight`, unordered `sokDeriveSym`, mutual cancellation boundary (`sokDeriveSym` = `0`
   when `hA₀ • hB₁ + hB₀ • hA₁ = 0` vs nonzero), `msk = 0` zero collapse, `hA = 0` collapse, and
   mismatched `msk ≠ msk'` disagreement.
2. **Nonvacuous `KeyExchange` and `DecisionBDH` failure on a fixed group:** exhibits a PPT
   eavesdropper `sokZeroTest` that distinguishes `sokKeyExchange` from `sokIdealKey` on any
   constant setup `fun _ => PMF.pure d` with advantage `1 / q - 1 / q²`, showing why passive SOK
   security requires a growing-order `DecisionBDH` setup rather than a fixed prime group.
-/

public section

namespace CslibFrontierTests.Crypto.SakaiOhgishiKasahara

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PairingGroupFamily
open Cslib.Crypto.KeyExchange CslibFrontierTests.Crypto.PrimeFieldGroups
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- The prime `7` as group parameters. -/
abbrev d₇ : PrimeDesc := ⟨7, by decide⟩

/-- Multiplication modulo `p` of binary-encoded residues. -/
@[expose] def primePairEncoded : PrimeDesc × List Bool × List Bool → List Bool
  | (p, x, y) => ((ofBits x * ofBits y) % p.val).bits

/-- Symmetric pairing group family over `primeFields` (`ZMod p`, `pair x y = x * y`). -/
abbrev primePairing : PairingGroupFamily where
  G₀ := primeFields
  G₁ := primeFields.self
  GT := primeFields.self
  pair d := LinearMap.mul (ZMod d.val) (ZMod d.val)
  pair_generator _ := by
    simp only [primeFields, PrimeOrderGroupFamily.self, LinearMap.mul_apply', mul_one]
  pairEncoded := primePairEncoded
  pairEncoded_encode p u v := by
    have : NeZero p.val := ⟨p.property.ne_zero⟩
    simp only [primePairEncoded, primeFields, PrimeOrderGroupFamily.self, LinearMap.mul_apply',
      ofBits_bits, ZMod.val_mul]
  computableInPolyTime_pairEncoded := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encPrime)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (computableInPolyTime_val.comp hp.fst')).encoding_comp

/-! ### Concrete `decide` boundary witnesses on `ZMod 7` -/

example :
    primePairing.sokDeriveLeft (primePairing.sokExtractLeft (d := d₇) 3 2) 5 =
      primePairing.sokDeriveRight 2 (primePairing.sokExtractRight (d := d₇) 3 5) ∧
    primePairing.sokDeriveSym
        (primePairing.sokExtractLeft (d := d₇) 3 2)
        (primePairing.sokExtractRight (d := d₇) 3 4) 5 6 =
      primePairing.sokDeriveSym
        (primePairing.sokExtractLeft (d := d₇) 3 5)
        (primePairing.sokExtractRight (d := d₇) 3 6) 2 4 ∧
    primePairing.sokDeriveSym
        (primePairing.sokExtractLeft (d := d₇) 3 2)
        (primePairing.sokExtractRight (d := d₇) 3 5) 2 2 = 0 ∧
    primePairing.sokDeriveSym
        (primePairing.sokExtractLeft (d := d₇) 3 2)
        (primePairing.sokExtractRight (d := d₇) 3 4) 5 6 ≠ 0 := by
  decide

example :
    (∀ a b : ZMod 7,
      primePairing.sokDeriveLeft (primePairing.sokExtractLeft (d := d₇) 0 a) b = 0) ∧
    primePairing.sokDeriveLeft (primePairing.sokExtractLeft (d := d₇) 3 0) 5 = 0 ∧
    primePairing.sokDeriveLeft (primePairing.sokExtractLeft (d := d₇) 3 2) 5 ≠
      primePairing.sokDeriveRight 2 (primePairing.sokExtractRight (d := d₇) 4 5) := by
  decide

/-! ### Fixed-group passive eavesdropper distinguisher witness -/

private noncomputable def sokZeroTest (P : PairingGroupFamily) :
    Eavesdropper P.SOKTranscript P.SOKKey :=
  fun _ v => pure (decide (v.transcript.masterPubZero = 0) && decide (v.key = 0))

private theorem isPPT_sokZeroTest (P : PairingGroupFamily) :
    (sokZeroTest P).IsPPT P.encSOKTranscript P.encSOKKey := by
  have h1 : ComputableInPolyTime
      (fun x : ℕ × View P.SOKTranscript P.SOKKey =>
        P.G₀.encode x.snd.transcript.groupParameters x.snd.transcript.masterPubZero)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    fun_prop
  have h0 : ComputableInPolyTime
      (fun x : ℕ × View P.SOKTranscript P.SOKKey =>
        P.G₀.encode x.snd.transcript.groupParameters 0)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    fun_prop
  have hk : ComputableInPolyTime
      (fun x : ℕ × View P.SOKTranscript P.SOKKey =>
        P.encSOKKey x.snd.transcript x.snd.key)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    fun_prop
  have hk0 : ComputableInPolyTime
      (fun x : ℕ × View P.SOKTranscript P.SOKKey =>
        P.GT.encode x.snd.transcript.groupParameters 0)
      (encEavInput P.encSOKTranscript P.encSOKKey) encBits := by
    fun_prop
  refine (h1.beq h0 |>.bool_and' (hk.beq hk0)).isPPTOn.congr fun x => ?_
  simp only [sokZeroTest, ProbComp.eval_pure, Bool.beq_eq_decide_eq,
    PairingGroupFamily.encSOKKey_apply, (P.G₀.encode_injective _).eq_iff,
    (P.GT.encode_injective _).eq_iff]

/-- On a constant group `d`, `sokZeroTest` breaks passive security of `sokKeyExchange` with
advantage `1 / q - 1 / q²`, witnessing nonvacuity of the `DecisionBDH` setup requirement. -/
theorem not_sokKeyExchange_eavSecure_const (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ¬ (P.sokKeyExchange fun _ => PMF.pure d).EavSecure
        P.encSOKTranscript P.encSOKKey fun _ => P.sokIdealKey := by
  intro hsec
  have : Fact (Nat.Prime (P.G₀.order d)) := ⟨P.G₀.prime_order d⟩
  have hneg := hsec (sokZeroTest P) (isPPT_sokZeroTest P)
  simp only [realGame_sokKeyExchange, idealGame_sokKeyExchange, dbdhRealGame, dbdhRandomGame,
    Game.withSetup_pure, eval_dbdhRealExperiment, eval_dbdhRandomExperiment, sokEavToDBDH,
    sokZeroTest, ProbComp.eval_pure] at hneg
  have hz₀ : ∀ α : ZMod (P.G₀.order d), (α • P.G₀.generator d = 0) ↔ (α = 0) := fun α => by
    simp only [smul_eq_zero, P.G₀.generator_ne_zero, or_false]
  have hzT : ∀ δ : ZMod (P.G₀.order d), (δ • P.GT.generator d = 0) ↔ (δ = 0) := fun δ => by
    simp only [smul_eq_zero, P.GT.toFamily.generator_ne_zero, or_false]
  simp only [hz₀, hzT] at hneg
  have hreal : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
        PMF.pure (decide (α = 0) && decide (α * β * γ = 0))) true =
      (P.G₀.order d : ℝ≥0∞)⁻¹ := by
    have hcond : ∀ α β γ : ZMod (P.G₀.order d),
        (decide (α = 0) && decide (α * β * γ = 0)) = decide (α = 0) := fun α β γ => by
      cases h0 : decide (α = 0)
      · simp only [Bool.false_and]
      · simp only [decide_eq_true_eq] at h0
        simp only [h0, zero_mul, decide_true, Bool.true_and]
    simp only [hcond, PMF.bind_const, PMF.bind_pure_decide_eq_apply_true',
      PMF.uniformOfFintype_apply, ZMod.card]
  have hideal : ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
        PMF.pure (decide (α = 0) && decide (δ = 0))) true =
      (P.G₀.order d : ℝ≥0∞)⁻¹ ^ 2 := by
    simp only [PMF.bind_const]
    simp [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, PMF.pure_apply, ite_and,
      Finset.sum_ite_eq', sq]
  simp only [Game.advantage, Game.succProbability, hreal, hideal, ENNReal.toNNReal_inv,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_natCast] at hneg
  refine not_negligible_const ?_ hneg
  rw [ne_eq, nndist_eq_zero]
  intro heq
  have hq : (2 : ℝ) ≤ P.G₀.order d := by
    exact_mod_cast (P.G₀.prime_order d).two_le
  have hr : ((P.G₀.order d : ℝ))⁻¹ = ((P.G₀.order d : ℝ))⁻¹ ^ 2 := by
    simpa only [NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast] using
      congrArg (fun x : ℝ≥0 => (x : ℝ)) heq
  field_simp at hr
  nlinarith

end CslibFrontierTests.Crypto.SakaiOhgishiKasahara
