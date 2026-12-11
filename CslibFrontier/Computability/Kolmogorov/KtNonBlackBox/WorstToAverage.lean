/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.ConcreteScheme
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Distinguisher
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.BoundedHalting
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Distributional
public import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.DescriptionSize
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.PolyTime

/-!
# Regime-parametric worst-case to average-case reductions (`GapMINKT`, `GapMKtP`), after Hirahara

This module formalizes regime-parametric `PromiseCoRP` worst-case to average-case reductions for
`GapMINKT` (after [Hirahara, Theorem 1.1][Hirahara2018]) and, using the `GapMKtP` formulation
([Oliveira and Santhanam][OliveiraSanthanam2018]), an original adaptation to Levin's `Kt`. It is a
regime-parametric step rather than the faithful [Hirahara, Theorem 1.1][Hirahara2018] itself (see
`gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP` for the three deviations), connecting
`Cslib.Complexity.DistNP`, `Cslib.Complexity.AvgP`, and `Cslib.Complexity.PromiseCoRP`
(`⊆ PromiseBPP`) via `CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.Distinguisher`, and
instantiates both regimes non-vacuously on `sudanHadamardNWScheme`:

1. **Prefix-collapsed distributional problems (`PaddedKt`):**
   Following [Bogdanov and Trevisan, §3.2][BogdanovTrevisan2006] (`HeaderParser`), we reuse the
   prefix-collapsed uniform ensemble `BoundedHalting.uniformBH` at `PaddedKt.header θ y`, under
   which `(θ, y, 1^t)` has point mass `2^{-|header θ y|}`. Pairing it with `paddedMINKT` (resp.
   `paddedMKtP`) places `paddedMINKTProblem ∈ DistNP` and `paddedMKtP ∈ E encBits` (`DistNP ⊆ AvgP`
   supplies `paddedMINKTProblem ∈ AvgP`, not `paddedMKtPProblem ∈ AvgP`), and bounds the
   `none`-density of any errorless scheme `H` on every `(θ, m, t)` slice
   (`PaddedKt.dens_none_le_of_isErrorlessScheme`).
2. **Uniform `MultiTapeTM` distinguisher extraction:**
   Hardcoding binary parameters `(θ, padExp)` via `prependTM` followed by `rewindInput` and a
   padded `MultiTapeTM` evaluator from `exists_computableInO_pad` produces an explicit
   `universalTM` program `prog` of size `O((θ.size + padExp.size + 1)^2)` computing
   `y ↦ !decide (H (PaddedKt.encode θ y (2 ^ padExp), 256 * (m + 1)^4) = some false)` within
   `poly(2^padExp, m, θ.size, padExp.size)` steps (`exists_padded_distinguisher_of_polyTime`).
3. **Worst-case `GapMINKT` and `GapMKtP` in `PromiseCoRP` (`⊆ PromiseBPP`):**
   For any `S : PolyTimeNWScheme` and compressing parameter regime (`GapMINKTRegime` /
   `GapMKtPRegime`), deterministic bounded search handles large clocks `2^(s + 1) ≤ t` and finite
   small-length exceptions `< N₀`, while 3-seed NW sampling and amplification places:
   * `GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc` assuming `DistNP ⊆ AvgP` and
     `GapMINKTRegime S σ τ` (`gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP`;
     `PromiseCoRP ⊆ PromiseBPP` via `PromiseCoRP_subset_PromiseBPP`), and
   * `GapMKtP s₁ s₂ hs ∈ PromiseCoRP encBits` assuming `PaddedKt.paddedMKtPProblem ∈ AvgP` and
     `GapMKtPRegime S s₁ s₂` (`gapMKtP_mem_PromiseCoRP_of_regime_of_paddedMKtP_mem_avgP`,
     an original adaptation to Levin's `Kt` after Hirahara).

## References

* [A. Bogdanov, L. Trevisan, *Average-Case Complexity*][BogdanovTrevisan2006]
* [S. Hirahara, *Non-Black-Box Worst-Case to Average-Case Reductions within NP*][Hirahara2018]
* [I. C. Oliveira, R. Santhanam, *Hardness Magnification for Natural Problems*]
  [OliveiraSanthanam2018]
-/

public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open scoped ENNReal
open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson
open Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime Universal Finset

/-! ### Prefix-collapsed distributional `MINKT` and `MKtP` (`PaddedKt`) -/

namespace PaddedKt

/-- Prefix-free header encoding a threshold `θ` via `BoundedHalting.lenWord θ` and payload `y`. -/
def header (θ : ℕ) (y : List Bool) : List Bool :=
  BoundedHalting.header (BoundedHalting.lenWord θ) y

/-- Defining equation of `header`. -/
theorem header_eq (θ : ℕ) (y : List Bool) :
    header θ y = BoundedHalting.header (BoundedHalting.lenWord θ) y := by
  rw [header]

/-- Length of `header θ y`. -/
@[simp]
theorem length_header (θ : ℕ) (y : List Bool) :
    (header θ y).length = 2 * θ.size + 1 + (2 * y.length.size + 1) + y.length := by
  rw [header, BoundedHalting.length_header, BoundedHalting.length_lenWord]

/-- Padded distributional instance `(θ, y, 1^t)` at `PaddedKt`, delegating to
`BoundedHalting.encode`. -/
def encode (θ : ℕ) (y : List Bool) (t : ℕ) : List Bool :=
  BoundedHalting.encode (BoundedHalting.lenWord θ) y t

/-- Defining equation of `encode`. -/
theorem encode_eq (θ : ℕ) (y : List Bool) (t : ℕ) :
    encode θ y t = BoundedHalting.encode (BoundedHalting.lenWord θ) y t := by
  rw [encode]

/-- Length of `encode θ y t`. -/
@[simp]
theorem length_encode (θ : ℕ) (y : List Bool) (t : ℕ) :
    (encode θ y t).length = (header θ y).length + t :=
  BoundedHalting.length_encode (BoundedHalting.lenWord θ) y t

/-- Common bit-length of every encoded `m`-bit slice element `(θ, y, 1^t)`. -/
private def sliceLen (θ m t : ℕ) : ℕ :=
  2 * θ.size + 1 + (2 * m.size + 1) + m + t

private theorem length_encode_ofFn (θ m t : ℕ) (y : Fin m → Bool) :
    (encode θ (List.ofFn y) t).length = sliceLen θ m t := by
  simp [sliceLen]

/-- Threshold decoded from the first frame, capped at `w.length + 1` so extraction is polytime
in unary. -/
private def declTheta (w : List Bool) : ℕ :=
  min (w.length + 1) (BitString.binaryValue (undelimit w))

private theorem declTheta_encode {θ : ℕ} {y : List Bool} {t : ℕ}
    (hθ : θ ≤ (encode θ y t).length) :
    declTheta (encode θ y t) = θ := by
  rw [declTheta, encode, BoundedHalting.undelimit_encode, BoundedHalting.binaryValue_lenWord]
  exact min_eq_right (hθ.trans (Nat.le_succ _))

theorem encode_injective {θ θ' : ℕ} {y y' : List Bool} {t t' : ℕ}
    (h : encode θ y t = encode θ' y' t') : θ = θ' ∧ y = y' ∧ t = t' := by
  obtain ⟨hc, hy, ht⟩ := BoundedHalting.encode_injective h
  have hθ : θ = θ' := by
    simpa only [BoundedHalting.binaryValue_lenWord] using congrArg BitString.binaryValue hc
  exact ⟨hθ, hy, ht⟩

theorem encode_mem_support (θ : ℕ) (y : List Bool) (t : ℕ) :
    encode θ y t ∈ (BoundedHalting.uniformBH.dist (encode θ y t).length).support := by
  rw [PMF.mem_support_iff, encode, BoundedHalting.uniformBH_dist_encode]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- Distributional `paddedMINKT`: collapsed `(θ, y, 1^t)` instances with `θ ≤ |w|` and
`K^t(y) ≤ θ`. -/
def paddedMINKT : Set (List Bool) :=
  {w | ∃ (y : List Bool) (θ t : ℕ), w = encode θ y t ∧ θ ≤ w.length ∧ timeBoundedAt t y ≤ θ}

/-- Membership characterization for `paddedMINKT`. -/
theorem mem_paddedMINKT_iff {w : List Bool} :
    w ∈ paddedMINKT ↔
      ∃ (y : List Bool) (θ t : ℕ), w = encode θ y t ∧ θ ≤ w.length ∧ timeBoundedAt t y ≤ θ :=
  Iff.rfl

/-- The canonical `DistProblem` for padded `MINKT`. -/
@[expose] noncomputable def paddedMINKTProblem : DistProblem :=
  ⟨paddedMINKT, BoundedHalting.uniformBH⟩

private theorem declTheta_polyTime : ComputableInPolyTime declTheta encBits encUnary := by
  unfold declTheta
  have hlen1 : ComputableInPolyTime (fun w : List Bool => w.length + 1) encBits encUnary :=
    (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.id' (encIn := encBits))).unary_add' (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.binary_min_unary' hlen1
    (ComputableInPolyTime.bitsBinaryValue.comp ComputableInPolyTime.undelimit)

private def isValidEncode (w : List Bool) : Bool :=
  let t := w.length - (BoundedHalting.parseHeader w).length
  decide (w = BoundedHalting.encode (BoundedHalting.lenWord (declTheta w))
      (BoundedHalting.input w) t) &&
    decide (declTheta w ≤ w.length)

private theorem isValidEncode_polyTime : ComputableInPolyTime isValidEncode encBits encBool := by
  have hw := ComputableInPolyTime.id' (encIn := encBits)
  have hlenW := ComputableInPolyTime.length_bits
  have ht := hlenW.unary_sub'
    (ComputableInPolyTime.length_bits.comp BoundedHalting.parseHeader_polyTime)
  have henc := BoundedHalting.encode_polyTime
    (BoundedHalting.lenWord_polyTime.comp declTheta_polyTime) BoundedHalting.input_polyTime ht
  unfold isValidEncode
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_eq' hw henc)
    (ComputableInPolyTime.unary_le.comp (declTheta_polyTime.prod hlenW))

private theorem sub_length_parseHeader_encode (θ : ℕ) (y : List Bool) (t : ℕ) :
    (encode θ y t).length - (BoundedHalting.parseHeader (encode θ y t)).length = t := by
  rw [encode, BoundedHalting.parseHeader_encode, BoundedHalting.length_encode,
    Nat.add_sub_cancel_left]

private theorem input_encode (θ : ℕ) (y : List Bool) (t : ℕ) :
    BoundedHalting.input (encode θ y t) = y :=
  BoundedHalting.input_encode _ _ _

private theorem isValidEncode_encode {θ : ℕ} {y : List Bool} {t : ℕ}
    (hθ : θ ≤ (encode θ y t).length) :
    isValidEncode (encode θ y t) = true := by
  simp only [isValidEncode, Bool.and_eq_true, decide_eq_true_eq, sub_length_parseHeader_encode,
    input_encode, declTheta_encode hθ]
  exact ⟨encode_eq θ y t, hθ⟩

private def paddedMINKTVerifier (wp : List Bool × List Bool) : Bool :=
  let w := wp.fst
  let p := undelimit wp.snd
  let t := w.length - (BoundedHalting.parseHeader w).length
  isValidEncode w &&
    decide (p.length ≤ declTheta w) &&
    decide (universalTMRunFor p t = some (BoundedHalting.input w))

private theorem paddedMINKTVerifier_polyTime :
    ComputableInPolyTime paddedMINKTVerifier (encProd encBits encBits) encBool := by
  have hw := ComputableInPolyTime.fst encBits encBits
  have hp := ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd encBits encBits)
  have ht := (ComputableInPolyTime.length_bits.comp hw).unary_sub'
    (ComputableInPolyTime.length_bits.comp (BoundedHalting.parseHeader_polyTime.comp hw))
  have h3 := ComputableInPolyTime.unary_le.comp
    ((ComputableInPolyTime.length_bits.comp hp).prod (declTheta_polyTime.comp hw))
  have h4 := ComputableInPolyTime.decide_eq'
    (computableInPolyTime_universalTMRunFor.comp (hp.prod ht))
    ((ComputableInPolyTime.optionSome encBits).comp (BoundedHalting.input_polyTime.comp hw))
  unfold paddedMINKTVerifier
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (isValidEncode_polyTime.comp hw) h3) h4

/-- **`paddedMINKT ∈ NP encBits`**: a binary `universalTM` witness `p` of length `≤ θ ≤ |w|`
is verified in polynomial time via its delimited certificate `delimit p` of length
`≤ 2|w| + 1`. -/
theorem paddedMINKT_mem_NP : paddedMINKT ∈ NP encBits := by
  refine mem_NP.mpr ⟨2 * Polynomial.X + 1, paddedMINKTVerifier, paddedMINKTVerifier_polyTime,
    mem_iff_exists_certificate_of_padding ?_ ?_⟩
  · intro w cert _ hV
    simp only [paddedMINKTVerifier, isValidEncode, Bool.and_eq_true, decide_eq_true_eq] at hV
    obtain ⟨⟨⟨hw, hθ⟩, hplen⟩, hrun⟩ := hV
    exact ⟨BoundedHalting.input w, declTheta w,
      w.length - (BoundedHalting.parseHeader w).length, hw, hθ,
      timeBoundedAt_le_natCast_iff.mpr ⟨undelimit cert, hplen,
        by simpa [universalTM_runFor] using hrun⟩⟩
  · rintro w ⟨y, θ, t, rfl, hθ, htb⟩
    obtain ⟨p, hplen, hp⟩ := timeBoundedAt_le_natCast_iff.mp htb
    refine ⟨delimit p, ?_, fun _ => ?_⟩
    · simp only [length_delimit, encBits_apply, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
      omega
    · simp only [paddedMINKTVerifier, isValidEncode_encode hθ, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq, undelimit_delimit_append, sub_length_parseHeader_encode,
        input_encode, declTheta_encode hθ]
      exact ⟨hplen, by simpa [universalTM_runFor] using hp⟩

/-- **`paddedMINKTProblem ∈ DistNP`**: the canonical distributional `MINKT` problem. -/
theorem paddedMINKTProblem_mem_DistNP : paddedMINKTProblem ∈ DistNP :=
  mem_DistNP.mpr ⟨paddedMINKT_mem_NP, BoundedHalting.uniformBH_pComp⟩

/-- Distributional `paddedMKtP`: collapsed `(θ, y, 1^t)` instances with `θ ≤ |w|` and
`levinKt y ≤ θ`. -/
def paddedMKtP : Set (List Bool) :=
  {w | ∃ (y : List Bool) (θ t : ℕ), w = encode θ y t ∧ θ ≤ w.length ∧ levinKt y ≤ θ}

/-- Membership characterization for `paddedMKtP`. -/
theorem mem_paddedMKtP_iff {w : List Bool} :
    w ∈ paddedMKtP ↔
      ∃ (y : List Bool) (θ t : ℕ), w = encode θ y t ∧ θ ≤ w.length ∧ levinKt y ≤ θ :=
  Iff.rfl

/-- The canonical `DistProblem` for padded `MKtP`. -/
@[expose] noncomputable def paddedMKtPProblem : DistProblem :=
  ⟨paddedMKtP, BoundedHalting.uniformBH⟩

private def paddedMKtPDecider (w : List Bool) (N : ℕ) : Bool :=
  isValidEncode w && MKtP.boundedSearch ⟨BoundedHalting.input w, declTheta w⟩ N

private theorem paddedMKtPDecider_polyTime :
    ComputableInPolyTime (fun wn : List Bool × ℕ => paddedMKtPDecider wn.fst wn.snd)
      (encProd encBits encUnary) encBool := by
  have hw := ComputableInPolyTime.fst encBits encUnary
  have hN := ComputableInPolyTime.snd encBits encUnary
  have hinst : ComputableInPolyTime (fun wn : List Bool × ℕ =>
      (⟨BoundedHalting.input wn.fst, declTheta wn.fst⟩ : MKtPInstance))
      (encProd encBits encUnary) encMKtP :=
    ((BoundedHalting.input_polyTime.comp hw).prod
      (declTheta_polyTime.comp hw)).of_enc_eq fun _ => rfl
  unfold paddedMKtPDecider
  exact ComputableInPolyTime.bool_and' (isValidEncode_polyTime.comp hw)
    (MKtP.computableInPolyTime_boundedSearch hinst hN)

private theorem paddedMKtPDecider_eq_true_iff (w : List Bool) :
    paddedMKtPDecider w (2 ^ (declTheta w + 1)) = true ↔ w ∈ paddedMKtP := by
  simp only [paddedMKtPDecider, Bool.and_eq_true,
    MKtP.boundedSearch_eq_true_iff_of_two_pow_le le_rfl, MKtP.mk_mem_iff]
  constructor
  · simp only [isValidEncode, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨hw, hθ⟩, hkt⟩
    exact ⟨BoundedHalting.input w, declTheta w,
      w.length - (BoundedHalting.parseHeader w).length, hw, hθ, hkt⟩
  · rintro ⟨y, θ, t, rfl, hθ, hkt⟩
    rw [isValidEncode_encode hθ, input_encode, declTheta_encode hθ]
    exact ⟨rfl, hkt⟩

/-- **`paddedMKtP ∈ E encBits` (`⊆ EXP encBits`)** alongside `BoundedHalting.uniformBH_pComp`. -/
theorem paddedMKtP_mem_E : paddedMKtP ∈ E encBits := by
  obtain ⟨C, D, hO⟩ := ComputableInPolyTime.exists_computableInO_pad
    (f := fun wn : List Bool × ℕ => paddedMKtPDecider wn.1 wn.2)
    (ν := fun w => declTheta w + 1) paddedMKtPDecider_polyTime
    (declTheta_polyTime.unary_add' (ComputableInPolyTime.const 1))
  have heq : paddedMKtP = {w | paddedMKtPDecider w (2 ^ (declTheta w + 1)) = true} :=
    Set.ext fun w => (paddedMKtPDecider_eq_true_iff w).symm
  rw [heq]
  refine mem_E_iff.mpr ⟨2 * D, DTIME_mono_of_le_mul_add (C := C * 4 ^ D) (fun _ => le_rfl)
    (setOf_mem_DTIME_of_computableInO
      (t := fun n => C * 4 ^ D * 2 ^ (2 * D * n) + C * 4 ^ D) hO fun w => ?_)⟩
  have hθ : declTheta w + 1 ≤ w.length + 2 := by
    have := min_le_left (w.length + 1) (BitString.binaryValue (undelimit w))
    change declTheta w ≤ w.length + 1 at this
    omega
  have hw2 : w.length + 1 ≤ 2 ^ w.length := Nat.lt_two_pow_self
  have hpow : 2 ^ (declTheta w + 1) ≤ 4 * 2 ^ w.length := by
    calc 2 ^ (declTheta w + 1) ≤ 2 ^ (w.length + 2) := Nat.pow_le_pow_right (by omega) hθ
      _ = 4 * 2 ^ w.length := by ring
  calc C * 2 ^ (D * (declTheta w + 1)) * (w.length + 1) ^ D
      = C * (2 ^ (declTheta w + 1)) ^ D * (w.length + 1) ^ D := by
        rw [Nat.mul_comm D, pow_mul]
    _ ≤ C * (4 * 2 ^ w.length) ^ D * (2 ^ w.length) ^ D := by gcongr
    _ = C * 4 ^ D * 2 ^ (2 * D * w.length) := by ring
    _ ≤ _ := Nat.le_add_right _ _

private theorem encode_ofFn_mem_padded_iff {P : List Bool → ℕ → ℕ → Prop} {θ m t : ℕ}
    (hθ : θ ≤ m) (y : Fin m → Bool) :
    encode θ (List.ofFn y) t ∈
        {w | ∃ (y' : List Bool) (θ' t' : ℕ), w = encode θ' y' t' ∧ θ' ≤ w.length ∧ P y' θ' t'} ↔
      P (List.ofFn y) θ t := by
  constructor
  · rintro ⟨y', θ', t', heq, _, hp⟩
    obtain ⟨rfl, hy, rfl⟩ := encode_injective heq
    rwa [← hy] at hp
  · intro hp
    have hθlen : θ ≤ (encode θ (List.ofFn y) t).length := by
      simp only [length_encode, length_header, List.length_ofFn]
      omega
    exact ⟨List.ofFn y, θ, t, rfl, hθlen, hp⟩

theorem encode_ofFn_mem_paddedMINKT_iff {θ m t : ℕ} (hθ : θ ≤ m) (y : Fin m → Bool) :
    encode θ (List.ofFn y) t ∈ paddedMINKT ↔ timeBoundedAt t (List.ofFn y) ≤ θ :=
  encode_ofFn_mem_padded_iff hθ y

theorem encode_ofFn_mem_paddedMKtP_iff {θ m t : ℕ} (hθ : θ ≤ m) (y : Fin m → Bool) :
    encode θ (List.ofFn y) t ∈ paddedMKtP ↔ levinKt (List.ofFn y) ≤ θ :=
  encode_ofFn_mem_padded_iff hθ y

/-- **Slice `none`-density bound** for any `IsErrorlessScheme` on `BoundedHalting.uniformBH`:
fixing `θ ≤ m` and `t`, if `c_inv * 64 * (m + 1) ^ 4 ≤ k_conf + 1`, then the uniform fraction
of `m`-bit strings `y` on which `H (encode θ (List.ofFn y) t, k_conf) = none` is at most
`c_inv⁻¹`. -/
theorem dens_none_le_of_isErrorlessScheme
    {L : DistProblem} (hens : L.ens = BoundedHalting.uniformBH)
    {H : List Bool × ℕ → Option Bool} (hH : L.IsErrorlessScheme H)
    {θ m t c_inv k_conf : ℕ} (hc : 1 ≤ c_inv) (hθ : θ ≤ m)
    (hk : c_inv * 64 * (m + 1) ^ 4 ≤ k_conf + 1) :
    (Finset.dens {y : Fin m → Bool | H (encode θ (List.ofFn y) t, k_conf) = none} : ℝ) ≤
      (c_inv : ℝ)⁻¹ := by
  let S : Finset (Fin m → Bool) :=
    Finset.univ.filter fun y => H (encode θ (List.ofFn y) t, k_conf) = none
  let f : (Fin m → Bool) → List Bool := fun y => encode θ (List.ofFn y) t
  let B : ℕ := 2 * θ.size + 1 + (2 * m.size + 1)
  have hf_inj : Function.Injective f := fun y₁ y₂ h =>
    List.ofFn_injective (encode_injective h).2.1
  let N := sliceLen θ m t
  have hf_len : ∀ y, (f y).length = N := length_encode_ofFn θ m t
  have hsub : (↑(S.image f) : Set (List Bool)) ⊆ {w | H (w, k_conf) = none} := by
    rintro w hw
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      S] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    exact hy
  have hsum_eq :
      (L.ens.dist N).toOuterMeasure (↑(S.image f) : Set (List Bool)) =
        (S.card : ℝ≥0∞) * (2 ^ (B + m) : ℝ≥0∞)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_finset, Finset.sum_image (fun y₁ _ y₂ _ h => hf_inj h)]
    have hterm : ∀ y ∈ S, L.ens.dist N (f y) = (2 ^ (B + m) : ℝ≥0∞)⁻¹ := by
      intro y _
      rw [hens, ← hf_len y]
      dsimp only [f]
      rw [encode, BoundedHalting.uniformBH_dist_encode, BoundedHalting.length_header,
        BoundedHalting.length_lenWord, List.length_ofFn]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hfail : (L.ens.dist N).toOuterMeasure {w | H (w, k_conf) = none} ≤
      ((k_conf + 1 : ℕ) : ℝ≥0∞)⁻¹ := hH.failure_le N k_conf
  have hmono : (L.ens.dist N).toOuterMeasure (↑(S.image f) : Set (List Bool)) ≤
      (L.ens.dist N).toOuterMeasure {w | H (w, k_conf) = none} :=
    (L.ens.dist N).toOuterMeasure.mono hsub
  rw [hsum_eq] at hmono
  have hcard_enn : (S.card : ℝ≥0∞) * (2 ^ (B + m) : ℝ≥0∞)⁻¹ ≤ ((k_conf + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    hmono.trans hfail
  have hB_le : 2 ^ B ≤ 64 * (m + 1) ^ 4 := by
    have hθ_pow : 2 ^ θ.size ≤ 2 * (m + 1) := by
      have := Nat.two_pow_size_le θ
      omega
    have hm_pow : 2 ^ m.size ≤ 2 * (m + 1) := by
      have := Nat.two_pow_size_le m
      omega
    have hB_eq : 2 ^ B = 4 * (2 ^ θ.size) ^ 2 * (2 ^ m.size) ^ 2 := by
      dsimp only [B]
      ring
    rw [hB_eq]
    calc 4 * (2 ^ θ.size) ^ 2 * (2 ^ m.size) ^ 2
        ≤ 4 * (2 * (m + 1)) ^ 2 * (2 * (m + 1)) ^ 2 := by gcongr
      _ = 64 * (m + 1) ^ 4 := by ring
  have hdens_enn : (S.card : ℝ≥0∞) / (2 ^ m : ℝ≥0∞) ≤ (c_inv : ℝ≥0∞)⁻¹ := by
    have h2Bm : (2 ^ (B + m) : ℝ≥0∞)⁻¹ = (2 ^ B : ℝ≥0∞)⁻¹ * (2 ^ m : ℝ≥0∞)⁻¹ := by
      rw [pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
    rw [h2Bm, ← mul_assoc, mul_comm (S.card : ℝ≥0∞) (2 ^ B : ℝ≥0∞)⁻¹] at hcard_enn
    have hmul := mul_le_mul_right hcard_enn (2 ^ B : ℝ≥0∞)
    have h2B_ne0 : (2 ^ B : ℝ≥0∞) ≠ 0 := by positivity
    have h2B_ntop : (2 ^ B : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hrw :
        (2 ^ B : ℝ≥0∞) * ((2 ^ B : ℝ≥0∞)⁻¹ * (S.card : ℝ≥0∞) * (2 ^ m : ℝ≥0∞)⁻¹) =
          ((2 ^ B : ℝ≥0∞) * (2 ^ B : ℝ≥0∞)⁻¹) * ((S.card : ℝ≥0∞) * (2 ^ m : ℝ≥0∞)⁻¹) := by
      ring
    rw [hrw, ENNReal.mul_inv_cancel h2B_ne0 h2B_ntop, one_mul] at hmul
    rw [ENNReal.div_eq_inv_mul, mul_comm]
    refine hmul.trans ?_
    have hc_ne0 : (c_inv : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_ne0 : ((k_conf + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hprod_le : c_inv * 2 ^ B ≤ k_conf + 1 :=
      (Nat.mul_le_mul_left c_inv hB_le).trans (by simpa only [mul_assoc] using hk)
    calc (2 ^ B : ℝ≥0∞) * ((k_conf + 1 : ℕ) : ℝ≥0∞)⁻¹
        = ((c_inv : ℝ≥0∞) * (c_inv : ℝ≥0∞)⁻¹) *
            ((2 ^ B : ℝ≥0∞) * ((k_conf + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel hc_ne0 (ENNReal.natCast_ne_top c_inv), one_mul]
      _ = ((c_inv : ℝ≥0∞) * (2 ^ B : ℝ≥0∞)) *
            ((c_inv : ℝ≥0∞)⁻¹ * ((k_conf + 1 : ℕ) : ℝ≥0∞)⁻¹) := by ring
      _ ≤ ((k_conf + 1 : ℕ) : ℝ≥0∞) *
            ((c_inv : ℝ≥0∞)⁻¹ * ((k_conf + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          gcongr
          exact_mod_cast hprod_le
      _ = (c_inv : ℝ≥0∞)⁻¹ * (((k_conf + 1 : ℕ) : ℝ≥0∞) * ((k_conf + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
          ring
      _ = (c_inv : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hk_ne0 (ENNReal.natCast_ne_top (k_conf + 1)), mul_one]
  have hdens_eq : (Finset.dens S : ℝ) = ((S.card : ℝ) / (2 ^ m : ℝ)) := by
    rw [Finset.dens_eq_card_div_card]
    simp [NNRat.cast_div]
  have hcard_real : (S.card : ℝ) / (2 ^ m : ℝ) ≤ (c_inv : ℝ)⁻¹ := by
    have hc_ne0 : (c_inv : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hto := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hc_ne0) hdens_enn
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.toReal_inv] using hto
  simpa only [S, Finset.mem_univ, true_and, hdens_eq] using hcard_real

private theorem slice_isErrorless_of_iff {P : Set (List Bool)} {Q : List Bool → Prop}
    {H : List Bool × ℕ → Option Bool}
    (hH : (⟨P, BoundedHalting.uniformBH⟩ : DistProblem).IsErrorlessScheme H)
    {θ m t k_conf : ℕ}
    (hiff : ∀ y : Fin m → Bool, encode θ (List.ofFn y) t ∈ P ↔ Q (List.ofFn y)) :
    (∀ y : Fin m → Bool,
      H (encode θ (List.ofFn y) t, k_conf) = some true → Q (List.ofFn y)) ∧
    (∀ y : Fin m → Bool,
      Q (List.ofFn y) → H (encode θ (List.ofFn y) t, k_conf) ≠ some false) :=
  ⟨fun y hy => (hiff y).mp
      ((hH.correct _ _ k_conf true (encode_mem_support θ (List.ofFn y) t) hy).mp rfl),
    fun y hy hfalse => Bool.false_ne_true
      ((hH.correct _ _ k_conf false (encode_mem_support θ (List.ofFn y) t) hfalse).mpr
        ((hiff y).mpr hy))⟩

/-- Soundness of an errorless `paddedMINKTProblem` scheme on any `(θ, m, t)` slice (`θ ≤ m`). -/
theorem slice_isErrorless_minkt {H : List Bool × ℕ → Option Bool}
    (hH : paddedMINKTProblem.IsErrorlessScheme H) {θ m t k_conf : ℕ} (hθ : θ ≤ m) :
    (∀ y : Fin m → Bool,
      H (encode θ (List.ofFn y) t, k_conf) = some true → timeBoundedAt t (List.ofFn y) ≤ θ) ∧
    (∀ y : Fin m → Bool,
      timeBoundedAt t (List.ofFn y) ≤ θ → H (encode θ (List.ofFn y) t, k_conf) ≠ some false) :=
  slice_isErrorless_of_iff (Q := fun s => timeBoundedAt t s ≤ θ) hH
    (encode_ofFn_mem_paddedMINKT_iff (t := t) hθ)

/-- Soundness of an errorless `paddedMKtPProblem` scheme on any `(θ, m, t)` slice (`θ ≤ m`). -/
theorem slice_isErrorless_mktp {H : List Bool × ℕ → Option Bool}
    (hH : paddedMKtPProblem.IsErrorlessScheme H) {θ m t k_conf : ℕ} (hθ : θ ≤ m) :
    (∀ y : Fin m → Bool,
      H (encode θ (List.ofFn y) t, k_conf) = some true → levinKt (List.ofFn y) ≤ θ) ∧
    (∀ y : Fin m → Bool,
      levinKt (List.ofFn y) ≤ θ → H (encode θ (List.ofFn y) t, k_conf) ≠ some false) :=
  slice_isErrorless_of_iff (Q := fun s => levinKt s ≤ θ) hH
    (encode_ofFn_mem_paddedMKtP_iff (t := t) hθ)

end PaddedKt

/-! ### Prefix-hardcoding machine (`prependTM`) and `universalTM` distinguisher extraction -/

private def prependTM (param : List Bool) : MultiTapeTM 0 Bool (Fin (param.length + 1)) :=
  ofTr ⟨0, Nat.zero_lt_succ _⟩ fun i inp _ =>
    if hi : i.val < param.length then
      ⟨0, Fin.elim0, some param[i.val], some ⟨i.val + 1, by omega⟩⟩
    else
      match inp with
      | some b => ⟨.pos, Fin.elim0, some b, some i⟩
      | none => ⟨0, Fin.elim0, none, none⟩

private lemma prependTM_runFrom_prefix (param w : List Bool) {j : ℕ} (hj : j ≤ param.length) :
    (prependTM param).runFrom ((prependTM param).initCfg w) j =
      { state := some ⟨j, by omega⟩,
        inputPos := 1,
        workTapes := fun _ _ => none,
        workTapePos := fun _ => 0,
        output := param.take j } := by
  simp only [runFrom]
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply, MultiTapeNTM.initCfg, List.take_zero]
    ext <;> simp [prependTM]
  | succ j ih =>
    have hj' : j ≤ param.length := by omega
    rw [Function.iterate_succ_apply', ih hj']
    rw [step_of_state (q := ⟨j, by omega⟩) rfl]
    refine Cfg.ext ?_ ?_ (Subsingleton.elim _ _) (Subsingleton.elim _ _) ?_
    · simp [prependTM, tr_ofTr, show j < param.length by omega]
    · simp only [prependTM, tr_ofTr, Action.apply_inputPos, show j < param.length by omega,
        ↓reduceDIte, moveInputPos]
      rfl
    · simp only [prependTM, tr_ofTr, Action.apply_output, show j < param.length by omega,
        ↓reduceDIte, Option.toList_some]
      exact (List.take_succ_eq_append_getElem (by omega : j < param.length)).symm

private lemma prependTM_runFrom_copy (param w : List Bool) {j : ℕ} (hj : j ≤ w.length) :
    (prependTM param).runFrom ((prependTM param).initCfg w) (param.length + j) =
      { state := some ⟨param.length, Nat.lt_succ_self _⟩,
        inputPos := ⟨1 + j, by omega⟩,
        workTapes := fun _ _ => none,
        workTapePos := fun _ => 0,
        output := param ++ w.take j } := by
  induction j with
  | zero =>
    change (prependTM param).runFrom ((prependTM param).initCfg w) param.length = _
    rw [prependTM_runFrom_prefix param w le_rfl]
    refine Cfg.ext rfl (Fin.ext (by simp [Nat.mod_eq_of_lt]))
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (by simp)
  | succ j ih =>
    have hj' : j ≤ w.length := by omega
    let cfg : Cfg 0 Bool (Fin (param.length + 1)) w :=
      { state := some ⟨param.length, Nat.lt_succ_self _⟩,
        inputPos := ⟨1 + j, by omega⟩,
        workTapes := fun _ _ => none,
        workTapePos := fun _ => 0,
        output := param ++ w.take j }
    have ih' : (prependTM param).runFrom ((prependTM param).initCfg w) (param.length + j) =
        cfg := ih hj'
    rw [← Nat.add_assoc, runFrom, Function.iterate_succ_apply', ← runFrom, ih']
    rw [step_of_state (q := ⟨param.length, Nat.lt_succ_self _⟩) rfl]
    have hpos : cfg.inputSymbol = some w[j] := by
      dsimp only [cfg]
      exact inputSymbolInner j rfl (by omega)
    have hmove : moveInputPos (⟨1 + j, by omega⟩ : Fin (w.length + 2)) SignType.pos =
        ⟨1 + (j + 1), by omega⟩ :=
      moveInputPos_pos_of_ne_right ⟨1 + j, by omega⟩ (by simp; omega)
    refine Cfg.ext ?_ ?_ (Subsingleton.elim _ _) (Subsingleton.elim _ _) ?_
    · simp only [Action.apply_state, prependTM, tr_ofTr, lt_irrefl, ↓reduceDIte, hpos]
    · simp only [Action.apply_inputPos, prependTM, tr_ofTr, lt_irrefl, ↓reduceDIte, hpos]
      exact hmove
    · simp only [Action.apply_output, prependTM, tr_ofTr, lt_irrefl, ↓reduceDIte, hpos,
        Option.toList_some, cfg]
      rw [List.append_assoc]
      exact congrArg (param ++ ·)
        (List.take_succ_eq_append_getElem (by omega : j < w.length)).symm

private theorem prependTM_computesInTimeAndSpace (param w : List Bool) :
    (prependTM param).ComputesInTimeAndSpace w (param ++ w) (param.length + w.length + 1) 0 := by
  have hcopy := prependTM_runFrom_copy param w le_rfl
  have hhalt : ((prependTM param).runFrom ((prependTM param).initCfg w)
      (param.length + w.length + 1)).state = none ∧
      ((prependTM param).runFrom ((prependTM param).initCfg w)
        (param.length + w.length + 1)).output = param ++ w := by
    let cfg : Cfg 0 Bool (Fin (param.length + 1)) w :=
      { state := some ⟨param.length, Nat.lt_succ_self _⟩,
        inputPos := ⟨1 + w.length, by omega⟩,
        workTapes := fun _ _ => none,
        workTapePos := fun _ => 0,
        output := param ++ w.take w.length }
    have hcopy' : (prependTM param).runFrom ((prependTM param).initCfg w)
        (param.length + w.length) = cfg := hcopy
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, hcopy']
    rw [step_of_state (q := ⟨param.length, Nat.lt_succ_self _⟩) rfl]
    have hnone : cfg.inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (.inr (by dsimp only [cfg]; omega))
    simp only [prependTM, tr_ofTr, lt_irrefl, ↓reduceDIte]
    rw [hnone]
    refine ⟨rfl, ?_⟩
    simp [cfg]
  refine ⟨⟨param.length + w.length + 1, hhalt.1, hhalt.2⟩,
    runsInTime_of_halted hhalt.1, Turing.MultiTapeNTM.runsInSpace_zero_tapes _ _ _⟩

private lemma card_comp_prepend (n Q₂ : ℕ) :
    Fintype.card (((Fin (n + 1) ⊕ RewindState) ⊕ RewindWorkState) ⊕
      (MarkWorkState ⊕ Fin Q₂ ⊕ MarkWorkState) ⊕ Unit ⊕ RewindWorkState) = n + Q₂ + 12 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  have h1 : Fintype.card RewindState = 2 := by decide
  have h2 : Fintype.card RewindWorkState = 2 := by decide
  have h3 : Fintype.card MarkWorkState = 2 := by decide
  omega

private lemma descSizeBound_quadratic (k c : ℕ) (n : ℕ) :
    descSizeBound k (n + c) ≤
      (2 * k + 2 * (c + 1) + 2 + (c + 1) * 3 * 3 ^ k * (10 * (c + 1) + 88 * k + 45)) *
        (n + 1) ^ 2 := by
  set Q := n + c
  have hQ : Q ≤ (c + 1) * (n + 1) := by
    dsimp only [Q]
    nlinarith
  have h1 : 2 * k + 2 * Q + 2 ≤ (2 * k + 2 * (c + 1) + 2) * (n + 1) ^ 2 := by
    have hn1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
    have hn2 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
    nlinarith
  have h2 : (Q * 3 * 3 ^ k) * (10 * Q + 88 * k + 45) ≤
      ((c + 1) * 3 * 3 ^ k * (10 * (c + 1) + 88 * k + 45)) * (n + 1) ^ 2 := by
    have hleft : Q * 3 * 3 ^ k ≤ ((c + 1) * 3 * 3 ^ k) * (n + 1) := by
      calc Q * 3 * 3 ^ k ≤ ((c + 1) * (n + 1)) * 3 * 3 ^ k := by gcongr
        _ = ((c + 1) * 3 * 3 ^ k) * (n + 1) := by ring
    have hright : 10 * Q + 88 * k + 45 ≤ (10 * (c + 1) + 88 * k + 45) * (n + 1) := by
      have hn : 1 ≤ n + 1 := Nat.succ_pos n
      nlinarith
    calc (Q * 3 * 3 ^ k) * (10 * Q + 88 * k + 45)
        ≤ (((c + 1) * 3 * 3 ^ k) * (n + 1)) * ((10 * (c + 1) + 88 * k + 45) * (n + 1)) :=
          Nat.mul_le_mul hleft hright
      _ = ((c + 1) * 3 * 3 ^ k * (10 * (c + 1) + 88 * k + 45)) * (n + 1) ^ 2 := by ring
  unfold descSizeBound
  nlinarith

/-- **Uniform `universalTM` distinguisher extraction from a polytime partial heuristic `H`:**
given any polynomial-time evaluator `H : List Bool × ℕ → Option Bool` and unary polynomial padding
bound `padBound : ℕ → ℕ`, there exist uniform constants `C_prog, C_time, D_time ≥ 1` such that
for any `(θ, padExp, m)` with `padExp ≤ padBound m`, hardcoding `(θ, padExp)` produces a
`universalTM` program `prog` of size `≤ C_prog * (θ.size + padExp.size + 1) ^ 2` and clock
`T ≤ C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time` deciding
`!decide (H (PaddedKt.encode θ y (2 ^ padExp), 256 * (m + 1) ^ 4) = some false)` on every
`m`-bit input `y`. -/
theorem exists_padded_distinguisher_of_polyTime
    {H : List Bool × ℕ → Option Bool}
    (hH : ComputableInPolyTime H (encProd encBits encUnary) (encOption encBool))
    {padBound : ℕ → ℕ} (hpad : ComputableInPolyTime padBound encUnary encUnary) :
    ∃ (C_prog C_time D_time : ℕ), 1 ≤ C_prog ∧ 1 ≤ C_time ∧ 1 ≤ D_time ∧
      ∀ {θ padExp m : ℕ}, padExp ≤ padBound m →
        ∃ (prog : List Bool) (T : ℕ),
          prog.length ≤ C_prog * (θ.size + padExp.size + 1) ^ 2 ∧
          T ≤ C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time ∧
          ∀ y : Fin m → Bool,
            [!decide (H (PaddedKt.encode θ (List.ofFn y) (2 ^ padExp),
              256 * (m + 1) ^ 4) = some false)] ∈
              universalTMRunFor (delimit prog ++ List.ofFn y) T := by
  let encIn : ((List Bool × ℕ) × List Bool) ↪ List Bool :=
    encProd (encProd encBits encNat) encBits
  let evalSlice (q : (List Bool × ℕ) × List Bool) (N : ℕ) : Bool :=
    !decide (H (BoundedHalting.encode q.1.1 q.2 N, 256 * (q.2.length + 1) ^ 4) = some false)
  have hf :
      ComputableInPolyTime (fun qn : ((List Bool × ℕ) × List Bool) × ℕ => evalSlice qn.1 qn.2)
        (encProd encIn encUnary) encBool := by
    have hq := ComputableInPolyTime.fst encIn encUnary
    have hN := ComputableInPolyTime.snd encIn encUnary
    have hp1 := (ComputableInPolyTime.fst (encProd encBits encNat) encBits).comp hq
    have hy := (ComputableInPolyTime.snd (encProd encBits encNat) encBits).comp hq
    have hc := (ComputableInPolyTime.fst encBits encNat).comp hp1
    have hlen_y := ComputableInPolyTime.length_bits.comp hy
    have henc : ComputableInPolyTime (fun qn : ((List Bool × ℕ) × List Bool) × ℕ =>
        BoundedHalting.encode qn.1.1.1 qn.1.2 qn.2) (encProd encIn encUnary) encBits :=
      BoundedHalting.encode_polyTime hc hy hN
    have hkconf : ComputableInPolyTime (fun qn : ((List Bool × ℕ) × List Bool) × ℕ =>
        256 * (qn.1.2.length + 1) ^ 4) (encProd encIn encUnary) encUnary := by
      have h1 : ComputableInPolyTime (fun l : ℕ => 256 * (l + 1) ^ 4) encUnary encUnary :=
        (ComputableInPolyTime.const 256).unary_mul'
          ((ComputableInPolyTime.unary_pow 4).comp
            ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add'
              (ComputableInPolyTime.const 1)))
      exact h1.comp hlen_y
    have heval := hH.comp (henc.prod hkconf)
    exact ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' heval (ComputableInPolyTime.const (some false)))
  have hν : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × List Bool => min (padBound q.2.length) q.1.2) encIn encUnary := by
    have hpadExp := (ComputableInPolyTime.snd encBits encNat).comp
      (ComputableInPolyTime.fst (encProd encBits encNat) encBits)
    have hB := hpad.comp (ComputableInPolyTime.length_bits.comp
      (ComputableInPolyTime.snd (encProd encBits encNat) encBits))
    exact ComputableInPolyTime.binary_min_unary' hB hpadExp
  obtain ⟨C_H, D_H, hO⟩ := ComputableInPolyTime.exists_computableInO_pad hf hν
  obtain ⟨c_nf, ⟨k₂, S₂, hfin₂, tm₂, htm₂⟩, _⟩ := Internal.NormalForm.inO hO
  let _ : Fintype S₂ := Fintype.ofFinite S₂
  let Q₂ := Fintype.card S₂
  let D_time := max D_H 1
  let C_prog_raw :=
    2 * (k₂ + 2) + 2 * (Q₂ + 12 + 1) + 2 +
      (Q₂ + 12 + 1) * 3 * 3 ^ (k₂ + 2) * (10 * (Q₂ + 12 + 1) + 88 * (k₂ + 2) + 45)
  let C_prog := max (C_prog_raw * 64) 1
  let C_raw := c_nf * C_H + c_nf + 30
  let C_time := max (C_raw * 10 ^ D_time) 1
  refine ⟨C_prog, C_time, D_time, le_max_right _ _, le_max_right _ _, le_max_right _ _, ?_⟩
  intro θ padExp m hpadExp
  let param := delimit (encProd encBits encNat (BoundedHalting.lenWord θ, padExp))
  have hparam_len : param.length ≤ 4 * (θ.size + padExp.size + 1) := by
    simp only [param, length_delimit, length_encProd, encBits_apply, BoundedHalting.length_lenWord,
      encNat_apply, Nat.size_eq_bits_len]
    omega
  let tm₁ := (prependTM param).seq (rewindInput Bool)
  let tm_prog := tm₂.comp tm₁ false
  let S_comp := ((Fin (param.length + 1) ⊕ RewindState) ⊕ RewindWorkState) ⊕
    (MarkWorkState ⊕ S₂ ⊕ MarkWorkState) ⊕ Unit ⊕ RewindWorkState
  let eS_prog : S_comp ↪ ℕ :=
    (Fintype.equivFin S_comp).toEmbedding.trans Fin.valEmbedding
  let prog := eDesc (desc eS_prog eBit tm_prog)
  have hcard : Fintype.card S_comp = param.length + Q₂ + 12 := by
    have heq : S_comp ≃ (((Fin (param.length + 1) ⊕ RewindState) ⊕ RewindWorkState) ⊕
        (MarkWorkState ⊕ Fin Q₂ ⊕ MarkWorkState) ⊕ Unit ⊕ RewindWorkState) :=
      Equiv.sumCongr (Equiv.refl _)
        (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _)
          (Equiv.sumCongr (Fintype.equivFin S₂) (Equiv.refl _))) (Equiv.refl _))
    rw [Fintype.card_congr heq, card_comp_prepend]
  have heS_lt : ∀ q, eS_prog q < param.length + Q₂ + 12 := fun q =>
    hcard ▸ (Fintype.equivFin S_comp q).isLt
  have hprog_len : prog.length ≤ C_prog * (θ.size + padExp.size + 1) ^ 2 := by
    have hdesc : prog.length ≤ descSizeBound (k₂ + 2) (param.length + (Q₂ + 12)) := by
      have he := descLen_desc_le eS_prog heS_lt tm_prog
      rwa [Nat.add_assoc param.length Q₂ 12] at he
    have hquad : descSizeBound (k₂ + 2) (param.length + (Q₂ + 12)) ≤
        C_prog_raw * (param.length + 1) ^ 2 :=
      descSizeBound_quadratic (k₂ + 2) (Q₂ + 12) param.length
    have hparam1 : param.length + 1 ≤ 8 * (θ.size + padExp.size + 1) := by omega
    have hsq : (param.length + 1) ^ 2 ≤ 64 * (θ.size + padExp.size + 1) ^ 2 := by
      calc (param.length + 1) ^ 2 ≤ (8 * (θ.size + padExp.size + 1)) ^ 2 := by gcongr
        _ = 64 * (θ.size + padExp.size + 1) ^ 2 := by ring
    refine (hdesc.trans hquad).trans ?_
    refine (Nat.mul_le_mul_left C_prog_raw hsq).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (le_max_left _ _)
  let L_in := 2 * (2 * θ.size + 1 + padExp.size) + 1 + m
  have hL_in_le : L_in + 1 ≤ 10 * (m + θ.size + padExp.size + 1) := by
    dsimp only [L_in]; omega
  let T_body := c_nf * (C_H * 2 ^ (D_H * padExp) * (L_in + 1) ^ D_H + 1)
  let T_prog := (2 * (param.length + m + 1) + 2) + T_body + 4 * (param.length + m) + 9
  have hT_le :
      T_prog ≤ C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time := by
    let X := m + θ.size + padExp.size + 1
    have hX1 : 1 ≤ X := by omega
    have h2p : 1 ≤ 2 ^ padExp := Nat.one_le_two_pow
    have hpow_pad : 2 ^ (D_H * padExp) ≤ (2 ^ padExp) ^ D_time := by
      rw [Nat.mul_comm D_H padExp, pow_mul]
      exact Nat.pow_le_pow_right h2p (le_max_left _ _)
    have hpow_L : (L_in + 1) ^ D_H ≤ (10 * X) ^ D_time :=
      (Nat.pow_le_pow_left hL_in_le D_H).trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have hP1 : 1 ≤ (2 ^ padExp) ^ D_time * (10 * X) ^ D_time :=
      Nat.mul_pos (Nat.pow_pos h2p) (Nat.pow_pos (by omega))
    have hX_le : 10 * X ≤ (2 ^ padExp) ^ D_time * (10 * X) ^ D_time := by
      calc 10 * X ≤ 1 * (10 * X) ^ D_time := by simpa using Nat.le_self_pow (by omega) (10 * X)
        _ ≤ (2 ^ padExp) ^ D_time * (10 * X) ^ D_time := Nat.mul_le_mul_right _ (Nat.pow_pos h2p)
    have hTbody_le :
        T_body ≤ (c_nf * C_H + c_nf) * ((2 ^ padExp) ^ D_time * (10 * X) ^ D_time) := by
      dsimp only [T_body]
      have h1 : C_H * 2 ^ (D_H * padExp) * (L_in + 1) ^ D_H + 1 ≤
          C_H * ((2 ^ padExp) ^ D_time * (10 * X) ^ D_time) +
            ((2 ^ padExp) ^ D_time * (10 * X) ^ D_time) := by
        rw [mul_assoc C_H]
        exact Nat.add_le_add (Nat.mul_le_mul_left C_H (Nat.mul_le_mul hpow_pad hpow_L)) hP1
      calc c_nf * (C_H * 2 ^ (D_H * padExp) * (L_in + 1) ^ D_H + 1)
          ≤ c_nf * (C_H * ((2 ^ padExp) ^ D_time * (10 * X) ^ D_time) +
              ((2 ^ padExp) ^ D_time * (10 * X) ^ D_time)) := Nat.mul_le_mul_left _ h1
        _ = (c_nf * C_H + c_nf) * ((2 ^ padExp) ^ D_time * (10 * X) ^ D_time) := by ring
    have hlin_le : (2 * (param.length + m + 1) + 2) + 4 * (param.length + m) + 9 ≤
        30 * ((2 ^ padExp) ^ D_time * (10 * X) ^ D_time) := by
      have h6 : 2 * (param.length + m + 1) + 2 + 4 * (param.length + m) + 9 ≤ 30 * (10 * X) := by
        have := hparam_len
        dsimp only [X]
        omega
      exact h6.trans (Nat.mul_le_mul_left 30 hX_le)
    calc T_prog ≤ C_raw * ((2 ^ padExp) ^ D_time * (10 * X) ^ D_time) := by
          dsimp only [T_prog, C_raw]; nlinarith
      _ = C_raw * 10 ^ D_time * (2 ^ padExp) ^ D_time * X ^ D_time := by
          rw [Nat.mul_pow]; ring
      _ ≤ C_time * (2 ^ padExp) ^ D_time * X ^ D_time := by gcongr; exact le_max_left _ _
  refine ⟨prog, T_prog, hprog_len, hT_le, fun y => ?_⟩
  have hy_len : (List.ofFn y).length = m := List.length_ofFn
  let a : (List Bool × ℕ) × List Bool := ((BoundedHalting.lenWord θ, padExp), List.ofFn y)
  have ha_len : (encIn a).length = L_in := by
    simp only [encIn, a, L_in, length_encProd, encBits_apply, BoundedHalting.length_lenWord,
      encNat_apply, Nat.size_eq_bits_len, hy_len]
  have hν_eq : min (padBound a.2.length) a.1.2 = padExp :=
    min_eq_right (hy_len.symm ▸ hpadExp)
  have htm₁ : tm₁.ComputesTidilyInTimeAndSpace (List.ofFn y) (encIn a)
      (2 * (param.length + m + 1) + 2) 0 := by
    have hraw :=
      (prependTM_computesInTimeAndSpace param (List.ofFn y)).computesTidily_seq_rewindInput
    simpa only [hy_len, show param ++ List.ofFn y = encIn a from rfl] using hraw
  have htm₂' : tm₂.ComputesTidilyInTimeAndSpace (encIn a)
      [evalSlice a (2 ^ padExp)] T_body
      (c_nf * (C_H * 2 ^ (D_H * padExp) * (L_in + 1) ^ D_H + 1)) := by
    have hrun := htm₂ a
    dsimp only at hrun
    rwa [hν_eq, ha_len] at hrun
  have hcomp := (htm₁.comp htm₂' false).mono (t' := T_prog)
    (by
      have henc_len : (encIn a).length = param.length + m := by
        change (param ++ List.ofFn y).length = param.length + m
        rw [List.length_append, hy_len]
      dsimp only [T_prog, T_body]
      omega)
    le_rfl
  have hcomp' := hcomp.computesInTimeAndSpace
  have hmem : [evalSlice a (2 ^ padExp)] ∈ tm_prog.runFor (List.ofFn y) T_prog :=
    mem_ofMultiTapeTM_runFor_iff.mpr ⟨hcomp'.2.1, hcomp'.1⟩
  have hrun_eq := universalTMRunFor_delimit_eDesc_append eS_prog tm_prog (List.ofFn y) T_prog
  have heval_eq : evalSlice a (2 ^ padExp) =
      !decide (H (PaddedKt.encode θ (List.ofFn y) (2 ^ padExp), 256 * (m + 1) ^ 4) =
        some false) := by
    dsimp only [evalSlice, a, PaddedKt.encode]
    exact congrArg (fun k => !decide
      (H (BoundedHalting.encode (BoundedHalting.lenWord θ) (List.ofFn y) (2 ^ padExp),
        256 * (k + 1) ^ 4) = some false)) hy_len
  rw [← hrun_eq, heval_eq] at hmem
  exact hmem

/-! ### Padding, prefix-take, and bounded-search helpers -/

private theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr Nat.lt_two_pow_self.le

private theorem clog_two_succ_le (t : ℕ) : Nat.clog 2 (t + 1) ≤ Nat.clog 2 t + 1 := by
  have hle : t + 1 ≤ 2 ^ (Nat.clog 2 t + 1) := by
    rw [pow_succ']
    have := Nat.le_pow_clog Nat.one_lt_two t
    have := Nat.one_le_two_pow (n := Nat.clog 2 t)
    omega
  exact (Nat.clog_mono_right 2 hle).trans_eq (Nat.clog_pow _ _ Nat.one_lt_two)

private theorem mul_pow_le_two_pow_clog (C D M L : ℕ) :
    C * (2 ^ M) ^ D * L ^ D ≤ 2 ^ (Nat.clog 2 C + D * M + D * Nat.clog 2 L) := by
  rw [pow_add, pow_add, mul_comm D M, mul_comm D (Nat.clog 2 L), pow_mul, pow_mul]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two C))
    (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two L) D)

private theorem exists_timeBoundedAt_sim_pad_le {α β : Type} (encTail : α ↪ List Bool)
    {getProg : α → List Bool} (hprog : ComputableInPolyTime getProg encTail encBits)
    (getExtra : α → β) (combine : ℕ → List Bool → β → List Bool)
    (hcomb : ComputableInPolyTime
      (fun q : ℕ × List Bool × α => combine q.fst q.snd.fst (getExtra q.snd.snd))
      (encProd encUnary (encProd encBits encTail)) encBits) :
    ∃ (C D c_sim : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      ∀ {y : List Bool} {m t_y B L_tail : ℕ} (extra : β) (mkTail : List Bool → α),
        timeBoundedAt t_y y ≤ B →
        (∀ p : List Bool, p.length ≤ B →
          getProg (mkTail p) = p ∧ getExtra (mkTail p) = extra ∧
            (encTail (mkTail p)).length ≤ L_tail) →
        let k_t := Nat.clog 2 (t_y + 1)
        let T_out := C * (2 ^ max m.size k_t) ^ D * (2 * m.size + 2 * k_t + L_tail + 3) ^ D
        timeBoundedAt T_out (combine m y extra) ≤ (2 * m.size + 2 * k_t + L_tail + c_sim : ℕ) := by
  let encArg : (ℕ × ℕ × α) ↪ List Bool := encProd encNat (encProd encUnary encTail)
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hf : ComputableInPolyTime
      (fun q : (ℕ × ℕ × α) × ℕ =>
        combine (BitString.boundedBinaryValue q.snd q.fst.fst.bits.reverse)
          ((universalTMRunFor (getProg q.fst.snd.snd) q.snd).getD [])
          (getExtra q.fst.snd.snd))
      (encProd encArg encUnary) encBits := by
    have h1 := ComputableInPolyTime.fst encArg encUnary
    have hN := ComputableInPolyTime.snd encArg encUnary
    have hm_bin := (ComputableInPolyTime.fst encNat (encProd encUnary encTail)).comp h1
    have htail := (ComputableInPolyTime.snd encUnary encTail).comp
      ((ComputableInPolyTime.snd encNat (encProd encUnary encTail)).comp h1)
    have hm := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hN
      (ComputableInPolyTime.bitsReverse.comp (hbits.comp hm_bin))
    have hy := ComputableInPolyTime.optionGetDWithInput
      (computableInPolyTime_universalTMRunFor.comp ((hprog.comp htail).prod hN))
      (ComputableInPolyTime.const ([] : List Bool))
    exact hcomb.comp (hm.prod (hy.prod htail))
  have hν : ComputableInPolyTime (fun a : ℕ × ℕ × α => max a.fst.bits.length a.snd.fst)
      encArg encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.length_bits.comp
        (hbits.comp (ComputableInPolyTime.fst encNat (encProd encUnary encTail)))).prod
        ((ComputableInPolyTime.fst encUnary encTail).comp
          (ComputableInPolyTime.snd encNat (encProd encUnary encTail))))
  obtain ⟨C, D, c_sim, hC, hD, hpad⟩ := exists_timeBoundedAt_le_of_computableInO_pad hf hν
  refine ⟨C, D, c_sim + 2, hC, hD, fun {y m t_y B L_tail} extra mkTail htb hmk => ?_⟩
  dsimp only
  obtain ⟨p, hplen, hp⟩ := timeBoundedAt_le_natCast_iff.mp htb
  obtain ⟨hp_eq, hex_eq, htail_len⟩ := hmk p hplen
  let k_t := Nat.clog 2 (t_y + 1)
  have hm_val : BitString.boundedBinaryValue (2 ^ max m.bits.length k_t) m.bits.reverse = m :=
    boundedBinaryValue_two_pow_bits_reverse (le_max_left _ _)
  have ht_le : t_y ≤ 2 ^ max m.bits.length k_t :=
    (le_trans (Nat.le_succ t_y) (Nat.le_pow_clog Nat.one_lt_two _)).trans
      (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hrun_eq : universalTMRunFor p (2 ^ max m.bits.length k_t) = some y :=
    universalTMRunFor_mono p ht_le (by simpa [universalTM_runFor] using hp)
  let a : ℕ × ℕ × α := (m, k_t, mkTail p)
  have ha_len : (encArg a).length ≤ 2 * m.size + 2 * k_t + L_tail + 2 := by
    simp only [encArg, a, length_encProd, encNat_apply, Nat.size_eq_bits_len, encUnary_apply,
      List.length_replicate]
    omega
  have heval : combine
      (BitString.boundedBinaryValue (2 ^ max a.fst.bits.length a.snd.fst) a.fst.bits.reverse)
      ((universalTMRunFor (getProg a.snd.snd) (2 ^ max a.fst.bits.length a.snd.fst)).getD [])
      (getExtra a.snd.snd) = combine m y extra := by
    dsimp only [a]; rw [hm_val, hp_eq, hrun_eq, Option.getD_some, hex_eq]
  have hT_le : C * (2 ^ max a.fst.bits.length a.snd.fst) ^ D * ((encArg a).length + 1) ^ D ≤
      C * (2 ^ max m.size k_t) ^ D * (2 * m.size + 2 * k_t + L_tail + 3) ^ D := by
    have hlen1 : (encArg a).length + 1 ≤ 2 * m.size + 2 * k_t + L_tail + 3 := by omega
    dsimp only [a]; rw [Nat.size_eq_bits_len]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen1 D)
  have h1 := (timeBoundedAt_anti hT_le).trans (hpad a)
  rw [heval] at h1
  exact h1.trans (Nat.cast_le.mpr (by omega))

private theorem exists_timeBoundedAt_take_le :
    ∃ (C_take D_take c_take : ℕ), 1 ≤ C_take ∧ 1 ≤ D_take ∧
      ∀ {y : List Bool} {n t_y B : ℕ},
        timeBoundedAt t_y y ≤ B →
        let k_ty := Nat.clog 2 (t_y + 1)
        let t_take := C_take * (2 ^ max n.size k_ty) ^ D_take *
          (2 * n.size + 2 * k_ty + B + 4) ^ D_take
        timeBoundedAt t_take (y.take n) ≤ (2 * n.size + 2 * k_ty + B + c_take : ℕ) := by
  have hcomb : ComputableInPolyTime
      (fun q : ℕ × List Bool × List Bool => q.snd.fst.take q.fst)
      (encProd encUnary (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      ((ComputableInPolyTime.fst encBits encBits).comp
        (ComputableInPolyTime.snd encUnary (encProd encBits encBits)))
      (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  obtain ⟨C, D, c_sim, hC, hD, hsim⟩ := exists_timeBoundedAt_sim_pad_le encBits
    (ComputableInPolyTime.id' (encIn := encBits)) (fun _ => ()) (fun n y _ => y.take n) hcomb
  refine ⟨C, D, c_sim + 1, hC, hD, fun {y n t_y B} htb => ?_⟩
  have h := hsim (m := n) (L_tail := B + 1) () (fun p => p) htb fun p hp =>
    ⟨rfl, rfl, by simp only [encBits_apply]; omega⟩
  exact h.trans (Nat.cast_le.mpr (by omega))

private theorem exists_levinKt_take_le :
    ∃ (D_take c_take : ℕ), 1 ≤ D_take ∧
      ∀ {y : List Bool} {n B : ℕ},
        levinKt y ≤ B →
        levinKt (y.take n) ≤ ((D_take + 3) * B + (D_take + 2) * n.size +
          D_take * Nat.clog 2 (2 * n.size + 2 * B + 3) + c_take : ℕ) := by
  obtain ⟨C, D, c, _, hD, htake⟩ := exists_timeBoundedAt_take_le
  refine ⟨D, c + Nat.clog 2 C + 3 * D + 4, hD, fun {y n B} hlev => ?_⟩
  obtain ⟨p, t_y, _, hp_run, hopt⟩ := exists_length_add_clog_eq_levinKtNat y
  have hkt_nat : levinKtNat y ≤ B := levinKtNat_le_iff.mpr hlev
  have hpB : p.length + Nat.clog 2 t_y ≤ B := by omega
  have htb : timeBoundedAt t_y y ≤ B :=
    timeBoundedAt_le_natCast_iff.mpr ⟨p, le_trans (Nat.le_add_right _ _) hpB, hp_run⟩
  have hkB : Nat.clog 2 (t_y + 1) ≤ B + 1 := (clog_two_succ_le t_y).trans (by omega)
  let k_ty := Nat.clog 2 (t_y + 1)
  let t_take := C * (2 ^ max n.size k_ty) ^ D * (2 * n.size + 2 * k_ty + B + 4) ^ D
  have htb_take := htake (y := y) (n := n) (t_y := t_y) (B := B) htb
  have hlev_take : levinKt (y.take n) ≤ timeBoundedAt t_take (y.take n) + Nat.clog 2 t_take :=
    levinKt_le_timeBoundedAt_add t_take (y.take n)
  have hclog_take : Nat.clog 2 t_take ≤
      Nat.clog 2 C + D * max n.size k_ty + D * Nat.clog 2 (2 * n.size + 2 * k_ty + B + 4) :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
      (mul_pow_le_two_pow_clog C D (max n.size k_ty) (2 * n.size + 2 * k_ty + B + 4))
  have hclog_arg : Nat.clog 2 (2 * n.size + 2 * k_ty + B + 4) ≤
      Nat.clog 2 (2 * n.size + 2 * B + 3) + 2 := by
    have h1 : 2 * n.size + 2 * k_ty + B + 4 ≤ 2 ^ (Nat.clog 2 (2 * n.size + 2 * B + 3) + 2) := by
      rw [pow_add]
      have := Nat.le_pow_clog Nat.one_lt_two (2 * n.size + 2 * B + 3)
      omega
    exact (Nat.clog_mono_right 2 h1).trans_eq (Nat.clog_pow _ _ Nat.one_lt_two)
  have hsum_nat :
      (2 * n.size + 2 * k_ty + B + c) + Nat.clog 2 t_take ≤
        (D + 3) * B + (D + 2) * n.size + D * Nat.clog 2 (2 * n.size + 2 * B + 3) +
          (c + Nat.clog 2 C + 3 * D + 4) := by
    have hmax : max n.size k_ty ≤ n.size + B + 1 := max_le (by omega) (by omega)
    nlinarith
  have hle_enn : levinKt (y.take n) ≤ ((2 * n.size + 2 * k_ty + B + c : ℕ) : ℕ∞) +
      Nat.clog 2 t_take := hlev_take.trans (add_le_add htb_take le_rfl)
  rw [← Nat.cast_add] at hle_enn
  exact hle_enn.trans (Nat.cast_le.mpr hsum_nat)

/-- Deterministic bounded search for `MINKT` up to `2 ^ (i.size + 1) ≤ i.time`. -/
@[expose] def boundedSearchMINKT (i : MINKT.Instance) : Bool :=
  (List.range i.time).any fun j =>
    decide ((Cslib.Complexity.Ladner.word j).length ≤ i.size) &&
      decide (universalTMRunFor (Cslib.Complexity.Ladner.word j) i.time = some i.string)

theorem computableInPolyTime_boundedSearchMINKT :
    ComputableInPolyTime boundedSearchMINKT MINKT.enc encBool := by
  unfold boundedSearchMINKT
  simp only [← beq_eq_decide]
  fun_prop

theorem boundedSearchMINKT_eq_true_iff_of_two_pow_le {i : MINKT.Instance}
    (ht : 0 < i.time) (hs : i.size + 1 ≤ Nat.log 2 i.time) :
    boundedSearchMINKT i = true ↔ i ∈ MINKT := by
  have hpow : 2 ^ (i.size + 1) ≤ i.time :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two ht.ne').mp hs
  dsimp only [boundedSearchMINKT]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    MINKT.mem_iff_exists_program]
  refine ⟨fun ⟨j, _, hlen, hrun⟩ =>
      ⟨Cslib.Complexity.Ladner.word j, hlen, by simpa [universalTM_runFor] using hrun⟩,
    fun ⟨p, hplen, hp⟩ => ⟨Cslib.Complexity.Ladner.index p, ?_, ?_, ?_⟩⟩
  · have hidx := Cslib.Complexity.Ladner.index_add_two_le p
    have hp1 : 2 ^ (p.length + 1) ≤ 2 ^ (i.size + 1) :=
      Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hplen 1)
    omega
  · simpa [Cslib.Complexity.Ladner.word_index] using hplen
  · simpa [Cslib.Complexity.Ladner.word_index, universalTM_runFor] using hp

private theorem finite_listBool_lt (N₀ : ℕ) : {x : List Bool | x.length < N₀}.Finite := by
  have hsub : {x : List Bool | x.length < N₀} ⊆
      ↑((Finset.range N₀).biUnion fun k =>
        (Finset.univ : Finset (Fin k → Bool)).image List.ofFn) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨x.length, hx, BitString.ofList x.length x, BitString.ofFn_ofList rfl⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

private theorem computableInPolyTime_of_finite_exceptions {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {b : β} (hf : {a : α | f a ≠ b}.Finite) :
    ComputableInPolyTime f encIn encOut := by
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_exists_finite_ne ⟨b, hf⟩
  exact ⟨fun _ => c, fun _ => 0, by fun_prop, by fun_prop, hc⟩

private noncomputable def decSmallMINKT (N₀ : ℕ) (i : MINKT.Instance) : Bool :=
  if i.string.length < N₀ ∧ i.size < N₀ + copyOverhead ∧
      i.time < 2 ^ (N₀ + copyOverhead + 1) then
    @decide (i ∈ MINKT) (Classical.propDecidable _)
  else true

private theorem decSmallMINKT_polyTime (N₀ : ℕ) :
    ComputableInPolyTime (decSmallMINKT N₀) MINKT.enc encBool := by
  apply computableInPolyTime_of_finite_exceptions (b := true)
  have hbox : ({x : List Bool | x.length < N₀} ×ˢ
      (Set.Iio (N₀ + copyOverhead) ×ˢ Set.Iio (2 ^ (N₀ + copyOverhead + 1)))).Finite :=
    (finite_listBool_lt N₀).prod ((Set.finite_Iio _).prod (Set.finite_Iio _))
  let toTuple : MINKT.Instance → List Bool × ℕ × ℕ := fun i => (i.string, i.size, i.time)
  have hinj : Function.Injective toTuple := fun i j h => by
    cases i; cases j; simp only [toTuple, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl
  refine (hbox.preimage (fun _ _ _ _ h => hinj h)).subset fun i hi => ?_
  simp only [decSmallMINKT, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hi
  exact hi.1

private theorem decSmallMINKT_eq_decide {N₀ : ℕ} {i : MINKT.Instance}
    (hlen : i.string.length < N₀) (hs : i.size < i.string.length + copyOverhead)
    (hlog : ¬ (i.size + 1 ≤ Nat.log 2 i.time)) :
    decSmallMINKT N₀ i = @decide (i ∈ MINKT) (Classical.propDecidable _) := by
  have hlt_s : i.size < N₀ + copyOverhead := by omega
  have hlt_t : i.time < 2 ^ (N₀ + copyOverhead + 1) := by
    have hlt := Nat.lt_pow_succ_log_self Nat.one_lt_two i.time
    have hpow : 2 ^ (Nat.log 2 i.time + 1) ≤ 2 ^ (N₀ + copyOverhead + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    omega
  simp only [decSmallMINKT, hlen, hlt_s, hlt_t, and_self, ↓reduceIte]

private noncomputable def decSmallMKtP (N₀ : ℕ) (s₁ : ℕ → ℕ) (x : List Bool) : Bool :=
  if x.length < N₀ then @decide (levinKt x ≤ s₁ x.length) (Classical.propDecidable _)
  else true

private theorem decSmallMKtP_polyTime (N₀ : ℕ) (s₁ : ℕ → ℕ) :
    ComputableInPolyTime (decSmallMKtP N₀ s₁) encBits encBool := by
  apply computableInPolyTime_of_finite_exceptions (b := true)
  refine (finite_listBool_lt N₀).subset fun x hx => ?_
  simp only [decSmallMKtP, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, not_forall] at hx
  exact hx.1

private theorem ofList_ofFn_slice (ℓ N : ℕ) (r : Fin N → Bool) (j : ℕ) (hj : (j + 1) * ℓ ≤ N) :
    BitString.ofList ℓ (((List.ofFn r).drop (j * ℓ)).take ℓ) =
      fun k : Fin ℓ => r ⟨j * ℓ + k.val, by nlinarith [k.isLt]⟩ := by
  funext k
  have hk_lt : j * ℓ + k.val < N := by nlinarith [k.isLt]
  simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take, k.isLt, ↓reduceIte,
    List.getElem?_drop, List.getElem?_ofFn, hk_lt, ↓reduceDIte, Option.getD_some]

private theorem card_filter_threeSeeds_le {ℓ : ℕ} (bad : (Fin ℓ → Bool) → Bool)
    (p_len : ℕ) (hp : 3 * ℓ ≤ p_len)
    (hdetect : (1 / 4 : ℝ) ≤ Finset.dens {z : Fin ℓ → Bool | bad z = true}) :
    2 ^ p_len ≤ 2 * (Finset.univ.filter fun r : Fin p_len → Bool =>
      (!(bad (fun k => r ⟨0 * ℓ + k.val, by omega⟩) ||
        bad (fun k => r ⟨1 * ℓ + k.val, by omega⟩) ||
        bad (fun k => r ⟨2 * ℓ + k.val, by omega⟩))) = false).card := by
  let eIdx : (Fin 3 × Fin ℓ) ⊕ Fin (p_len - 3 * ℓ) ≃ Fin p_len :=
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
      (finCongr (Nat.add_sub_cancel' hp))
  let e : (Fin p_len → Bool) ≃ (Fin 3 → Fin ℓ → Bool) × (Fin (p_len - 3 * ℓ) → Bool) :=
    ((Equiv.arrowCongr eIdx.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow (Fin 3 × Fin ℓ) (Fin (p_len - 3 * ℓ)) Bool)).trans
      (Equiv.prodCongr (Equiv.curry (Fin 3) (Fin ℓ) Bool) (Equiv.refl _))
  have he_fst (r : Fin p_len → Bool) (j : Fin 3) :
      (e r).fst j = fun k : Fin ℓ => r ⟨j.val * ℓ + k.val, by nlinarith [j.isLt, k.isLt]⟩ :=
    funext fun k => congrArg r (Fin.ext (by dsimp only [e, eIdx]; simp; ring))
  let S_bad : Finset (Fin 3 → Fin ℓ → Bool) :=
    Finset.univ.filter fun zs => ∃ j : Fin 3, bad (zs j) = true
  have hamp := repeatedSeed_amplification (fun z : Fin ℓ → Bool => bad z = true)
    hdetect 3
  have hcomp_dens :
      (Finset.dens {zs : Fin 3 → Fin ℓ → Bool | ∃ j : Fin 3, bad (zs j) = true} : ℝ) ≥ 1 / 2 := by
    have hnot : (Finset.univ.filter fun zs : Fin 3 → Fin ℓ → Bool =>
        ∀ j : Fin 3, ¬ bad (zs j) = true) =
        Finset.univ.filter fun zs : Fin 3 → Fin ℓ → Bool =>
          ¬ ∃ j : Fin 3, bad (zs j) = true := by
      ext zs; simp
    have hsplit_raw := Finset.dens_filter_add_dens_filter_not_eq_dens
      (s := (Finset.univ : Finset (Fin 3 → Fin ℓ → Bool)))
      (fun zs => ∃ j : Fin 3, bad (zs j) = true)
    rw [← hnot] at hsplit_raw
    have hsplit :
        (Finset.dens {zs : Fin 3 → Fin ℓ → Bool | ∃ j : Fin 3, bad (zs j) = true} : ℝ) +
          Finset.dens {zs : Fin 3 → Fin ℓ → Bool | ∀ j : Fin 3, ¬ bad (zs j) = true} = 1 := by
      exact_mod_cast hsplit_raw.trans (by simp)
    have hpow : ((1 - (1 / 4 : ℝ)) ^ 3) = 27 / 64 := by norm_num
    linarith
  have hcard_bad : 2 ^ (3 * ℓ) ≤ 2 * S_bad.card := by
    have hd_eq : (Finset.dens S_bad : ℝ) = (S_bad.card : ℝ) / 2 ^ (3 * ℓ) := by
      rw [Finset.dens_eq_card_div_card]
      simp [NNRat.cast_div, Fintype.card_pi, Finset.prod_const, pow_mul']
    have hd1 : (1 / 2 : ℝ) ≤ (S_bad.card : ℝ) / 2 ^ (3 * ℓ) := hd_eq ▸ hcomp_dens
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hd1
    have : (2 ^ (3 * ℓ) : ℝ) ≤ 2 * (S_bad.card : ℝ) := by linarith
    exact_mod_cast this
  let T_filt : Finset (Fin p_len → Bool) := Finset.univ.filter fun r =>
    (!(bad (fun k => r ⟨0 * ℓ + k.val, by omega⟩) ||
      bad (fun k => r ⟨1 * ℓ + k.val, by omega⟩) ||
      bad (fun k => r ⟨2 * ℓ + k.val, by omega⟩))) = false
  have hmem_T (r : Fin p_len → Bool) : r ∈ T_filt ↔ (e r).fst ∈ S_bad := by
    simp only [T_filt, S_bad, Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.not_eq_false', Bool.or_eq_true, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false]
    rw [he_fst r 0, he_fst r (Fin.succ 0), he_fst r (Fin.succ 0).succ]
    exact or_assoc
  have himage : T_filt.image e = S_bad ×ˢ (Finset.univ : Finset (Fin (p_len - 3 * ℓ) → Bool)) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨fun ⟨r, hr, hp⟩ => hp ▸ (hmem_T r).mp hr,
      fun hp => ⟨e.symm p, (hmem_T _).mpr (by simpa using hp), e.apply_symm_apply p⟩⟩
  have hcard_T : T_filt.card = S_bad.card * 2 ^ (p_len - 3 * ℓ) := by
    rw [← Finset.card_image_of_injective T_filt e.injective, himage, Finset.card_product,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  calc 2 ^ p_len = 2 ^ (3 * ℓ + (p_len - 3 * ℓ)) := by rw [Nat.add_sub_cancel' hp]
    _ = 2 ^ (3 * ℓ) * 2 ^ (p_len - 3 * ℓ) := pow_add _ _ _
    _ ≤ (2 * S_bad.card) * 2 ^ (p_len - 3 * ℓ) := Nat.mul_le_mul_right _ hcard_bad
    _ = 2 * T_filt.card := by rw [hcard_T, Nat.mul_assoc]

private abbrev genBase {α : Type} (S : PolyTimeNWScheme) (scaleOf sOf kOf : α → ℕ) (a : α) : ℕ :=
  2 * (scaleOf a).size + 2 * sOf a + 2 * kOf a + S.ℓ (scaleOf a)

private abbrev genLen {α : Type} (S : PolyTimeNWScheme) (scaleOf sOf kOf : α → ℕ) (a : α) : ℕ :=
  genBase S scaleOf sOf kOf a + 3

private abbrev genClogT {α : Type} (S : PolyTimeNWScheme) (C_g D_g : ℕ) (scaleOf sOf kOf : α → ℕ)
    (a : α) : ℕ :=
  Nat.clog 2 C_g + D_g * max (scaleOf a).size (kOf a) +
    D_g * Nat.clog 2 (genLen S scaleOf sOf kOf a + 1)

private theorem genBase_polyTime {α : Type} {enc : α ↪ List Bool} (S : PolyTimeNWScheme)
    {scaleOf sOf kOf : α → ℕ} (hscale : ComputableInPolyTime scaleOf enc encUnary)
    (hs : ComputableInPolyTime sOf enc encUnary) (hk : ComputableInPolyTime kOf enc encUnary) :
    ComputableInPolyTime (genBase S scaleOf sOf kOf) enc encUnary := by
  have hrsize := ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp hscale)
  have h2r := (ComputableInPolyTime.const 2).unary_mul' hrsize
  have h2s := (ComputableInPolyTime.const 2).unary_mul' hs
  have h2k := (ComputableInPolyTime.const 2).unary_mul' hk
  exact ((h2r.unary_add' h2s).unary_add' h2k).unary_add' (S.polyTime_ℓ.comp hscale)

private theorem genClogT_polyTime {α : Type} {enc : α ↪ List Bool} (S : PolyTimeNWScheme)
    (C_g D_g : ℕ) {scaleOf sOf kOf : α → ℕ} (hscale : ComputableInPolyTime scaleOf enc encUnary)
    (hs : ComputableInPolyTime sOf enc encUnary) (hk : ComputableInPolyTime kOf enc encUnary) :
    ComputableInPolyTime (genClogT S C_g D_g scaleOf sOf kOf) enc encUnary := by
  have hrsize := ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.unary_to_binary.comp hscale)
  have hlen := (genBase_polyTime S hscale hs hk).unary_add' (ComputableInPolyTime.const 3)
  have hmax := ComputableInPolyTime.unary_max' hrsize hk
  have hclog := (ComputableInPolyTime.unary_clog_const 2).comp
    (hlen.unary_add' (ComputableInPolyTime.const 1))
  exact ((ComputableInPolyTime.const (Nat.clog 2 C_g)).unary_add'
    ((ComputableInPolyTime.const D_g).unary_mul' hmax)).unary_add'
    ((ComputableInPolyTime.const D_g).unary_mul' hclog)

private theorem generator_time_le_two_pow_genClogT {α : Type} (S : PolyTimeNWScheme)
    {C_genL D_genL C_g D_g : ℕ} (hCg : C_genL ≤ C_g) (hDg : D_genL ≤ D_g)
    (scaleOf sOf kOf : α → ℕ) (a : α) {k_act : ℕ} (hk : k_act ≤ kOf a) :
    C_genL * (2 ^ max (scaleOf a).size k_act) ^ D_genL *
        (2 * (scaleOf a).size + 2 * sOf a + 2 * k_act + S.ℓ (scaleOf a) + 3 + 1) ^ D_genL ≤
      2 ^ genClogT S C_g D_g scaleOf sOf kOf a := by
  have hm1 : max (scaleOf a).size k_act ≤ max (scaleOf a).size (kOf a) := max_le_max_left _ hk
  have hm2 : 2 * (scaleOf a).size + 2 * sOf a + 2 * k_act + S.ℓ (scaleOf a) + 3 + 1 ≤
      genLen S scaleOf sOf kOf a + 1 := by
    dsimp only [genLen, genBase]; omega
  have hmono :
      C_genL * (2 ^ max (scaleOf a).size k_act) ^ D_genL *
          (2 * (scaleOf a).size + 2 * sOf a + 2 * k_act + S.ℓ (scaleOf a) + 3 + 1) ^ D_genL ≤
        C_g * (2 ^ max (scaleOf a).size (kOf a)) ^ D_g *
          (genLen S scaleOf sOf kOf a + 1) ^ D_g :=
    Nat.mul_le_mul
      (Nat.mul_le_mul hCg ((Nat.pow_le_pow_left (Nat.pow_le_pow_right two_pos hm1) D_genL).trans
        (Nat.pow_le_pow_right Nat.one_le_two_pow hDg)))
      ((Nat.pow_le_pow_left hm2 D_genL).trans (Nat.pow_le_pow_right (by omega) hDg))
  exact hmono.trans (mul_pow_le_two_pow_clog C_g D_g _ _)

private abbrev recBoundBase (S : PolyTimeNWScheme) (r progLen T : ℕ) : ℕ :=
  2 * (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r)) +
    4 * r.size + 2 * progLen + T.size

private abbrev recTime (S : PolyTimeNWScheme) (p_rec : Polynomial ℕ) (r progLen T : ℕ) : ℕ :=
  p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
    Nat.clog 2 (S.L r)) + 1 + (2 * progLen + 1 + T))

private theorem recBoundBase_and_recTime_mono (S : PolyTimeNWScheme) (r : ℕ) {p_rec : Polynomial ℕ}
    (hp_mono : Monotone p_rec.eval) {p₁ p₂ T₁ T₂ : ℕ} (hp : p₁ ≤ p₂) (hT : T₁ ≤ T₂) :
    recBoundBase S r p₁ T₁ ≤ recBoundBase S r p₂ T₂ ∧
      recTime S p_rec r p₁ T₁ ≤ recTime S p_rec r p₂ T₂ := by
  have hTs : T₁.size ≤ T₂.size := Nat.size_le_size hT
  exact ⟨by dsimp only [recBoundBase]; omega, hp_mono (by omega)⟩

private theorem take_ofFn_ofList_self {m : ℕ} {s : List Bool} (hs : s.length ≤ m) :
    (List.ofFn (BitString.ofList m s)).take s.length = s := by
  have hx : List.ofFn (BitString.ofList s.length s) = s := BitString.ofFn_ofList rfl
  simpa only [hx] using BitString.take_ofFn_ofList hs (BitString.ofList s.length s)

private theorem nwSlice_setup (S : PolyTimeNWScheme) {P : Set (List Bool)} {Q : List Bool → Prop}
    {H : List Bool × ℕ → Option Bool}
    (hH : (⟨P, BoundedHalting.uniformBH⟩ : DistProblem).IsErrorlessScheme H)
    {r θ t : ℕ} (hθ_lt : θ + 2 < S.m r)
    (hiff : θ ≤ S.m r → ∀ y : Fin (S.m r) → Bool,
      PaddedKt.encode θ (List.ofFn y) t ∈ P ↔ Q (List.ofFn y))
    (hdec : (S.C r).ListDecodes (1 / 2 - 1 / (4 * S.m r))) :
    let m_val := S.m r
    let A : (Fin m_val → Bool) → Option Bool :=
      fun y => H (PaddedKt.encode θ (List.ofFn y) t, 256 * (m_val + 1) ^ 4)
    θ < S.m r - 2 ∧
      (∀ y : Fin m_val → Bool, A y = some true → Q (List.ofFn y)) ∧
      (∀ y : Fin m_val → Bool, Q (List.ofFn y) → A y ≠ some false) ∧
      ((Finset.dens {y : Fin m_val → Bool | A y = none} : ℝ) ≤ 1 / 4) ∧
      (S.C r).ListDecodes
        (1 / 2 - ((1 - (1 / 4 : ℝ) - (2 : ℝ) ^ (-((2 : ℕ) : ℝ))) - 1 / 4) / S.m r) := by
  dsimp only
  have hθ_m : θ ≤ S.m r := by omega
  have hsnd := PaddedKt.slice_isErrorless_of_iff hH (k_conf := 256 * (S.m r + 1) ^ 4) (hiff hθ_m)
  have hnone := PaddedKt.dens_none_le_of_isErrorlessScheme
    (L := ⟨P, BoundedHalting.uniformBH⟩) rfl hH (θ := θ) (m := S.m r) (t := t) (c_inv := 4)
    (k_conf := 256 * (S.m r + 1) ^ 4) (by decide) hθ_m (by omega)
  have hdec' : (S.C r).ListDecodes
      (1 / 2 - ((1 - (1 / 4 : ℝ) - (2 : ℝ) ^ (-((2 : ℕ) : ℝ))) - 1 / 4) / S.m r) := by
    have hnorm : ((1 - (1 / 4 : ℝ) - (2 : ℝ) ^ (-((2 : ℕ) : ℝ))) - 1 / 4) = 1 / 4 := by norm_num
    have hfrac : (1 / 2 - (1 / 4 : ℝ) / S.m r) = 1 / 2 - 1 / (4 * S.m r) := by ring
    rwa [hnorm, hfrac]
  exact ⟨by omega, hsnd.1, hsnd.2, by simpa only [Nat.cast_ofNat, one_div] using hnone, hdec'⟩

private theorem mem_PromiseCoRP_of_threeSeedNW {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} (S : PolyTimeNWScheme)
    {H : List Bool × ℕ → Option Bool}
    (hH_poly : ComputableInPolyTime H (encProd encBits encUnary) (encOption encBool))
    {str : α → List Bool} (hstr : ComputableInPolyTime str enc encBits)
    {scaleOf evalTheta evalTslice : α → ℕ}
    (hscale : ComputableInPolyTime scaleOf enc encUnary)
    (hθ : ComputableInPolyTime evalTheta enc encUnary)
    (hTslice : ComputableInPolyTime evalTslice enc encUnary)
    {detOpt : α → Option Bool}
    (hdetOpt : ComputableInPolyTime detOpt enc (encOption encBool))
    (hyes : ∀ a ∈ Q.yes, detOpt a = some true ∨ (detOpt a = none ∧
      ∀ z : Fin (S.ℓ (scaleOf a)) → Bool,
        H (PaddedKt.encode (evalTheta a)
          (List.ofFn (generator (S.D (scaleOf a))
            ((S.C (scaleOf a)).encode (BitString.ofList (S.msgLen (scaleOf a)) (str a))) z))
          (evalTslice a), 256 * (S.m (scaleOf a) + 1) ^ 4) ≠ some false))
    (hno : ∀ a ∈ Q.no, detOpt a = some false ∨ (detOpt a = none ∧
      (1 / 4 : ℝ) ≤ Finset.dens {z : Fin (S.ℓ (scaleOf a)) → Bool |
        H (PaddedKt.encode (evalTheta a)
          (List.ofFn (generator (S.D (scaleOf a))
            ((S.C (scaleOf a)).encode (BitString.ofList (S.msgLen (scaleOf a)) (str a))) z))
          (evalTslice a), 256 * (S.m (scaleOf a) + 1) ^ 4) = some false})) :
    Q ∈ PromiseCoRP enc := by
  let threeL : α → ℕ := fun a => 3 * S.ℓ (scaleOf a)
  have hthreeL_poly : ComputableInPolyTime threeL enc encUnary :=
    (ComputableInPolyTime.const 3).unary_mul' (S.polyTime_ℓ.comp hscale)
  obtain ⟨p, hp⟩ := hthreeL_poly.polyBounded_length.exists_polynomial
  let checkSeed : (α × List Bool) → ℕ → Bool := fun ac j =>
    let a := ac.fst
    let coins := ac.snd
    let r := scaleOf a
    let ℓ_val := S.ℓ r
    let zBits := (coins.drop (j * ℓ_val)).take ℓ_val
    let yBits := List.ofFn (generator (S.D r)
      ((S.C r).encode (BitString.ofList (S.msgLen r) (str a)))
      (BitString.ofList ℓ_val zBits))
    decide (H (PaddedKt.encode (evalTheta a) yBits (evalTslice a),
      256 * (S.m r + 1) ^ 4) = some false)
  let V : α × List Bool → Bool := fun ac =>
    if decide (detOpt ac.fst = some true) then true
    else if decide (detOpt ac.fst = some false) then false
    else !(checkSeed ac 0 || checkSeed ac 1 || checkSeed ac 2)
  have hV_poly : ComputableInPolyTime V (encProd enc encBits) encBool := by
    have hac₁ := ComputableInPolyTime.fst enc encBits
    have hac₂ := ComputableInPolyTime.snd enc encBits
    have hcheck (j : ℕ) : ComputableInPolyTime (fun ac : α × List Bool => checkSeed ac j)
        (encProd enc encBits) encBool := by
      have hr := hscale.comp hac₁
      have hℓ := S.polyTime_ℓ.comp hr
      have hm := S.polyTime_m.comp hr
      have hz := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput hac₂
          ((ComputableInPolyTime.const j).unary_mul' hℓ)) hℓ
      have hyBits := S.polyTime_generator.comp (hr.prod ((hstr.comp hac₁).prod hz))
      have henc := BoundedHalting.encode_polyTime
        (BoundedHalting.lenWord_polyTime.comp (hθ.comp hac₁)) hyBits (hTslice.comp hac₁)
      have hkconf := (ComputableInPolyTime.const 256).unary_mul'
        ((ComputableInPolyTime.unary_pow 4).comp (hm.unary_add' (ComputableInPolyTime.const 1)))
      exact ComputableInPolyTime.decide_eq' (hH_poly.comp (henc.prod hkconf))
        (ComputableInPolyTime.const (some false))
    have hrand := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_or'
        (ComputableInPolyTime.bool_or' (hcheck 0) (hcheck 1)) (hcheck 2))
    have hd := hdetOpt.comp hac₁
    unfold V
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' hd (ComputableInPolyTime.const (some true)))
      (ComputableInPolyTime.const true)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' hd (ComputableInPolyTime.const (some false)))
        (ComputableInPolyTime.const false) hrand)
  refine mem_PromiseCoRP_iff.mpr ⟨p, V, hV_poly, ?_, ?_⟩
  · intro a ha r_bits
    rcases hyes a ha with hd | ⟨hd, hnw⟩
    · simp only [V, hd, decide_true, ↓reduceIte]
    · simp only [V, hd, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.not_eq_true', Bool.or_eq_false_eq_eq_false_and_eq_false, checkSeed,
        decide_eq_false_iff_not]
      exact ⟨⟨hnw _, hnw _⟩, hnw _⟩
  · intro a ha
    rcases hno a ha with hd | ⟨hd, hnw⟩
    · have huniv :
          (Finset.univ.filter fun r_bits : Fin (p.eval (enc a).length) → Bool =>
            V (a, List.ofFn r_bits) = false) = Finset.univ :=
        Finset.filter_eq_self.mpr fun _ _ => by
          simp only [V, hd, Bool.false_eq_true, Option.some.injEq, decide_false, ↓reduceIte,
            decide_true]
      rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      omega
    · let r := scaleOf a
      let bad : (Fin (S.ℓ r) → Bool) → Bool := fun z =>
        decide (H (PaddedKt.encode (evalTheta a)
          (List.ofFn (generator (S.D r)
            ((S.C r).encode (BitString.ofList (S.msgLen r) (str a))) z))
          (evalTslice a), 256 * (S.m r + 1) ^ 4) = some false)
      have hdetect : (1 / 4 : ℝ) ≤ Finset.dens {z : Fin (S.ℓ r) → Bool | bad z = true} :=
        hnw.trans_eq (congrArg (fun s : Finset _ => (Finset.dens s : ℝ))
          (Finset.ext fun z => by simp [bad, r]))
      have hp_len : 3 * S.ℓ r ≤ p.eval (enc a).length := by simpa [threeL, r] using hp a
      have hcard := card_filter_threeSeeds_le bad (p.eval (enc a).length) hp_len hdetect
      refine hcard.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun r_bits hr_bits => ?_))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_bits ⊢
      have hs0 := ofList_ofFn_slice (S.ℓ r) (p.eval (enc a).length) r_bits 0 (by omega)
      have hs1 := ofList_ofFn_slice (S.ℓ r) (p.eval (enc a).length) r_bits 1 (by omega)
      have hs2 := ofList_ofFn_slice (S.ℓ r) (p.eval (enc a).length) r_bits 2 (by omega)
      simp only [V, hd, reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hchk (j : ℕ) :
          checkSeed (a, List.ofFn r_bits) j =
            bad (BitString.ofList (S.ℓ r)
              (((List.ofFn r_bits).drop (j * S.ℓ r)).take (S.ℓ r))) := rfl
      rw [hchk 0, hchk 1, hchk 2, hs0, hs1, hs2]
      exact hr_bits

/-! ### Parameter Regimes and `GapMINKT` / `GapMKtP ∈ PromiseCoRP ⊆ PromiseBPP` -/

/-- Parameter regime certifying that a uniform polynomial-time NW scheme `S : PolyTimeNWScheme`
compresses `GapMINKT σ τ` instances:
* `scale n s` selects a scale `r` in polynomial time (in unary) with `n ≤ S.msgLen r` and
  `(S.C r).ListDecodes (1 / 2 - 1 / (4 * S.m r))`;
* `τ n t ≥ n + 1` everywhere (so `s ≥ n + copyOverhead` contains no NO-instances);
* for every fixed `universalTM` simulation and NW reconstruction overhead, for all sufficiently
  large `n` and non-trivial instances (`0 < t`, `s < n + copyOverhead`, `¬ (s + 1 ≤ Nat.log 2 t)`),
  the YES-threshold `θ` stays below `S.m r - 2` while `σ n s` dominates `B_uncond + take_overhead`
  and `τ n t` dominates the reconstruction-and-take clock `t_take`. -/
structure GapMINKTRegime (S : PolyTimeNWScheme) (σ τ : ℕ → ℕ → ℕ) where
  /-- Polynomial-time scale selector from `(n, s)`. -/
  scale : ℕ → ℕ → ℕ
  /-- `scale` is computable in polynomial time in unary. -/
  polyTime_scale :
    ComputableInPolyTime (fun p : ℕ × ℕ => scale p.1 p.2) (encProd encUnary encUnary) encUnary
  /-- List-decoding radius `1 / 2 - 1 / (4 * S.m r)` at `r = scale n s`. -/
  listDecodes : ∀ n s, (S.C (scale n s)).ListDecodes (1 / 2 - 1 / (4 * S.m (scale n s)))
  /-- Target strings of length `n` pad into `S.msgLen (scale n s)` bits. -/
  msgLen_ge : ∀ n s, n ≤ S.msgLen (scale n s)
  /-- `τ n t ≥ n + 1` so `K^{τ(n,t)}(x) ≤ n + copyOverhead` unconditionally. -/
  tau_ge : ∀ n t, n + 1 ≤ τ n t
  /-- Eventual compressing, NO-gap, and clock-domination inequalities for any fixed simulator and
  reconstruction overheads: `p_rec, c_rec` come from
  `S.nonBlackBox_uncond_gapMINKT_of_zeroErrorHeuristic`; `C_gen, D_gen, c_gen` from taking maxima
  over that lemma and `S.exists_timeBoundedAt_generator_le_of_mem_MINKT_list`; `C_prog, C_time,
  D_time` from `exists_padded_distinguisher_of_polyTime`; and `C_take, D_take, c_take` from
  `exists_timeBoundedAt_take_le`. -/
  regime_eventually :
    ∀ (p_rec : Polynomial ℕ)
      (c_rec C_gen D_gen c_gen C_prog C_time D_time C_take D_take c_take : ℕ),
      ∃ N₀ : ℕ, ∀ n t s : ℕ, N₀ ≤ n → 0 < t → s < n + copyOverhead → ¬ (s + 1 ≤ Nat.log 2 t) →
        let r := scale n s
        let k_t := Nat.clog 2 (t + 1)
        let len := 2 * r.size + 2 * s + 2 * k_t + S.ℓ r + 3
        let padExp := max (Nat.clog 2 (S.m r + 1))
          (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1))
        let θ := 2 * r.size + 2 * s + 2 * k_t + S.ℓ r + c_gen
        let progLen := C_prog * (θ.size + padExp.size + 1) ^ 2
        let T_step := C_time * (2 ^ padExp) ^ D_time * (S.m r + θ.size + padExp.size + 1) ^ D_time
        let B_uncond := 2 * (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r)) +
          4 * r.size + 2 * progLen + T_step.size + c_rec
        let t_min := p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
          Nat.clog 2 (S.L r)) + 1 + (2 * progLen + 1 + T_step))
        let k_tmin := Nat.clog 2 (t_min + 1)
        let t_take := C_take * (2 ^ max n.size k_tmin) ^ D_take *
          (2 * n.size + 2 * k_tmin + B_uncond + 4) ^ D_take
        θ + 2 < S.m r ∧
        B_uncond + 2 * n.size + 2 * k_tmin + c_take ≤ σ n s ∧
        t_take ≤ τ n t

/-- Regime-parametric coRP worst-case to average-case reduction for `GapMINKT`, after
[Hirahara, Theorem 1.1][Hirahara2018]. A step, not the cited theorem.

This theorem assumes `PaddedKt.paddedMINKTProblem ∈ AvgP` and a fixed `GapMINKTRegime S σ τ`,
deviating from [Hirahara, Theorem 1.1][Hirahara2018] in three ways:
* The conclusion is `GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc` (`⊆ PromiseBPP MINKT.enc`),
  whereas [Hirahara, Theorem 1.1][Hirahara2018] proves `pr-ZPP`.
* The gap parameters `(σ, τ)` are fixed before quantifying over arbitrary polynomial-time
  errorless heuristics in `AvgP`, so every `GapMINKTRegime S σ τ` forces superpolynomial `τ` and
  eventually `σ n s ≥ D * s` for every simulator exponent `D`, whereas
  [Hirahara, Theorem 1.1][Hirahara2018] allows polynomial `τ` and an additive `s + Õ(√s)` gap.
* In particular, `sudanHadamardGapMINKTRegime` witnesses a concrete non-vacuous regime
  (`sudanHadamardSigma`, `sudanHadamardTau`) on `sudanHadamardNWScheme` with superpolynomial `τ`
  and superlinear `σ`. -/
theorem gapMINKT_mem_PromiseCoRP_of_regime_of_paddedMINKT_mem_avgP {S : PolyTimeNWScheme}
    {σ τ : ℕ → ℕ → ℕ} {hσ : ∀ n s, s ≤ σ n s} {hτ : ∀ n t, t ≤ τ n t}
    (hAvg : PaddedKt.paddedMINKTProblem ∈ AvgP) (hReg : GapMINKTRegime S σ τ) :
    GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc := by
  obtain ⟨H, hH⟩ := hAvg
  obtain ⟨p_rec, c_rec, C_gen, D_gen, c_gen, _, hp_mono, _, _, hgap⟩ :=
    S.nonBlackBox_uncond_gapMINKT_of_zeroErrorHeuristic
  obtain ⟨C_genL, D_genL, c_genL, _, _, hgen_list⟩ :=
    S.exists_timeBoundedAt_generator_le_of_mem_MINKT_list
  let C_g := max C_gen C_genL; let D_g := max D_gen D_genL; let c_g := max c_gen c_genL
  obtain ⟨C_take, D_take, c_take, _, _, htake⟩ := exists_timeBoundedAt_take_le
  let padBound : ℕ → ℕ := fun m =>
    (m + 1) + (C_g + D_g * (S.scaleBound.eval m + m) + D_g * (m + 4))
  have hpadBound_poly : ComputableInPolyTime padBound encUnary encUnary := by
    have _ := ComputableInPolyTime.unary_eval S.scaleBound
    polytime [padBound]
  obtain ⟨C_prog, C_time, D_time, _, _, _, hdist⟩ :=
    exists_padded_distinguisher_of_polyTime hH.polyTime hpadBound_poly
  obtain ⟨N₀, hN₀⟩ := hReg.regime_eventually p_rec c_rec C_g D_g c_g
    C_prog C_time D_time C_take D_take c_take
  let scaleInst : MINKT.Instance → ℕ := fun i => hReg.scale i.string.length i.size
  let evalKt : MINKT.Instance → ℕ := fun i => Nat.clog 2 (i.time + 1)
  let evalLen : MINKT.Instance → ℕ := genLen S scaleInst MINKT.Instance.size evalKt
  let evalPadExp : MINKT.Instance → ℕ := fun i =>
    max (Nat.clog 2 (S.m (scaleInst i) + 1))
      (genClogT S C_g D_g scaleInst MINKT.Instance.size evalKt i)
  let evalTheta : MINKT.Instance → ℕ := fun i =>
    genBase S scaleInst MINKT.Instance.size evalKt i + c_g
  let evalUb : MINKT.Instance → ℕ := fun i =>
    max (2 * (S.m (scaleInst i) + 1))
      ((2 * (C_g + 1)) * (max (2 * scaleInst i + 1) (2 * (i.time + 1))) ^ D_g *
        (2 * (evalLen i + 1)) ^ D_g)
  let evalTslice : MINKT.Instance → ℕ := fun i => min (evalUb i) (2 ^ evalPadExp i)
  have hpadExp_le_ub (i : MINKT.Instance) : 2 ^ evalPadExp i ≤ evalUb i := by
    dsimp only [evalPadExp, evalUb, genClogT]
    rcases le_total (Nat.clog 2 (S.m (scaleInst i) + 1))
        (Nat.clog 2 C_g + D_g * max (scaleInst i).size (evalKt i) +
          D_g * Nat.clog 2 (evalLen i + 1)) with h | h
    · rw [max_eq_right h, pow_add, pow_add, mul_comm D_g, mul_comm D_g, pow_mul, pow_mul]
      have h2 : 2 ^ max (scaleInst i).size (evalKt i) ≤
          max (2 * scaleInst i + 1) (2 * (i.time + 1)) := by
        rcases max_cases (scaleInst i).size (evalKt i) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact hm.symm ▸ (Nat.two_pow_size_le _).trans (le_max_left _ _)
        · exact hm.symm ▸
            (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)).trans (le_max_right _ _)
      exact (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.two_pow_clog_two_le C_g) (Nat.pow_le_pow_left h2 D_g))
        (Nat.pow_le_pow_left (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)) D_g)).trans
        (le_max_right _ _)
    · rw [max_eq_left h]
      exact (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)).trans (le_max_left _ _)
  have hstr_poly := MINKT.Instance.computableInPolyTime_string
  have hstrlen_poly := ComputableInPolyTime.length_bits.comp hstr_poly
  have hsize_poly := MINKT.Instance.computableInPolyTime_size
  have htime_poly := MINKT.Instance.computableInPolyTime_time
  have hscale_poly : ComputableInPolyTime scaleInst MINKT.enc encUnary :=
    hReg.polyTime_scale.comp (hstrlen_poly.prod hsize_poly)
  have hkt_poly : ComputableInPolyTime evalKt MINKT.enc encUnary := by polytime [evalKt]
  have hbase_poly := genBase_polyTime S hscale_poly hsize_poly hkt_poly
  have hm_poly := S.polyTime_m.comp hscale_poly
  have hpadExp_poly : ComputableInPolyTime evalPadExp MINKT.enc encUnary :=
    ComputableInPolyTime.unary_max'
      ((ComputableInPolyTime.unary_clog_const 2).comp
        (hm_poly.unary_add' (ComputableInPolyTime.const 1)))
      (genClogT_polyTime S C_g D_g hscale_poly hsize_poly hkt_poly)
  have hub_poly : ComputableInPolyTime evalUb MINKT.enc encUnary := by
    have hm2 := (ComputableInPolyTime.const (encIn := MINKT.enc) 2).unary_mul'
      (hm_poly.unary_add' (ComputableInPolyTime.const 1))
    have ht1 := ((ComputableInPolyTime.const 2).unary_mul' hscale_poly).unary_add'
      (ComputableInPolyTime.const 1)
    have ht2 := (ComputableInPolyTime.const 2).unary_mul'
      (htime_poly.unary_add' (ComputableInPolyTime.const 1))
    have hmax_p := (ComputableInPolyTime.unary_pow D_g).comp
      (ComputableInPolyTime.unary_max' ht1 ht2)
    have hlen_p := (ComputableInPolyTime.unary_pow D_g).comp
      ((ComputableInPolyTime.const 2).unary_mul'
        ((hbase_poly.unary_add' (ComputableInPolyTime.const 3)).unary_add'
          (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.unary_max' hm2
      (((ComputableInPolyTime.const (2 * (C_g + 1))).unary_mul' hmax_p).unary_mul' hlen_p)
  have hTslice_poly : ComputableInPolyTime evalTslice MINKT.enc encUnary :=
    ComputableInPolyTime.binary_min_unary' hub_poly
      (ComputableInPolyTime.binary_two_pow.comp hpadExp_poly)
  have hθ_poly : ComputableInPolyTime evalTheta MINKT.enc encUnary :=
    hbase_poly.unary_add' (ComputableInPolyTime.const c_g)
  let detOpt : MINKT.Instance → Option Bool := fun i =>
    if decide (i.time = 0) then some false
    else if decide (0 < i.time ∧ i.size + 1 ≤ Nat.log 2 i.time) then some (boundedSearchMINKT i)
    else if decide (i.string.length + copyOverhead ≤ i.size) then some true
    else if decide (i.string.length < N₀) then some (decSmallMINKT N₀ i)
    else none
  have hdetOpt_poly : ComputableInPolyTime detOpt MINKT.enc (encOption encBool) := by
    have hb1 := ComputableInPolyTime.decide_eq' htime_poly (ComputableInPolyTime.const 0)
    have hb2 : ComputableInPolyTime
        (fun i : MINKT.Instance => decide (0 < i.time ∧ i.size + 1 ≤ Nat.log 2 i.time))
        MINKT.enc encBool :=
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod htime_poly))
        (ComputableInPolyTime.unary_le.comp
          ((hsize_poly.unary_add' (ComputableInPolyTime.const 1)).prod
            ((ComputableInPolyTime.unary_log_const 2).comp htime_poly)))).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp [Nat.succ_le_iff]))
    have hb3 := ComputableInPolyTime.unary_le.comp
      ((hstrlen_poly.unary_add' (ComputableInPolyTime.const copyOverhead)).prod hsize_poly)
    have hb4 := ComputableInPolyTime.unary_lt.comp
      (hstrlen_poly.prod (ComputableInPolyTime.const N₀))
    have hsome := ComputableInPolyTime.optionSome encBool
    exact ComputableInPolyTime.ite' hb1 (ComputableInPolyTime.const (some false))
      (ComputableInPolyTime.ite' hb2 (hsome.comp computableInPolyTime_boundedSearchMINKT)
        (ComputableInPolyTime.ite' hb3 (ComputableInPolyTime.const (some true))
          (ComputableInPolyTime.ite' hb4 (hsome.comp (decSmallMINKT_polyTime N₀))
            (ComputableInPolyTime.const none))))
  refine mem_PromiseCoRP_of_threeSeedNW S hH.polyTime hstr_poly hscale_poly hθ_poly hTslice_poly
    hdetOpt_poly ?_ ?_
  · intro i hi
    by_cases ht0 : i.time = 0
    · obtain ⟨_, _, hp_run⟩ := MINKT.mem_iff_exists_universalTMRunFor.mp hi
      rw [ht0, universalTMRunFor_zero] at hp_run
      cases hp_run
    · by_cases hb2 : 0 < i.time ∧ i.size + 1 ≤ Nat.log 2 i.time
      · refine Or.inl ?_
        dsimp only [detOpt]
        simp [ht0, hb2, (boundedSearchMINKT_eq_true_iff_of_two_pow_le hb2.1 hb2.2).mpr hi]
      · by_cases hb3 : i.string.length + copyOverhead ≤ i.size
        · refine Or.inl ?_
          simp only [detOpt, ht0, hb2, decide_false, Bool.false_eq_true, ↓reduceIte, hb3,
            decide_true]
        · by_cases hb4 : i.string.length < N₀
          · refine Or.inl ?_
            simp only [detOpt, ht0, hb2, hb3, decide_false, Bool.false_eq_true, ↓reduceIte, hb4,
              decide_true, decSmallMINKT_eq_decide hb4 (lt_of_not_ge hb3)
                (fun h => hb2 ⟨Nat.pos_of_ne_zero ht0, h⟩),
              @decide_eq_true (i ∈ MINKT) (Classical.propDecidable _) hi]
          · refine Or.inr ⟨by simp only [detOpt, ht0, hb2, hb3, hb4, decide_false,
              Bool.false_eq_true, ↓reduceIte], fun z => ?_⟩
            have ht_pos : 0 < i.time := Nat.pos_of_ne_zero ht0
            obtain ⟨hθ_lt, _, _⟩ := hN₀ i.string.length i.time i.size (le_of_not_gt hb4) ht_pos
              (lt_of_not_ge hb3) (fun h => hb2 ⟨ht_pos, h⟩)
            have hθ_m : evalTheta i ≤ S.m (scaleInst i) := by
              dsimp only [evalTheta, genBase, evalKt, scaleInst] at *; omega
            have hsnd := (PaddedKt.slice_isErrorless_minkt (t := evalTslice i)
              (k_conf := 256 * (S.m (scaleInst i) + 1) ^ 4) hH hθ_m).2
            have hT_out_le :
                C_genL * (2 ^ max (scaleInst i).size (evalKt i)) ^ D_genL *
                    (evalLen i + 1) ^ D_genL ≤ evalTslice i := by
              dsimp only [evalTslice]
              rw [min_eq_right (hpadExp_le_ub i)]
              exact (generator_time_le_two_pow_genClogT S (le_max_right _ _) (le_max_right _ _)
                scaleInst MINKT.Instance.size evalKt i le_rfl).trans
                (Nat.pow_le_pow_right two_pos (le_max_right _ _))
            refine hsnd _ ((timeBoundedAt_anti hT_out_le).trans
              ((hgen_list (r := scaleInst i) (t_in := i.time) (s_in := i.size) (x := i.string)
                z hi).trans (Nat.cast_le.mpr ?_)))
            dsimp only [evalTheta, genBase, evalKt]
            have hcg : c_genL ≤ c_g := le_max_right _ _
            omega
  · intro i hi
    have hno : (σ i.string.length i.size : ℕ∞) <
        timeBoundedAt (τ i.string.length i.time) i.string := by
      simpa [GapMINKT.no_eq, GapMINKT.mem_noSet_iff] using hi
    have hnot_mem : i ∉ MINKT :=
      Set.disjoint_left.mp (GapMINKT.disjoint_yesSet_noSet hσ hτ).symm hi
    have hnot_hb3 : ¬ (i.string.length + copyOverhead ≤ i.size) := fun hle =>
      not_lt_of_ge ((timeBoundedAt_le_length_add (hReg.tau_ge i.string.length i.time)).trans
        (Nat.cast_le.mpr (hle.trans (hσ _ _)))) hno
    by_cases ht0 : i.time = 0
    · refine Or.inl ?_
      dsimp only [detOpt]; simp [ht0]
    · by_cases hb2 : 0 < i.time ∧ i.size + 1 ≤ Nat.log 2 i.time
      · refine Or.inl ?_
        dsimp only [detOpt]
        simp [ht0, hb2, Bool.eq_false_iff.mpr
          (mt (boundedSearchMINKT_eq_true_iff_of_two_pow_le hb2.1 hb2.2).mp hnot_mem)]
      · by_cases hb4 : i.string.length < N₀
        · refine Or.inl ?_
          simp only [detOpt, ht0, hb2, hnot_hb3, decide_false, Bool.false_eq_true, ↓reduceIte, hb4,
            decide_true, decSmallMINKT_eq_decide hb4 (lt_of_not_ge hnot_hb3)
              (fun h => hb2 ⟨Nat.pos_of_ne_zero ht0, h⟩),
            @decide_eq_false (i ∈ MINKT) (Classical.propDecidable _) hnot_mem]
        · refine Or.inr ⟨by simp only [detOpt, ht0, hb2, hnot_hb3, hb4, decide_false,
            Bool.false_eq_true, ↓reduceIte], ?_⟩
          have ht_pos : 0 < i.time := Nat.pos_of_ne_zero ht0
          obtain ⟨hθ_lt, hσ_le, hτ_le⟩ := hN₀ i.string.length i.time i.size (le_of_not_gt hb4)
            ht_pos (lt_of_not_ge hnot_hb3) (fun h => hb2 ⟨ht_pos, h⟩)
          let r := scaleInst i
          let m_val := S.m r
          let θ := evalTheta i
          let padExp := evalPadExp i
          have hθ_lt' : θ + 2 < S.m r := hθ_lt
          have hpad_le_bound : padExp ≤ padBound m_val := by
            dsimp only [padExp, padBound, evalPadExp, genClogT]
            have h3 : r.size ≤ S.scaleBound.eval m_val :=
              (Nat.size_le_self r).trans (S.le_scaleBound r)
            have h4 : evalKt i ≤ m_val := by dsimp only [θ, evalTheta, genBase] at hθ_lt'; omega
            have h6 : Nat.clog 2 (evalLen i + 1) ≤ m_val + 4 :=
              (clog_two_le_self _).trans
                (by dsimp only [evalLen, genLen, θ, evalTheta, genBase] at *; omega)
            have h2 : Nat.clog 2 C_g ≤ C_g := clog_two_le_self _
            have hmax : max r.size (evalKt i) ≤ S.scaleBound.eval m_val + m_val :=
              max_le (h3.trans (Nat.le_add_right _ _)) (h4.trans (Nat.le_add_left _ _))
            have h2nd : Nat.clog 2 C_g + D_g * max r.size (evalKt i) +
                D_g * Nat.clog 2 (evalLen i + 1) ≤
                C_g + D_g * (S.scaleBound.eval m_val + m_val) + D_g * (m_val + 4) := by gcongr
            exact max_le ((clog_two_le_self _).trans (Nat.le_add_right _ _))
              (h2nd.trans (Nat.le_add_left _ _))
          obtain ⟨prog, T, hprog_len, hT_le, hprog_run⟩ :=
            hdist (θ := θ) (padExp := padExp) (m := m_val) hpad_le_bound
          obtain ⟨hθ_gap, hsnd₁, hsnd₂, hnone', hdec⟩ :=
            nwSlice_setup (Q := fun s => timeBoundedAt (2 ^ padExp) s ≤ θ) S hH
              (t := 2 ^ padExp) hθ_lt' (fun h => PaddedKt.encode_ofFn_mem_paddedMINKT_iff h)
              (hReg.listDecodes i.string.length i.size)
          have ht' : S.m r + 1 ≤ 2 ^ padExp :=
            (Nat.le_pow_clog Nat.one_lt_two (S.m r + 1)).trans
              (Nat.pow_le_pow_right two_pos (le_max_left _ _))
          let progLen_ub := C_prog * (θ.size + padExp.size + 1) ^ 2
          let T_ub := C_time * (2 ^ padExp) ^ D_time * (m_val + θ.size + padExp.size + 1) ^ D_time
          let B_ub := recBoundBase S r progLen_ub T_ub + c_rec
          let t_min_ub := recTime S p_rec r progLen_ub T_ub
          obtain ⟨hB_base, ht_min_le⟩ := recBoundBase_and_recTime_mono S r hp_mono
            (p₂ := progLen_ub) (T₂ := T_ub) hprog_len hT_le
          let x' : BitString (S.msgLen r) := BitString.ofList (S.msgLen r) i.string
          have hB_lt : (recBoundBase S r prog.length T + c_rec : ℕ∞) <
              timeBoundedAt t_min_ub (List.ofFn x') := by
            by_contra hle
            push Not at hle
            have htake_bound := htake (y := List.ofFn x') (n := i.string.length)
              (t_y := t_min_ub) (B := B_ub)
              (hle.trans (Nat.cast_le.mpr (Nat.add_le_add_right hB_base c_rec)))
            rw [take_ofFn_ofList_self (hReg.msgLen_ge i.string.length i.size)] at htake_bound
            have hσ_le' :
                2 * i.string.length.size + 2 * Nat.clog 2 (t_min_ub + 1) + B_ub + c_take ≤
                  σ i.string.length i.size :=
              le_trans (le_of_eq (by ring)) hσ_le
            exact not_lt_of_ge ((timeBoundedAt_anti hτ_le).trans
              (htake_bound.trans (Nat.cast_le.mpr hσ_le'))) hno
          refine ((hgap (r := r) (T := T) (t_rec := t_min_ub) (t' := 2 ^ padExp) (θ := θ) (k := 2)
            (t_in := i.time) (s_in := i.size) (prog := prog) (δ := 1 / 4) (α := 1 / 4) (x := x')
            hprog_run ht' hθ_gap hsnd₁ hsnd₂ hnone' hdec).2 hB_lt ht_min_le).trans_eq
            (congrArg (fun s : Finset _ => (Finset.dens s : ℝ)) (Finset.ext fun z => ?_))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, evalTslice,
            min_eq_right (hpadExp_le_ub i)]
          exact Iff.rfl

/-- Regime-parametric coRP worst-case to average-case reduction for `GapMINKT`, after
[Hirahara, Theorem 1.1][Hirahara2018]. A step, not the cited theorem.

This theorem applies `gapMINKT_mem_PromiseCoRP_of_regime_of_paddedMINKT_mem_avgP` to
`PaddedKt.paddedMINKTProblem_mem_DistNP`, deviating from [Hirahara, Theorem 1.1][Hirahara2018] in
three ways:
* The conclusion is `GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc` (`⊆ PromiseBPP MINKT.enc`),
  whereas [Hirahara, Theorem 1.1][Hirahara2018] proves `pr-ZPP`.
* The gap parameters `(σ, τ)` are fixed before quantifying over arbitrary polynomial-time
  errorless heuristics from `DistNP ⊆ AvgP`, so every `GapMINKTRegime S σ τ` forces
  superpolynomial `τ` and eventually `σ n s ≥ D * s` for every simulator exponent `D`, whereas
  [Hirahara, Theorem 1.1][Hirahara2018] allows polynomial `τ` and an additive `s + Õ(√s)` gap.
* In particular, `sudanHadamardGapMINKTRegime` witnesses a concrete non-vacuous regime
  (`sudanHadamardSigma`, `sudanHadamardTau`) on `sudanHadamardNWScheme` with superpolynomial `τ`
  and superlinear `σ`. -/
theorem gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP {S : PolyTimeNWScheme}
    {σ τ : ℕ → ℕ → ℕ} {hσ : ∀ n s, s ≤ σ n s} {hτ : ∀ n t, t ≤ τ n t}
    (hDist : DistNP ⊆ AvgP) (hReg : GapMINKTRegime S σ τ) :
    GapMINKT σ τ hσ hτ ∈ PromiseCoRP MINKT.enc :=
  gapMINKT_mem_PromiseCoRP_of_regime_of_paddedMINKT_mem_avgP
    (hDist PaddedKt.paddedMINKTProblem_mem_DistNP) hReg

/-- Parameter regime certifying that a uniform polynomial-time NW scheme `S : PolyTimeNWScheme`
compresses `GapMKtP s₁ s₂` instances (`poly(n)`-time heuristic slice `t = 1`). -/
structure GapMKtPRegime (S : PolyTimeNWScheme) (s₁ s₂ : ℕ → ℕ) where
  /-- Polynomial-time scale selector from `n`. -/
  scale : ℕ → ℕ
  /-- `scale` is computable in polynomial time in unary. -/
  polyTime_scale : ComputableInPolyTime scale encUnary encUnary
  /-- `s₁` is computable in polynomial time in unary. -/
  polyTime_s₁ : ComputableInPolyTime s₁ encUnary encUnary
  /-- List-decoding radius `1 / 2 - 1 / (4 * S.m r)` at `r = scale n`. -/
  listDecodes : ∀ n, (S.C (scale n)).ListDecodes (1 / 2 - 1 / (4 * S.m (scale n)))
  /-- Target strings of length `n` pad into `S.msgLen (scale n)` bits. -/
  msgLen_ge : ∀ n, n ≤ S.msgLen (scale n)
  /-- Eventual compressing and `GapMKtP` NO-threshold domination for any fixed simulator and
  reconstruction overheads: `p_rec, c_rec` come from `S.nonBlackBox_gapMKtP_of_zeroErrorHeuristic`;
  `C_gen, D_gen, c_gen` from taking maxima over that lemma and
  `S.exists_levinKt_generator_le_of_mem_MINKT_list`; `C_prog, C_time, D_time` from
  `exists_padded_distinguisher_of_polyTime`; and `D_take, c_take` from `exists_levinKt_take_le`. -/
  regime_eventually :
    ∀ (p_rec : Polynomial ℕ)
      (c_rec C_gen D_gen c_gen C_prog C_time D_time D_take c_take : ℕ),
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → s₁ n < n + copyOverhead + Nat.clog 2 (n + 1) →
        let r := scale n
        let len := 2 * r.size + 2 * s₁ n + 2 * (s₁ n + 1) + S.ℓ r + 3
        let clogT_ub := Nat.clog 2 C_gen + D_gen * max r.size (s₁ n + 1) +
          D_gen * Nat.clog 2 (len + 1)
        let θ := 2 * r.size + 2 * s₁ n + 2 * (s₁ n + 1) + S.ℓ r + clogT_ub + c_gen
        let progLen := C_prog * (θ.size + 1) ^ 2
        let T_step := C_time * (S.m r + θ.size + 1) ^ D_time
        let t_min := p_rec.eval (2 * (2 * r.size + 1 + S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) +
          Nat.clog 2 (S.L r)) + 1 + (2 * progLen + 1 + T_step))
        let B_kt := 2 * (S.m r * 2 ^ S.a r + Nat.clog 2 (S.m r) + Nat.clog 2 (S.L r)) +
          4 * r.size + 2 * progLen + T_step.size + Nat.clog 2 t_min + c_rec
        θ + 2 < S.m r ∧
        (D_take + 3) * B_kt + (D_take + 2) * n.size +
          D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) + c_take ≤ s₂ n

/-- Regime-parametric coRP worst-case to average-case reduction for `GapMKtP`, an original
adaptation to Levin's `Kt` after Hirahara.

Here `GapMKtP` follows [Oliveira and Santhanam][OliveiraSanthanam2018], and this theorem assumes
`PaddedKt.paddedMKtPProblem ∈ AvgP` together with a compressing `GapMKtPRegime S s₁ s₂`. Note
that `DistNP ⊆ AvgP` does **not** supply `PaddedKt.paddedMKtPProblem ∈ AvgP`, because only
`PaddedKt.paddedMKtP ∈ E` is proved (not `DistNP`). `sudanHadamardGapMKtPRegime` witnesses a
concrete non-vacuous regime (`sudanHadamardS₁`, `sudanHadamardS₂`) on `sudanHadamardNWScheme`. -/
theorem gapMKtP_mem_PromiseCoRP_of_regime_of_paddedMKtP_mem_avgP {S : PolyTimeNWScheme}
    {s₁ s₂ : ℕ → ℕ} {hs : ∀ n, s₁ n ≤ s₂ n}
    (hAvg : PaddedKt.paddedMKtPProblem ∈ AvgP) (hReg : GapMKtPRegime S s₁ s₂) :
    GapMKtP s₁ s₂ hs ∈ PromiseCoRP encBits := by
  obtain ⟨H, hH⟩ := hAvg
  obtain ⟨p_rec, c_rec, C_gen, D_gen, c_gen, _, hp_mono, _, _, hgap⟩ :=
    S.nonBlackBox_gapMKtP_of_zeroErrorHeuristic
  obtain ⟨C_genL, D_genL, c_genL, _, _, hgen_list⟩ :=
    S.exists_levinKt_generator_le_of_mem_MINKT_list
  let C_g := max C_gen C_genL
  let D_g := max D_gen D_genL
  let c_g := max c_gen c_genL
  obtain ⟨D_take, c_take, _, htake⟩ := exists_levinKt_take_le
  obtain ⟨C_prog, C_time, D_time, _, _, _, hdist⟩ :=
    exists_padded_distinguisher_of_polyTime hH.polyTime (padBound := fun _ : ℕ => 0)
      (ComputableInPolyTime.const 0)
  obtain ⟨N₀, hN₀⟩ := hReg.regime_eventually p_rec c_rec C_g D_g c_g
    C_prog C_time D_time D_take c_take
  let scaleStr : List Bool → ℕ := fun x => hReg.scale x.length
  let evalTheta : List Bool → ℕ := fun x =>
    genBase S scaleStr (fun y => s₁ y.length) (fun y => s₁ y.length + 1) x +
      genClogT S C_g D_g scaleStr (fun y => s₁ y.length) (fun y => s₁ y.length + 1) x + c_g
  have hlen_bits := ComputableInPolyTime.length_bits
  have hscale_poly : ComputableInPolyTime scaleStr encBits encUnary :=
    hReg.polyTime_scale.comp hlen_bits
  have hs₁_poly : ComputableInPolyTime (fun y : List Bool => s₁ y.length) encBits encUnary :=
    hReg.polyTime_s₁.comp hlen_bits
  have hk_poly : ComputableInPolyTime (fun y : List Bool => s₁ y.length + 1) encBits encUnary :=
    hs₁_poly.unary_add' (ComputableInPolyTime.const 1)
  have hθ_poly : ComputableInPolyTime evalTheta encBits encUnary :=
    ((genBase_polyTime S hscale_poly hs₁_poly hk_poly).unary_add'
      (genClogT_polyTime S C_g D_g hscale_poly hs₁_poly hk_poly)).unary_add'
      (ComputableInPolyTime.const c_g)
  let detOpt : List Bool → Option Bool := fun x =>
    if decide (x.length + copyOverhead + Nat.clog 2 (x.length + 1) ≤ s₁ x.length) then some true
    else if decide (x.length < N₀) then some (decSmallMKtP N₀ s₁ x)
    else none
  have hdetOpt_poly : ComputableInPolyTime detOpt encBits (encOption encBool) := by
    have hclen := (hlen_bits.unary_add' (ComputableInPolyTime.const copyOverhead)).unary_add'
      ((ComputableInPolyTime.unary_clog_const 2).comp
        (hlen_bits.unary_add' (ComputableInPolyTime.const 1)))
    have hb1 := ComputableInPolyTime.unary_le.comp (hclen.prod hs₁_poly)
    have hb2 := ComputableInPolyTime.unary_lt.comp (hlen_bits.prod (ComputableInPolyTime.const N₀))
    exact ComputableInPolyTime.ite' hb1 (ComputableInPolyTime.const (some true))
      (ComputableInPolyTime.ite' hb2
        ((ComputableInPolyTime.optionSome encBool).comp (decSmallMKtP_polyTime N₀ s₁))
        (ComputableInPolyTime.const none))
  refine mem_PromiseCoRP_of_threeSeedNW S hH.polyTime
    (ComputableInPolyTime.id' (encIn := encBits)) hscale_poly hθ_poly
    (ComputableInPolyTime.const 1) hdetOpt_poly ?_ ?_
  · intro x hx
    have hyes : levinKt x ≤ s₁ x.length := by simpa [GapMKtP.yes_eq] using hx
    by_cases hb1 : x.length + copyOverhead + Nat.clog 2 (x.length + 1) ≤ s₁ x.length
    · refine Or.inl ?_
      dsimp only [detOpt]; simp [hb1]
    · by_cases hb2 : x.length < N₀
      · refine Or.inl ?_
        dsimp only [detOpt]
        simp [hb1, hb2, decSmallMKtP,
          @decide_eq_true (levinKt x ≤ s₁ x.length) (Classical.propDecidable _) hyes]
      · refine Or.inr ⟨by dsimp only [detOpt]; simp [hb1, hb2], fun z => ?_⟩
        obtain ⟨hθ_lt, _⟩ := hN₀ x.length (le_of_not_gt hb2) (lt_of_not_ge hb1)
        have hθ_m : evalTheta x ≤ S.m (scaleStr x) := by
          dsimp only [evalTheta, genBase, genClogT, genLen, scaleStr] at *; omega
        have hsnd := (PaddedKt.slice_isErrorless_mktp (t := 1)
          (k_conf := 256 * (S.m (scaleStr x) + 1) ^ 4) hH hθ_m).2
        obtain ⟨p_x, t_x, _, hp_run, hopt⟩ := exists_length_add_clog_eq_levinKtNat x
        have hkt_le : levinKtNat x ≤ s₁ x.length := levinKtNat_le_iff.mpr hyes
        have hp_le : p_x.length ≤ s₁ x.length := by omega
        have ht_clog : Nat.clog 2 (t_x + 1) ≤ s₁ x.length + 1 :=
          (clog_two_succ_le t_x).trans (by omega)
        have hmin_in : (⟨x, t_x, s₁ x.length⟩ : MINKT.Instance) ∈ MINKT :=
          MINKT.mk_mem_iff.mpr (timeBoundedAt_le_natCast_iff.mpr ⟨p_x, hp_le, hp_run⟩)
        have hT_out_le :
            Nat.clog 2 (C_genL * (2 ^ max (scaleStr x).size (Nat.clog 2 (t_x + 1))) ^ D_genL *
              (2 * (scaleStr x).size + 2 * s₁ x.length + 2 * Nat.clog 2 (t_x + 1) +
                S.ℓ (scaleStr x) + 3 + 1) ^ D_genL) ≤
              genClogT S C_g D_g scaleStr (fun y => s₁ y.length) (fun y => s₁ y.length + 1) x :=
          (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
            (generator_time_le_two_pow_genClogT S (le_max_right _ _) (le_max_right _ _)
              scaleStr (fun y => s₁ y.length) (fun y => s₁ y.length + 1) x ht_clog)
        refine hsnd _ ((hgen_list (r := scaleStr x) (t_in := t_x) (s_in := s₁ x.length) (x := x)
          z hmin_in).trans (Nat.cast_le.mpr ?_))
        have hcg : c_genL ≤ c_g := le_max_right _ _
        dsimp only [evalTheta, genBase]
        omega
  · intro x hx
    have hno : (s₂ x.length : ℕ∞) < levinKt x := by
      simpa [GapMKtP.no_eq, GapMKtP.mem_noSet_iff] using hx
    have hnot_mem : levinKt x > s₁ x.length := (Nat.cast_le.mpr (hs x.length)).trans_lt hno
    have hnot_hb1 : ¬ (x.length + copyOverhead + Nat.clog 2 (x.length + 1) ≤ s₁ x.length) :=
      fun hle => not_lt_of_ge ((levinKt_le_length_add x).trans (Nat.cast_le.mpr hle)) hnot_mem
    by_cases hb2 : x.length < N₀
    · refine Or.inl ?_
      dsimp only [detOpt]
      simp [hnot_hb1, hb2, decSmallMKtP,
        @decide_eq_false (levinKt x ≤ s₁ x.length) (Classical.propDecidable _)
          (not_le.mpr hnot_mem)]
    · refine Or.inr ⟨by dsimp only [detOpt]; simp [hnot_hb1, hb2], ?_⟩
      obtain ⟨hθ_lt, hs₂_le⟩ := hN₀ x.length (le_of_not_gt hb2) (lt_of_not_ge hnot_hb1)
      let r := scaleStr x
      let m_val := S.m r
      let θ := evalTheta x
      have hθ_lt' : θ + 2 < S.m r := hθ_lt
      obtain ⟨prog, T, hprog_len, hT_le, hprog_run⟩ :=
        hdist (θ := θ) (padExp := 0) (m := m_val) (Nat.zero_le _)
      have hprog_len' : prog.length ≤ C_prog * (θ.size + 1) ^ 2 := by
        simpa only [Nat.size_zero, Nat.add_zero] using hprog_len
      have hT_le' : T ≤ C_time * (m_val + θ.size + 1) ^ D_time := by
        simpa only [pow_zero, one_pow, mul_one, Nat.size_zero, Nat.add_zero] using hT_le
      have hprog_neg : ∀ y : Fin m_val → Bool,
          [!decide (H (PaddedKt.encode θ (List.ofFn y) 1, 256 * (m_val + 1) ^ 4) = some false)] ∈
            universalTMRunFor (delimit prog ++ List.ofFn y) T := by
        simpa only [pow_zero] using hprog_run
      obtain ⟨hθ_gap, hsnd₁, hsnd₂, hnone', hdec⟩ :=
        nwSlice_setup (Q := fun s => levinKt s ≤ θ) S hH (t := 1) hθ_lt'
          (fun h => PaddedKt.encode_ofFn_mem_paddedMKtP_iff h)
          (hReg.listDecodes x.length)
      let progLen_ub := C_prog * (θ.size + 1) ^ 2
      let T_ub := C_time * (m_val + θ.size + 1) ^ D_time
      let B_kt_raw := recBoundBase S r prog.length T +
        Nat.clog 2 (recTime S p_rec r prog.length T) + c_rec
      let B_kt_ub := recBoundBase S r progLen_ub T_ub +
        Nat.clog 2 (recTime S p_rec r progLen_ub T_ub) + c_rec
      obtain ⟨hB_base, ht_min_le⟩ := recBoundBase_and_recTime_mono S r hp_mono
        (p₂ := progLen_ub) (T₂ := T_ub) hprog_len' hT_le'
      have hB_le : B_kt_raw ≤ B_kt_ub := by
        have hcl := Nat.clog_mono_right 2 ht_min_le
        dsimp only [B_kt_raw, B_kt_ub]; omega
      let x' : BitString (S.msgLen r) := BitString.ofList (S.msgLen r) x
      have hB_lt : (B_kt_raw : ℕ∞) < levinKt (List.ofFn x') := by
        by_contra hle
        push Not at hle
        have htake_bound := htake (y := List.ofFn x') (n := x.length) (B := B_kt_ub)
          (hle.trans (Nat.cast_le.mpr hB_le))
        rw [take_ofFn_ofList_self (hReg.msgLen_ge x.length)] at htake_bound
        exact not_lt_of_ge (htake_bound.trans (Nat.cast_le.mpr hs₂_le)) hno
      exact (hgap (r := r) (T := T) (θ := θ) (k := 2) (s₁ := s₁ x.length) (prog := prog)
        (δ := 1 / 4) (α := 1 / 4) (x := x') hprog_neg hθ_gap hsnd₁ hsnd₂ hnone' hdec).2 hB_lt

/-! ### Concrete Non-Vacuous Regimes on `sudanHadamardNWScheme` -/

/-- Concrete superlinear `GapMINKT` size gap paired with `sudanHadamardNWScheme`. -/
@[expose] def sudanHadamardSigma (n s : ℕ) : ℕ :=
  64 * (n / Nat.clog 2 (n + 16)) + (s + 1) * Nat.clog 2 (n + 16) + (Nat.clog 2 (n + 16)) ^ 3

/-- Concrete slightly superpolynomial `GapMINKT` time gap paired with
`sudanHadamardNWScheme`. -/
@[expose] def sudanHadamardTau (n t : ℕ) : ℕ :=
  (n + t + 2) ^ (Nat.clog 2 (Nat.clog 2 (n + 16) + 2) + 4)

/-- Concrete `GapMKtP` YES-threshold `n / ⌈log₂(n + 16)⌉²` paired with
`sudanHadamardNWScheme`. -/
@[expose] def sudanHadamardS₁ (n : ℕ) : ℕ :=
  n / (Nat.clog 2 (n + 16) ^ 2)

/-- Concrete `GapMKtP` NO-threshold paired with `sudanHadamardNWScheme`. -/
@[expose] def sudanHadamardS₂ (n : ℕ) : ℕ :=
  max (sudanHadamardS₁ n) (n / Nat.clog 2 (Nat.clog 2 (n + 16) + 2))

theorem le_sudanHadamardSigma (n s : ℕ) : s ≤ sudanHadamardSigma n s := by
  have hL : 1 ≤ Nat.clog 2 (n + 16) := Nat.clog_pos Nat.one_lt_two (by omega)
  have h1 : s ≤ (s + 1) * Nat.clog 2 (n + 16) :=
    le_trans (Nat.le_succ s) (Nat.le_mul_of_pos_right (s + 1) hL)
  dsimp only [sudanHadamardSigma]
  omega

theorem le_sudanHadamardTau (n t : ℕ) : t ≤ sudanHadamardTau n t := by
  have h := Nat.le_self_pow (by omega : Nat.clog 2 (Nat.clog 2 (n + 16) + 2) + 4 ≠ 0) (n + t + 2)
  dsimp only [sudanHadamardTau]
  omega

theorem succ_le_sudanHadamardTau (n t : ℕ) : n + 1 ≤ sudanHadamardTau n t := by
  have h := Nat.le_self_pow (by omega : Nat.clog 2 (Nat.clog 2 (n + 16) + 2) + 4 ≠ 0) (n + t + 2)
  dsimp only [sudanHadamardTau]
  omega

theorem sudanHadamardS₁_le_sudanHadamardS₂ (n : ℕ) : sudanHadamardS₁ n ≤ sudanHadamardS₂ n :=
  le_max_left _ _

private theorem add_two_sq_le (a b : ℕ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b)]

private theorem add_three_sq_le (a b c : ℕ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - c), sq_nonneg ((b : ℤ) - c)]

private theorem pow_five_le_two_pow_pred {k : ℕ} (hk : 25 ≤ k) : k ^ 5 ≤ 2 ^ (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hprev := ih (by omega)
    have hsub : 25 + (d + 1) - 1 = (25 + d - 1) + 1 := by omega
    rw [hsub, pow_succ' 2]
    have hm : 25 ≤ 25 + d := by omega
    have hm2 : 25 * (25 + d) ≤ (25 + d) ^ 2 := by nlinarith
    have hm3 : 25 * (25 + d) ^ 2 ≤ (25 + d) ^ 3 := by nlinarith
    have hm4 : 25 * (25 + d) ^ 3 ≤ (25 + d) ^ 4 := by nlinarith
    have hstep : (25 + (d + 1)) ^ 5 ≤ 2 * (25 + d) ^ 5 := by nlinarith
    exact hstep.trans (Nat.mul_le_mul_left 2 hprev)

private theorem sq_add_sixteen_le_two_pow_pred {k : ℕ} (hk : 10 ≤ k) :
    k ^ 2 + 16 ≤ 2 ^ (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => decide
  | succ d ih =>
    have hprev := ih (by omega)
    have hsub : 10 + (d + 1) - 1 = (10 + d - 1) + 1 := by omega
    rw [hsub, pow_succ' 2]
    have hstep : (10 + (d + 1)) ^ 2 + 16 ≤ 2 * ((10 + d) ^ 2 + 16) := by nlinarith
    exact hstep.trans (Nat.mul_le_mul_left 2 hprev)

private theorem clog_two_le_log_two_add_one (n : ℕ) : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le

private theorem mul_clog_two_le_of_ge {C m : ℕ} (hm : 8 * C * C + 4 * C ≤ m) :
    C * Nat.clog 2 m ≤ m := by
  have h1 := Nat.mul_log_le_add_sq Nat.one_lt_two (2 * C) m
  have h2 := clog_two_le_log_two_add_one m
  nlinarith

private theorem size_le_clog_two_succ (a : ℕ) : a.size ≤ Nat.clog 2 (a + 1) :=
  Nat.size_le.mpr ((Nat.lt_succ_self a).trans_le (Nat.le_pow_clog Nat.one_lt_two (a + 1)))

private theorem clog_two_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b :=
  (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two a) (Nat.le_pow_clog Nat.one_lt_two b))

private theorem clog_two_add_sixteen_ge {M n : ℕ} (hn : 2 ^ M ≤ n) :
    M ≤ Nat.clog 2 (n + 16) :=
  ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ M < n + 16)).le

private theorem mul_clog_pow_four_le {C n : ℕ} (hn : 2 ^ (max 25 (C + 2)) ≤ n) :
    C * (Nat.clog 2 (n + 16)) ^ 4 ≤ n := by
  set L := Nat.clog 2 (n + 16)
  have hL : max 25 (C + 2) ≤ L := clog_two_add_sixteen_ge hn
  have h25 : 25 ≤ L := le_trans (le_max_left _ _) hL
  have hC : C + 2 ≤ L := le_trans (le_max_right _ _) hL
  have hpow : L ^ 5 ≤ 2 ^ (L - 1) := pow_five_le_two_pow_pred h25
  have hlt : 2 ^ (L - 1) < n + 16 := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 16)
  have hL4 : 16 ≤ L ^ 4 := by
    have hL2 : 25 * 25 ≤ L ^ 2 := by nlinarith
    nlinarith
  have hmul : (C + 2) * L ^ 4 ≤ L ^ 5 := by
    calc (C + 2) * L ^ 4 ≤ L * L ^ 4 := Nat.mul_le_mul_right _ hC
      _ = L ^ 5 := by ring
  nlinarith

private theorem sqrt_div_clog_ge {B n : ℕ} (hn : 2 ^ (max 25 (4 * Nat.clog 2 (B + 2) + 12)) ≤ n) :
    B ≤ Nat.sqrt (n / Nat.clog 2 (n + 16)) := by
  set L := Nat.clog 2 (n + 16)
  have hL : max 25 (4 * Nat.clog 2 (B + 2) + 12) ≤ L := clog_two_add_sixteen_ge hn
  have hL_pos : 0 < L := by omega
  have hL_pow : L < 2 ^ (L / 4 + 2) := by
    have hq : L / 4 + 1 ≤ 2 ^ (L / 4) := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hB_pow : B ^ 2 + 1 ≤ 2 ^ (2 * Nat.clog 2 (B + 2) + 1) := by
    have hB : B ≤ 2 ^ Nat.clog 2 (B + 2) :=
      (Nat.le_add_right B 2).trans (Nat.le_pow_clog Nat.one_lt_two _)
    have hsq : B ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (B + 2)) := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hB 2
    rw [pow_succ' 2]
    have := Nat.one_le_two_pow (n := 2 * Nat.clog 2 (B + 2))
    omega
  have hexp : 2 * Nat.clog 2 (B + 2) + 1 + (L / 4 + 2) ≤ L - 1 := by omega
  have hprod : (B ^ 2 + 1) * L ≤ 2 ^ (L - 1) := by
    calc (B ^ 2 + 1) * L
        ≤ 2 ^ (2 * Nat.clog 2 (B + 2) + 1) * 2 ^ (L / 4 + 2) := Nat.mul_le_mul hB_pow hL_pow.le
      _ = 2 ^ (2 * Nat.clog 2 (B + 2) + 1 + (L / 4 + 2)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right two_pos hexp
  have hlt : 2 ^ (L - 1) < n + 16 := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 16)
  rw [add_mul, one_mul] at hprod
  have hmul : B ^ 2 * L ≤ n := by omega
  exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hL_pos).mpr (by simpa only [sq] using hmul))

private theorem sudanHadamard_msgLen_ge_of_sqrt_le {n r : ℕ}
    (hr : Nat.sqrt (n / Nat.clog 2 (n + 16)) ≤ r) : n ≤ sudanHadamardNWScheme.msgLen r := by
  set L := Nat.clog 2 (n + 16)
  have hL_pos : 0 < L := Nat.clog_pos Nat.one_lt_two (by omega)
  have hm_lo : (r + 2000) ^ 2 ≤ sudanHadamardNWScheme.m r := (sudanHadamardNWScheme_m_bounds r).1
  have hdiv_lt : n / L < sudanHadamardNWScheme.m r := by
    have hsq := Nat.lt_succ_sqrt (n / L)
    have hr1 : Nat.sqrt (n / L) + 1 ≤ r + 2000 := by omega
    nlinarith
  have hn_le : n ≤ sudanHadamardNWScheme.m r * L := by
    have hlt := Nat.lt_mul_div_succ n hL_pos
    have h1 : n / L + 1 ≤ sudanHadamardNWScheme.m r := hdiv_lt
    nlinarith
  have hL_le_m : L ≤ sudanHadamardNWScheme.m r := by
    by_contra hlt
    push Not at hlt
    have h10 : 10 ≤ L := by nlinarith
    have hpow := sq_add_sixteen_le_two_pow_pred h10
    have hclog : 2 ^ (L - 1) < n + 16 := by
      simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n + 16)
    nlinarith
  have h16_le : n + 16 ≤ 12288 * sudanHadamardNWScheme.m r ^ 5 := by
    have hm1 : 1 ≤ sudanHadamardNWScheme.m r := by nlinarith
    have hm2 : sudanHadamardNWScheme.m r ^ 2 ≤ sudanHadamardNWScheme.m r ^ 5 :=
      Nat.pow_le_pow_right hm1 (by decide)
    nlinarith
  have hL_clog : L ≤ Nat.clog 2 (12288 * sudanHadamardNWScheme.m r ^ 5) :=
    Nat.clog_mono_right 2 h16_le
  have hmsg := sudanHadamardNWScheme_msgLen_ge r
  nlinarith

private theorem four_mul_ell_le_of_ge {r ℓ : ℕ} (hr : 8000000 ≤ r)
    (hℓ : ℓ ≤ (144 + 60 * Nat.clog 2 (r + 2000)) * (2 * (r + 2000))) :
    4 * ℓ ≤ (r + 2000) ^ 2 := by
  have hcl : 960 * Nat.clog 2 (r + 2000) ≤ r + 2000 := mul_clog_two_le_of_ge (by omega)
  have hlin : 8 * (144 + 60 * Nat.clog 2 (r + 2000)) ≤ r + 2000 := by omega
  nlinarith

private theorem poly_eval_le_sum_mul_pow (p : Polynomial ℕ) (x : ℕ) :
    p.eval x ≤ (p.sum fun _ c => c) * (x + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (Nat.le_succ x) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos x) (Polynomial.le_natDegree_of_mem_supp i hi))

/-- Non-vacuity of `sudanHadamardSigma`: for all sufficiently large `n`,
`sudanHadamardSigma n (n / ⌈log₂(n + 16)⌉²) < n` (in particular `sudanHadamardSigma n 0 < n`). -/
theorem exists_sudanHadamardSigma_lt :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → sudanHadamardSigma n (n / (Nat.clog 2 (n + 16) ^ 2)) < n := by
  refine ⟨2 ^ 132, fun n hn => ?_⟩
  set L := Nat.clog 2 (n + 16)
  have hL : 132 ≤ L := clog_two_add_sixteen_ge hn
  have hdiv1 : L * (n / L) ≤ n := Nat.mul_div_le n L
  have hdiv2 : L * (n / L ^ 2) ≤ n / L := by
    rw [sq, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le (n / L) L
  have h65 : 65 * (n / L) * 2 ≤ n := by nlinarith
  have hcube : 4 * (L + L ^ 3) ≤ n := by
    have h4 := mul_clog_pow_four_le (C := 8)
      (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn)
    change 8 * L ^ 4 ≤ n at h4
    have h1 : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
    have h3 : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hn_pos : 0 < n := lt_of_lt_of_le (by decide) hn
  dsimp only [sudanHadamardSigma]
  nlinarith

/-- Non-vacuity of `(sudanHadamardS₁, sudanHadamardS₂)`: for all sufficiently large `n`,
`0 < s₁(n) < s₂(n) < n`. -/
theorem exists_sudanHadamardS₁_lt_S₂_lt :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      0 < sudanHadamardS₁ n ∧ sudanHadamardS₁ n < sudanHadamardS₂ n ∧ sudanHadamardS₂ n < n := by
  refine ⟨2 ^ 30, fun n hn => ?_⟩
  set L := Nat.clog 2 (n + 16)
  set LL := Nat.clog 2 (L + 2)
  have hL : 30 ≤ L := clog_two_add_sixteen_ge hn
  have hLL_ge : 5 ≤ LL :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 4 < L + 2)
  have hLL_le : LL ≤ L := by
    have hL5 : L + 2 ≤ L ^ 5 := by
      have h1 : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
      have h2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    have hpow := pow_five_le_two_pow_pred (by omega : 25 ≤ L)
    have hmono : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega)
  have h4 := mul_clog_pow_four_le (C := 4) (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn)
  change 4 * L ^ 4 ≤ n at h4
  have hL2_le : L ^ 2 ≤ n := by
    have h2 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hs1_pos : 0 < n / L ^ 2 := Nat.div_pos hL2_le (by positivity)
  have hs1_lt_s2 : n / L ^ 2 < n / LL := by
    have hprod : (n / L ^ 2 + 1) * LL ≤ n := by
      have hdiv : L ^ 2 * (n / L ^ 2) ≤ n := Nat.mul_div_le n (L ^ 2)
      have hL2_ge : 2 * LL ≤ L ^ 2 := by nlinarith
      have h1 : 2 * ((n / L ^ 2) * LL) ≤ n := by nlinarith
      have h2 : 2 * LL ≤ n := by
        have h1' : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
        omega
      rw [add_mul, one_mul]
      omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < LL)).mpr hprod
  have hs1_lt_n : n / L ^ 2 < n := Nat.div_lt_self (by omega) (by nlinarith)
  have hs2_lt_n : n / LL < n := Nat.div_lt_self (by omega) (by omega)
  refine ⟨hs1_pos, lt_of_lt_of_le hs1_lt_s2 (le_max_right _ _), max_lt hs1_lt_n hs2_lt_n⟩

private theorem sudanHadamard_log_bounds {n r m L_sz k : ℕ}
    (hm_lo : (r + 2000) ^ 2 ≤ m) (hm_lin : m ≤ 2 ^ k * n)
    (hL_ub : L_sz ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3) :
    let L := Nat.clog 2 (n + 16)
    m ≤ 2 ^ (L + k) ∧ Nat.clog 2 (m + 1) ≤ L + k + 1 ∧ Nat.clog 2 m ≤ L + k + 1 ∧
      r.size ≤ L + k + 1 ∧ Nat.clog 2 L_sz ≤ 3 * L + 3 * k + 14 := by
  set L := Nat.clog 2 (n + 16)
  have hn16 : n ≤ 2 ^ L := (Nat.le_add_right n 16).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have hm_pow : m ≤ 2 ^ (L + k) := by
    calc m ≤ 2 ^ k * n := hm_lin
      _ ≤ 2 ^ k * 2 ^ L := Nat.mul_le_mul_left _ hn16
      _ = 2 ^ (L + k) := by rw [pow_add, mul_comm]
  have hclog_m1 : Nat.clog 2 (m + 1) ≤ L + k + 1 := by
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    rw [pow_succ']
    have := Nat.one_le_two_pow (n := L + k)
    omega
  have hclog_m : Nat.clog 2 m ≤ L + k + 1 :=
    (Nat.clog_mono_right 2 (Nat.le_succ m)).trans hclog_m1
  have hr_size : r.size ≤ L + k + 1 := by
    have hr_le_m : r ≤ m :=
      le_trans (by omega : r ≤ r + 2000)
        ((Nat.le_self_pow (by decide) (r + 2000)).trans hm_lo)
    exact (size_le_clog_two_succ r).trans
      ((Nat.clog_mono_right 2 (Nat.add_le_add_right hr_le_m 1)).trans hclog_m1)
  have hclog_L : Nat.clog 2 L_sz ≤ 3 * L + 3 * k + 14 := by
    have h4m : 4 * (r + 2000) ^ 2 ≤ 4 * 2 ^ (L + k) :=
      (Nat.mul_le_mul_left 4 hm_lo).trans (Nat.mul_le_mul_left 4 hm_pow)
    have hL_pow : L_sz ≤ 2 ^ (3 * L + 3 * k + 14) := by
      calc L_sz ≤ 256 * (4 * (r + 2000) ^ 2) ^ 3 := hL_ub
        _ ≤ 256 * (4 * 2 ^ (L + k)) ^ 3 :=
            Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left h4m 3)
        _ = 2 ^ 14 * (2 ^ (L + k)) ^ 3 := by ring
        _ = 2 ^ (3 * L + 3 * k + 14) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hL_pow
  exact ⟨hm_pow, hclog_m1, hclog_m, hr_size, hclog_L⟩

private theorem sudanHadamard_arg_tmin_pow (p_rec : Polynomial ℕ)
    {n nonT T_step E K : ℕ} (hT_pow : T_step + 1 ≤ 2 ^ (E + 1))
    (hnonT : nonT ≤ K * (n + 16)) :
    let L := Nat.clog 2 (n + 16)
    let K_arg := Nat.clog 2 K + 6
    let C_p := p_rec.sum (fun _ c => c) + 1
    p_rec.eval (nonT + T_step) + 1 ≤
      2 ^ (Nat.clog 2 (C_p + 1) + p_rec.natDegree * (E + L + K_arg)) := by
  set L := Nat.clog 2 (n + 16)
  set K_arg := Nat.clog 2 K + 6
  set C_p := p_rec.sum (fun _ c => c) + 1
  set arg := nonT + T_step
  have hnonT_pow : nonT ≤ 2 ^ (L + Nat.clog 2 K) := by
    rw [pow_add, mul_comm (2 ^ L)]
    exact hnonT.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
      (Nat.le_pow_clog Nat.one_lt_two _))
  have harg_pow : arg + 1 ≤ 2 ^ (E + L + K_arg) := by
    have h1 : 2 ^ (L + Nat.clog 2 K) ≤ 2 ^ (E + L + K_arg - 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    have h2 : T_step + 1 ≤ 2 ^ (E + L + K_arg - 1) :=
      hT_pow.trans (Nat.pow_le_pow_right two_pos (by omega))
    have h3 : 2 ^ (E + L + K_arg) = 2 * 2 ^ (E + L + K_arg - 1) := by
      have hpos : 1 ≤ E + L + K_arg := by omega
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega
  have hp := poly_eval_le_sum_mul_pow p_rec arg
  have hpos : 1 ≤ (arg + 1) ^ p_rec.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos arg)
  have ht_le : p_rec.eval arg + 1 ≤ (C_p + 1) * (arg + 1) ^ p_rec.natDegree := by
    change p_rec.eval arg + 1 ≤
      ((p_rec.sum fun _ c => c) + 1 + 1) * (arg + 1) ^ p_rec.natDegree
    rw [add_mul, one_mul, add_mul, one_mul]
    omega
  calc p_rec.eval arg + 1
      ≤ 2 ^ Nat.clog 2 (C_p + 1) * (2 ^ (E + L + K_arg)) ^ p_rec.natDegree :=
        ht_le.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
          (Nat.pow_le_pow_left harg_pow p_rec.natDegree))
    _ = 2 ^ (Nat.clog 2 (C_p + 1) + p_rec.natDegree * (E + L + K_arg)) := by
        rw [← pow_mul, ← pow_add, mul_comm _ p_rec.natDegree]

private theorem sudanHadamard_minkt_tau_le
    {p_rec : Polynomial ℕ} {C_gen D_gen C_prog C_time D_time C_take D_take c_take : ℕ}
    {n t s r m L_sz k_t len padExp θ progLen T_step B_uncond : ℕ}
    (hn : 2 ^ 25 ≤ n) (hs : s < n + copyOverhead)
    (hm_lo : (r + 2000) ^ 2 ≤ m) (hm_lin : m ≤ 256 * n) (hlen : len ≤ m)
    (hθ_size : θ.size ≤ 2 * Nat.clog 2 (n + 16))
    (hpadExp_size : padExp.size ≤ 2 * Nat.clog 2 (n + 16))
    (hprogLen : progLen ≤ 25 * C_prog * Nat.clog 2 (n + 16) ^ 2)
    (hclog_m : Nat.clog 2 m ≤ Nat.clog 2 (n + 16) + 9)
    (hclog_L : Nat.clog 2 L_sz ≤ 3 * Nat.clog 2 (n + 16) + 38)
    (hr_size : r.size ≤ Nat.clog 2 (n + 16) + 9)
    (hpadExp_eq : padExp = max (Nat.clog 2 (m + 1))
      (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1)))
    (hk_t_eq : k_t = Nat.clog 2 (t + 1))
    (hTstep_eq : T_step = C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time)
    (hM_bounds : 2 * (C_gen + 1) ≤ n + t + 2 ∧ 50 * C_prog + 2000 ≤ n + t + 2 ∧
      C_time + (p_rec.sum fun _ c => c) + 1 + C_take + copyOverhead + 1000 ≤ n + t + 2)
    (hLL_ge : (p_rec.natDegree * ((4 * D_gen + 4) * D_time + 4) + 5) * D_take + 1 ≤
      Nat.clog 2 (Nat.clog 2 (n + 16) + 2))
    (hσ_le : B_uncond + 2 * n.size +
      2 * Nat.clog 2 (p_rec.eval (2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m +
        Nat.clog 2 L_sz) + 1 + (2 * progLen + 1 + T_step)) + 1) + c_take ≤
      sudanHadamardSigma n s) :
    let t_min := p_rec.eval (2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m +
      Nat.clog 2 L_sz) + 1 + (2 * progLen + 1 + T_step))
    let k_tmin := Nat.clog 2 (t_min + 1)
    C_take * (2 ^ max n.size k_tmin) ^ D_take *
      (2 * n.size + 2 * k_tmin + B_uncond + 4) ^ D_take ≤ sudanHadamardTau n t := by
  dsimp only
  set L := Nat.clog 2 (n + 16)
  set M := n + t + 2
  set C_p := (p_rec.sum fun _ c => c) + 1
  set d_p := p_rec.natDegree
  set E₁ := (4 * D_gen + 4) * D_time + 4
  set arg := 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
    (2 * progLen + 1 + T_step)
  set t_min := p_rec.eval arg
  set k_tmin := Nat.clog 2 (t_min + 1)
  have hM1000 : 1000 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hL25 : 25 ≤ L := clog_two_add_sixteen_ge hn
  have h4 := mul_clog_pow_four_le (C := 2) (n := n)
    (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn)
  change 2 * L ^ 4 ≤ n at h4
  have hL_le_n : L ≤ n := by
    have : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
    omega
  have hmul_M2 (k x : ℕ) (hk : k ≤ M) (hx : x ≤ k * M) : x ≤ M ^ 2 :=
    hx.trans ((Nat.mul_le_mul_right M hk).trans_eq (sq M).symm)
  have hpad_M : 2 ^ padExp ≤ M ^ (4 * D_gen + 2) := by
    have hm1_M : 2 ^ Nat.clog 2 (m + 1) ≤ M ^ 2 := hmul_M2 514 _ (by omega)
      ((Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero m)).trans (by omega))
    have hrmax_M : 2 ^ max r.size k_t ≤ M ^ 2 := by
      rcases max_cases r.size k_t with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]
        have hr_le_m : r ≤ m :=
          le_trans (by omega : r ≤ r + 2000) ((Nat.le_self_pow (by decide) (r + 2000)).trans hm_lo)
        exact hmul_M2 514 _ (by omega) ((Nat.two_pow_size_le r).trans (by omega))
      · rw [heq, hk_t_eq]
        exact hmul_M2 2 _ hM2
          ((Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero t)).trans (by omega))
    have hlen_M : 2 ^ Nat.clog 2 (len + 1) ≤ M ^ 2 := hmul_M2 514 _ (by omega)
      ((Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero len)).trans (by omega))
    have hC_M : 2 ^ Nat.clog 2 C_gen ≤ M := (Nat.two_pow_clog_two_le C_gen).trans hM_bounds.1
    rw [hpadExp_eq]
    rcases le_total (Nat.clog 2 (m + 1))
        (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1)) with h | h
    · rw [max_eq_right h, pow_add, pow_add, mul_comm D_gen, mul_comm D_gen, pow_mul, pow_mul]
      calc 2 ^ Nat.clog 2 C_gen * (2 ^ max r.size k_t) ^ D_gen *
            (2 ^ Nat.clog 2 (len + 1)) ^ D_gen
          ≤ M * (M ^ 2) ^ D_gen * (M ^ 2) ^ D_gen := by gcongr
        _ = M ^ (4 * D_gen + 1) := by
            rw [← pow_mul]
            ring
        _ ≤ M ^ (4 * D_gen + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    · rw [max_eq_left h]
      exact hm1_M.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hTstep_M : T_step ≤ M ^ ((4 * D_gen + 4) * D_time + 1) := by
    have hsum_M : m + θ.size + padExp.size + 1 ≤ M ^ 2 := hmul_M2 265 _ (by omega) (by omega)
    rw [hTstep_eq]
    calc C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time
        ≤ M * (M ^ (4 * D_gen + 2)) ^ D_time * (M ^ 2) ^ D_time := by
          gcongr
          omega
      _ = M ^ ((4 * D_gen + 4) * D_time + 1) := by
          rw [← pow_mul, ← pow_mul]
          ring
  have harg_M : arg + 1 ≤ M ^ E₁ := by
    have hnonT_M :
        2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
          (2 * progLen + 1) + 1 ≤ M ^ 3 := by
      have h1 : 2 * progLen ≤ 50 * C_prog * M ^ 2 := by
        have hLM : L ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
        calc 2 * progLen ≤ 2 * (25 * C_prog * L ^ 2) := Nat.mul_le_mul_left 2 hprogLen
          _ = 50 * C_prog * L ^ 2 := by ring
          _ ≤ 50 * C_prog * M ^ 2 := Nat.mul_le_mul_left _ hLM
      have h2 : 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 3 ≤
          2000 * M ^ 2 := by
        have hM_sq : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
        have hlin : 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 3 ≤
            2000 * M := by omega
        exact hlin.trans (Nat.mul_le_mul_left 2000 hM_sq)
      calc 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
            (2 * progLen + 1) + 1
          ≤ (50 * C_prog + 2000) * M ^ 2 := by
            rw [add_mul]
            omega
        _ ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hM_bounds.2.1
        _ = M ^ 3 := by ring
    have h3_le : M ^ 3 ≤ M ^ ((4 * D_gen + 4) * D_time + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hT_le : T_step ≤ M ^ ((4 * D_gen + 4) * D_time + 3) :=
      hTstep_M.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2mul : 2 * M ^ ((4 * D_gen + 4) * D_time + 3) ≤ M ^ E₁ := by
      calc 2 * M ^ ((4 * D_gen + 4) * D_time + 3)
          ≤ M * M ^ ((4 * D_gen + 4) * D_time + 3) := Nat.mul_le_mul_right _ hM2
        _ = M ^ E₁ := by
            dsimp only [E₁]
            rw [← pow_succ']
    dsimp only [arg]
    omega
  have htmin_M : t_min + 1 ≤ M ^ (d_p * E₁ + 1) := by
    have hp := poly_eval_le_sum_mul_pow p_rec arg
    have h1 : 1 ≤ (arg + 1) ^ p_rec.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos arg)
    have ht : t_min + 1 ≤ C_p * (arg + 1) ^ d_p := by
      change p_rec.eval arg + 1 ≤ ((p_rec.sum fun _ c => c) + 1) * (arg + 1) ^ p_rec.natDegree
      rw [add_mul, one_mul]
      omega
    calc t_min + 1 ≤ C_p * (arg + 1) ^ d_p := ht
      _ ≤ M * (M ^ E₁) ^ d_p := by
          gcongr
          omega
      _ = M ^ (d_p * E₁ + 1) := by rw [← pow_mul, mul_comm E₁ d_p, pow_succ']
  have hktmin_M : 2 ^ max n.size k_tmin ≤ M ^ (d_p * E₁ + 2) := by
    rcases max_cases n.size k_tmin with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]
      have h1 : 2 ^ n.size ≤ M ^ 2 := hmul_M2 2 _ hM2 ((Nat.two_pow_size_le n).trans (by omega))
      exact h1.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [heq]
      have h1 := Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero t_min)
      calc 2 ^ k_tmin ≤ 2 * M ^ (d_p * E₁ + 1) := h1.trans (Nat.mul_le_mul_left 2 htmin_M)
        _ ≤ M * M ^ (d_p * E₁ + 1) := Nat.mul_le_mul_right _ hM2
        _ = M ^ (d_p * E₁ + 2) := by rw [← pow_succ']
  have hB_M : 2 * n.size + 2 * k_tmin + B_uncond + 4 ≤ M ^ 3 := by
    have h1 : 2 * n.size + 2 * k_tmin + B_uncond + 4 ≤ sudanHadamardSigma n s + 4 := by omega
    have hdiv : n / L ≤ n := Nat.div_le_self n L
    have hL3_n : L ^ 3 ≤ n := by
      have : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have hsL : (s + 1) * L ≤ 2 * M ^ 2 := by
      calc (s + 1) * L ≤ (2 * M) * M := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * M ^ 2 := by ring
    have hlin : 64 * (n / L) + L ^ 3 + 4 ≤ M ^ 2 := hmul_M2 70 _ (by omega) (by omega)
    have h2 : sudanHadamardSigma n s + 4 ≤ M ^ 3 := by
      dsimp only [sudanHadamardSigma]
      calc 64 * (n / L) + (s + 1) * L + L ^ 3 + 4 ≤ 3 * M ^ 2 := by omega
        _ ≤ M * M ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = M ^ 3 := by ring
    exact h1.trans h2
  calc C_take * (2 ^ max n.size k_tmin) ^ D_take *
        (2 * n.size + 2 * k_tmin + B_uncond + 4) ^ D_take
      ≤ M * (M ^ (d_p * E₁ + 2)) ^ D_take * (M ^ 3) ^ D_take := by
        gcongr
        omega
    _ = M ^ ((d_p * E₁ + 5) * D_take + 1) := by
        rw [← pow_mul, ← pow_mul]
        ring
    _ ≤ sudanHadamardTau n t :=
        Nat.pow_le_pow_right (by omega) (hLL_ge.trans (Nat.le_add_right _ 4))

private theorem sudanHadamard_minkt_eventually
    (p_rec : Polynomial ℕ)
    (c_rec C_gen D_gen c_gen C_prog C_time D_time C_take D_take c_take : ℕ) :
    ∃ N₀ : ℕ, ∀ n t s : ℕ, N₀ ≤ n → 0 < t → s < n + copyOverhead → ¬ (s + 1 ≤ Nat.log 2 t) →
      let r := Nat.sqrt (n / Nat.clog 2 (n + 16)) + Nat.sqrt (16 * s)
      let k_t := Nat.clog 2 (t + 1)
      let len := 2 * r.size + 2 * s + 2 * k_t + sudanHadamardNWScheme.ℓ r + 3
      let padExp := max (Nat.clog 2 (sudanHadamardNWScheme.m r + 1))
        (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1))
      let θ := 2 * r.size + 2 * s + 2 * k_t + sudanHadamardNWScheme.ℓ r + c_gen
      let progLen := C_prog * (θ.size + padExp.size + 1) ^ 2
      let T_step := C_time * (2 ^ padExp) ^ D_time *
        (sudanHadamardNWScheme.m r + θ.size + padExp.size + 1) ^ D_time
      let B_uncond := 2 * (sudanHadamardNWScheme.m r * 2 ^ sudanHadamardNWScheme.a r +
        Nat.clog 2 (sudanHadamardNWScheme.m r) + Nat.clog 2 (sudanHadamardNWScheme.L r)) +
        4 * r.size + 2 * progLen + T_step.size + c_rec
      let t_min := p_rec.eval (2 * (2 * r.size + 1 +
        sudanHadamardNWScheme.m r * 2 ^ sudanHadamardNWScheme.a r +
        Nat.clog 2 (sudanHadamardNWScheme.m r) + Nat.clog 2 (sudanHadamardNWScheme.L r)) + 1 +
        (2 * progLen + 1 + T_step))
      let k_tmin := Nat.clog 2 (t_min + 1)
      let t_take := C_take * (2 ^ max n.size k_tmin) ^ D_take *
        (2 * n.size + 2 * k_tmin + B_uncond + 4) ^ D_take
      θ + 2 < sudanHadamardNWScheme.m r ∧
      B_uncond + 2 * n.size + 2 * k_tmin + c_take ≤ sudanHadamardSigma n s ∧
      t_take ≤ sudanHadamardTau n t := by
  let C_p := p_rec.sum (fun _ c => c) + 1
  let d_p := p_rec.natDegree
  let A_pad := D_gen + 1
  let B_pad := C_gen + 22 * D_gen + 10
  let K_arg := Nat.clog 2 (50 * C_prog + 2000) + 6
  let K_step := Nat.clog 2 (C_time + 1) + 9 * D_time
  let K_s := (1 + 2 * d_p) * D_time * A_pad + 768
  let K_L := 192000000 + 20 + 50 * C_prog + c_rec + c_take +
    (1 + 2 * d_p) * (K_step + D_time * (B_pad + 1)) +
    2 * (Nat.clog 2 (C_p + 1) + d_p * (K_arg + 1)) + 200
  let E_final := (d_p * ((4 * D_gen + 4) * D_time + 4) + 5) * D_take + 1
  let B_r := 8000000 + c_gen
  let L_req := max 25 (max (4 * Nat.clog 2 (B_r + 2) + 12) (max K_s (max K_L
    (max (Nat.clog 2 (3 * (A_pad + B_pad) + 1) + 12) (max (2 ^ E_final)
      (max (192 * copyOverhead + 48000000) (max (2 * (C_gen + 1)) (max (50 * C_prog + 2000)
        (C_time + C_p + C_take + copyOverhead + 1000)))))))))
  refine ⟨2 ^ L_req, fun n t s hn _ hs hnotlog => ?_⟩
  dsimp only
  have hL_ge : L_req ≤ Nat.clog 2 (n + 16) := clog_two_add_sixteen_ge hn
  have hn_ge : L_req ≤ n := le_trans Nat.lt_two_pow_self.le hn
  simp only [L_req, max_le_iff] at hL_ge hn_ge
  obtain ⟨hL25, _, hKs_le, hKL_le, hAB_le, h2E_le, _, _, _, _⟩ := hL_ge
  obtain ⟨_, _, _, _, _, _, hn_const, hn_Cgen, hn_Cprog, hn_Misc⟩ := hn_ge
  have hn25 : 2 ^ 25 ≤ n :=
    le_trans (Nat.pow_le_pow_right two_pos (le_max_left _ _)) hn
  have hr_ge_raw : B_r ≤ Nat.sqrt (n / Nat.clog 2 (n + 16)) :=
    sqrt_div_clog_ge (B := B_r) (le_trans (Nat.pow_le_pow_right two_pos
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hn)
  have h4_1 : 1 * Nat.clog 2 (n + 16) ^ 4 ≤ n :=
    mul_clog_pow_four_le (C := 1) (n := n)
      (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn25)
  clear hn
  -- Abstract all chained expressions into opaque variables so `omega` never expands them.
  generalize hr_def : Nat.sqrt (n / Nat.clog 2 (n + 16)) + Nat.sqrt (16 * s) = r
  have hm_bds := sudanHadamardNWScheme_m_bounds r
  have hℓ_ub := sudanHadamardNWScheme_ℓ_le r
  have hL_ub := sudanHadamardNWScheme_L_le r
  rw [sudanHadamardNWScheme_a r]
  generalize sudanHadamardNWScheme.m r = m at hm_bds ⊢
  generalize sudanHadamardNWScheme.ℓ r = ℓ at hℓ_ub ⊢
  generalize sudanHadamardNWScheme.L r = L_sz at hL_ub ⊢
  generalize hk_t_def : Nat.clog 2 (t + 1) = k_t
  generalize hlen_def : 2 * r.size + 2 * s + 2 * k_t + ℓ + 3 = len
  generalize hpad_def : max (Nat.clog 2 (m + 1))
    (Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1)) = padExp
  generalize hθ_def : 2 * r.size + 2 * s + 2 * k_t + ℓ + c_gen = θ
  generalize hprog_def : C_prog * (θ.size + padExp.size + 1) ^ 2 = progLen
  generalize hTstep_def : C_time * (2 ^ padExp) ^ D_time *
    (m + θ.size + padExp.size + 1) ^ D_time = T_step
  generalize hB_def : 2 * (m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) +
    4 * r.size + 2 * progLen + T_step.size + c_rec = B_uncond
  generalize harg_def : 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
    (2 * progLen + 1 + T_step) = arg
  generalize htmin_def : p_rec.eval arg = t_min
  generalize hktmin_def : Nat.clog 2 (t_min + 1) = k_tmin
  set L := Nat.clog 2 (n + 16)
  have hL_le_n : L ≤ n := by
    have : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
    omega
  have hL2_le : L ^ 2 ≤ n + 16 := by
    have : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hk_t : k_t ≤ s + 1 := by
    have hlog : Nat.log 2 t ≤ s := by omega
    rw [← hk_t_def]
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
      ((Nat.lt_pow_succ_log_self Nat.one_lt_two t).trans_le
        (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right hlog 1)))
  have hr_ge : B_r ≤ r := hr_def ▸ hr_ge_raw.trans (Nat.le_add_right _ _)
  have hr_ge_B : 8000000 + c_gen ≤ r := hr_ge
  have hm_ub : m ≤ 12 * (n / L) + 192 * s + 48000000 := by
    have hsq1 : Nat.sqrt (n / L) ^ 2 ≤ n / L := by simpa only [sq] using Nat.sqrt_le (n / L)
    have hsq2 : Nat.sqrt (16 * s) ^ 2 ≤ 16 * s := by simpa only [sq] using Nat.sqrt_le (16 * s)
    have h3 := add_three_sq_le (Nat.sqrt (n / L)) (Nat.sqrt (16 * s)) 2000
    have h4 := hm_bds.2
    rw [← hr_def] at h4
    omega
  have hm_lin : m ≤ 256 * n := by
    have := Nat.div_le_self n L
    omega
  obtain ⟨hm_pow, hclog_m1, hclog_m, hr_size, hclog_L⟩ :=
    sudanHadamard_log_bounds (k := 8) hm_bds.1 hm_lin hL_ub
  change m ≤ 2 ^ (L + 8) at hm_pow
  have hn_size : n.size ≤ L := (size_le_clog_two_succ n).trans (Nat.clog_mono_right 2 (by omega))
  have hθ_lt : θ + 2 < m := by
    have h4s : 16 * s < (r + 2000) ^ 2 := by
      calc 16 * s < (Nat.sqrt (16 * s) + 1) ^ 2 := by
            simpa only [sq] using Nat.lt_succ_sqrt (16 * s)
        _ ≤ (r + 2000) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h4ell := four_mul_ell_le_of_ge (by omega) hℓ_ub
    have h4rem : 4 * (2 * r.size + c_gen + 4) ≤ (r + 2000) ^ 2 := by
      have hrs := Nat.size_le_self r
      calc 4 * (2 * r.size + c_gen + 4) ≤ 12 * (r + 2000) := by omega
        _ ≤ (r + 2000) * (r + 2000) := Nat.mul_le_mul_right _ (by omega)
        _ = (r + 2000) ^ 2 := (sq _).symm
    omega
  have hlen_le_m : len ≤ m := by omega
  have hclog_len1 : Nat.clog 2 (len + 1) ≤ L + 9 :=
    (Nat.clog_mono_right 2 (Nat.add_le_add_right hlen_le_m 1)).trans hclog_m1
  have hpadExp_lin : padExp ≤ A_pad * s + B_pad * L := by
    have hCcl : Nat.clog 2 C_gen ≤ C_gen := clog_two_le_self _
    have hmax : max r.size k_t ≤ s + L + 10 := max_le (by omega) (by omega)
    have hD1 : D_gen * max r.size k_t ≤ D_gen * (s + L + 10) := Nat.mul_le_mul_left _ hmax
    have hD2 : D_gen * Nat.clog 2 (len + 1) ≤ D_gen * (L + 9) := Nat.mul_le_mul_left _ hclog_len1
    have hC1 : C_gen + 19 * D_gen ≤ (C_gen + 19 * D_gen) * L :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h1 : Nat.clog 2 (m + 1) ≤ A_pad * s + B_pad * L := by
      have h10 : 10 * L ≤ B_pad * L := Nat.mul_le_mul_right L (Nat.le_add_left 10 _)
      omega
    have h2 : Nat.clog 2 C_gen + D_gen * max r.size k_t + D_gen * Nat.clog 2 (len + 1) ≤
        A_pad * s + B_pad * L := by
      have hA : D_gen * s ≤ A_pad * s := Nat.mul_le_mul_right s (Nat.le_succ D_gen)
      have hB : (C_gen + 19 * D_gen) * L + D_gen * L + D_gen * L ≤ B_pad * L := by
        calc (C_gen + 19 * D_gen) * L + D_gen * L + D_gen * L
            = (C_gen + 21 * D_gen) * L := by ring
          _ ≤ B_pad * L := Nat.mul_le_mul_right L (by
              change C_gen + 21 * D_gen ≤ C_gen + 22 * D_gen + 10
              omega)
      rw [mul_add, mul_add] at hD1
      rw [mul_add] at hD2
      omega
    rw [← hpad_def]
    exact max_le h1 h2
  have hpadExp_size : padExp.size ≤ 2 * L := by
    have hAs : A_pad * s ≤ 3 * A_pad * (n + 16) := by
      calc A_pad * s ≤ A_pad * (3 * (n + 16)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * A_pad * (n + 16) := by ring
    have hBL : B_pad * L ≤ 3 * B_pad * (n + 16) := by
      calc B_pad * L ≤ B_pad * (3 * (n + 16)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * B_pad * (n + 16) := by ring
    have hpad_ub : padExp + 1 ≤ (3 * (A_pad + B_pad) + 1) * (n + 16) := by
      have heq : (3 * (A_pad + B_pad) + 1) * (n + 16) =
          3 * A_pad * (n + 16) + 3 * B_pad * (n + 16) + (n + 16) := by ring
      omega
    have hcl := (size_le_clog_two_succ padExp).trans
      ((Nat.clog_mono_right 2 hpad_ub).trans (clog_two_mul_le _ _))
    omega
  have hθ_size : θ.size ≤ 2 * L := by
    have h1 := (size_le_clog_two_succ θ).trans
      ((Nat.clog_mono_right 2 (by omega : θ + 1 ≤ m + 1)).trans hclog_m1)
    omega
  have hprogLen : progLen ≤ 25 * C_prog * L ^ 2 := by
    have h1 : θ.size + padExp.size + 1 ≤ 5 * L := by omega
    rw [← hprog_def]
    calc C_prog * (θ.size + padExp.size + 1) ^ 2
        ≤ C_prog * (5 * L) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 25 * C_prog * L ^ 2 := by ring
  set X_exp := K_step + D_time * padExp + D_time * L
  have hT_step_pow : T_step + 1 ≤ 2 ^ (X_exp + 1) := by
    have h5L_n : 5 * L ≤ n + 16 := by
      have h5L_sq : 5 * L ≤ L ^ 2 := by
        calc 5 * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
          _ = L ^ 2 := (sq L).symm
      omega
    have hsum_le : m + θ.size + padExp.size + 1 ≤ 2 ^ (L + 9) := by
      have h5L : 5 * L ≤ 2 ^ (L + 8) :=
        h5L_n.trans ((Nat.le_pow_clog Nat.one_lt_two _).trans
          (Nat.pow_le_pow_right two_pos (by omega)))
      rw [pow_succ']
      omega
    have hT_le : T_step ≤ 2 ^ X_exp := by
      rw [← hTstep_def]
      calc C_time * (2 ^ padExp) ^ D_time * (m + θ.size + padExp.size + 1) ^ D_time
          ≤ 2 ^ Nat.clog 2 (C_time + 1) * (2 ^ padExp) ^ D_time * (2 ^ (L + 9)) ^ D_time :=
            Nat.mul_le_mul
              (Nat.mul_le_mul_right _
                ((Nat.le_succ C_time).trans (Nat.le_pow_clog Nat.one_lt_two _)))
              (Nat.pow_le_pow_left hsum_le D_time)
        _ = 2 ^ X_exp := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm padExp, mul_comm (L + 9)]
            congr 1
            dsimp only [X_exp, K_step]
            ring
    rw [pow_succ']
    have := Nat.one_le_two_pow (n := X_exp)
    omega
  have hT_step_size : T_step.size ≤ X_exp + 1 :=
    (size_le_clog_two_succ T_step).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hT_step_pow)
  have hk_tmin_le : k_tmin ≤ Nat.clog 2 (C_p + 1) + d_p * (X_exp + L + K_arg) + 1 := by
    have h2p : 2 * progLen ≤ 50 * C_prog * (n + 16) := by
      calc 2 * progLen ≤ 2 * (25 * C_prog * L ^ 2) := Nat.mul_le_mul_left 2 hprogLen
        _ = 50 * C_prog * L ^ 2 := by ring
        _ ≤ 50 * C_prog * (n + 16) := Nat.mul_le_mul_left _ hL2_le
    have hnonT : 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
        (2 * progLen + 1) ≤ (50 * C_prog + 2000) * (n + 16) := by
      rw [add_mul]
      omega
    have hpow := sudanHadamard_arg_tmin_pow p_rec hT_step_pow hnonT
    have harg_eq : 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
        (2 * progLen + 1) + T_step = arg := by omega
    rw [harg_eq, htmin_def] at hpow
    rw [← hktmin_def]
    exact ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hpow).trans (Nat.le_succ _)
  have hσ_le : B_uncond + 2 * n.size + 2 * k_tmin + c_take ≤ sudanHadamardSigma n s := by
    have hX_lin : X_exp ≤ K_step + D_time * A_pad * s + D_time * (B_pad + 1) * L := by
      have h1 : D_time * padExp ≤ D_time * (A_pad * s + B_pad * L) :=
        Nat.mul_le_mul_left _ hpadExp_lin
      have h2 : D_time * (A_pad * s + B_pad * L) + D_time * L =
          D_time * A_pad * s + D_time * (B_pad + 1) * L := by ring
      dsimp only [X_exp]
      omega
    have hL_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
    have h1_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
    have hmul_L2 (c : ℕ) : c ≤ c * L ^ 2 := Nat.le_mul_of_pos_right c (by omega)
    have hmul_LL2 (c : ℕ) : c * L ≤ c * L ^ 2 := Nat.mul_le_mul_left c hL_sq
    have h2dpX : (1 + 2 * d_p) * X_exp ≤
        (1 + 2 * d_p) * D_time * A_pad * s +
          (1 + 2 * d_p) * (K_step + D_time * (B_pad + 1)) * L ^ 2 := by
      have h1 := Nat.mul_le_mul_left (1 + 2 * d_p) hX_lin
      have hK := hmul_L2 ((1 + 2 * d_p) * K_step)
      have hD := hmul_LL2 ((1 + 2 * d_p) * (D_time * (B_pad + 1)))
      have heq1 : (1 + 2 * d_p) * (K_step + D_time * A_pad * s + D_time * (B_pad + 1) * L) =
          (1 + 2 * d_p) * K_step + (1 + 2 * d_p) * D_time * A_pad * s +
            (1 + 2 * d_p) * (D_time * (B_pad + 1)) * L := by ring
      have heq2 : (1 + 2 * d_p) * (K_step + D_time * (B_pad + 1)) * L ^ 2 =
          (1 + 2 * d_p) * K_step * L ^ 2 + (1 + 2 * d_p) * (D_time * (B_pad + 1)) * L ^ 2 := by ring
      omega
    have h2dpK : 2 * (Nat.clog 2 (C_p + 1) + d_p * (L + K_arg)) ≤
        2 * (Nat.clog 2 (C_p + 1) + d_p * (K_arg + 1)) * L ^ 2 := by
      have h1 := hmul_L2 (2 * Nat.clog 2 (C_p + 1))
      have h2 := hmul_LL2 (2 * d_p)
      have h3 := hmul_L2 (2 * d_p * K_arg)
      have heq1 : 2 * (Nat.clog 2 (C_p + 1) + d_p * (L + K_arg)) =
          2 * Nat.clog 2 (C_p + 1) + 2 * d_p * L + 2 * d_p * K_arg := by ring
      have heq2 : 2 * (Nat.clog 2 (C_p + 1) + d_p * (K_arg + 1)) * L ^ 2 =
          2 * Nat.clog 2 (C_p + 1) * L ^ 2 + 2 * d_p * K_arg * L ^ 2 + 2 * d_p * L ^ 2 := by ring
      omega
    have h2k_exp : 2 * k_tmin ≤
        2 * d_p * X_exp + 2 * (Nat.clog 2 (C_p + 1) + d_p * (L + K_arg)) + 2 := by
      have heq : 2 * (d_p * (X_exp + L + K_arg)) =
          2 * d_p * X_exp + 2 * (d_p * (L + K_arg)) := by ring
      omega
    have h1dp : T_step.size + 2 * d_p * X_exp ≤ (1 + 2 * d_p) * X_exp + 1 := by
      rw [add_mul, one_mul]
      omega
    have h2p_L2 : 2 * progLen ≤ 50 * C_prog * L ^ 2 := by
      calc 2 * progLen ≤ 2 * (25 * C_prog * L ^ 2) := Nat.mul_le_mul_left 2 hprogLen
        _ = 50 * C_prog * L ^ 2 := by ring
    have hconst_L2 := hmul_L2 (192000000 + c_rec + c_take + 200)
    have h20L : 14 * L ≤ 20 * L ^ 2 :=
      (by omega : 14 * L ≤ 20 * L).trans (Nat.mul_le_mul_left 20 hL_sq)
    have hsum_le : B_uncond + 2 * n.size + 2 * k_tmin + c_take ≤
        48 * (n / L) + K_s * s + K_L * L ^ 2 := by
      have hKs_eq : K_s * s = (1 + 2 * d_p) * D_time * A_pad * s + 768 * s := by
        dsimp only [K_s]
        ring
      have hKL_eq : K_L * L ^ 2 =
          (192000000 + c_rec + c_take + 200) * L ^ 2 + 20 * L ^ 2 + 50 * C_prog * L ^ 2 +
            (1 + 2 * d_p) * (K_step + D_time * (B_pad + 1)) * L ^ 2 +
            2 * (Nat.clog 2 (C_p + 1) + d_p * (K_arg + 1)) * L ^ 2 := by
        dsimp only [K_L]
        ring
      omega
    have h1 : K_s * s ≤ (s + 1) * L :=
      ((Nat.mul_le_mul_right s hKs_le).trans_eq (mul_comm L s)).trans
        (Nat.mul_le_mul_right L (Nat.le_succ s))
    have h2 : K_L * L ^ 2 ≤ L ^ 3 := by
      calc K_L * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul_right _ hKL_le
        _ = L ^ 3 := by ring
    change B_uncond + 2 * n.size + 2 * k_tmin + c_take ≤ 64 * (n / L) + (s + 1) * L + L ^ 3
    omega
  have hLL_ge : E_final ≤ Nat.clog 2 (L + 2) :=
    ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ E_final < L + 2)).le
  have hτ_le := sudanHadamard_minkt_tau_le (p_rec := p_rec) (C_gen := C_gen) (D_gen := D_gen)
    (C_prog := C_prog) (C_time := C_time) (D_time := D_time) (C_take := C_take) (D_take := D_take)
    (c_take := c_take) hn25 hs hm_bds.1 hm_lin hlen_le_m hθ_size hpadExp_size
    hprogLen hclog_m hclog_L hr_size hpad_def.symm hk_t_def.symm hTstep_def.symm
    ⟨by omega, by omega, by omega⟩ hLL_ge (by
      rw [harg_def, htmin_def, hktmin_def]
      exact hσ_le)
  exact ⟨hθ_lt, hσ_le, by simpa only [harg_def, htmin_def, hktmin_def] using hτ_le⟩

/-- Concrete non-vacuous `GapMINKTRegime` instantiating `sudanHadamardNWScheme` with
`(sudanHadamardSigma, sudanHadamardTau)`. -/
def sudanHadamardGapMINKTRegime :
    GapMINKTRegime sudanHadamardNWScheme sudanHadamardSigma sudanHadamardTau where
  scale n s := Nat.sqrt (n / Nat.clog 2 (n + 16)) + Nat.sqrt (16 * s)
  polyTime_scale :=
    (ComputableInPolyTime.unary_sqrt.comp
      (ComputableInPolyTime.unary_div.comp
        ((ComputableInPolyTime.fst encUnary encUnary).prod
          ((ComputableInPolyTime.unary_clog_const 2).comp
            ((ComputableInPolyTime.fst encUnary encUnary).unary_add'
              (ComputableInPolyTime.const 16)))))).unary_add'
      (ComputableInPolyTime.unary_sqrt.comp
        ((ComputableInPolyTime.const 16).unary_mul' (ComputableInPolyTime.snd encUnary encUnary)))
  listDecodes _ _ := listDecodes_sudanHadamardNWScheme _
  msgLen_ge _ _ := sudanHadamard_msgLen_ge_of_sqrt_le (Nat.le_add_right _ _)
  tau_ge := succ_le_sudanHadamardTau
  regime_eventually := sudanHadamard_minkt_eventually

/-- Concrete `GapMINKT` corollary instantiating
`gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP` on `sudanHadamardGapMINKTRegime`. -/
theorem gapMINKT_sudanHadamard_mem_PromiseCoRP_of_distNP_subset_avgP (hDist : DistNP ⊆ AvgP) :
    GapMINKT sudanHadamardSigma sudanHadamardTau le_sudanHadamardSigma le_sudanHadamardTau ∈
      PromiseCoRP MINKT.enc :=
  gapMINKT_mem_PromiseCoRP_of_regime_of_distNP_subset_avgP hDist sudanHadamardGapMINKTRegime

private theorem sudanHadamard_mktp_eventually
    (p_rec : Polynomial ℕ)
    (c_rec C_gen D_gen c_gen C_prog C_time D_time D_take c_take : ℕ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → sudanHadamardS₁ n < n + copyOverhead + Nat.clog 2 (n + 1) →
      let r := Nat.sqrt (n / Nat.clog 2 (n + 16))
      let len := 2 * r.size + 2 * sudanHadamardS₁ n + 2 * (sudanHadamardS₁ n + 1) +
        sudanHadamardNWScheme.ℓ r + 3
      let clogT_ub := Nat.clog 2 C_gen + D_gen * max r.size (sudanHadamardS₁ n + 1) +
        D_gen * Nat.clog 2 (len + 1)
      let θ := 2 * r.size + 2 * sudanHadamardS₁ n + 2 * (sudanHadamardS₁ n + 1) +
        sudanHadamardNWScheme.ℓ r + clogT_ub + c_gen
      let progLen := C_prog * (θ.size + 1) ^ 2
      let T_step := C_time * (sudanHadamardNWScheme.m r + θ.size + 1) ^ D_time
      let t_min := p_rec.eval (2 * (2 * r.size + 1 +
        sudanHadamardNWScheme.m r * 2 ^ sudanHadamardNWScheme.a r +
        Nat.clog 2 (sudanHadamardNWScheme.m r) + Nat.clog 2 (sudanHadamardNWScheme.L r)) + 1 +
        (2 * progLen + 1 + T_step))
      let B_kt := 2 * (sudanHadamardNWScheme.m r * 2 ^ sudanHadamardNWScheme.a r +
        Nat.clog 2 (sudanHadamardNWScheme.m r) + Nat.clog 2 (sudanHadamardNWScheme.L r)) +
        4 * r.size + 2 * progLen + T_step.size + Nat.clog 2 t_min + c_rec
      θ + 2 < sudanHadamardNWScheme.m r ∧
      (D_take + 3) * B_kt + (D_take + 2) * n.size +
        D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) + c_take ≤ sudanHadamardS₂ n := by
  let C_p := p_rec.sum (fun _ c => c) + 1
  let d_p := p_rec.natDegree
  let K_theta := 4 * (D_gen + 4) + 1
  let K_rem := 4 * (4 * D_gen + C_gen + c_gen + 20) + 1
  let K_arg := Nat.clog 2 (100 * C_prog + 1000) + 6
  let K_t := Nat.clog 2 (C_p + 1) +
    d_p * (Nat.clog 2 (C_time + 1) + 6 * D_time + K_arg + 2) + 2
  let K_b := 128000000 + 20 + 72 * C_prog + Nat.clog 2 (C_time + 1) + 6 * D_time + K_t + c_rec + 100
  let K_lead := 64 * (D_take + 3) + 1
  let K_tot := (D_take + 3) * K_b + (D_take + 2) + 2 * D_take + c_take + 10
  let L_req := max 25 (max (4 * Nat.clog 2 (8000000 + 2) + 12) (max K_theta (max K_rem
    (max (2 * K_tot + 2) (max (8 * K_lead * K_lead + 4 * K_lead + 10)
      (max (Nat.clog 2 (K_b + 100) + 20) 32000000))))))
  refine ⟨2 ^ L_req, fun n hn _ => ?_⟩
  dsimp only
  have hL_ge : L_req ≤ Nat.clog 2 (n + 16) := clog_two_add_sixteen_ge hn
  have hn_ge : L_req ≤ n := le_trans Nat.lt_two_pow_self.le hn
  simp only [L_req, max_le_iff] at hL_ge hn_ge
  obtain ⟨hL25, _, hKth_le, hKrem_le, _, hKlead_le, hKb_le, _⟩ := hL_ge
  obtain ⟨_, _, _, _, _, _, _, h32⟩ := hn_ge
  have hn25 : 2 ^ 25 ≤ n :=
    le_trans (Nat.pow_le_pow_right two_pos (le_max_left _ _)) hn
  have hr_ge : 8000000 ≤ Nat.sqrt (n / Nat.clog 2 (n + 16)) :=
    sqrt_div_clog_ge (B := 8000000) (le_trans (Nat.pow_le_pow_right two_pos
      (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hn)
  have h4_2 : 2 * Nat.clog 2 (n + 16) ^ 4 ≤ n :=
    mul_clog_pow_four_le (C := 2) (n := n)
      (le_trans (Nat.pow_le_pow_right two_pos (by decide)) hn25)
  have h4_tot : 2 * K_tot * Nat.clog 2 (n + 16) ^ 4 ≤ n :=
    mul_clog_pow_four_le (C := 2 * K_tot) (n := n) (le_trans (Nat.pow_le_pow_right two_pos
      (max_le (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hn)
  clear hn
  generalize hr_def : Nat.sqrt (n / Nat.clog 2 (n + 16)) = r
  rw [hr_def] at hr_ge
  have hm_bds := sudanHadamardNWScheme_m_bounds r
  have hℓ_ub := sudanHadamardNWScheme_ℓ_le r
  have hL_ub := sudanHadamardNWScheme_L_le r
  rw [sudanHadamardNWScheme_a r]
  generalize sudanHadamardNWScheme.m r = m at hm_bds ⊢
  generalize sudanHadamardNWScheme.ℓ r = ℓ at hℓ_ub ⊢
  generalize sudanHadamardNWScheme.L r = L_sz at hL_ub ⊢
  generalize hs1_def : sudanHadamardS₁ n = s₁
  generalize hlen_def : 2 * r.size + 2 * s₁ + 2 * (s₁ + 1) + ℓ + 3 = len
  generalize hclogT_def : Nat.clog 2 C_gen + D_gen * max r.size (s₁ + 1) +
    D_gen * Nat.clog 2 (len + 1) = clogT_ub
  generalize hθ_def : 2 * r.size + 2 * s₁ + 2 * (s₁ + 1) + ℓ + clogT_ub + c_gen = θ
  generalize hprog_def : C_prog * (θ.size + 1) ^ 2 = progLen
  generalize hTstep_def : C_time * (m + θ.size + 1) ^ D_time = T_step
  generalize harg_def : 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
    (2 * progLen + 1 + T_step) = arg
  generalize htmin_def : p_rec.eval arg = t_min
  generalize hB_def : 2 * (m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) +
    4 * r.size + 2 * progLen + T_step.size + Nat.clog 2 t_min + c_rec = B_kt
  set L := Nat.clog 2 (n + 16)
  set LL := Nat.clog 2 (L + 2)
  have hL1_le : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
  have hL2_le : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL3_le : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hL2_25 : 25 * L ≤ L ^ 2 := by
    calc 25 * L ≤ L * L := Nat.mul_le_mul_right L hL25
      _ = L ^ 2 := (sq L).symm
  have hdiv_lt : n / L < (r + 2000) ^ 2 := by
    rw [← hr_def]
    calc n / L < (Nat.sqrt (n / L) + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (n / L)
      _ ≤ (Nat.sqrt (n / L) + 2000) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hm_ub : m ≤ 8 * (n / L) + 32000000 := by
    have hsq : r ^ 2 ≤ n / L := by
      rw [← hr_def]
      simpa only [sq] using Nat.sqrt_le (n / L)
    have h2 := add_two_sq_le r 2000
    have h4 := hm_bds.2
    omega
  have hm_lin : m ≤ 16 * n := by
    have := Nat.div_le_self n L
    omega
  obtain ⟨hm_pow, hclog_m1, hclog_m, hr_size, hclog_L⟩ :=
    sudanHadamard_log_bounds (k := 4) hm_bds.1 hm_lin hL_ub
  change m ≤ 2 ^ (L + 4) at hm_pow
  have hn_size : n.size ≤ L := (size_le_clog_two_succ n).trans (Nat.clog_mono_right 2 (by omega))
  have h4ell := four_mul_ell_le_of_ge hr_ge hℓ_ub
  have hs1_mul : ∀ K : ℕ, K ≤ L → K * s₁ ≤ n / L := fun K hK => by
    rw [← hs1_def]
    dsimp only [sudanHadamardS₁]
    rw [sq, ← Nat.div_div_eq_div_mul]
    exact (Nat.mul_le_mul_right _ hK).trans (Nat.mul_div_le (n / L) L)
  have hclog_len1 : Nat.clog 2 (len + 1) ≤ L + 6 := by
    have hs1_le : 4 * s₁ ≤ n / L := hs1_mul 4 (by omega)
    have h1 : len + 1 ≤ 2 * m + 2 * L + 20 := by omega
    have h2L : 2 * L + 20 ≤ 2 ^ (L + 4) :=
      (by omega : 2 * L + 20 ≤ n + 16).trans ((Nat.le_pow_clog Nat.one_lt_two _).trans
        (Nat.pow_le_pow_right two_pos (by omega)))
    refine (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ?_
    have hpow : 2 ^ (L + 6) = 4 * 2 ^ (L + 4) := by
      rw [pow_add, pow_add]
      ring
    omega
  have hθ_lt : θ + 2 < m := by
    have hq1 : 4 * (4 + D_gen) * s₁ ≤ n / L := hs1_mul _ (by
      dsimp only [K_theta] at hKth_le
      omega)
    have hq3 :
        4 * ((2 + D_gen) * r.size + D_gen * (L + 7) + C_gen + c_gen + 5) ≤ (r + 2000) ^ 2 := by
      have hD1 : (2 + D_gen) * r.size ≤ (2 + D_gen) * (2 * L) := Nat.mul_le_mul_left _ (by omega)
      have hD2 : D_gen * (L + 7) ≤ D_gen * (2 * L) := Nat.mul_le_mul_left _ (by omega)
      have hCc : C_gen + c_gen + 5 ≤ (C_gen + c_gen + 5) * L := Nat.le_mul_of_pos_right _ (by omega)
      have hlin : 4 * ((2 + D_gen) * r.size + D_gen * (L + 7) + C_gen + c_gen + 5) ≤ K_rem * L := by
        have h1 : 4 * ((2 + D_gen) * (2 * L) + D_gen * (2 * L) + (C_gen + c_gen + 5) * L) =
            4 * (4 * D_gen + C_gen + c_gen + 9) * L := by ring
        have h2 : 4 * (4 * D_gen + C_gen + c_gen + 9) * L ≤ K_rem * L :=
          Nat.mul_le_mul_right L (by
            dsimp only [K_rem]
            omega)
        omega
      have hKL_div : K_rem * L ≤ n / L := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr ?_
        calc K_rem * L * L ≤ L * L * L :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKrem_le)
          _ = L ^ 3 := by ring
          _ ≤ n := by omega
      omega
    have hCcl : Nat.clog 2 C_gen ≤ C_gen := clog_two_le_self _
    have hDmax : D_gen * max r.size (s₁ + 1) ≤ D_gen * (r.size + s₁ + 1) :=
      Nat.mul_le_mul_left _ (max_le (by omega) (by omega))
    have hDlen : D_gen * Nat.clog 2 (len + 1) ≤ D_gen * (L + 6) :=
      Nat.mul_le_mul_left _ hclog_len1
    have h4θ : 4 * (θ + 2) < 4 * (r + 2000) ^ 2 := by
      have heq1 : 4 * (4 + D_gen) * s₁ = 16 * s₁ + 4 * (D_gen * s₁) := by ring
      have heq2 : D_gen * (r.size + s₁ + 1) = D_gen * r.size + D_gen * s₁ + D_gen := by ring
      have heq3 : (2 + D_gen) * r.size = 2 * r.size + D_gen * r.size := by ring
      have heq4 : D_gen * (L + 7) = D_gen * (L + 6) + D_gen := by ring
      omega
    omega
  have hθ_size : θ.size ≤ L + 5 :=
    (size_le_clog_two_succ θ).trans
      ((Nat.clog_mono_right 2 (by omega : θ + 1 ≤ m + 1)).trans hclog_m1)
  have hprogLen : progLen ≤ 36 * C_prog * L ^ 2 := by
    have h1 : θ.size + 1 ≤ 6 * L := by omega
    rw [← hprog_def]
    calc C_prog * (θ.size + 1) ^ 2 ≤ C_prog * (6 * L) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
      _ = 36 * C_prog * L ^ 2 := by ring
  set E_T := Nat.clog 2 (C_time + 1) + D_time * (L + 5)
  have hT_pow : T_step + 1 ≤ 2 ^ (E_T + 1) := by
    have hsum_le : m + θ.size + 1 ≤ 2 ^ (L + 5) := by
      have hL6 : L + 6 ≤ 2 ^ (L + 4) :=
        (by omega : L + 6 ≤ n + 16).trans ((Nat.le_pow_clog Nat.one_lt_two _).trans
          (Nat.pow_le_pow_right two_pos (by omega)))
      rw [pow_succ']
      omega
    have hT_le : T_step ≤ 2 ^ E_T := by
      rw [← hTstep_def]
      calc C_time * (m + θ.size + 1) ^ D_time
          ≤ 2 ^ Nat.clog 2 (C_time + 1) * (2 ^ (L + 5)) ^ D_time :=
            Nat.mul_le_mul ((Nat.le_succ C_time).trans (Nat.le_pow_clog Nat.one_lt_two _))
              (Nat.pow_le_pow_left hsum_le D_time)
        _ = 2 ^ E_T := by rw [← pow_mul, ← pow_add, mul_comm (L + 5)]
    rw [pow_succ']
    have := Nat.one_le_two_pow (n := E_T)
    omega
  have hT_size : T_step.size ≤ E_T + 1 :=
    (size_le_clog_two_succ T_step).trans ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr hT_pow)
  have hclog_tmin : Nat.clog 2 t_min ≤ K_t * L := by
    have h2p : 2 * progLen ≤ 100 * C_prog * (n + 16) := by
      calc 2 * progLen ≤ 2 * (36 * C_prog * L ^ 2) := Nat.mul_le_mul_left 2 hprogLen
        _ = 72 * C_prog * L ^ 2 := by ring
        _ ≤ 100 * C_prog * (n + 16) := Nat.mul_le_mul (by omega) (by omega)
    have hnonT : 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
        (2 * progLen + 1) ≤ (100 * C_prog + 1000) * (n + 16) := by
      rw [add_mul]
      omega
    have ht_pow := sudanHadamard_arg_tmin_pow p_rec hT_pow hnonT
    have harg_eq : 2 * (2 * r.size + 1 + m * 2 ^ 1 + Nat.clog 2 m + Nat.clog 2 L_sz) + 1 +
        (2 * progLen + 1) + T_step = arg := by omega
    rw [harg_eq, htmin_def] at ht_pow
    have hcl : Nat.clog 2 t_min ≤ Nat.clog 2 (C_p + 1) + d_p * (E_T + L + K_arg) :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr ((Nat.le_succ t_min).trans ht_pow)
    have hET_lin : E_T + L + K_arg ≤ (Nat.clog 2 (C_time + 1) + 6 * D_time + K_arg + 2) * L := by
      have h1 := Nat.le_mul_of_pos_right
        (Nat.clog 2 (C_time + 1) + 5 * D_time + K_arg) (by omega : 0 < L)
      have heq1 : D_time * (L + 5) = D_time * L + 5 * D_time := by ring
      have heq2 : (Nat.clog 2 (C_time + 1) + 6 * D_time + K_arg + 2) * L =
          (Nat.clog 2 (C_time + 1) + 5 * D_time + K_arg) * L + D_time * L + 2 * L := by ring
      dsimp only [E_T]
      omega
    have hCp := Nat.le_mul_of_pos_right (Nat.clog 2 (C_p + 1)) (by omega : 0 < L)
    have hdp := Nat.mul_le_mul_left d_p hET_lin
    have hKt_eq : K_t * L =
        Nat.clog 2 (C_p + 1) * L + d_p * ((Nat.clog 2 (C_time + 1) + 6 * D_time + K_arg + 2) * L) +
          2 * L := by
      dsimp only [K_t]
      ring
    omega
  have hL_sq : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
  have h1_sq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
  have hmul_L2 (c : ℕ) : c ≤ c * L ^ 2 := Nat.le_mul_of_pos_right c (by omega)
  have hmul_LL2 (c : ℕ) : c * L ≤ c * L ^ 2 := Nat.mul_le_mul_left c hL_sq
  have hB_le : B_kt ≤ 32 * (n / L) + K_b * L ^ 2 := by
    have hET_L2 : E_T + 1 ≤ (Nat.clog 2 (C_time + 1) + 6 * D_time + 1) * L ^ 2 := by
      have h1 := hmul_L2 (Nat.clog 2 (C_time + 1) + 5 * D_time + 1)
      have h2 := hmul_LL2 D_time
      have heq1 : D_time * (L + 5) = D_time * L + 5 * D_time := by ring
      have heq2 : (Nat.clog 2 (C_time + 1) + 6 * D_time + 1) * L ^ 2 =
          (Nat.clog 2 (C_time + 1) + 5 * D_time + 1) * L ^ 2 + D_time * L ^ 2 := by ring
      dsimp only [E_T]
      omega
    have h2p_L2 : 2 * progLen ≤ 72 * C_prog * L ^ 2 := by
      calc 2 * progLen ≤ 2 * (36 * C_prog * L ^ 2) := Nat.mul_le_mul_left 2 hprogLen
        _ = 72 * C_prog * L ^ 2 := by ring
    have hKt_L2 := hmul_LL2 K_t
    have hc_L2 := hmul_L2 (128000000 + c_rec + 99)
    have h12L : 12 * L ≤ 20 * L ^ 2 :=
      (by omega : 12 * L ≤ 20 * L).trans (Nat.mul_le_mul_left 20 hL_sq)
    have hKb_eq : K_b * L ^ 2 =
        (128000000 + c_rec + 99) * L ^ 2 + 20 * L ^ 2 + 72 * C_prog * L ^ 2 +
          (Nat.clog 2 (C_time + 1) + 6 * D_time + 1) * L ^ 2 + K_t * L ^ 2 := by
      dsimp only [K_b]
      ring
    omega
  have hclog_B : Nat.clog 2 (2 * n.size + 2 * B_kt + 3) ≤ 2 * L := by
    have hdiv := Nat.div_le_self n L
    have h2B : 2 * B_kt ≤ 64 * (n / L) + 2 * K_b * L ^ 2 := by
      calc 2 * B_kt ≤ 2 * (32 * (n / L) + K_b * L ^ 2) := Nat.mul_le_mul_left 2 hB_le
        _ = 64 * (n / L) + 2 * K_b * L ^ 2 := by ring
    have hKb_n : 2 * K_b * L ^ 2 ≤ 2 * K_b * (n + 16) := Nat.mul_le_mul_left _ (by omega)
    have hsum : 2 * n.size + 2 * B_kt + 3 ≤ 2 * (K_b + 100) * (n + 16) := by
      have heq : 2 * (K_b + 100) * (n + 16) = 2 * K_b * (n + 16) + 200 * (n + 16) := by ring
      omega
    have hcl := (Nat.clog_mono_right 2 hsum).trans
      ((clog_two_mul_le _ _).trans (Nat.add_le_add_right (clog_two_mul_le 2 (K_b + 100)) L))
    have hc2 : Nat.clog 2 2 = 1 := by decide
    omega
  have hlhs_le : (D_take + 3) * B_kt + (D_take + 2) * n.size +
      D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) + c_take ≤
      32 * (D_take + 3) * (n / L) + K_tot * L ^ 2 := by
    have h1 := Nat.mul_le_mul_left (D_take + 3) hB_le
    have h2 : (D_take + 2) * n.size ≤ (D_take + 2) * L ^ 2 := Nat.mul_le_mul_left _ (by omega)
    have h3 : D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) ≤ 2 * D_take * L ^ 2 := by
      calc D_take * Nat.clog 2 (2 * n.size + 2 * B_kt + 3) ≤ D_take * (2 * L) :=
            Nat.mul_le_mul_left _ hclog_B
        _ = 2 * D_take * L := by ring
        _ ≤ 2 * D_take * L ^ 2 := Nat.mul_le_mul_left _ hL_sq
    have h4 := hmul_L2 (c_take + 10)
    have heq1 : (D_take + 3) * (32 * (n / L) + K_b * L ^ 2) =
        32 * (D_take + 3) * (n / L) + (D_take + 3) * K_b * L ^ 2 := by ring
    have heq2 : K_tot * L ^ 2 = (D_take + 3) * K_b * L ^ 2 + (D_take + 2) * L ^ 2 +
        2 * D_take * L ^ 2 + (c_take + 10) * L ^ 2 := by
      dsimp only [K_tot]
      ring
    omega
  have hlead_mul : 2 * (32 * (D_take + 3) * (n / L) * LL) ≤ n := by
    have hLL : K_lead * LL ≤ L + 2 :=
      mul_clog_two_le_of_ge
        ((Nat.le_add_right _ 10).trans (hKlead_le.trans (Nat.le_add_right _ 2)))
    have hLL2 : 2 ≤ LL :=
      (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega : 2 ^ 1 < L + 2)
    have hLL_le_L : 2 * (32 * (D_take + 3)) * LL ≤ L := by
      have heq : K_lead * LL = 2 * (32 * (D_take + 3)) * LL + LL := by
        dsimp only [K_lead]
        ring
      omega
    have h1 : 2 * (32 * (D_take + 3) * (n / L) * LL) =
        (2 * (32 * (D_take + 3)) * LL) * (n / L) := by ring
    rw [h1]
    exact (Nat.mul_le_mul_right _ hLL_le_L).trans (Nat.mul_div_le n L)
  have htail_mul : 2 * (K_tot * L ^ 2 * LL) ≤ n := by
    have hLL_le : LL ≤ L := by
      have hL5 : L + 2 ≤ L ^ 5 := by
        have h2 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      have hpow := pow_five_le_two_pow_pred hL25
      have hmono : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
      exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega)
    have hL3 : L ^ 2 * LL ≤ L ^ 4 := by
      calc L ^ 2 * LL ≤ L ^ 2 * L := Nat.mul_le_mul_left _ hLL_le
        _ = L ^ 3 := by ring
        _ ≤ L ^ 4 := hL3_le
    calc 2 * (K_tot * L ^ 2 * LL) = (2 * K_tot) * (L ^ 2 * LL) := by ring
      _ ≤ (2 * K_tot) * L ^ 4 := Nat.mul_le_mul_left _ hL3
      _ ≤ n := h4_tot
  have hdiv_le : 32 * (D_take + 3) * (n / L) + K_tot * L ^ 2 ≤ n / LL := by
    refine (Nat.le_div_iff_mul_le (Nat.clog_pos Nat.one_lt_two (by omega))).mpr ?_
    change (32 * (D_take + 3) * (n / L) + K_tot * L ^ 2) * LL ≤ n
    rw [add_mul]
    omega
  exact ⟨hθ_lt, hlhs_le.trans (hdiv_le.trans (le_max_right _ _))⟩

/-- Concrete non-vacuous `GapMKtPRegime` instantiating `sudanHadamardNWScheme` with
`(sudanHadamardS₁, sudanHadamardS₂)`. -/
def sudanHadamardGapMKtPRegime :
    GapMKtPRegime sudanHadamardNWScheme sudanHadamardS₁ sudanHadamardS₂ where
  scale n := Nat.sqrt (n / Nat.clog 2 (n + 16))
  polyTime_scale :=
    ComputableInPolyTime.unary_sqrt.comp
      (ComputableInPolyTime.unary_div.comp
        ((ComputableInPolyTime.id' (encIn := encUnary)).prod
          ((ComputableInPolyTime.unary_clog_const 2).comp
            ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add'
              (ComputableInPolyTime.const 16)))))
  polyTime_s₁ :=
    ComputableInPolyTime.unary_div.comp
      ((ComputableInPolyTime.id' (encIn := encUnary)).prod
        ((ComputableInPolyTime.unary_pow 2).comp
          ((ComputableInPolyTime.unary_clog_const 2).comp
            ((ComputableInPolyTime.id' (encIn := encUnary)).unary_add'
              (ComputableInPolyTime.const 16)))))
  listDecodes _ := listDecodes_sudanHadamardNWScheme _
  msgLen_ge _ := sudanHadamard_msgLen_ge_of_sqrt_le le_rfl
  regime_eventually := sudanHadamard_mktp_eventually

/-- Concrete `GapMKtP` corollary instantiating
`gapMKtP_mem_PromiseCoRP_of_regime_of_paddedMKtP_mem_avgP` on `sudanHadamardGapMKtPRegime`. -/
theorem gapMKtP_sudanHadamard_mem_PromiseCoRP_of_paddedMKtP_mem_avgP
    (hAvg : PaddedKt.paddedMKtPProblem ∈ AvgP) :
    GapMKtP sudanHadamardS₁ sudanHadamardS₂ sudanHadamardS₁_le_sudanHadamardS₂ ∈
      PromiseCoRP encBits :=
  gapMKtP_mem_PromiseCoRP_of_regime_of_paddedMKtP_mem_avgP hAvg sudanHadamardGapMKtPRegime

end Cslib.Kolmogorov.KtNonBlackBox
