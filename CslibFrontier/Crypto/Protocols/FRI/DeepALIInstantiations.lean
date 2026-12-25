/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.Concrete
public import CslibFrontier.Crypto.Protocols.FRI.DeepALI
public import CslibFrontier.Crypto.Protocols.FRI.SmallPrimeFields
public import CslibFrontier.Crypto.Protocols.Plonk.Concrete
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DEEP-ALI, PLONK PIOP, and BCS-FRI ROM Instantiations over Small-Prime Extensions

Parameterized instantiations connecting `CslibFrontier.Crypto.Protocols.FRI.DeepALI`,
`CslibFrontier.Crypto.Protocols.FRI.Concrete`, `CslibFrontier.Crypto.Protocols.Plonk.Concrete`, and
`CslibFrontier.Crypto.Protocols.FRI.SmallPrimeFields` across `GoldilocksExt2`, `BabyBearExt4`, and
`KoalaBearExt4`:

1. **Canonical Fixed-Width `List Bool` Field Codecs & Rate-`1 / 8` Binary FRI Builder**:
   fixed-width little-endian codecs `encodeZModLE`/`decodeZModLE`,
   `encodeQuadraticAlgebraLE`/`decodeQuadraticAlgebraLE`, and
   `encodeBinomialExt4LE`/`decodeBinomialExt4LE` built directly on `Cslib.BitString.lowBits` and
   `Cslib.BitString.lsbValue` (complementing the variable-width `FRI.encZMod`/`decZMod` codec in
   `CslibFrontier/Crypto/Protocols/FRI/Soundness/Composition.lean` so multi-limb extension elements
   concatenate without delimiters and slice at fixed width `w`), together with exact left-inverse
   proofs and the generic rate-`1 / 8` binary 2-to-1 builder `binaryRate8FRIParams`.
2. **Parameterized 2-Column Nonlinear Degree-2 AIR `DeepALISystem`** (`quadraticAirDeepALISystem`,
   `babyBearExt4AirSystem`, `koalaBearExt4AirSystem`): generic over any finite field `F` with
   `deepALIOodDom`, enforcing boundary constraints `T₀(1) = pub0`, `T₁(1) = pub1`,
   `T₁(ω_H^{N-1}) = pubOut` and nonlinear step transitions `T₀(ω_H X) = T₁(X)`,
   `T₁(ω_H X) = T₀(X) * T₁(X) + 1`, with exact iff satisfiability
   (`quadraticAirDeepALISystem_satisfiable_iff`) and a concrete `< 1` adaptive UDR soundness RHS
   witness on `deepALIGame`.
3. **Parameterized 4-Column Affine-Recurrence `DeepALISystem` & 3-Wire Cyclic `PlonkCircuit`**
   (`affineRecurrenceDeepALISystem`, `goldilocksExt2AffineSystem`, `cyclicMulPlonkCircuit`,
   `goldilocksCosetK`): generic 4-column, 6-mask, 6-constraint (`q_extra = 0`) system with
   grand-product linking and affine step recurrence `a(ω_H X) = 3 a(X) + pub1 + 5` (with
   unconditional satisfiable and unsatisfiable non-vacuity witnesses), plus a 1024-gate cyclic
   multiplication-gate `PlonkCircuit` over `GoldilocksExt2` with `Nat.powMod`-certified coset-tag
   injectivity (`goldilocksCosetTag_injective`) and concrete `Game.SuccWithin` PLONK PIOP soundness
   (`goldilocks_plonkPIOP_succWithin`).
4. **Generic `Game.SuccWithin` Batched BCS-FRI ROM Soundness**: unconditional unique-decoding
   (`friBatchBCS_romSoundness_succWithin_of_unique`) and conjecture-free Johnson `η`-gap
   (`friBatchBCS_romSoundness_succWithin_of_johnson_eta`) compiled batched BCS-FRI ROM bounds over
   `ℝ≥0` via `bcsROMError` and `WithinBCSProverQueries`, instantiated on `GoldilocksExt2`,
   `BabyBearExt4`, and `KoalaBearExt4` at `N = 2 ^ 14, d = 17, m = 14, q = 123`.

## Scope

* **Standalone compiled batched FRI:** `friBatchBCS_romSoundness_succWithin_of_unique` and
  `friBatchBCS_romSoundness_succWithin_of_johnson_eta` compile standalone `friSmoothBatchIOP` under
  `BCS.ROM` (not an end-to-end BCS compilation of `deepALIGame` or `Plonk`).
* **`FRIBatchChal` challenge cardinality:** `FRIBatchChal F d q t` has cardinality
  `|F| ^ (t + 1) * (2 ^ d) ^ q`, which makes `BCS.ROM`'s chained Fiat–Shamir `(t_FS + r) ^ 2 /
  |Chal|` birthday term substantially smaller than that of a fixed-capacity sponge state.
* **Merkle digest domain:** `BCS.ROM` models Merkle hash outputs as uniform `σ`-bit `List Bool`
  values (`2 ^ σ`) rather than prime-field-vector sponge digests.
* **Proximity regimes:** every proximity bound proved here is unconditional—either within the
  unique-decoding radius or within the conjecture-free Guruswami–Sudan / Johnson `1 - √ρ - η`
  regime (using this library's explicit Siegel constants for batched FRI). No capacity-regime
  correlated-agreement conjecture is assumed.
* **Out of scope:** proof-of-work grinding, concrete algebraic sponge transcript challengers, and
  concrete wire/transcript parsers are outside the scope of this module.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.encodeZModLE`, `decodeZModLE`, `encodeQuadraticAlgebraLE`,
  `decodeQuadraticAlgebraLE`, `encodeBinomialExt4LE`, `decodeBinomialExt4LE`: fixed-width
  little-endian `List Bool` field codecs.
* `Cslib.Crypto.Protocols.FRI.binaryRate8FRIParams`: generic binary 2-to-1 rate-`1 / 8`
  `FRISmoothParams` builder.
* `Cslib.Crypto.Protocols.FRI.quadraticAirDeepALISystem`, `quadraticAirStepSeq`,
  `babyBearExt4AirSystem`, `koalaBearExt4AirSystem`: 2-column nonlinear AIR `DeepALISystem`s.
* `Cslib.Crypto.Protocols.FRI.affineRecurrenceDeepALISystem`, `affineStepSeq`,
  `goldilocksExt2AffineSystem`: 4-column affine-recurrence `DeepALISystem`s.
* `Cslib.Crypto.Protocols.FRI.cyclicCopyPerm`, `cyclicMulPlonkCircuit`, `goldilocksCosetK`:
  cyclic 3-wire multiplication-gate `PlonkCircuit` and `GoldilocksExt2` coset-tag multipliers.

## Main results

* `Cslib.Crypto.Protocols.FRI.decodeZModLE_leftInverse`, `decodeQuadraticAlgebraLE_leftInverse`,
  `decodeBinomialExt4LE_leftInverse`: codec invertibility.
* `Cslib.Crypto.Protocols.FRI.quadraticAirDeepALISystem_pubOut_eq`,
  `quadraticAirDeepALISystem_satisfiable_iff`: exact AIR output pinning and satisfiability
  characterization.
* `Cslib.Crypto.Protocols.FRI.affineRecurrenceDeepALISystem_pubOut_eq`,
  `affineRecurrenceDeepALISystem_exists_satisfiable`,
  `affineRecurrenceDeepALISystem_exists_not_satisfiable`: affine-recurrence output pinning and
  unconditional satisfiable/unsatisfiable non-vacuity.
* `Cslib.Crypto.Protocols.FRI.goldilocksCosetTag_injective`,
  `goldilocks_plonkPIOP_succWithin`: kernel-certified coset-tag injectivity and `Game.SuccWithin`
  PLONK PIOP soundness (`7170 / goldilocksP ^ 2`).
* `Cslib.Crypto.Protocols.FRI.friBatchBCS_romSoundness_succWithin_of_unique`,
  `friBatchBCS_romSoundness_succWithin_of_johnson_eta`: generic `Game.SuccWithin` UDR and
  conjecture-free Johnson `η`-gap compiled batched BCS-FRI ROM soundness bounds.

## References

* [E. Ben-Sasson, L. Goldberg, S. Kopparty, S. Saraf,
  *DEEP-FRI: Sampling Outside the Box Improves Soundness*][BenSassonGoldbergKoppartySaraf2020]
  (locator not verified).
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
  (locator not verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
  (locator not verified).
* [A. Gabizon, Z. J. Williamson, O. Ciobotaru, *PLONK: Permutations over Lagrange-bases for
  Oecumenical Noninteractive arguments of Knowledge*][GabizonWilliamsonCiobotaru2019]
  (locator not verified).
* Polygon Zero, *Plonky2: Fast Recursive Arguments with PLONK and FRI*, 2022 (locator not
  verified).
* Polygon Zero, *Plonky3* (`baby-bear`, `koala-bear`, `fri`, `uni-stark`; locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open Polynomial Finset
open Cslib.Crypto Cslib.Crypto.Protocols.Plonk Cslib.Crypto.Protocols.PolynomialIOP
open Cslib.Crypto.Protocols.BCS Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### 1. Canonical Fixed-Width `List Bool` Field Codecs & Generic Rate-`1 / 8` FRI Builder -/

/-- Canonical fixed-width `w`-bit little-endian encoding of a `ZMod p` element via
`Cslib.BitString.lowBits`. Unlike the variable-width `FRI.encZMod` in
`CslibFrontier/Crypto/Protocols/FRI/Soundness/Composition.lean`, fixed width lets multi-limb
extension codecs concatenate limbs without delimiters and slice at fixed offsets `w`. -/
@[expose] def encodeZModLE (w p : ℕ) (x : ZMod p) : List Bool :=
  Cslib.BitString.lowBits w x.val

/-- Canonical little-endian decoder into `ZMod p` via `Cslib.BitString.lsbValue` (counterpart to
`encodeZModLE`; compare `FRI.decZMod` for variable-width `Nat.bits` encodings). -/
@[expose] def decodeZModLE (p : ℕ) (bs : List Bool) : ZMod p :=
  (Cslib.BitString.lsbValue bs : ZMod p)

/-- `encodeZModLE w p x` always has length `w`. -/
@[simp] theorem encodeZModLE_length (w p : ℕ) (x : ZMod p) :
    (encodeZModLE w p x).length = w :=
  Cslib.BitString.length_lowBits w x.val

/-- `decodeZModLE p` is a left inverse of `encodeZModLE w p` whenever `p ≤ 2 ^ w`. -/
theorem decodeZModLE_leftInverse {w p : ℕ} [NeZero p] (hp : p ≤ 2 ^ w) :
    Function.LeftInverse (decodeZModLE p) (encodeZModLE w p) := fun x => by
  simp only [decodeZModLE, encodeZModLE,
    Cslib.BitString.lsbValue_lowBits (lt_of_lt_of_le (ZMod.val_lt x) hp), ZMod.natCast_zmod_val]

private theorem take_drop_append_chunk {α : Type*} (a b : List α) {k : ℕ} (ha : a.length = k) :
    (a ++ b).take k = a ∧ (a ++ b).drop k = b :=
  ⟨List.take_left' ha, List.drop_left' ha⟩

/-- Canonical `2 * w`-bit little-endian encoding of `QuadraticAlgebra (ZMod p) a b` (two `w`-bit
limbs `[re, im]`). -/
@[expose] def encodeQuadraticAlgebraLE (w p : ℕ) {a b : ZMod p}
    (x : QuadraticAlgebra (ZMod p) a b) : List Bool :=
  encodeZModLE w p x.re ++ encodeZModLE w p x.im

/-- Canonical `2 * w`-bit little-endian decoder for `QuadraticAlgebra (ZMod p) a b`. -/
@[expose] def decodeQuadraticAlgebraLE (w p : ℕ) {a b : ZMod p} (bs : List Bool) :
    QuadraticAlgebra (ZMod p) a b :=
  ⟨decodeZModLE p (bs.take w), decodeZModLE p (bs.drop w)⟩

/-- `encodeQuadraticAlgebraLE w p x` has length `2 * w`. -/
@[simp] theorem encodeQuadraticAlgebraLE_length (w p : ℕ) {a b : ZMod p}
    (x : QuadraticAlgebra (ZMod p) a b) :
    (encodeQuadraticAlgebraLE w p x).length = 2 * w := by
  simp only [encodeQuadraticAlgebraLE, List.length_append, encodeZModLE_length]
  omega

/-- `decodeQuadraticAlgebraLE w p` is a left inverse of `encodeQuadraticAlgebraLE w p` whenever
`p ≤ 2 ^ w`. -/
theorem decodeQuadraticAlgebraLE_leftInverse {w p : ℕ} [NeZero p] {a b : ZMod p}
    (hp : p ≤ 2 ^ w) :
    Function.LeftInverse (decodeQuadraticAlgebraLE w p (a := a) (b := b))
      (encodeQuadraticAlgebraLE w p (a := a) (b := b)) := fun x => by
  obtain ⟨ht, hd⟩ := take_drop_append_chunk (encodeZModLE w p x.re) (encodeZModLE w p x.im)
    (encodeZModLE_length w p x.re)
  exact QuadraticAlgebra.ext
    (by simpa only [decodeQuadraticAlgebraLE, encodeQuadraticAlgebraLE, ht] using
      decodeZModLE_leftInverse hp x.re)
    (by simpa only [decodeQuadraticAlgebraLE, encodeQuadraticAlgebraLE, hd] using
      decodeZModLE_leftInverse hp x.im)

/-- Canonical `4 * w`-bit little-endian encoding of `BinomialExt4 (ZMod p) W` (four `w`-bit
limbs `[c0, c1, c2, c3]`). -/
@[expose] def encodeBinomialExt4LE (w p : ℕ) {W : ZMod p}
    (x : BinomialExt4 (ZMod p) W) : List Bool :=
  encodeZModLE w p x.c0 ++ (encodeZModLE w p x.c1 ++
    (encodeZModLE w p x.c2 ++ encodeZModLE w p x.c3))

/-- Canonical `4 * w`-bit little-endian decoder for `BinomialExt4 (ZMod p) W`. -/
@[expose] def decodeBinomialExt4LE (w p : ℕ) {W : ZMod p} (bs : List Bool) :
    BinomialExt4 (ZMod p) W :=
  let bs1 := bs.drop w
  let bs2 := bs1.drop w
  let bs3 := bs2.drop w
  ⟨decodeZModLE p (bs.take w), decodeZModLE p (bs1.take w),
   decodeZModLE p (bs2.take w), decodeZModLE p bs3⟩

/-- `encodeBinomialExt4LE w p x` has length `4 * w`. -/
@[simp] theorem encodeBinomialExt4LE_length (w p : ℕ) {W : ZMod p}
    (x : BinomialExt4 (ZMod p) W) :
    (encodeBinomialExt4LE w p x).length = 4 * w := by
  simp only [encodeBinomialExt4LE, List.length_append, encodeZModLE_length]
  omega

/-- `decodeBinomialExt4LE w p` is a left inverse of `encodeBinomialExt4LE w p` whenever
`p ≤ 2 ^ w`. -/
theorem decodeBinomialExt4LE_leftInverse {w p : ℕ} [NeZero p] {W : ZMod p} (hp : p ≤ 2 ^ w) :
    Function.LeftInverse (decodeBinomialExt4LE w p (W := W))
      (encodeBinomialExt4LE w p (W := W)) := fun x => by
  obtain ⟨ht0, hd0⟩ := take_drop_append_chunk (encodeZModLE w p x.c0)
    (encodeZModLE w p x.c1 ++ (encodeZModLE w p x.c2 ++ encodeZModLE w p x.c3))
    (encodeZModLE_length w p x.c0)
  obtain ⟨ht1, hd1⟩ := take_drop_append_chunk (encodeZModLE w p x.c1)
    (encodeZModLE w p x.c2 ++ encodeZModLE w p x.c3) (encodeZModLE_length w p x.c1)
  obtain ⟨ht2, hd2⟩ := take_drop_append_chunk (encodeZModLE w p x.c2)
    (encodeZModLE w p x.c3) (encodeZModLE_length w p x.c2)
  exact BinomialExt4.ext
    (by simpa only [decodeBinomialExt4LE, encodeBinomialExt4LE, ht0] using
      decodeZModLE_leftInverse hp x.c0)
    (by simpa only [decodeBinomialExt4LE, encodeBinomialExt4LE, hd0, ht1] using
      decodeZModLE_leftInverse hp x.c1)
    (by simpa only [decodeBinomialExt4LE, encodeBinomialExt4LE, hd0, hd1, ht2] using
      decodeZModLE_leftInverse hp x.c2)
    (by simpa only [decodeBinomialExt4LE, encodeBinomialExt4LE, hd0, hd1, hd2] using
      decodeZModLE_leftInverse hp x.c3)

/-- Generic binary 2-to-1 rate-`1 / 8` smooth FRI parameters (`N = 2 ^ logN`, `d = logN + 3`,
`m = logN`, `kFinal = 1`, `q` queries) over any field `F` of characteristic `≠ 2` equipped with
a nonzero coset shift `g` and a primitive `2 ^ (logN + 3)`-th root of unity `ω`. -/
@[expose] def binaryRate8FRIParams {F : Type} [Field F] (logN q : ℕ) (g ω : F)
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 ^ (logN + 3))) :
    FRISmoothParams F :=
  FRISmoothParams.binary (d := logN + 3) (m := logN) (kFinal := 1) (q := q) g ω
    (by omega) le_rfl (by rw [Nat.add_sub_cancel_left]; norm_num) hg h2 hω

/-- Initial Reed–Solomon dimension of `binaryRate8FRIParams` is `2 ^ logN`. -/
@[simp] theorem binaryRate8FRIParams_dim0 {F : Type} [Field F] (logN q : ℕ) (g ω : F)
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 ^ (logN + 3))) :
    (binaryRate8FRIParams logN q g ω hg h2 hω).dim 0 = 2 ^ logN := by
  simp only [binaryRate8FRIParams, FRISmoothParams.dim, FRISmoothParams.totalLog,
    FRISmoothParams.binary_cumLog (Nat.zero_le logN), FRISmoothParams.binary_cumLog le_rfl,
    Nat.sub_zero, one_mul]

private theorem binaryRate8FRIParams_totalLog {F : Type} [Field F] (logN q : ℕ) (g ω : F)
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 ^ (logN + 3))) :
    (binaryRate8FRIParams logN q g ω hg h2 hω).totalLog = logN := by
  simp only [binaryRate8FRIParams, FRISmoothParams.totalLog, FRISmoothParams.binary_cumLog le_rfl]

/-! ### Shared Private Plumbing -/

private theorem ood_card_bound {logN maxLog a b c cardF base k : ℕ}
    (hlog : logN ≤ maxLog) (hsmall : a * (8 * 2 ^ maxLog) + (b * 2 ^ maxLog + c) < base ^ k)
    (hbase : base ^ k < cardF) :
    a * 2 ^ (logN + 3) + (b * 2 ^ logN + c) < cardF := by
  have hpow : 2 ^ logN ≤ 2 ^ maxLog := Nat.pow_le_pow_right (by omega) hlog
  have hpow3 : 2 ^ (logN + 3) = 8 * 2 ^ logN := by rw [pow_add]; ring
  rw [hpow3]
  have h1 : a * (8 * 2 ^ logN) ≤ a * (8 * 2 ^ maxLog) :=
    Nat.mul_le_mul_left a (Nat.mul_le_mul_left 8 hpow)
  have h2 : b * 2 ^ logN ≤ b * 2 ^ maxLog := Nat.mul_le_mul_left b hpow
  omega

private theorem constraintDegBound_X_some_sub_C {F : Type*} [Field F] {M : ℕ}
    (u : Fin M) (c : F) (k : ℕ) :
    constraintDegBound (MvPolynomial.X (some u) - MvPolynomial.C c) k ≤ k := by
  refine (constraintDegBound_sub_le _ _ k).trans ?_
  simp only [constraintDegBound_X_some, constraintDegBound_C]
  omega

private theorem constraintDegBound_X_none_sub_C {F : Type*} [Field F] {M : ℕ}
    (c : F) (k : ℕ) :
    constraintDegBound (MvPolynomial.X (none : Option (Fin M)) - MvPolynomial.C c) k ≤ 1 := by
  refine (constraintDegBound_sub_le _ _ k).trans ?_
  simp only [constraintDegBound_X_none, constraintDegBound_C]
  omega

private theorem constraintDegBound_trans_mul_lt {F : Type*} [Field F] {M : ℕ}
    {p : MvPolynomial (Option (Fin M)) F} {c : F} {k : ℕ}
    (hp : constraintDegBound p k ≤ 2 * k) :
    constraintDegBound ((MvPolynomial.X none - MvPolynomial.C c) * p) k <
      k + (1 + 1) * (k + 1) := by
  refine (constraintDegBound_mul_le _ _ k).trans_lt ?_
  have h1 := constraintDegBound_X_none_sub_C (M := M) c k
  omega

private theorem evalConstraintPoint_eq_zero_of_isValidWitness {F : Type} [Field F]
    {w M c_num q_extra : ℕ} {sys : DeepALISystem F w M c_num q_extra} {P : Fin w → F[X]}
    (hP : sys.IsValidWitness P) (m : Fin c_num) {x : F} (hz : (sys.zerofier m).eval x = 0) :
    sys.evalConstraintPoint m x
      (fun u => (P (sys.maskCol u)).eval (sys.maskShift u * x)) = 0 := by
  rcases hP.2 m with ⟨q, hq⟩
  rw [← sys.eval_evalMaskPoly, hq, eval_mul, hz, zero_mul]

private theorem root_pow_sub_one_eq_zero {F : Type*} [CommRing F] {N : ℕ} {ωH : F}
    (hω : IsPrimitiveRoot ωH N) (k : ℕ) : (ωH ^ k) ^ N - 1 = 0 := by
  rw [← pow_mul, mul_comm k, pow_mul, hω.pow_eq_one, one_pow, sub_self]

private theorem root_pow_sub_last_ne_zero {F : Type*} [CommRing F] {N : ℕ} {ωH : F}
    (hω : IsPrimitiveRoot ωH N) {k : ℕ} (hk : k + 1 < N) :
    ωH ^ k - ωH ^ (N - 1) ≠ 0 :=
  sub_ne_zero.mpr fun heq => by
    have := hω.pow_inj (by omega) (by omega) heq
    omega

private theorem degree_subgroupInterp_lt_succ {F : Type*} [Field F] {N : ℕ}
    (ωH : F) (f : Fin N → F) :
    (subgroupInterp N ωH f).degree < (N + 1 : ℕ) :=
  lt_of_le_of_lt (degree_le_natDegree.trans (Nat.cast_le.mpr (natDegree_subgroupInterp_le ωH f)))
    (Nat.cast_lt.mpr (by omega))

private theorem X_pow_sub_C_one_dvd_iff {F : Type*} [Field F] {N : ℕ} [NeZero N] {ωH : F}
    (hω : IsPrimitiveRoot ωH N) (p : F[X]) :
    (Polynomial.X ^ N - Polynomial.C 1) ∣ p ↔ ∀ i : Fin N, p.eval (subgroupNodes N ωH i) = 0 := by
  rw [map_one]
  exact X_pow_sub_one_dvd_iff hω p

private theorem two_pow_div_two_pow_add_three (logN : ℕ) :
    ((2 ^ logN : ℕ) : ℝ) / (2 ^ (logN + 3) : ℝ) = (1 / 8 : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num,
    div_mul_eq_div_div, div_self (pow_ne_zero logN (by norm_num))]

private theorem sqrt_one_eighth_le : Real.sqrt (1 / 8 : ℝ) ≤ 36 / 100 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private theorem ceil_thirty_seven_hundredths_ge :
    48496 ≤ ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ := by
  by_contra hlt
  have h1 : (⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ : ℝ) < 48496 := by
    exact_mod_cast Nat.lt_of_not_ge hlt
  have h2 : (48496 : ℝ) ≤ (37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ) := by norm_num
  linarith [Nat.le_ceil ((37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ))]

private theorem johnson_alpha_14 :
    Real.sqrt (((2 ^ 14 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ)) + 1 / 100 ≤ 37 / 100 := by
  rw [two_pow_div_two_pow_add_three]
  linarith [sqrt_one_eighth_le]

private theorem johnson_interp_14 :
    2 ^ 14 + 1 ≤ ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ := by
  have h : 48496 ≤ ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ := ceil_thirty_seven_hundredths_ge
  omega

private theorem johnson_list_14 :
    2 ^ (14 + 3) * 2 ^ 14 < ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ ^ 2 := by
  have h1 : 2 ^ (14 + 3) * 2 ^ 14 < 48496 ^ 2 := by decide
  have h2 : 48496 ≤ ⌈(37 / 100 : ℝ) * (2 ^ (14 + 3) : ℝ)⌉₊ := ceil_thirty_seven_hundredths_ge
  nlinarith

private theorem johnson_e_14 :
    ((82575 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ) ≤
      1 - Real.sqrt (((2 ^ 14 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ)) - 1 / 100 := by
  rw [two_pow_div_two_pow_add_three]
  have hnum : ((82575 : ℕ) : ℝ) / (2 ^ (14 + 3) : ℝ) ≤ 1 - 36 / 100 - 1 / 100 := by norm_num
  linarith [sqrt_one_eighth_le]

private theorem ennreal_div_le_of_mul_le {a b n d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ n * b) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (n : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have hb' : (b : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hd' : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← ENNReal.coe_natCast a, ← ENNReal.coe_natCast b, ← ENNReal.coe_natCast n,
    ← ENNReal.coe_natCast d, ← ENNReal.coe_div hb', ← ENNReal.coe_div hd', ENNReal.coe_le_coe,
    div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd)]
  exact_mod_cast h

/-! ### 2. Parameterized 2-Column Nonlinear Degree-2 AIR `DeepALISystem` -/

private def quadraticAirMaskCol : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

private def quadraticAirMaskShift {F : Type} [One F] (ωH : F) : Fin 4 → F
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => ωH
  | ⟨3, _⟩ => ωH

private noncomputable def quadraticAirConstraints {F : Type} [Field F] (logN : ℕ)
    (ωH pub0 pub1 pubOut : F) : Fin 5 → MvPolynomial (Option (Fin 4)) F
  | ⟨0, _⟩ => MvPolynomial.X (some 0) - MvPolynomial.C pub0
  | ⟨1, _⟩ => MvPolynomial.X (some 1) - MvPolynomial.C pub1
  | ⟨2, _⟩ =>
    (MvPolynomial.X none - MvPolynomial.C (ωH ^ (2 ^ logN - 1))) *
      (MvPolynomial.X (some 2) - MvPolynomial.X (some 1))
  | ⟨3, _⟩ =>
    (MvPolynomial.X none - MvPolynomial.C (ωH ^ (2 ^ logN - 1))) *
      (MvPolynomial.X (some 3) -
        (MvPolynomial.X (some 0) * MvPolynomial.X (some 1) + MvPolynomial.C 1))
  | ⟨4, _⟩ => MvPolynomial.X (some 1) - MvPolynomial.C pubOut

private noncomputable def quadraticAirZerofiers {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    Fin 5 → F[X]
  | ⟨0, _⟩ => Polynomial.X - Polynomial.C 1
  | ⟨1, _⟩ => Polynomial.X - Polynomial.C 1
  | ⟨2, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨3, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨4, _⟩ => Polynomial.X - Polynomial.C (ωH ^ (2 ^ logN - 1))

private theorem quadraticAirZerofiers_monic {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    ∀ m : Fin 5, (quadraticAirZerofiers logN ωH m).Monic
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ => monic_X_sub_C _
  | ⟨2, _⟩ | ⟨3, _⟩ => monic_X_pow_sub_C 1 (Nat.two_pow_pos logN).ne'

private theorem quadraticAirZerofiers_sum_natDegree {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    (∑ m : Fin 5, (quadraticAirZerofiers logN ωH m).natDegree) = 2 * 2 ^ logN + 3 := by
  rw [Fin.sum_univ_five]
  have h0 : (quadraticAirZerofiers logN ωH 0).natDegree = 1 := natDegree_X_sub_C 1
  have h1 : (quadraticAirZerofiers logN ωH 1).natDegree = 1 := natDegree_X_sub_C 1
  have h2 : (quadraticAirZerofiers logN ωH 2).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
  have h3 : (quadraticAirZerofiers logN ωH 3).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
  have h4 : (quadraticAirZerofiers logN ωH 4).natDegree = 1 := natDegree_X_sub_C _
  rw [h0, h1, h2, h3, h4]
  omega

private theorem quadraticAirConstraints_degBound {F : Type} [Field F] (logN : ℕ)
    (ωH pub0 pub1 pubOut : F) :
    ∀ m : Fin 5,
      constraintDegBound (quadraticAirConstraints logN ωH pub0 pub1 pubOut m) (2 ^ logN) <
        (quadraticAirZerofiers logN ωH m).natDegree + (1 + 1) * (2 ^ logN + 1)
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ => by
    dsimp only [quadraticAirConstraints, quadraticAirZerofiers]
    rw [natDegree_X_sub_C]
    exact (constraintDegBound_X_some_sub_C _ _ _).trans_lt (by omega)
  | ⟨2, _⟩ => by
    dsimp only [quadraticAirConstraints, quadraticAirZerofiers]
    rw [natDegree_X_pow_sub_C]
    refine constraintDegBound_trans_mul_lt ?_
    have h2 := constraintDegBound_sub_le
      (MvPolynomial.X (some (2 : Fin 4)) : MvPolynomial (Option (Fin 4)) F)
      (MvPolynomial.X (some 1)) (2 ^ logN)
    simp only [constraintDegBound_X_some] at h2
    omega
  | ⟨3, _⟩ => by
    dsimp only [quadraticAirConstraints, quadraticAirZerofiers]
    rw [natDegree_X_pow_sub_C]
    refine constraintDegBound_trans_mul_lt ?_
    have h2 := constraintDegBound_sub_le
      (MvPolynomial.X (some (3 : Fin 4)) : MvPolynomial (Option (Fin 4)) F)
      (MvPolynomial.X (some 0) * MvPolynomial.X (some 1) + MvPolynomial.C 1) (2 ^ logN)
    have h3 := constraintDegBound_add_le
      (MvPolynomial.X (some (0 : Fin 4)) * MvPolynomial.X (some 1) :
        MvPolynomial (Option (Fin 4)) F) (MvPolynomial.C 1) (2 ^ logN)
    have h4 := constraintDegBound_mul_le
      (MvPolynomial.X (some (0 : Fin 4)) : MvPolynomial (Option (Fin 4)) F)
      (MvPolynomial.X (some 1)) (2 ^ logN)
    simp only [constraintDegBound_X_some, constraintDegBound_C] at h2 h3 h4
    omega

/-- Generic parameterized 2-column nonlinear degree-2 AIR `DeepALISystem`
(`w = 2, M = 4, c = 5, q_extra = 1`) over any finite field `F` with `params.d = logN + 3`,
`params.dim 0 = 2 ^ logN`, subgroup generator `ωH`, and out-of-domain sampling set `deepALIOodDom`.
Enforces `T₀(1) = pub0`, `T₁(1) = pub1`, `T₀(ω_H X) = T₁(X)`, `T₁(ω_H X) = T₀(X) * T₁(X) + 1` on
`H \ {ω_H^{N-1}}`, and `T₁(ω_H^{N-1}) = pubOut`. -/
noncomputable def quadraticAirDeepALISystem {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (logN : ℕ) (params : FRISmoothParams F) (hd : params.d = logN + 3)
    (hdim : params.dim 0 = 2 ^ logN) (ωH pub0 pub1 pubOut : F)
    (hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F) :
    DeepALISystem F 2 4 5 1 where
  params := params
  maskCol := quadraticAirMaskCol
  maskShift := quadraticAirMaskShift ωH
  constraintPoly := quadraticAirConstraints logN ωH pub0 pub1 pubOut
  zerofier := quadraticAirZerofiers logN ωH
  hzerofier_monic := quadraticAirZerofiers_monic logN ωH
  hquot_deg := fun m => by
    rw [hdim]
    exact quadraticAirConstraints_degBound logN ωH pub0 pub1 pubOut m
  oodDom := deepALIOodDom params (quadraticAirMaskShift ωH) (quadraticAirZerofiers logN ωH)
  hood_nonempty := by
    refine Finset.card_pos.mp ?_
    have hge :=
      card_deepALIOodDom_ge params (quadraticAirMaskShift ωH) (quadraticAirZerofiers logN ωH)
    rw [hd, quadraticAirZerofiers_sum_natDegree] at hge
    omega
  hood_coset := fun _ hz => deepALIOodDom_avoids_coset _ _ _ hz
  hood_mask := fun _ hz => deepALIOodDom_avoids_mask _ _ _ hz
  hood_zerofier := fun _ hz m =>
    deepALIOodDom_avoids_zerofier _ _ _ hz (quadraticAirZerofiers_monic logN ωH m).ne_zero

/-- Underlying FRI parameters of `quadraticAirDeepALISystem`. -/
@[simp] theorem quadraticAirDeepALISystem_params {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (logN : ℕ) (params : FRISmoothParams F) (hd : params.d = logN + 3)
    (hdim : params.dim 0 = 2 ^ logN) (ωH pub0 pub1 pubOut : F)
    (hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F) :
    (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard).params = params := by
  unfold quadraticAirDeepALISystem
  rfl

/-- Deterministic nonlinear degree-2 AIR step recurrence:
`(t0_0, t1_0) = (pub0, pub1)`, `(t0_{i+1}, t1_{i+1}) = (t1_i, t0_i * t1_i + 1)`. -/
@[expose] def quadraticAirStepSeq {F : Type*} [Ring F] (pub0 pub1 : F) : ℕ → F × F
  | 0 => (pub0, pub1)
  | i + 1 =>
    let cur := quadraticAirStepSeq pub0 pub1 i
    (cur.2, cur.1 * cur.2 + 1)

/-- Every valid witness for `quadraticAirDeepALISystem` forces `pubOut` to equal the deterministic
`(2 ^ logN - 1)`-th recurrence output `(quadraticAirStepSeq pub0 pub1 (2 ^ logN - 1)).2`. -/
theorem quadraticAirDeepALISystem_pubOut_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) {pub0 pub1 pubOut : F}
    {hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F}
    {P : Fin 2 → F[X]}
    (hP : (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut
      hcard).IsValidWitness P) :
    pubOut = (quadraticAirStepSeq pub0 pub1 (2 ^ logN - 1)).2 := by
  set sys := quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard
  have hNpos : 1 ≤ 2 ^ logN := Nat.one_le_two_pow
  have hstep : ∀ i : ℕ, i < 2 ^ logN →
      (P 0).eval (ωH ^ i) = (quadraticAirStepSeq pub0 pub1 i).1 ∧
      (P 1).eval (ωH ^ i) = (quadraticAirStepSeq pub0 pub1 i).2 := by
    intro i
    induction i with
    | zero =>
      intro _
      have hev0 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨0, by decide⟩ (x := 1) (by
        simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_X,
          eval_C, sub_self])
      have hev1 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨1, by decide⟩ (x := 1) (by
        simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_X,
          eval_C, sub_self])
      simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
        quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
        MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul,
        sub_eq_zero] at hev0 hev1
      simpa only [pow_zero, quadraticAirStepSeq] using And.intro hev0 hev1
    | succ k ih =>
      intro hk1
      obtain ⟨ht0, ht1⟩ := ih (by omega)
      have hc2 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨2, by decide⟩ (x := ωH ^ k) (by
        simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_pow,
          eval_X, eval_C, root_pow_sub_one_eq_zero hω k])
      have hc3 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨3, by decide⟩ (x := ωH ^ k) (by
        simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_pow,
          eval_X, eval_C, root_pow_sub_one_eq_zero hω k])
      simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
        quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_mul, map_sub,
        map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_none, Option.elim'_some,
        one_mul] at hc2 hc3
      rw [← pow_succ'] at hc2 hc3
      have hne := root_pow_sub_last_ne_zero hω hk1
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_left hne)
      have h3 := sub_eq_zero.mp ((mul_eq_zero.mp hc3).resolve_left hne)
      simp only [quadraticAirStepSeq]
      exact ⟨h2.trans ht1, by rw [h3, ht0, ht1]⟩
  have h4 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨4, by decide⟩
    (x := ωH ^ (2 ^ logN - 1)) (by
      simp only [sys, quadraticAirDeepALISystem, quadraticAirZerofiers, eval_sub, eval_X, eval_C,
        sub_self])
  simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
    quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul, sub_eq_zero] at h4
  exact h4.symm.trans (hstep (2 ^ logN - 1) (by omega)).2

/-- **Exact satisfiability characterization for `quadraticAirDeepALISystem`**: the system is
satisfiable iff `pubOut` equals `(quadraticAirStepSeq pub0 pub1 (2 ^ logN - 1)).2`. -/
theorem quadraticAirDeepALISystem_satisfiable_iff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) (pub0 pub1 pubOut : F)
    {hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F} :
    (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard).Satisfiable ↔
      pubOut = (quadraticAirStepSeq pub0 pub1 (2 ^ logN - 1)).2 := by
  refine ⟨fun ⟨_, hP⟩ => quadraticAirDeepALISystem_pubOut_eq hω hP, fun hout => ?_⟩
  set sys := quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard
  have hNpos : 0 < 2 ^ logN := Nat.two_pow_pos logN
  have : NeZero (2 ^ logN) := ⟨hNpos.ne'⟩
  let f0 : Fin (2 ^ logN) → F := fun i => (quadraticAirStepSeq pub0 pub1 i.val).1
  let f1 : Fin (2 ^ logN) → F := fun i => (quadraticAirStepSeq pub0 pub1 i.val).2
  let P : Fin 2 → F[X] := fun
    | ⟨0, _⟩ => subgroupInterp (2 ^ logN) ωH f0 | ⟨1, _⟩ => subgroupInterp (2 ^ logN) ωH f1
  have hP0 : P 0 = subgroupInterp (2 ^ logN) ωH f0 := rfl
  have hP1 : P 1 = subgroupInterp (2 ^ logN) ωH f1 := rfl
  have hstep_val {i : Fin (2 ^ logN)} (hl : i.val ≠ 2 ^ logN - 1) : (i + 1).val = i.val + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  refine ⟨P, fun i => by
      rw [show sys.params.dim 0 = 2 ^ logN from hdim]
      match i with
      | ⟨0, _⟩ => exact degree_subgroupInterp_lt_succ ωH f0
      | ⟨1, _⟩ => exact degree_subgroupInterp_lt_succ ωH f1,
    fun | ⟨0, _⟩ => ?_ | ⟨1, _⟩ => ?_ | ⟨2, _⟩ => ?_ | ⟨3, _⟩ => ?_ | ⟨4, _⟩ => ?_⟩
  · refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, sys.eval_evalMaskPoly]
    simpa only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul, hP0, subgroupNodes,
      pow_zero, f0, quadraticAirStepSeq, sub_self] using
      congrArg (· - pub0) (eval_subgroupInterp hω f0 ⟨0, hNpos⟩)
  · refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, sys.eval_evalMaskPoly]
    simpa only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul, hP1, subgroupNodes,
      pow_zero, f1, quadraticAirStepSeq, sub_self] using
      congrArg (· - pub1) (eval_subgroupInterp hω f1 ⟨0, hNpos⟩)
  · refine (X_pow_sub_C_one_dvd_iff hω _).mpr fun i => ?_
    rw [sys.eval_evalMaskPoly]
    simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_mul, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_none, Option.elim'_some, one_mul,
      hP0, hP1]
    by_cases hl : i.val = 2 ^ logN - 1
    · simp only [subgroupNodes, hl, sub_self, zero_mul]
    · rw [subgroupNodes_mul_ω hω i, eval_subgroupInterp hω f0 (i + 1), eval_subgroupInterp hω f1 i]
      simp only [f0, f1, hstep_val hl, quadraticAirStepSeq, sub_self, mul_zero]
  · refine (X_pow_sub_C_one_dvd_iff hω _).mpr fun i => ?_
    rw [sys.eval_evalMaskPoly]
    simp only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_mul, map_sub,
      map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_none, Option.elim'_some,
      one_mul, hP0, hP1]
    by_cases hl : i.val = 2 ^ logN - 1
    · simp only [subgroupNodes, hl, sub_self, zero_mul]
    · rw [subgroupNodes_mul_ω hω i, eval_subgroupInterp hω f1 (i + 1),
        eval_subgroupInterp hω f0 i, eval_subgroupInterp hω f1 i]
      simp only [f0, f1, hstep_val hl, quadraticAirStepSeq, sub_self, mul_zero]
  · refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, sys.eval_evalMaskPoly]
    simpa only [sys, quadraticAirDeepALISystem, DeepALISystem.evalConstraintPoint,
      quadraticAirConstraints, quadraticAirMaskCol, quadraticAirMaskShift, map_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, one_mul, hP1, subgroupNodes,
      f1, ← hout, sub_self] using
      congrArg (· - pubOut) (eval_subgroupInterp hω f1 ⟨2 ^ logN - 1, by omega⟩)

/-- Parameterized 2-column nonlinear degree-2 AIR `DeepALISystem` over `BabyBearExt4`
(`N = 2 ^ logN`, blowup `8`, `q` queries, `logN + 3 ≤ babyBearTwoAdicity`). -/
noncomputable def babyBearExt4AirSystem (logN q : ℕ)
    (hlog : logN + 3 ≤ babyBearTwoAdicity) (pub0 pub1 pubOut : BabyBearExt4) :
    DeepALISystem BabyBearExt4 2 4 5 1 :=
  quadraticAirDeepALISystem logN
    (binaryRate8FRIParams logN q
      (algebraMap (ZMod babyBearP) BabyBearExt4 (babyBearGen : ZMod babyBearP))
      (babyBearExt4TwoAdicRoot (logN + 3)) babyBearExt4_shift_ne_zero babyBearExt4_two_ne_zero
      (babyBearExt4_twoAdicRoot_isPrimitiveRoot hlog))
    rfl (binaryRate8FRIParams_dim0 ..) (babyBearExt4TwoAdicRoot logN) pub0 pub1 pubOut (by
      rw [babyBearExt4_card]
      exact ood_card_bound (maxLog := 24) (base := 1000) (k := 4)
        (by simp only [babyBearTwoAdicity] at hlog; omega) (by decide)
        (Nat.pow_lt_pow_left (by decide) (by decide)))

/-- Underlying FRI parameters of `babyBearExt4AirSystem`. -/
@[simp] theorem babyBearExt4AirSystem_params (logN q : ℕ)
    (hlog : logN + 3 ≤ babyBearTwoAdicity) (pub0 pub1 pubOut : BabyBearExt4) :
    (babyBearExt4AirSystem logN q hlog pub0 pub1 pubOut).params =
      binaryRate8FRIParams logN q
        (algebraMap (ZMod babyBearP) BabyBearExt4 (babyBearGen : ZMod babyBearP))
        (babyBearExt4TwoAdicRoot (logN + 3)) babyBearExt4_shift_ne_zero babyBearExt4_two_ne_zero
        (babyBearExt4_twoAdicRoot_isPrimitiveRoot hlog) := by
  unfold babyBearExt4AirSystem quadraticAirDeepALISystem
  rfl

/-- Parameterized 2-column nonlinear degree-2 AIR `DeepALISystem` over `KoalaBearExt4`
(`N = 2 ^ logN`, blowup `8`, `q` queries, `logN + 3 ≤ koalaBearTwoAdicity`). -/
noncomputable def koalaBearExt4AirSystem (logN q : ℕ)
    (hlog : logN + 3 ≤ koalaBearTwoAdicity) (pub0 pub1 pubOut : KoalaBearExt4) :
    DeepALISystem KoalaBearExt4 2 4 5 1 :=
  quadraticAirDeepALISystem logN
    (binaryRate8FRIParams logN q
      (algebraMap (ZMod koalaBearP) KoalaBearExt4 (koalaBearW : ZMod koalaBearP))
      (koalaBearExt4TwoAdicRoot (logN + 3)) koalaBearExt4_shift_ne_zero koalaBearExt4_two_ne_zero
      (koalaBearExt4_twoAdicRoot_isPrimitiveRoot hlog))
    rfl (binaryRate8FRIParams_dim0 ..) (koalaBearExt4TwoAdicRoot logN) pub0 pub1 pubOut (by
      rw [koalaBearExt4_card]
      exact ood_card_bound (maxLog := 21) (base := 1000) (k := 4)
        (by simp only [koalaBearTwoAdicity] at hlog; omega) (by decide)
        (Nat.pow_lt_pow_left (by decide) (by decide)))

/-- Underlying FRI parameters of `koalaBearExt4AirSystem`. -/
@[simp] theorem koalaBearExt4AirSystem_params (logN q : ℕ)
    (hlog : logN + 3 ≤ koalaBearTwoAdicity) (pub0 pub1 pubOut : KoalaBearExt4) :
    (koalaBearExt4AirSystem logN q hlog pub0 pub1 pubOut).params =
      binaryRate8FRIParams logN q
        (algebraMap (ZMod koalaBearP) KoalaBearExt4 (koalaBearW : ZMod koalaBearP))
        (koalaBearExt4TwoAdicRoot (logN + 3)) koalaBearExt4_shift_ne_zero koalaBearExt4_two_ne_zero
        (koalaBearExt4_twoAdicRoot_isPrimitiveRoot hlog) := by
  unfold koalaBearExt4AirSystem quadraticAirDeepALISystem
  rfl

-- Non-vacuity witnesses for `quadraticAirDeepALISystem` (both satisfiable and unsatisfiable).
private example {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F} (hω : IsPrimitiveRoot ωH (2 ^ logN))
    {hcard : (1 + 4) * 2 ^ (logN + 3) + (2 * 2 ^ logN + 3) < Fintype.card F} :
    (∃ pub0 pub1 pubOut : F,
      (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard).Satisfiable) ∧
    (∃ pub0 pub1 pubOut : F,
      ¬ (quadraticAirDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut hcard).Satisfiable) := by
  let x := (quadraticAirStepSeq (0 : F) 0 (2 ^ logN - 1)).2
  refine ⟨⟨0, 0, x, (quadraticAirDeepALISystem_satisfiable_iff hω 0 0 x).mpr rfl⟩,
    ⟨0, 0, x + 1, fun hsat => ?_⟩⟩
  have heq : x + 1 = x := (quadraticAirDeepALISystem_satisfiable_iff hω 0 0 (x + 1)).mp hsat
  exact one_ne_zero (add_left_cancel (heq.trans (add_zero x).symm))

-- Concrete non-vacuity `< 1` RHS witness on `deepALIGame` for `babyBearExt4AirSystem` at
-- `N = 2 ^ 14, d = 17, m = 14, q = 123, e = 57343`: both the adaptive UDR bound holds and its
-- explicit RHS is strictly `< 1`.
private example (pub0 pub1 pubOut : BabyBearExt4)
    (hunsat : ¬ (babyBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut).Satisfiable)
    (adv : DeepALIProver (babyBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut)) :
    let sys := babyBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut
    let rhs : ℝ≥0∞ :=
      (1 : ℝ≥0∞) / (Fintype.card BabyBearExt4 : ℝ≥0∞) +
        (sys.linkDegBound : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) +
        (((2 * 2 ^ sys.params.d - 2 ^ (sys.params.d - sys.params.totalLog) : ℕ) : ℝ≥0∞) /
            (Fintype.card BabyBearExt4 : ℝ≥0∞) +
          (((2 ^ sys.params.d - 57343 - 1 : ℕ) : ℝ≥0∞) / (2 ^ sys.params.d : ℝ≥0∞)) ^
            sys.params.q)
    deepALIGame sys adv true ≤ rhs ∧ rhs < 1 := by
  intro sys rhs
  have hdim : sys.params.dim 0 = 2 ^ 14 :=
    (congrArg (·.dim 0) (babyBearExt4AirSystem_params 14 123 (by decide) pub0 pub1 pubOut)).trans
      (binaryRate8FRIParams_dim0 ..)
  have htot : sys.params.totalLog = 14 :=
    (congrArg FRISmoothParams.totalLog
      (babyBearExt4AirSystem_params 14 123 (by decide) pub0 pub1 pubOut)).trans
      (binaryRate8FRIParams_totalLog ..)
  refine ⟨deepALIGame_le_of_unique (e := 57343) sys hunsat
    (by rw [hdim]; change 2 * 57343 + (2 ^ 14 + 1) ≤ 2 ^ (14 + 3); decide) adv, ?_⟩
  have hcard : 10 ^ 12 ≤ Fintype.card BabyBearExt4 := by
    rw [babyBearExt4_card]
    exact le_of_lt (lt_of_eq_of_lt (by decide : 10 ^ 12 = 1000 ^ 4)
      (Nat.pow_lt_pow_left (by decide) (by decide)))
  have hsumZ : (∑ m : Fin 5, (sys.zerofier m).natDegree) = 2 * 2 ^ 14 + 3 :=
    quadraticAirZerofiers_sum_natDegree 14 _
  have hlink : sys.linkDegBound = 65540 := by rw [DeepALISystem.linkDegBound, hdim, hsumZ]; decide
  have hood : Fintype.card BabyBearExt4 - ((1 + 4) * 2 ^ 17 + (2 * 2 ^ 14 + 3)) ≤
      sys.oodDom.card := by
    have hge := card_deepALIOodDom_ge sys.params sys.maskShift sys.zerofier
    rw [hsumZ] at hge
    exact hge
  have h1 : (1 : ℝ≥0∞) / (Fintype.card BabyBearExt4 : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / (8 : ℝ≥0∞) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      ennreal_div_le_of_mul_le (a := 1) (n := 1) (d := 8) (by omega) (by decide) (by omega)
  have h2 : (sys.linkDegBound : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / (8 : ℝ≥0∞) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      ennreal_div_le_of_mul_le (n := 1) (d := 8) (by omega) (by decide) (by omega)
  have h3 : (((2 * 2 ^ sys.params.d - 2 ^ (sys.params.d - sys.params.totalLog) : ℕ) : ℝ≥0∞) /
      (Fintype.card BabyBearExt4 : ℝ≥0∞)) ≤ (1 : ℝ≥0∞) / (8 : ℝ≥0∞) := by
    rw [htot]
    change (((2 * 2 ^ 17 - 2 ^ (17 - 14) : ℕ) : ℝ≥0∞) / (Fintype.card BabyBearExt4 : ℝ≥0∞)) ≤ _
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      ennreal_div_le_of_mul_le (n := 1) (d := 8) (by omega) (by decide) (by omega)
  have h4 : ((((2 ^ sys.params.d - 57343 - 1 : ℕ) : ℝ≥0∞) / (2 ^ sys.params.d : ℝ≥0∞)) ^
      sys.params.q) ≤ (9 : ℝ≥0∞) / (16 : ℝ≥0∞) := by
    have hnn : ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / (2 ^ 17 : ℝ≥0)) ^ 123) ≤ (9 / 16 : ℝ≥0) := by
      have h9 : (((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / (2 ^ 17 : ℝ≥0)) = (9 / 16 : ℝ≥0) := by
        rw [show 2 ^ 17 - 57343 - 1 = 73728 by decide]
        norm_num
      rw [h9]
      exact (pow_le_pow_of_le_one zero_le (div_le_one_of_le₀ (by norm_num) (by norm_num))
        (by decide : 1 ≤ 123)).trans_eq (pow_one _)
    change ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0∞) / (2 ^ 17 : ℝ≥0∞)) ^ 123) ≤ _
    simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ^ 17 ≠ 0),
      ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0), ENNReal.coe_natCast, ENNReal.coe_ofNat]
      using ENNReal.coe_le_coe.mpr hnn
  have hsum_lt : ((1 : ℝ≥0∞) / 8 + 1 / 8 + (1 / 8 + 9 / 16)) < 1 := by
    have hnn : ((1 : ℝ≥0) / 8 + 1 / 8 + (1 / 8 + 9 / 16)) < 1 := by norm_num
    simpa only [ENNReal.coe_add, ENNReal.coe_div (by norm_num : (8 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (16 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
      using ENNReal.coe_lt_coe.mpr hnn
  exact lt_of_le_of_lt (add_le_add (add_le_add h1 h2) (add_le_add h3 h4)) hsum_lt

-- Completeness and conjecture-free Johnson (`η = 1 / 100, α = 37 / 100`) witness for
-- `koalaBearExt4AirSystem` at `N = 2 ^ 14, d = 17, m = 14, q = 123`.
private example (pub0 pub1 pubOut : KoalaBearExt4) {P : Fin 2 → KoalaBearExt4[X]}
    (hP : (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut).IsValidWitness P) :
    deepALIGame (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut)
      (honestDeepALIProver _ P) = PMF.pure true :=
  deepALIGame_honest_eq_pure_true _ hP

private example (pub0 pub1 pubOut : KoalaBearExt4)
    (hunsat : ¬ (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut).Satisfiable)
    (adv : DeepALIProver (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut)) :
    let sys := koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut
    let L := sys.johnsonListBound (37 / 100 : ℝ)
    deepALIGame sys adv true ≤
      ((L ^ 2 : ℕ) : ℝ≥0∞) / (Fintype.card KoalaBearExt4 : ℝ≥0∞) +
        ((L ^ (2 + (1 + 1)) * sys.linkDegBound : ℕ) : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) +
        ENNReal.ofReal
          (friSmoothBatchJohnsonEtaCommitError sys.params (1 / 100 : ℝ) +
            (37 / 100 : ℝ) ^ sys.params.q) := by
  have hdim : (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut).params.dim 0 = 2 ^ 14 :=
    by rw [koalaBearExt4AirSystem_params, binaryRate8FRIParams_dim0]
  exact deepALIGame_le_of_johnson_eta (η := 1 / 100) (α := 37 / 100)
    (koalaBearExt4AirSystem 14 123 (by decide) pub0 pub1 pubOut) hunsat (by norm_num)
    (by rw [hdim]; exact johnson_alpha_14) (by norm_num)
    (by rw [hdim]; exact johnson_interp_14) (by rw [hdim]; exact johnson_list_14) adv

/-! ### 3. Parameterized 4-Column Affine-Recurrence `DeepALISystem` & 3-Wire Cyclic PLONK PIOP -/

private def affineMaskCol : Fin 6 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 3

private def affineMaskShift {F : Type} [One F] (ωH : F) : Fin 6 → F
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => ωH
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => ωH

private noncomputable def affineConstraints {F : Type} [Field F] (logN : ℕ)
    (ωH pub0 pub1 pubOut β γ : F) : Fin 6 → MvPolynomial (Option (Fin 6)) F
  | ⟨0, _⟩ => MvPolynomial.X (some 0) * MvPolynomial.X (some 1) - MvPolynomial.X (some 2)
  | ⟨1, _⟩ =>
    MvPolynomial.X (some 4) *
        (MvPolynomial.X (some 0) + MvPolynomial.C β * MvPolynomial.X none + MvPolynomial.C γ) -
      MvPolynomial.X (some 5) *
        (MvPolynomial.X (some 1) + MvPolynomial.C (β * ωH) * MvPolynomial.X none +
          MvPolynomial.C γ)
  | ⟨2, _⟩ => MvPolynomial.X (some 0) - MvPolynomial.C pub0
  | ⟨3, _⟩ => MvPolynomial.X (some 4) - MvPolynomial.C 1
  | ⟨4, _⟩ =>
    (MvPolynomial.X none - MvPolynomial.C (ωH ^ (2 ^ logN - 1))) *
      (MvPolynomial.X (some 3) -
        (MvPolynomial.C (3 : F) * MvPolynomial.X (some 0) + MvPolynomial.C pub1 +
          MvPolynomial.C (5 : F)))
  | ⟨5, _⟩ => MvPolynomial.X (some 0) - MvPolynomial.C pubOut

private noncomputable def affineZerofiers {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    Fin 6 → F[X]
  | ⟨0, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨1, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨2, _⟩ => Polynomial.X - Polynomial.C 1
  | ⟨3, _⟩ => Polynomial.X - Polynomial.C 1
  | ⟨4, _⟩ => Polynomial.X ^ (2 ^ logN) - Polynomial.C 1
  | ⟨5, _⟩ => Polynomial.X - Polynomial.C (ωH ^ (2 ^ logN - 1))

private theorem affineZerofiers_monic {F : Type} [Field F] (logN : ℕ) (ωH : F) :
    ∀ m : Fin 6, (affineZerofiers logN ωH m).Monic
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ => monic_X_pow_sub_C 1 (Nat.two_pow_pos logN).ne'
  | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => monic_X_sub_C _

private theorem affine_c1_degBound {F : Type} [Field F] {k : ℕ} (hk : 1 ≤ k) (ωH β γ : F) :
    constraintDegBound
      (MvPolynomial.X (some (4 : Fin 6)) *
          (MvPolynomial.X (some 0) + MvPolynomial.C β * MvPolynomial.X none + MvPolynomial.C γ) -
        MvPolynomial.X (some 5) *
          (MvPolynomial.X (some 1) + MvPolynomial.C (β * ωH) * MvPolynomial.X none +
            MvPolynomial.C γ)) k < k + (k + 1) := by
  have hterm (z u : Fin 6) (c : F) :
      constraintDegBound (MvPolynomial.X (some z) *
        (MvPolynomial.X (some u) + MvPolynomial.C c * MvPolynomial.X none +
          MvPolynomial.C γ)) k ≤ 2 * k := by
    have hm := constraintDegBound_mul_le (MvPolynomial.X (some z))
      (MvPolynomial.X (some u) + MvPolynomial.C c * MvPolynomial.X none + MvPolynomial.C γ) k
    have h1 := constraintDegBound_add_le
      (MvPolynomial.X (some u) + MvPolynomial.C c * MvPolynomial.X none) (MvPolynomial.C γ) k
    have h2 := constraintDegBound_add_le
      (MvPolynomial.X (some u)) (MvPolynomial.C c * MvPolynomial.X none) k
    have h3 := constraintDegBound_mul_le
      (MvPolynomial.C c : MvPolynomial (Option (Fin 6)) F) (MvPolynomial.X none) k
    simp only [constraintDegBound_X_some, constraintDegBound_X_none, constraintDegBound_C]
      at hm h1 h2 h3
    omega
  refine (constraintDegBound_sub_le _ _ k).trans_lt ?_
  have h1 := hterm 4 0 β
  have h2 := hterm 5 1 (β * ωH)
  omega

private theorem affine_c4_degBound {F : Type} [Field F] {k : ℕ} (hk : 1 ≤ k) (wLast pub1 : F) :
    constraintDegBound
      ((MvPolynomial.X none - MvPolynomial.C wLast) *
        (MvPolynomial.X (some (3 : Fin 6)) -
          (MvPolynomial.C (3 : F) * MvPolynomial.X (some 0) +
            MvPolynomial.C pub1 + MvPolynomial.C (5 : F)))) k < k + (k + 1) := by
  refine (constraintDegBound_mul_le _ _ k).trans_lt ?_
  have hl := constraintDegBound_X_none_sub_C (M := 6) wLast k
  have hr := constraintDegBound_sub_le (MvPolynomial.X (some (3 : Fin 6)))
    (MvPolynomial.C (3 : F) * MvPolynomial.X (some 0) + MvPolynomial.C pub1 + MvPolynomial.C 5) k
  have ha1 := constraintDegBound_add_le
    (MvPolynomial.C (3 : F) * MvPolynomial.X (some (0 : Fin 6)) + MvPolynomial.C pub1)
    (MvPolynomial.C 5) k
  have ha2 := constraintDegBound_add_le
    (MvPolynomial.C (3 : F) * MvPolynomial.X (some (0 : Fin 6))) (MvPolynomial.C pub1) k
  have hm3 := constraintDegBound_mul_le (MvPolynomial.C (3 : F) :
    MvPolynomial (Option (Fin 6)) F) (MvPolynomial.X (some 0)) k
  simp only [constraintDegBound_X_some, constraintDegBound_C] at hr ha1 ha2 hm3
  omega

private theorem affineConstraints_degBound {F : Type} [Field F] (logN : ℕ)
    (ωH pub0 pub1 pubOut β γ : F) :
    ∀ m : Fin 6,
      constraintDegBound (affineConstraints logN ωH pub0 pub1 pubOut β γ m) (2 ^ logN) <
        (affineZerofiers logN ωH m).natDegree + (0 + 1) * (2 ^ logN + 1)
  | ⟨0, _⟩ => by
    rw [zero_add, one_mul]
    dsimp only [affineConstraints, affineZerofiers]
    rw [natDegree_X_pow_sub_C]
    refine (constraintDegBound_sub_le _ _ (2 ^ logN)).trans_lt ?_
    have hm := constraintDegBound_mul_le
      (MvPolynomial.X (some (0 : Fin 6)) : MvPolynomial (Option (Fin 6)) F)
      (MvPolynomial.X (some 1)) (2 ^ logN)
    simp only [constraintDegBound_X_some] at hm ⊢
    omega
  | ⟨1, _⟩ => by
    rw [zero_add, one_mul]
    dsimp only [affineConstraints, affineZerofiers]
    rw [natDegree_X_pow_sub_C]
    exact affine_c1_degBound Nat.one_le_two_pow ωH β γ
  | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => by
    rw [zero_add, one_mul]
    dsimp only [affineConstraints, affineZerofiers]
    rw [natDegree_X_sub_C]
    exact (constraintDegBound_X_some_sub_C _ _ _).trans_lt (by omega)
  | ⟨4, _⟩ => by
    rw [zero_add, one_mul]
    dsimp only [affineConstraints, affineZerofiers]
    rw [natDegree_X_pow_sub_C]
    exact affine_c4_degBound Nat.one_le_two_pow _ pub1

/-- Generic parameterized 4-column, 6-mask, 6-constraint (`q_extra = 0`) affine-recurrence
`DeepALISystem` over any finite field `F` with `params.d = logN + 3`, `params.dim 0 = 2 ^ logN`,
subgroup generator `ωH`, and out-of-domain sampling set `deepALIOodDom`. Enforces multiplication
gate `a * b = c`, grand-product step linking with `(β, γ)`, boundary checks `a(1) = pub0`,
`Z(1) = 1`, `a(ω_H^{N-1}) = pubOut`, and step recurrence `a(ω_H X) = 3 a(X) + pub1 + 5`. -/
noncomputable def affineRecurrenceDeepALISystem {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (logN : ℕ) (params : FRISmoothParams F) (hd : params.d = logN + 3)
    (hdim : params.dim 0 = 2 ^ logN) (ωH pub0 pub1 pubOut β γ : F)
    (hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F) :
    DeepALISystem F 4 6 6 0 where
  params := params
  maskCol := affineMaskCol
  maskShift := affineMaskShift ωH
  constraintPoly := affineConstraints logN ωH pub0 pub1 pubOut β γ
  zerofier := affineZerofiers logN ωH
  hzerofier_monic := affineZerofiers_monic logN ωH
  hquot_deg := fun m => by
    rw [hdim]
    exact affineConstraints_degBound logN ωH pub0 pub1 pubOut β γ m
  oodDom := deepALIOodDom params (affineMaskShift ωH) (affineZerofiers logN ωH)
  hood_nonempty := by
    refine Finset.card_pos.mp ?_
    have hge := card_deepALIOodDom_ge params (affineMaskShift ωH) (affineZerofiers logN ωH)
    have hsum : (∑ m : Fin 6, (affineZerofiers logN ωH m).natDegree) = 3 * 2 ^ logN + 3 := by
      rw [Fin.sum_univ_six]
      have h0 : (affineZerofiers logN ωH 0).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
      have h1 : (affineZerofiers logN ωH 1).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
      have h2 : (affineZerofiers logN ωH 2).natDegree = 1 := natDegree_X_sub_C 1
      have h3 : (affineZerofiers logN ωH 3).natDegree = 1 := natDegree_X_sub_C 1
      have h4 : (affineZerofiers logN ωH 4).natDegree = 2 ^ logN := natDegree_X_pow_sub_C 1
      have h5 : (affineZerofiers logN ωH 5).natDegree = 1 := natDegree_X_sub_C _
      rw [h0, h1, h2, h3, h4, h5]
      omega
    rw [hd, hsum] at hge
    omega
  hood_coset := fun _ hz => deepALIOodDom_avoids_coset _ _ _ hz
  hood_mask := fun _ hz => deepALIOodDom_avoids_mask _ _ _ hz
  hood_zerofier := fun _ hz m =>
    deepALIOodDom_avoids_zerofier _ _ _ hz (affineZerofiers_monic logN ωH m).ne_zero

/-- Underlying FRI parameters of `affineRecurrenceDeepALISystem`. -/
@[simp] theorem affineRecurrenceDeepALISystem_params {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (logN : ℕ) (params : FRISmoothParams F) (hd : params.d = logN + 3)
    (hdim : params.dim 0 = 2 ^ logN) (ωH pub0 pub1 pubOut β γ : F)
    (hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F) :
    (affineRecurrenceDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut β γ hcard).params =
      params := by
  unfold affineRecurrenceDeepALISystem
  rfl

/-- Deterministic affine step recurrence `a_{i+1} = 3 a_i + pub1 + 5` from `a_0 = pub0`. -/
@[expose] def affineStepSeq {F : Type*} [Ring F] (pub0 pub1 : F) : ℕ → F
  | 0 => pub0
  | i + 1 => 3 * affineStepSeq pub0 pub1 i + pub1 + 5

/-- Every valid witness for `affineRecurrenceDeepALISystem` pins
`pubOut = affineStepSeq pub0 pub1 (2 ^ logN - 1)`. -/
theorem affineRecurrenceDeepALISystem_pubOut_eq {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) {pub0 pub1 pubOut β γ : F}
    {hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F}
    {P : Fin 4 → F[X]}
    (hP : (affineRecurrenceDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut β γ
      hcard).IsValidWitness P) :
    pubOut = affineStepSeq pub0 pub1 (2 ^ logN - 1) := by
  set sys := affineRecurrenceDeepALISystem logN params hd hdim ωH pub0 pub1 pubOut β γ hcard
  have hNpos : 1 ≤ 2 ^ logN := Nat.one_le_two_pow
  have heval : ∀ i : ℕ, i < 2 ^ logN → (P 0).eval (ωH ^ i) = affineStepSeq pub0 pub1 i := by
    intro i
    induction i with
    | zero =>
      intro _
      have h2 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨2, by decide⟩ (x := 1) (by
        simp only [sys, affineRecurrenceDeepALISystem, affineZerofiers, eval_sub, eval_X, eval_C,
          sub_self])
      simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
        affineConstraints, affineMaskCol, affineMaskShift, map_sub, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Option.elim'_some, one_mul, sub_eq_zero] at h2
      simpa only [pow_zero, affineStepSeq] using h2
    | succ k ih =>
      intro hk1
      have hprev := ih (by omega)
      have h4 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨4, by decide⟩ (x := ωH ^ k) (by
        simp only [sys, affineRecurrenceDeepALISystem, affineZerofiers, eval_sub, eval_pow,
          eval_X, eval_C, root_pow_sub_one_eq_zero hω k])
      simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
        affineConstraints, affineMaskCol, affineMaskShift, map_mul, map_sub, map_add,
        MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_none, Option.elim'_some,
        one_mul] at h4
      rw [← pow_succ'] at h4
      have hstep := sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left
        (root_pow_sub_last_ne_zero hω hk1))
      rw [hprev] at hstep
      simpa only [affineStepSeq] using hstep
  have h5 := evalConstraintPoint_eq_zero_of_isValidWitness hP ⟨5, by decide⟩
    (x := ωH ^ (2 ^ logN - 1)) (by
      simp only [sys, affineRecurrenceDeepALISystem, affineZerofiers, eval_sub, eval_X, eval_C,
        sub_self])
  simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
    affineConstraints, affineMaskCol, affineMaskShift, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, Option.elim'_some, one_mul, sub_eq_zero] at h5
  exact h5.symm.trans (heval (2 ^ logN - 1) (by omega))

/-- Unconditional non-vacuity (unsatisfiable instance): for every `(β, γ)`,
`affineRecurrenceDeepALISystem` admits an unsatisfiable public-input triple. -/
theorem affineRecurrenceDeepALISystem_exists_not_satisfiable {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) (β γ : F)
    {hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F} :
    ∃ pub0 pub1 pubOut : F,
      ¬ (affineRecurrenceDeepALISystem logN params hd hdim ωH
          pub0 pub1 pubOut β γ hcard).Satisfiable := by
  let x := affineStepSeq (0 : F) 0 (2 ^ logN - 1)
  refine ⟨0, 0, x + 1, ?_⟩
  rintro ⟨P, hP⟩
  have heq : x + 1 = x := affineRecurrenceDeepALISystem_pubOut_eq hω hP
  exact one_ne_zero (add_left_cancel (heq.trans (add_zero x).symm))

/-- Unconditional non-vacuity (satisfiable instance): for every `(β, γ)` (requiring no
nonzero-denominator guard), setting `c₀ = -(β + γ)`, constant wires `a = b = C c₀`,
`c = C (c₀ ^ 2)`, and the first-node indicator `Z(1) = 1`, `Z(ωH ^ i) = 0` (`i ≠ 0`) satisfies
`affineRecurrenceDeepALISystem` at `(pub0, pub1, pubOut) = (c₀, -2 * c₀ - 5, c₀)`. -/
theorem affineRecurrenceDeepALISystem_exists_satisfiable {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {logN : ℕ} {params : FRISmoothParams F} {hd : params.d = logN + 3}
    {hdim : params.dim 0 = 2 ^ logN} {ωH : F}
    (hω : IsPrimitiveRoot ωH (2 ^ logN)) (β γ : F)
    {hcard : (1 + 6) * 2 ^ (logN + 3) + (3 * 2 ^ logN + 3) < Fintype.card F} :
    ∃ pub0 pub1 pubOut : F,
      (affineRecurrenceDeepALISystem logN params hd hdim ωH
        pub0 pub1 pubOut β γ hcard).Satisfiable := by
  let c₀ : F := -(β + γ)
  set sys := affineRecurrenceDeepALISystem logN params hd hdim ωH c₀ (-2 * c₀ - 5) c₀ β γ hcard
  have : NeZero (2 ^ logN) := ⟨(Nat.two_pow_pos logN).ne'⟩
  let fZ : Fin (2 ^ logN) → F := fun i => if i = 0 then 1 else 0
  let P : Fin 4 → F[X] := fun
    | ⟨0, _⟩ | ⟨1, _⟩ => Polynomial.C c₀
    | ⟨2, _⟩ => Polynomial.C (c₀ ^ 2)
    | ⟨3, _⟩ => subgroupInterp (2 ^ logN) ωH fZ
  have hP0 : P 0 = Polynomial.C c₀ := rfl
  have hP1 : P 1 = Polynomial.C c₀ := rfl
  have hP2 : P 2 = Polynomial.C (c₀ ^ 2) := rfl
  have hP3 : P 3 = subgroupInterp (2 ^ logN) ωH fZ := rfl
  have hdvd0 {m : Fin 6} (h : sys.evalMaskPoly m P = 0) : sys.zerofier m ∣ sys.evalMaskPoly m P :=
    h.symm ▸ dvd_zero _
  have hbdry {m : Fin 6} (hc : sys.constraintPoly m = MvPolynomial.X (some 0) - MvPolynomial.C c₀) :
      sys.zerofier m ∣ sys.evalMaskPoly m P := by
    refine hdvd0 ?_
    rw [DeepALISystem.evalMaskPoly, hc, ← MvPolynomial.coe_eval₂Hom]
    simp only [sys, affineRecurrenceDeepALISystem, affineMaskCol, map_sub,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Option.elim'_some, hP0, C_comp, sub_self]
  have hkill (j : Fin (2 ^ logN)) : fZ j * (c₀ + β * subgroupNodes (2 ^ logN) ωH j + γ) = 0 := by
    by_cases hj : j = 0
    · subst hj
      simp only [fZ, ↓reduceIte, one_mul, subgroupNodes, Fin.val_zero, pow_zero, mul_one, c₀]
      ring
    · simp only [fZ, hj, ↓reduceIte, zero_mul]
  refine ⟨c₀, -2 * c₀ - 5, c₀, P, fun i => by
      rw [show sys.params.dim 0 = 2 ^ logN from hdim]
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos _)
      | ⟨3, _⟩ => exact degree_subgroupInterp_lt_succ ωH fZ,
    (fun
      | ⟨0, _⟩ => ?_
      | ⟨1, _⟩ => ?_
      | ⟨2, _⟩ => hbdry rfl
      | ⟨3, _⟩ => ?_
      | ⟨4, _⟩ => ?_
      | ⟨5, _⟩ => hbdry rfl)⟩
  · refine hdvd0 ?_
    rw [DeepALISystem.evalMaskPoly, ← MvPolynomial.coe_eval₂Hom]
    simp only [sys, affineRecurrenceDeepALISystem, affineConstraints, affineMaskCol, map_sub,
      map_mul, MvPolynomial.eval₂Hom_X', Option.elim'_some, hP0, hP1, hP2, C_comp]
    rw [map_pow]
    ring
  · refine (X_pow_sub_C_one_dvd_iff hω _).mpr fun i => ?_
    rw [sys.eval_evalMaskPoly]
    simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
      affineConstraints, affineMaskCol, affineMaskShift, map_sub, map_mul, map_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim'_some, Option.elim'_none, hP0, hP1,
      hP3, eval_C, one_mul]
    rw [subgroupNodes_mul_ω hω i, eval_subgroupInterp hω fZ i, eval_subgroupInterp hω fZ (i + 1),
      mul_assoc β, subgroupNodes_mul_ω hω i, hkill i, hkill (i + 1), sub_self]
  · refine Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, sys.eval_evalMaskPoly]
    simp only [sys, affineRecurrenceDeepALISystem, DeepALISystem.evalConstraintPoint,
      affineConstraints, affineMaskCol, affineMaskShift, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, Option.elim'_some, one_mul, hP3, sub_eq_zero]
    simpa only [subgroupNodes, Fin.val_zero, pow_zero, fZ, ↓reduceIte] using
      eval_subgroupInterp hω fZ 0
  · refine hdvd0 ?_
    rw [DeepALISystem.evalMaskPoly, ← MvPolynomial.coe_eval₂Hom]
    simp only [sys, affineRecurrenceDeepALISystem, affineConstraints, affineMaskCol, map_mul,
      map_sub, map_add, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, Option.elim'_some,
      Option.elim'_none, hP0, C_comp, map_neg, map_ofNat]
    ring

/-- Parameterized 4-column affine-recurrence `DeepALISystem` over `GoldilocksExt2`
(`N = 2 ^ logN`, blowup `8`, `q` queries, `logN + 3 ≤ goldilocksTwoAdicity`). -/
noncomputable def goldilocksExt2AffineSystem (logN q : ℕ)
    (hlog : logN + 3 ≤ goldilocksTwoAdicity) (pub0 pub1 pubOut β γ : GoldilocksExt2) :
    DeepALISystem GoldilocksExt2 4 6 6 0 :=
  affineRecurrenceDeepALISystem logN
    (binaryRate8FRIParams logN q
      (algebraMap (ZMod goldilocksP) GoldilocksExt2 (goldilocksW : ZMod goldilocksP))
      (goldilocksExt2TwoAdicRoot (logN + 3)) goldilocksExt2_shift_ne_zero
      goldilocksExt2_two_ne_zero (goldilocksExt2_twoAdicRoot_isPrimitiveRoot hlog))
    rfl (binaryRate8FRIParams_dim0 ..) (goldilocksExt2TwoAdicRoot logN) pub0 pub1 pubOut β γ (by
      rw [goldilocksExt2_card]
      exact ood_card_bound (maxLog := 29) (base := 10 ^ 10) (k := 2)
        (by simp only [goldilocksTwoAdicity] at hlog; omega) (by decide)
        (Nat.pow_lt_pow_left (by decide) (by decide)))

/-- Underlying FRI parameters of `goldilocksExt2AffineSystem`. -/
@[simp] theorem goldilocksExt2AffineSystem_params (logN q : ℕ)
    (hlog : logN + 3 ≤ goldilocksTwoAdicity) (pub0 pub1 pubOut β γ : GoldilocksExt2) :
    (goldilocksExt2AffineSystem logN q hlog pub0 pub1 pubOut β γ).params =
      binaryRate8FRIParams logN q
        (algebraMap (ZMod goldilocksP) GoldilocksExt2 (goldilocksW : ZMod goldilocksP))
        (goldilocksExt2TwoAdicRoot (logN + 3)) goldilocksExt2_shift_ne_zero
        goldilocksExt2_two_ne_zero (goldilocksExt2_twoAdicRoot_isPrimitiveRoot hlog) := by
  unfold goldilocksExt2AffineSystem affineRecurrenceDeepALISystem
  rfl

-- Concrete completeness and Johnson (`η = 1 / 100, α = 37 / 100`) witness for
-- `goldilocksExt2AffineSystem` at `N = 2 ^ 14, d = 17, m = 14, q = 123`.
private example (pub0 pub1 pubOut β γ : GoldilocksExt2) {P : Fin 4 → GoldilocksExt2[X]}
    (hP : (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ).IsValidWitness P) :
    deepALIGame (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ)
      (honestDeepALIProver _ P) = PMF.pure true :=
  deepALIGame_honest_eq_pure_true _ hP

private example (pub0 pub1 pubOut β γ : GoldilocksExt2)
    (hunsat : ¬ (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ).Satisfiable)
    (adv : DeepALIProver (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ)) :
    let sys := goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ
    let L := sys.johnsonListBound (37 / 100 : ℝ)
    deepALIGame sys adv true ≤
      ((L ^ 4 : ℕ) : ℝ≥0∞) / (Fintype.card GoldilocksExt2 : ℝ≥0∞) +
        ((L ^ (4 + (0 + 1)) * sys.linkDegBound : ℕ) : ℝ≥0∞) / (sys.oodDom.card : ℝ≥0∞) +
        ENNReal.ofReal
          (friSmoothBatchJohnsonEtaCommitError sys.params (1 / 100 : ℝ) +
            (37 / 100 : ℝ) ^ sys.params.q) := by
  have hdim :
      (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ).params.dim 0 = 2 ^ 14 :=
    by rw [goldilocksExt2AffineSystem_params, binaryRate8FRIParams_dim0]
  exact deepALIGame_le_of_johnson_eta (η := 1 / 100) (α := 37 / 100)
    (goldilocksExt2AffineSystem 14 123 (by decide) pub0 pub1 pubOut β γ) hunsat (by norm_num)
    (by rw [hdim]; exact johnson_alpha_14) (by norm_num)
    (by rw [hdim]; exact johnson_interp_14) (by rw [hdim]; exact johnson_list_14) adv

/-- Cyclic copy-constraint involution on `Fin 3 × Fin n` enforcing `b_i = a_{i + 1}` (mod `n`). -/
@[expose] def cyclicCopyPerm (n : ℕ) [NeZero n] : Equiv.Perm (Fin 3 × Fin n) where
  toFun
    | (0, i) => (1, i - 1)
    | (1, i) => (0, i + 1)
    | (2, i) => (2, i)
  invFun
    | (0, i) => (1, i - 1)
    | (1, i) => (0, i + 1)
    | (2, i) => (2, i)
  left_inv p := by
    rcases p with ⟨r, i⟩
    fin_cases r
    · simp only [Fin.isValue, Fin.zero_eta, sub_add_cancel]
    · simp only [Fin.isValue, Fin.mk_one, add_sub_cancel_right]
    · rfl
  right_inv p := by
    rcases p with ⟨r, i⟩
    fin_cases r
    · simp only [Fin.isValue, Fin.zero_eta, sub_add_cancel]
    · simp only [Fin.isValue, Fin.mk_one, add_sub_cancel_right]
    · rfl

/-- `n`-gate multiplication-gate PLONK circuit (`a_i * b_i - c_i = 0`) with cyclic wiring
`b_i = a_{i + 1}` over any commutative ring `F`. -/
@[expose] def cyclicMulPlonkCircuit (F : Type*) [CommRing F] (n : ℕ) [NeZero n] :
    PlonkCircuit F n where
  qL := fun _ => 0
  qR := fun _ => 0
  qO := fun _ => -1
  qM := fun _ => 1
  qC := fun _ => 0
  σ := cyclicCopyPerm n

/-- Coset tag multipliers `[1, 7, 49]` in `GoldilocksExt2` for the 3 PLONK wire columns. -/
@[expose] def goldilocksCosetK : Fin 3 → GoldilocksExt2
  | ⟨0, _⟩ => algebraMap (ZMod goldilocksP) GoldilocksExt2 (1 : ZMod goldilocksP)
  | ⟨1, _⟩ => algebraMap (ZMod goldilocksP) GoldilocksExt2 (7 : ZMod goldilocksP)
  | ⟨2, _⟩ => algebraMap (ZMod goldilocksP) GoldilocksExt2 (49 : ZMod goldilocksP)

private def goldilocksCosetKBase : Fin 3 → ZMod goldilocksP
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 49

private theorem goldilocksCosetK_eq_algebraMap :
    ∀ r : Fin 3,
      goldilocksCosetK r = algebraMap (ZMod goldilocksP) GoldilocksExt2 (goldilocksCosetKBase r)
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem zmod_pow_ne_of_powMod {a b e p : ℕ}
    (hne : Nat.powMod a e p ≠ Nat.powMod b e p) :
    (a : ZMod p) ^ e ≠ (b : ZMod p) ^ e := fun h => by
  rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff',
    ← Nat.powMod_def, ← Nat.powMod_def] at h
  exact hne h

private theorem goldilocks_pow1024_distinct :
    ((1 : ZMod goldilocksP) ^ 1024 ≠ (7 : ZMod goldilocksP) ^ 1024) ∧
    ((1 : ZMod goldilocksP) ^ 1024 ≠ (49 : ZMod goldilocksP) ^ 1024) ∧
    ((7 : ZMod goldilocksP) ^ 1024 ≠ (49 : ZMod goldilocksP) ^ 1024) := by
  have h17 : ((1 : ℕ) : ZMod goldilocksP) ^ 1024 ≠ ((7 : ℕ) : ZMod goldilocksP) ^ 1024 :=
    zmod_pow_ne_of_powMod (by decide +kernel)
  have h149 : ((1 : ℕ) : ZMod goldilocksP) ^ 1024 ≠ ((49 : ℕ) : ZMod goldilocksP) ^ 1024 :=
    zmod_pow_ne_of_powMod (by decide +kernel)
  have h749 : ((7 : ℕ) : ZMod goldilocksP) ^ 1024 ≠ ((49 : ℕ) : ZMod goldilocksP) ^ 1024 :=
    zmod_pow_ne_of_powMod (by decide +kernel)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using ⟨h17, h149, h749⟩

/-- Kernel-certified coset-tag injectivity of `tag goldilocksCosetK (goldilocksExt2TwoAdicRoot 10)`
on `Fin 3 × Fin 1024`. -/
theorem goldilocksCosetTag_injective :
    Function.Injective (tag (n := 1024) goldilocksCosetK (goldilocksExt2TwoAdicRoot 10)) := by
  have hω : IsPrimitiveRoot (goldilocksExt2TwoAdicRoot 10) 1024 :=
    goldilocksExt2_twoAdicRoot_isPrimitiveRoot (by decide)
  have hωpow : (goldilocksExt2TwoAdicRoot 10) ^ 1024 = 1 := hω.pow_eq_one
  intro ⟨r₁, i₁⟩ ⟨r₂, i₂⟩ heq
  simp only [tag] at heq
  have hpow : (goldilocksCosetK r₁) ^ 1024 = (goldilocksCosetK r₂) ^ 1024 := by
    have h1 := congrArg (· ^ 1024) heq
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm i₁.val, pow_mul, hωpow, one_pow, mul_one,
      ← pow_mul, mul_comm i₂.val, pow_mul, hωpow, one_pow, mul_one] at h1
    exact h1
  have hr : r₁ = r₂ := by
    obtain ⟨h17, h149, h749⟩ := goldilocks_pow1024_distinct
    rw [goldilocksCosetK_eq_algebraMap, goldilocksCosetK_eq_algebraMap, ← map_pow, ← map_pow]
      at hpow
    have hbase : goldilocksCosetKBase r₁ ^ 1024 = goldilocksCosetKBase r₂ ^ 1024 :=
      QuadraticAlgebra.algebraMap_injective hpow
    fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact absurd hbase h17
    · exact absurd hbase h149
    · exact absurd hbase.symm h17
    · rfl
    · exact absurd hbase h749
    · exact absurd hbase.symm h149
    · exact absurd hbase.symm h749
    · rfl
  subst hr
  have hk_ne : goldilocksCosetK r₁ ≠ 0 := by
    rw [goldilocksCosetK_eq_algebraMap]
    intro h0
    have hbase : goldilocksCosetKBase r₁ = 0 :=
      QuadraticAlgebra.algebraMap_injective (h0.trans (map_zero _).symm)
    fin_cases r₁ <;> exact absurd hbase (by decide)
  have hωeq : goldilocksExt2TwoAdicRoot 10 ^ i₁.val = goldilocksExt2TwoAdicRoot 10 ^ i₂.val :=
    mul_left_cancel₀ hk_ne heq
  exact Prod.ext rfl (Fin.ext (hω.pow_inj i₁.isLt i₂.isLt hωeq))

/-- **Concrete `Game.SuccWithin` PLONK univariate PIOP soundness** for
`cyclicMulPlonkCircuit GoldilocksExt2 1024`: any degree-bounded adaptive prover cheats in
`plonkPIOPSoundnessGame` with probability at most `7170 / goldilocksP ^ 2` (in `ℝ≥0`). -/
theorem goldilocks_plonkPIOP_succWithin {Resource : Type*}
    {Within : ℕ → Resource → PlonkPIOPProver (fun _ => GoldilocksExt2) (fun _ => 1024) → Prop}
    (hdeg : ∀ m r P, Within m r P → ∀ st ∈ (P.prove m).support, st.WithinDegree) :
    Game.SuccWithin
      (plonkPIOPSoundnessGame (fun _ => cyclicMulPlonkCircuit GoldilocksExt2 1024)
        (fun _ => goldilocksCosetK) (fun _ => goldilocksExt2TwoAdicRoot 10))
      Within
      (fun _ _ => (7170 : ℝ≥0) / ((goldilocksP ^ 2 : ℕ) : ℝ≥0)) := by
  have h := succWithin_plonkPIOPSoundnessGame
    (F := fun _ => GoldilocksExt2) (N := fun _ => 1024)
    (fun _ => cyclicMulPlonkCircuit GoldilocksExt2 1024)
    (fun _ => goldilocksCosetK) (fun _ => goldilocksExt2TwoAdicRoot 10) (Within := Within)
    (fun m r P hw => ⟨goldilocksExt2_twoAdicRoot_isPrimitiveRoot (by decide),
      goldilocksCosetTag_injective, hdeg m r P hw⟩)
  simpa only [goldilocksExt2_card, show ((7 * 1024 + 2 : ℕ) : ℝ≥0) = 7170 by norm_num] using h

-- Non-vacuity and completeness witnesses for `cyclicMulPlonkCircuit GoldilocksExt2 1024`.
private example :
    PlonkSat (cyclicMulPlonkCircuit GoldilocksExt2 1024)
      ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩ ∧
    ¬ PlonkSat (cyclicMulPlonkCircuit GoldilocksExt2 1024)
      ⟨fun _ => 1, fun _ => 1, fun _ => 0⟩ := by
  refine ⟨⟨fun _ => by dsimp only [cyclicMulPlonkCircuit]; ring,
    fun ⟨r, _⟩ => by fin_cases r <;> rfl⟩, fun h => ?_⟩
  have hg := h.1 0
  simp only [cyclicMulPlonkCircuit, zero_mul, one_mul, mul_zero, add_zero, zero_add] at hg
  exact one_ne_zero hg

private example (w : PlonkWitness GoldilocksExt2 1024)
    (hgate : PlonkGateSat (cyclicMulPlonkCircuit GoldilocksExt2 1024) w)
    (hcopy : PlonkCopySat (cyclicMulPlonkCircuit GoldilocksExt2 1024) w)
    (β γ α : GoldilocksExt2)
    (hden : ∀ p : Fin 3 × Fin 1024,
      wireVal w p + β * tag goldilocksCosetK (goldilocksExt2TwoAdicRoot 10)
        ((cyclicMulPlonkCircuit GoldilocksExt2 1024).σ p) + γ ≠ 0) :
    let C := cyclicMulPlonkCircuit GoldilocksExt2 1024
    let ω := goldilocksExt2TwoAdicRoot 10
    let a := subgroupInterp 1024 ω w.a
    let b := subgroupInterp 1024 ω w.b
    let c := subgroupInterp 1024 ω w.c
    let Z := plonkGrandProd goldilocksCosetK ω C.σ w β γ
    (Polynomial.X ^ 1024 - 1) ∣ plonkAggPoly C goldilocksCosetK ω a b c Z β γ α ∧
      plonkQuotPoly C goldilocksCosetK ω a b c Z β γ α * (Polynomial.X ^ 1024 - 1) =
        plonkAggPoly C goldilocksCosetK ω a b c Z β γ α ∧
      (plonkQuotPoly C goldilocksCosetK ω a b c Z β γ α).natDegree ≤ 3 * 1024 - 1 :=
  plonkPIOP_complete (cyclicMulPlonkCircuit GoldilocksExt2 1024) goldilocksCosetK
    (goldilocksExt2_twoAdicRoot_isPrimitiveRoot (by decide)) w hgate hcopy β γ α hden

/-! ### 4. Generic `Game.SuccWithin` Batched BCS-FRI ROM Soundness & Small-Prime Witnesses -/

private theorem coe_friSmoothRBRError_eq {F : Type} [Field F] [Fintype F]
    (params : FRISmoothParams F) (e B : ℕ) :
    friSmoothRBRError params e B =
      ((max ((B : ℝ≥0) / (Fintype.card F : ℝ≥0))
        ((((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / ((2 ^ params.d : ℕ) : ℝ≥0)) ^
          params.q) : ℝ≥0) : ℝ≥0∞) := by
  have hF : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2d : ((2 ^ params.d : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  rw [friSmoothRBRError, ENNReal.coe_max, ENNReal.coe_div hF, ENNReal.coe_pow, ENNReal.coe_div h2d]
  simp only [ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat]

private theorem friBatchBCS_succWithin_of_rbr {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) (t e : ℕ) (ε_rbr : ℝ≥0)
    (hesc : ∀ x ∉ params.batchProximityLang t e, ∀ pref π,
      friSmoothBatchDoomed params t (2 ^ params.d - e - 1) x pref →
      (PMF.uniformOfFintype (FRIBatchChal F params.d params.q t)).toOuterMeasure
        {c | ¬ friSmoothBatchGoodStep params t (2 ^ params.d - e - 1) x pref π c} ≤
      (ε_rbr : ℝ≥0∞))
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e)
          (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params t) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 2) σ
        (Fintype.card (FRIBatchChal F params.d params.q t)) b.fsQueries
        (b.mtQueries + b.verQueries) ε_rbr) :=
  (Game.indistinguishableWithin_pure_false_iff _ _ _).mp <|
    bcsROMSoundness_within (fun _ => friSmoothBatchIOP params t)
      (fun _ => params.batchProximityLang t e)
      (fun _ => friSmoothBatchDoomed params t (2 ^ params.d - e - 1))
      (fun _ => friSmoothBatchGoodStep params t (2 ^ params.d - e - 1))
      (fun _ => friSmoothBatchIOP_rbrSound params t e)
      (fun _ => ε_rbr) (fun _ => hesc)
      (fun _ => encSym) (fun _ => decSym) (fun _ => hdec) (fun _ => 0) id

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the unconditional
unique-decoding regime (`2 * e + params.dim 0 ≤ 2 ^ params.d`), indexed by Merkle digest length
`σ` and `BCSProverBudget`, over any finite field `F` with an invertible `List Bool` symbol codec.
-/
theorem friBatchBCS_romSoundness_succWithin_of_unique {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (params : FRISmoothParams F) (t : ℕ) {e : ℕ}
    (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e)
          (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params t) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 2) σ
        (Fintype.card (FRIBatchChal F params.d params.q t)) b.fsQueries
        (b.mtQueries + b.verQueries)
        (max (((2 ^ params.d : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0))
          ((((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / ((2 ^ params.d : ℕ) : ℝ≥0)) ^ params.q))) :=
  friBatchBCS_succWithin_of_rbr params t e _ (fun x hx pref π hd => by
    refine (friSmoothBatchRBREscape_of_escape params t
      (smoothBatchRound0Escape_of_unique params t huniq)
      (weightedCurveGapBound_of_unique params huniq) x hx pref π hd).trans ?_
    have hF : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h1 : (2 ^ params.d : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
        ((((2 ^ params.d : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div hF, ENNReal.coe_natCast, ENNReal.coe_natCast, Nat.cast_pow,
        Nat.cast_ofNat]
    rw [friSmoothBatchRBRError, coe_friSmoothRBRError_eq, h1, ENNReal.coe_max, ENNReal.coe_max]
    exact max_le (le_max_left _ _) (max_le
      ((ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _))).trans (le_max_left _ _))
      (le_max_right _ _))) hdec

/-- Concrete `Game.SuccWithin` compiled batched BCS-FRI ROM soundness in the conjecture-free
Johnson `η`-gap regime (`0 < η`, `(e : ℝ) / 2 ^ d ≤ 1 - √ρ - η`), indexed by Merkle digest length
`σ` and `BCSProverBudget`, over any finite field `F` with an invertible `List Bool` symbol codec.
-/
theorem friBatchBCS_romSoundness_succWithin_of_johnson_eta {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (params : FRISmoothParams F) (t : ℕ) {e : ℕ} {η : ℝ} (hη : 0 < η)
    (he : (e : ℝ) / (2 ^ params.d : ℝ) ≤
      1 - Real.sqrt ((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) - η)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) :
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt F params.d t)
            (FRIBatchChal F params.d params.q t))
          (FRIBatchStmt F params.d t × BCSProof (params.m + 2) F)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params t) encSym (params.batchProximityLang t e)
          (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params t) (fun _ => encSym))
      (fun σ b => bcsROMError (params.m + 2) σ
        (Fintype.card (FRIBatchChal F params.d params.q t)) b.fsQueries
        (b.mtQueries + b.verQueries)
        (max (Real.toNNReal (115200 * ((2 ^ params.d : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ params.d : ℝ)) * (η ^ 6) * (Fintype.card F : ℝ))))
          (max ((friSmoothJohnsonEtaCommitBound params η : ℝ≥0) / (Fintype.card F : ℝ≥0))
            ((((2 ^ params.d - e - 1 : ℕ) : ℝ≥0) / ((2 ^ params.d : ℕ) : ℝ≥0)) ^
              params.q)))) :=
  friBatchBCS_succWithin_of_rbr params t e _ (fun x hx pref π hd => by
    refine (friSmoothBatchRBREscape_of_escape params t
      (smoothBatchRound0Escape_of_johnson_eta params t hη he)
      (weightedCurveGapBound_of_johnson_eta params hη he) x hx pref π hd).trans_eq ?_
    rw [friSmoothBatchRBRError, coe_friSmoothRBRError_eq, ENNReal.coe_max]
    rfl) hdec

-- Concrete `N = 2 ^ 14, d = 17, m = 14, q = 123` BCS-FRI ROM `Game.SuccWithin` instantiations
-- wiring the fixed-width codecs for `GoldilocksExt2` (UDR `e = 57343`), `BabyBearExt4`
-- (Johnson `e = 82575, η = 1 / 100`), and `KoalaBearExt4` (UDR `e = 57343`).
private example :
    let params := binaryRate8FRIParams 14 123
      (algebraMap (ZMod goldilocksP) GoldilocksExt2 (goldilocksW : ZMod goldilocksP))
      (goldilocksExt2TwoAdicRoot 17) goldilocksExt2_shift_ne_zero goldilocksExt2_two_ne_zero
      (goldilocksExt2_twoAdicRoot_isPrimitiveRoot (by decide))
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt GoldilocksExt2 17 6)
            (FRIBatchChal GoldilocksExt2 17 123 6))
          (FRIBatchStmt GoldilocksExt2 17 6 × BCSProof 16 GoldilocksExt2)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params 6) (encodeQuadraticAlgebraLE 64 goldilocksP)
          (params.batchProximityLang 6 57343) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params 6)
        (fun _ => encodeQuadraticAlgebraLE 64 goldilocksP))
      (fun σ b => bcsROMError 16 σ (Fintype.card (FRIBatchChal GoldilocksExt2 17 123 6))
        b.fsQueries (b.mtQueries + b.verQueries)
        (max (((2 ^ 17 : ℕ) : ℝ≥0) / (Fintype.card GoldilocksExt2 : ℝ≥0))
          ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ^ 123))) := by
  intro params
  exact friBatchBCS_romSoundness_succWithin_of_unique params 6 (e := 57343)
    (by dsimp only [params]; rw [binaryRate8FRIParams_dim0]; decide)
    (decodeQuadraticAlgebraLE_leftInverse (w := 64) (p := goldilocksP)
      (a := (goldilocksW : ZMod goldilocksP)) (b := 0) (by decide))

private example :
    let params := binaryRate8FRIParams 14 123
      (algebraMap (ZMod babyBearP) BabyBearExt4 (babyBearGen : ZMod babyBearP))
      (babyBearExt4TwoAdicRoot 17) babyBearExt4_shift_ne_zero babyBearExt4_two_ne_zero
      (babyBearExt4_twoAdicRoot_isPrimitiveRoot (by decide))
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt BabyBearExt4 17 5)
            (FRIBatchChal BabyBearExt4 17 123 5))
          (FRIBatchStmt BabyBearExt4 17 5 × BCSProof 16 BabyBearExt4)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params 5) (encodeBinomialExt4LE 32 babyBearP)
          (params.batchProximityLang 5 82575) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params 5)
        (fun _ => encodeBinomialExt4LE 32 babyBearP))
      (fun σ b => bcsROMError 16 σ (Fintype.card (FRIBatchChal BabyBearExt4 17 123 5))
        b.fsQueries (b.mtQueries + b.verQueries)
        (max (Real.toNNReal (115200 * ((2 ^ 17 : ℝ) ^ 2) /
            (((params.dim 0 : ℝ) / (2 ^ 17 : ℝ)) * ((1 / 100 : ℝ) ^ 6) *
              (Fintype.card BabyBearExt4 : ℝ))))
          (max ((friSmoothJohnsonEtaCommitBound params (1 / 100 : ℝ) : ℝ≥0) /
              (Fintype.card BabyBearExt4 : ℝ≥0))
            ((((2 ^ 17 - 82575 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ^ 123)))) := by
  intro params
  exact friBatchBCS_romSoundness_succWithin_of_johnson_eta params 5 (e := 82575) (η := 1 / 100)
    (by norm_num) (by dsimp only [params]; rw [binaryRate8FRIParams_dim0]; exact johnson_e_14)
    (decodeBinomialExt4LE_leftInverse (w := 32) (p := babyBearP)
      (W := (babyBearW : ZMod babyBearP)) (by decide))

private example :
    let params := binaryRate8FRIParams 14 123
      (algebraMap (ZMod koalaBearP) KoalaBearExt4 (koalaBearW : ZMod koalaBearP))
      (koalaBearExt4TwoAdicRoot 17) koalaBearExt4_shift_ne_zero koalaBearExt4_two_ne_zero
      (koalaBearExt4_twoAdicRoot_isPrimitiveRoot (by decide))
    Game.SuccWithin
      (fun (P : ∀ _ : ℕ, OracleComp (BCSROMSpec (FRIBatchStmt KoalaBearExt4 17 5)
            (FRIBatchChal KoalaBearExt4 17 123 5))
          (FRIBatchStmt KoalaBearExt4 17 5 × BCSProof 16 KoalaBearExt4)) σ =>
        bcsSoundnessGame (friSmoothBatchIOP params 5) (encodeBinomialExt4LE 32 koalaBearP)
          (params.batchProximityLang 5 57343) (P σ) σ)
      (WithinBCSProverQueries (fun _ => friSmoothBatchIOP params 5)
        (fun _ => encodeBinomialExt4LE 32 koalaBearP))
      (fun σ b => bcsROMError 16 σ (Fintype.card (FRIBatchChal KoalaBearExt4 17 123 5))
        b.fsQueries (b.mtQueries + b.verQueries)
        (max (((2 ^ 17 : ℕ) : ℝ≥0) / (Fintype.card KoalaBearExt4 : ℝ≥0))
          ((((2 ^ 17 - 57343 - 1 : ℕ) : ℝ≥0) / ((2 ^ 17 : ℕ) : ℝ≥0)) ^ 123))) := by
  intro params
  exact friBatchBCS_romSoundness_succWithin_of_unique params 5 (e := 57343)
    (by dsimp only [params]; rw [binaryRate8FRIParams_dim0]; decide)
    (decodeBinomialExt4LE_leftInverse (w := 32) (p := koalaBearP)
      (W := (koalaBearW : ZMod koalaBearP)) (by decide))

end Cslib.Crypto.Protocols.FRI
