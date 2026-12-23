/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassRaw
public import CslibFrontier.Crypto.Primitives.Curves.ShortWeierstrassSEC1
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Crypto.Primitives.ByteString.Uniform
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Shared Helpers for Concrete Short-Weierstrass `NominalGroup` Adapters

This module provides curve-independent building blocks shared by the concrete NIST P-256 and
NIST P-384 `NominalGroup` and `EncodedGapDH` adapters ([ConnollyBarnes2026], Section 3.1.1;
[ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3):

* **Computable uniform byte and nonzero-scalar sampling**: `sampleFixedBytesComp`,
  `sampleFixedBytes`, and `sampleNonzeroZMod` (avoiding `Fintype` enumeration on 256/384-bit
  `ZMod` moduli).
* **Rejection-sampling statistical-distance bounds**: `tryScalarChunk` (single-chunk big-endian
  rejection sampling, used by P-384) and `rejectSample4` (four-chunk big-endian rejection sampling,
  used by P-256), with exact failure probabilities and `CloseTo` closeness to
  `some <$> sampleNonzeroZMod`.
* **Cofactor-1 Hasse characterization and strict uncompressed SEC 1 decoding**:
  `natCard_eq_of_hasse_cofactor_one`, `mem_zmultiples_of_natCard_eq`, `smul_ne_zero_of_prime`, and
  `deserializeUncompressedSubgroup` for prime-order short-Weierstrass curves wired directly into
  `NominalGroup` with `validElem := (· ≠ 0)` and `NominalGroup.Lawful.of_mulAction`.
* **Polymorphic polynomial-time `x`-coordinate lifting**: `liftXCoordRaw` together with
  `computableInPolyTime_liftXCoordRaw`, `liftXCoordRaw_isOnShortWeierstrassRaw`,
  `liftXCoordRaw_complete_shortWeierstrass`, and `liftXCoordRaw_sound_shortWeierstrass` for
  `SharedSecretEncoding.PreimageSpec.ofNegPair` (`k = 2`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.sampleFixedBytesComp`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.sampleFixedBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.sampleNonzeroZMod`: computable uniform byte
  and nonzero `ZMod` samplers.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.tryScalarChunk`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.rejectSample4`: single-chunk and four-chunk
  big-endian rejection-sampling scalar derivation ([ConnollyBarnes2026], Section 3.1.1).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.deserializeUncompressedSubgroup`: strict
  uncompressed SEC 1 non-identity decoder into a cofactor-1 subgroup.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.liftXCoordRaw`: polymorphic polynomial-time
  big-endian `x`-coordinate lifter for `p ≡ 3 (mod 4)` short-Weierstrass curves.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.eval_sampleFixedBytes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mem_support_sampleNonzeroZMod_iff`:
  exact distribution and support laws for byte and nonzero-scalar sampling.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.closeTo_oneChunkRejection`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.rejectSample4_pmf_none`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.closeTo_rejectSample4`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.ratio_lt_inv_two_pow`: exact rejection
  probability and `CloseTo` closeness to uniform nonzero scalars.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.natCard_eq_of_hasse_cofactor_one`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mem_zmultiples_of_natCard_eq`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.smul_ne_zero_of_prime`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.lawful_primeOrderNominalGroup`: Hasse
  cofactor-1 characterization, nonzero prime-order scalar action, and `NominalGroup.Lawful`
  builder.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.computableInPolyTime_liftXCoordRaw`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.liftXCoordRaw_isOnShortWeierstrassRaw`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.liftXCoordRaw_complete_shortWeierstrass`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.liftXCoordRaw_sound_shortWeierstrass`:
  polymorphic polynomial-time certificate and `k = 2` completeness/soundness for `x`-coordinate
  lifting.

## References

* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*][ConnollyBarnes2026],
  Section 3.1.1.
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.ShortWeierstrassRaw Cslib.Crypto.ShortWeierstrassSEC1
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Computable Uniform Byte and Nonzero-Scalar Samplers -/

/-- Computable uniform sampler for fixed-length byte arrays `FixedBytes m`, built recursively from
`ProbComp.unifFin 255`. -/
@[expose] def sampleFixedBytesComp : (m : ℕ) → ProbComp (FixedBytes m)
  | 0 => pure Fin.elim0
  | m + 1 => do
    let b ← ProbComp.unifFin 255
    let rest ← sampleFixedBytesComp m
    return Fin.cons b rest

/-- Computable uniform sampler for `m`-byte lists. -/
@[expose] def sampleFixedBytes (m : ℕ) : ProbComp (List Byte) :=
  FixedBytes.toList <$> sampleFixedBytesComp m

/-- `sampleFixedBytesComp m` denotes the exact uniform distribution on `FixedBytes m`. -/
theorem eval_sampleFixedBytesComp (m : ℕ) :
    ProbComp.eval (sampleFixedBytesComp m) = PMF.uniformOfFintype (FixedBytes m) := by
  induction m with
  | zero =>
    ext x
    have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
    subst hx
    simp [sampleFixedBytesComp]
  | succ m ih =>
    ext x
    simp only [sampleFixedBytesComp, ProbComp.eval_bind, ProbComp.eval_unifFin, ih,
      PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, FixedBytes.card]
    rw [tsum_eq_single (x 0)]
    · rw [tsum_eq_single (Fin.tail x)]
      · have h256 : ((256 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
        have htop : ((256 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hpow : 2 ^ (8 * (m + 1)) = 256 * 2 ^ (8 * m) := by
          rw [mul_add, mul_one, pow_add, mul_comm]
          rfl
        simp only [Fin.cons_self_tail, ProbComp.eval_pure, PMF.pure_apply_self, mul_one,
          show (255 + 1 : ℕ) = 256 from rfl, hpow, Nat.cast_mul,
          ENNReal.mul_inv (Or.inl h256) (Or.inl htop)]
      · intro r hr
        have hne : x ≠ Fin.cons (x 0) r := fun heq => hr (by
          have := congrArg Fin.tail heq
          simpa only [Fin.tail_cons] using this.symm)
        simp [hne]
    · intro b hb
      rw [tsum_eq_zero_iff.mpr fun r => ?_, mul_zero]
      have hne : x ≠ Fin.cons b r := fun heq => hb (by
        have := congrArg (fun f => f 0) heq
        simpa only [Fin.cons_zero] using this.symm)
      simp [hne]

/-- `sampleFixedBytes m` denotes `FixedBytes.toList` applied to uniform `FixedBytes m`. -/
theorem eval_sampleFixedBytes (m : ℕ) :
    ProbComp.eval (sampleFixedBytes m) =
      (PMF.uniformOfFintype (FixedBytes m)).map FixedBytes.toList := by
  rw [sampleFixedBytes, ProbComp.eval_map, eval_sampleFixedBytesComp]

/-- Computable uniform sampler for nonzero scalars in `ZMod n` (`1 ≤ k < n`), built directly from
`ProbComp.unifFin (n - 2)` so large moduli never enumerate `ZMod.fintype`. -/
@[expose] def sampleNonzeroZMod (n : ℕ) (_hn : 1 < n) : ProbComp (ZMod n) :=
  (fun i : Fin (n - 2 + 1) => ((i.val + 1 : ℕ) : ZMod n)) <$> ProbComp.unifFin (n - 2)

private theorem natCast_succ_ne_zero {n : ℕ} {i : Fin (n - 2 + 1)} (hn : 1 < n) :
    ((i.val + 1 : ℕ) : ZMod n) ≠ 0 := by
  intro hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

private theorem eval_sampleNonzeroZMod_apply (n : ℕ) [NeZero n] (hn : 1 < n) (k : ZMod n) :
    ProbComp.eval (sampleNonzeroZMod n hn) k =
      if k = 0 then 0 else ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [sampleNonzeroZMod, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fin]
  split_ifs with hk
  · subst hk
    exact tsum_eq_zero_iff.mpr fun i => ite_eq_right_iff.mpr fun h =>
      absurd h.symm (natCast_succ_ne_zero hn)
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero k).mp hk)
    have hklt : k.val < n := ZMod.val_lt k
    let i₀ : Fin (n - 2 + 1) := ⟨k.val - 1, by omega⟩
    rw [tsum_eq_single i₀]
    · have hi₀ : k = ((i₀.val + 1 : ℕ) : ZMod n) := by
        simp only [i₀, Nat.sub_add_cancel hkpos, ZMod.natCast_zmod_val]
      rw [ite_eq_left_iff.mpr (fun h => absurd hi₀ h), show n - 2 + 1 = n - 1 by omega]
    · intro i hi
      refine ite_eq_right_iff.mpr fun heq => absurd (Fin.ext ?_) hi
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (by omega)] at hval
      dsimp only [i₀]
      omega

/-- The support of `sampleNonzeroZMod n hn` consists of all nonzero elements of `ZMod n`. -/
theorem mem_support_sampleNonzeroZMod_iff (n : ℕ) [NeZero n] (hn : 1 < n) (k : ZMod n) :
    k ∈ (ProbComp.eval (sampleNonzeroZMod n hn)).support ↔ k ≠ 0 := by
  rw [PMF.mem_support_iff, eval_sampleNonzeroZMod_apply]
  split_ifs with hk
  · simp [hk]
  · refine ⟨fun _ => hk, fun _ => ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)⟩

/-! ### Big-Endian Rejection Sampling and `CloseTo` Bounds -/

/-- Parse a byte chunk as a big-endian scalar in `ZMod n`, accepting iff `0 < os2ip chunk < n`. -/
@[expose] def tryScalarChunk (n : ℕ) (chunk : List Byte) : Option (ZMod n) :=
  let s := os2ip chunk
  if 0 < s ∧ s < n then some (s : ZMod n) else none

/-- Every scalar accepted by `tryScalarChunk n` is nonzero in `ZMod n`. -/
theorem tryScalarChunk_ne_zero {n : ℕ} {chunk : List Byte} {k : ZMod n}
    (h : tryScalarChunk n chunk = some k) : k ≠ 0 := by
  dsimp only [tryScalarChunk] at h
  split_ifs at h with hr
  cases h
  intro hz
  have hval := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hr.2, ZMod.val_zero] at hval
  omega

/-- `tryScalarChunk n chunk` fails iff `os2ip chunk = 0` or `n ≤ os2ip chunk`. -/
@[simp, scoped grind =] theorem tryScalarChunk_eq_none_iff (n : ℕ) (chunk : List Byte) :
    tryScalarChunk n chunk = none ↔ os2ip chunk = 0 ∨ n ≤ os2ip chunk := by
  dsimp only [tryScalarChunk]
  split_ifs with hr <;> simp <;> omega

/-- Exact fiber characterization of `tryScalarChunk n` on `m`-byte fixed arrays (`n ≤ 256 ^ m`). -/
theorem tryScalarChunk_fixedBytes_eq_some_iff {m n : ℕ} [NeZero n] (hle : n ≤ 256 ^ m)
    (b : FixedBytes m) (k : ZMod n) :
    tryScalarChunk n b.toList = some k ↔ k ≠ 0 ∧ b = natToFixedBytesBE m k.val := by
  constructor
  · intro h
    have hk := tryScalarChunk_ne_zero h
    dsimp only [tryScalarChunk] at h
    split_ifs at h with hr
    cases h
    refine ⟨hk, FixedBytes.toList_injective ?_⟩
    have hval : ((os2ip b.toList : ZMod n).val) = os2ip b.toList := ZMod.val_natCast_of_lt hr.2
    have hblt : os2ip b.toList < 256 ^ m := by
      simpa [FixedBytes.length_toList] using os2ip_lt_pow b.toList
    apply os2ip_injective_of_length_eq
      ((FixedBytes.length_toList _).trans (FixedBytes.length_toList _).symm)
    rw [hval, os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hblt]
  · rintro ⟨hk, rfl⟩
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero k).mp hk)
    have hklt : k.val < n := ZMod.val_lt k
    have hos : os2ip (natToFixedBytesBE m k.val).toList = k.val := by
      rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_of_lt_of_le hklt hle)]
    simp only [tryScalarChunk, hos, hkpos, hklt, and_self, ↓reduceIte, ZMod.natCast_zmod_val]

private theorem two_pow_eight_mul_eq (m : ℕ) : 2 ^ (8 * m) = 256 ^ m := by
  rw [Nat.pow_mul]

private theorem pmf_tryScalarChunk_some {m n : ℕ} [NeZero n] (hle : n ≤ 256 ^ m) (k : ZMod n) :
    ((PMF.uniformOfFintype (FixedBytes m)).map (fun b => tryScalarChunk n b.toList)) (some k) =
      if k = 0 then 0 else ((256 ^ m : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply]
  split_ifs with hk
  · subst hk
    refine tsum_eq_zero_iff.mpr fun b => ?_
    simp only [ite_eq_right_iff]
    intro h
    exact absurd rfl (tryScalarChunk_ne_zero h.symm)
  · rw [tsum_eq_single (natToFixedBytesBE m k.val)]
    · have hself : some k = tryScalarChunk n (natToFixedBytesBE m k.val).toList :=
        ((tryScalarChunk_fixedBytes_eq_some_iff hle _ k).mpr ⟨hk, rfl⟩).symm
      simp only [hself, ↓reduceIte, PMF.uniformOfFintype_apply, FixedBytes.card,
        two_pow_eight_mul_eq]
    · intro b hb
      simp only [ite_eq_right_iff]
      intro h
      exact absurd ((tryScalarChunk_fixedBytes_eq_some_iff hle b k).mp h.symm).2 hb

private theorem pmf_tryScalarChunk_none {m n : ℕ} (hle : n ≤ 256 ^ m) :
    ((PMF.uniformOfFintype (FixedBytes m)).map (fun b => tryScalarChunk n b.toList)) none =
      ((256 ^ m - (n - 1) : ℕ) : ℝ≥0∞) / ((256 ^ m : ℕ) : ℝ≥0∞) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  have hunif : ∀ b : FixedBytes m,
      PMF.uniformOfFintype (FixedBytes m) b = ((256 ^ m : ℕ) : ℝ≥0∞)⁻¹ := fun b => by
    simp [PMF.uniformOfFintype_apply]
  have hcard : (Finset.univ.filter fun b : FixedBytes m => tryScalarChunk n b.toList = none).card =
      256 ^ m - (n - 1) := by
    rw [← two_pow_eight_mul_eq]
    exact FixedBytes.card_filter_reject_os2ip hle _ (fun b => tryScalarChunk_eq_none_iff n b.toList)
  simp only [hunif, eq_comm (a := (none : Option (ZMod n)))]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, hcard]

private theorem closeTo_of_le_some_and_none {n : ℕ} [NeZero n] (hn : 1 < n)
    {μ : PMF (Option (ZMod n))} {ε : ℝ≥0}
    (h0 : μ (some 0) = 0)
    (hk : ∀ k : ZMod n, k ≠ 0 → μ (some k) ≤ ((n - 1 : ℕ) : ℝ≥0∞)⁻¹)
    (hnone : μ none ≤ ε) :
    CloseTo μ (ProbComp.eval (some <$> sampleNonzeroZMod n hn)) ε := by
  have hle : ∀ a : Option (ZMod n), a ∉ ({none} : Set (Option (ZMod n))) →
      μ a ≤ ProbComp.eval (some <$> sampleNonzeroZMod n hn) a := by
    intro a ha
    cases a with
    | none => exact absurd rfl ha
    | some k =>
      have hmap : ProbComp.eval (some <$> sampleNonzeroZMod n hn) (some k) =
          ProbComp.eval (sampleNonzeroZMod n hn) k := by
        rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_single k]
        · simp
        · intro x hx
          simp [Ne.symm hx]
      rw [hmap, eval_sampleNonzeroZMod_apply]
      split_ifs with hz
      · subst hz
        rw [h0]
      · exact hk k hz
  have hc := CloseTo.of_le_off_event (μ := μ)
    (ν := ProbComp.eval (some <$> sampleNonzeroZMod n hn)) {none} hle
  have hmeas : μ.toOuterMeasure {none} = μ none := by simp
  rw [hmeas] at hc
  exact hc.mono hnone

/-- Single-chunk big-endian rejection sampling on `m`-byte seeds is statistically close to
`some <$> sampleNonzeroZMod n hn` within any `ε ≥ (256 ^ m - (n - 1)) / 256 ^ m`. -/
theorem closeTo_oneChunkRejection {m n : ℕ} [NeZero n] (hn : 1 < n) (hle : n ≤ 256 ^ m)
    {f : List Byte → Option (ZMod n)}
    (hf : ∀ b : FixedBytes m, f b.toList = tryScalarChunk n b.toList)
    {ε : ℝ≥0} (hε : ((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0) ≤ ε) :
    CloseTo (ProbComp.eval (f <$> sampleFixedBytes m))
      (ProbComp.eval (some <$> sampleNonzeroZMod n hn)) ε := by
  have heq : ProbComp.eval (f <$> sampleFixedBytes m) =
      (PMF.uniformOfFintype (FixedBytes m)).map (fun b => tryScalarChunk n b.toList) := by
    rw [ProbComp.eval_map, eval_sampleFixedBytes, PMF.map_comp]
    congr 1
    funext b
    exact hf b
  rw [heq]
  refine closeTo_of_le_some_and_none hn ?_ ?_ ?_
  · simp [pmf_tryScalarChunk_some hle 0]
  · intro k hk
    rw [pmf_tryScalarChunk_some hle k, ite_eq_right_iff.mpr (fun h => absurd h hk)]
    exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (by omega))
  · rw [pmf_tryScalarChunk_none hle]
    have hcoe : ((256 ^ m - (n - 1) : ℕ) : ℝ≥0∞) / ((256 ^ m : ℕ) : ℝ≥0∞) =
        (((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0) : ℝ≥0) := by
      simp
    rw [hcoe]
    exact ENNReal.coe_le_coe.mpr hε

/-- Four-chunk big-endian rejection sampling from a `4 * m`-byte seed into `ZMod n \ {0}`
([ConnollyBarnes2026], Section 3.1.1 for P-256 with `m = 32`). Tries the four consecutive
`m`-byte chunks in order and returns the first scalar in `1 .. n - 1`, or `none` if all four
fail or the seed length is not `4 * m`. -/
@[expose] def rejectSample4 (m n : ℕ) (seed : List Byte) : Option (ZMod n) :=
  if seed.length == 4 * m then
    (tryScalarChunk n (seed.take m)).orElse fun _ =>
      (tryScalarChunk n ((seed.drop m).take m)).orElse fun _ =>
        (tryScalarChunk n ((seed.drop (2 * m)).take m)).orElse fun _ =>
          tryScalarChunk n (seed.drop (3 * m))
  else none

/-- Every scalar returned by `rejectSample4 m n` is nonzero in `ZMod n`. -/
theorem rejectSample4_ne_zero {m n : ℕ} {seed : List Byte} {k : ZMod n}
    (h : rejectSample4 m n seed = some k) : k ≠ 0 := by
  dsimp only [rejectSample4] at h
  split_ifs at h
  cases h0 : tryScalarChunk n (seed.take m) with
  | some a =>
    rw [h0] at h
    cases h
    exact tryScalarChunk_ne_zero h0
  | none =>
    rw [h0] at h
    cases h1 : tryScalarChunk n ((seed.drop m).take m) with
    | some a =>
      rw [h1] at h
      cases h
      exact tryScalarChunk_ne_zero h1
    | none =>
      rw [h1] at h
      cases h2 : tryScalarChunk n ((seed.drop (2 * m)).take m) with
      | some a =>
        rw [h2] at h
        cases h
        exact tryScalarChunk_ne_zero h2
      | none =>
        rw [h2] at h
        exact tryScalarChunk_ne_zero h

/-- `rejectSample4 m n` accepts only seeds of exact length `4 * m`. -/
theorem length_of_rejectSample4_eq_some {m n : ℕ} {seed : List Byte} {k : ZMod n}
    (h : rejectSample4 m n seed = some k) : seed.length = 4 * m := by
  dsimp only [rejectSample4] at h
  split_ifs at h with hlen
  exact beq_iff_eq.mp hlen

private noncomputable def orElsePMF {α : Type*} (μ ν : PMF (Option α)) : PMF (Option α) :=
  μ.bind fun a => ν.map fun b => a.orElse fun _ => b

private theorem orElsePMF_none {α : Type*} (μ ν : PMF (Option α)) :
    orElsePMF μ ν none = μ none * ν none := by
  rw [orElsePMF, PMF.bind_apply, tsum_eq_single none]
  · rw [PMF.map_apply, tsum_eq_single none]
    · simp
    · intro b hb
      cases b with
      | none => exact absurd rfl hb
      | some _ => simp
  · intro a ha
    cases a with
    | none => exact absurd rfl ha
    | some _ => simp [PMF.map_apply]

private theorem orElsePMF_some {α : Type*} (μ ν : PMF (Option α)) (x : α) :
    orElsePMF μ ν (some x) = μ (some x) + μ none * ν (some x) := by
  rw [orElsePMF, PMF.bind_apply]
  have h1 : ∀ a : Option α, a ≠ none → a ≠ some x →
      μ a * (ν.map fun b => a.orElse fun _ => b) (some x) = 0 := by
    intro a hnone hsome
    cases a with
    | none => exact absurd rfl hnone
    | some y =>
      have hyx : y ≠ x := fun h => hsome (congrArg some h)
      simp [PMF.map_apply, Ne.symm hyx]
  rw [tsum_eq_add_tsum_ite none]
  rw [tsum_eq_single (some x)]
  · have hnone_term : (ν.map fun b => (none : Option α).orElse fun _ => b) (some x) =
        ν (some x) := by
      simp [PMF.map_apply]
    have hsome_term : (ν.map fun b => (some x).orElse fun _ => b) (some x) = 1 := by
      simp [PMF.map_apply, PMF.tsum_coe]
    simp only [reduceCtorEq, ↓reduceIte, hnone_term, hsome_term, mul_one, add_comm]
  · intro a ha
    by_cases h0 : a = none
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, h1 a h0 ha]

private theorem split4Equiv_right_inv (m : ℕ)
    (q : FixedBytes m × FixedBytes m × FixedBytes m × FixedBytes m) :
    let inv : Fin (4 * m) → Byte := fun i =>
      if h0 : i.val < m then q.1 ⟨i.val, h0⟩
      else if h1 : i.val < 2 * m then q.2.1 ⟨i.val - m, by omega⟩
      else if h2 : i.val < 3 * m then q.2.2.1 ⟨i.val - 2 * m, by omega⟩
      else q.2.2.2 ⟨i.val - 3 * m, by omega⟩
    (fun i : Fin m => inv ⟨i.val, by omega⟩,
     fun i : Fin m => inv ⟨m + i.val, by omega⟩,
     fun i : Fin m => inv ⟨2 * m + i.val, by omega⟩,
     fun i : Fin m => inv ⟨3 * m + i.val, by omega⟩) = q := by
  intro inv
  rcases q with ⟨q0, q1, q2, q3⟩
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    simp [inv, i.isLt]
  · funext i
    have h1 : ¬(m + i.val < m) := by omega
    have h2 : m + i.val < 2 * m := by omega
    simp only [inv, h1, ↓reduceDIte, h2]
    congr 1
    ext
    dsimp
    omega
  · funext i
    have h1 : ¬(2 * m + i.val < m) := by omega
    have h2 : ¬(2 * m + i.val < 2 * m) := by omega
    have h3 : 2 * m + i.val < 3 * m := by omega
    simp only [inv, h1, h2, ↓reduceDIte, h3]
    congr 1
    ext
    dsimp
    omega
  · funext i
    have h1 : ¬(3 * m + i.val < m) := by omega
    have h2 : ¬(3 * m + i.val < 2 * m) := by omega
    have h3 : ¬(3 * m + i.val < 3 * m) := by omega
    simp only [inv, h1, h2, h3, ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega

private def split4Equiv (m : ℕ) :
    FixedBytes (4 * m) ≃ FixedBytes m × FixedBytes m × FixedBytes m × FixedBytes m where
  toFun b :=
    (fun i => b ⟨i.val, by omega⟩,
     fun i => b ⟨m + i.val, by omega⟩,
     fun i => b ⟨2 * m + i.val, by omega⟩,
     fun i => b ⟨3 * m + i.val, by omega⟩)
  invFun q := fun i =>
    if h0 : i.val < m then q.1 ⟨i.val, h0⟩
    else if h1 : i.val < 2 * m then q.2.1 ⟨i.val - m, by omega⟩
    else if h2 : i.val < 3 * m then q.2.2.1 ⟨i.val - 2 * m, by omega⟩
    else q.2.2.2 ⟨i.val - 3 * m, by omega⟩
  left_inv b := by
    funext i
    dsimp only
    split_ifs <;> congr 1 <;> ext <;> dsimp <;> omega
  right_inv := split4Equiv_right_inv m

private theorem split4_chunks (m : ℕ) (b : FixedBytes (4 * m)) :
    b.toList.take m = (split4Equiv m b).1.toList ∧
    (b.toList.drop m).take m = (split4Equiv m b).2.1.toList ∧
    (b.toList.drop (2 * m)).take m = (split4Equiv m b).2.2.1.toList ∧
    b.toList.drop (3 * m) = (split4Equiv m b).2.2.2.toList := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp; omega)
    intro i hi _
    simp [FixedBytes.toList, split4Equiv]
  · apply List.ext_getElem (by simp; omega)
    intro i hi _
    simp [FixedBytes.toList, split4Equiv]
  · apply List.ext_getElem (by simp; omega)
    intro i hi _
    simp [FixedBytes.toList, split4Equiv]
  · apply List.ext_getElem (by simp; omega)
    intro i hi _
    simp [FixedBytes.toList, split4Equiv]

private theorem eval_rejectSample4_eq_orElse (m n : ℕ) :
    let μ₁ := (PMF.uniformOfFintype (FixedBytes m)).map (fun b => tryScalarChunk n b.toList)
    ProbComp.eval (rejectSample4 m n <$> sampleFixedBytes (4 * m)) =
      orElsePMF μ₁ (orElsePMF μ₁ (orElsePMF μ₁ μ₁)) := by
  intro μ₁
  rw [ProbComp.eval_map, eval_sampleFixedBytes, PMF.map_comp]
  simp only [orElsePMF, μ₁, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
  relabel_uniform (split4Equiv m) with b
  obtain ⟨h0, h1, h2, h3⟩ := split4_chunks m b
  simp only [rejectSample4, FixedBytes.length_toList, beq_self_eq_true, ↓reduceIte, h0, h1, h2, h3]

/-- Exact rejection probability of four-chunk rejection sampling `rejectSample4 m n` on a uniform
`4 * m`-byte seed: `((256 ^ m - (n - 1)) / 256 ^ m) ^ 4`. -/
theorem rejectSample4_pmf_none {m n : ℕ} (hle : n ≤ 256 ^ m) :
    ((ProbComp.eval (rejectSample4 m n <$> sampleFixedBytes (4 * m))) none).toNNReal =
      (((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0)) ^ 4 := by
  rw [eval_rejectSample4_eq_orElse, orElsePMF_none, orElsePMF_none, orElsePMF_none,
    pmf_tryScalarChunk_none hle]
  ennreal_to_nnreal
  ring

/-- If `a < 2 ^ (b - k)` with `k ≤ b`, then `a / 2 ^ b < 2 ^ (-k)` in `ℝ≥0`. -/
theorem ratio_lt_inv_two_pow {a b k : ℕ} (hk : k ≤ b) (hlt : a < 2 ^ (b - k)) :
    ((a : ℝ≥0) / ((2 ^ b : ℕ) : ℝ≥0)) < ((2 : ℝ≥0) ^ k)⁻¹ := by
  have hb : ((2 ^ b : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ k * (2 : ℝ≥0) ^ (b - k) := by
    conv_lhs => rw [show b = k + (b - k) by omega]
    rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_lt_iff₀ (by positivity), hb, inv_mul_cancel_left₀ (by positivity)]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ≥0)).mpr hlt

private theorem four_chunk_some_le_inv {m n : ℕ} (hn : 1 < n) (hle : n ≤ 256 ^ m) :
    let p : ℝ≥0∞ := ((256 ^ m : ℕ) : ℝ≥0∞)⁻¹
    let q : ℝ≥0∞ := ((256 ^ m - (n - 1) : ℕ) : ℝ≥0∞) / ((256 ^ m : ℕ) : ℝ≥0∞)
    p + q * (p + q * (p + q * p)) ≤ ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  intro p q
  let pR : ℝ≥0 := ((256 ^ m : ℕ) : ℝ≥0)⁻¹
  let qR : ℝ≥0 := ((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0)
  have hp : p = (pR : ℝ≥0∞) := by simp [p, pR]
  have hq : q = (qR : ℝ≥0∞) := by simp [q, qR]
  have hinv : ((n - 1 : ℕ) : ℝ≥0∞)⁻¹ = ((((n - 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    have hn1 : ((n - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ENNReal.coe_inv hn1, ENNReal.coe_natCast]
  rw [hp, hq, hinv, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
  have hposN : (0 : ℝ≥0) < ((n - 1 : ℕ) : ℝ≥0) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hposM : ((256 ^ m : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [← one_div, le_div_iff₀ hposN]
  have hsum : ((n - 1 : ℕ) : ℝ≥0) * pR + qR = 1 := by
    dsimp only [pR, qR]
    rw [← div_eq_mul_inv, ← add_div, ← Nat.cast_add, Nat.add_sub_of_le (by omega),
      div_self hposM]
  have h1 : (pR + qR * (pR + qR * (pR + qR * pR))) * ((n - 1 : ℕ) : ℝ≥0) + qR ^ 4 =
      (((n - 1 : ℕ) : ℝ≥0) * pR + qR) * (1 + qR + qR ^ 2 + qR ^ 3) -
        (qR + qR ^ 2 + qR ^ 3) := by
    have hmul : (pR + qR * (pR + qR * (pR + qR * pR))) * ((n - 1 : ℕ) : ℝ≥0) =
        (((n - 1 : ℕ) : ℝ≥0) * pR) * (1 + qR + qR ^ 2 + qR ^ 3) := by ring
    rw [hmul]
    have hsplit : (((n - 1 : ℕ) : ℝ≥0) * pR + qR) * (1 + qR + qR ^ 2 + qR ^ 3) =
        (((n - 1 : ℕ) : ℝ≥0) * pR) * (1 + qR + qR ^ 2 + qR ^ 3) +
          qR ^ 4 + (qR + qR ^ 2 + qR ^ 3) := by ring
    rw [hsplit, add_tsub_cancel_right]
  have h2 : (pR + qR * (pR + qR * (pR + qR * pR))) * ((n - 1 : ℕ) : ℝ≥0) + qR ^ 4 = 1 := by
    have : (((n - 1 : ℕ) : ℝ≥0) * pR + qR) * (1 + qR + qR ^ 2 + qR ^ 3) =
        1 + (qR + qR ^ 2 + qR ^ 3) := by
      rw [hsum, one_mul]
      ring
    rw [h1, this, add_tsub_cancel_right]
  exact le_trans le_self_add h2.le

/-- Four-chunk big-endian rejection sampling on `4 * m`-byte seeds is statistically close to
`some <$> sampleNonzeroZMod n hn` within any `ε ≥ ((256 ^ m - (n - 1)) / 256 ^ m) ^ 4`. -/
theorem closeTo_rejectSample4 {m n : ℕ} [NeZero n] (hn : 1 < n) (hle : n ≤ 256 ^ m)
    {ε : ℝ≥0} (hε : (((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0)) ^ 4 ≤ ε) :
    CloseTo (ProbComp.eval (rejectSample4 m n <$> sampleFixedBytes (4 * m)))
      (ProbComp.eval (some <$> sampleNonzeroZMod n hn)) ε := by
  rw [eval_rejectSample4_eq_orElse]
  refine closeTo_of_le_some_and_none hn ?_ ?_ ?_
  · simp [orElsePMF_some, pmf_tryScalarChunk_some hle 0]
  · intro k hk
    simp only [orElsePMF_some, pmf_tryScalarChunk_some hle k,
      ite_eq_right_iff.mpr (fun h => absurd h hk), pmf_tryScalarChunk_none hle]
    exact four_chunk_some_le_inv hn hle
  · simp only [orElsePMF_none, pmf_tryScalarChunk_none hle]
    let qR : ℝ≥0 := ((256 ^ m - (n - 1) : ℕ) : ℝ≥0) / ((256 ^ m : ℕ) : ℝ≥0)
    have hq : ((256 ^ m - (n - 1) : ℕ) : ℝ≥0∞) / ((256 ^ m : ℕ) : ℝ≥0∞) = (qR : ℝ≥0∞) := by
      simp [qR]
    rw [hq, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    simpa only [qR, pow_succ, pow_zero, one_mul, mul_assoc] using hε

/-! ### Cofactor-1 Hasse Characterization and Nonzero Prime-Order Scalar Action -/

/-- Scaling a nonzero element of a prime-order `ZMod p`-module by a nonzero scalar stays nonzero.
-/
theorem smul_ne_zero_of_prime {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    {x : ZMod p} {P : G} (hx : x ≠ 0) (hP : P ≠ 0) : x • P ≠ 0 := by
  intro h0
  have h1 := congrArg (x⁻¹ • ·) h0
  rw [smul_smul, inv_mul_cancel₀ hx, one_smul, smul_zero] at h1
  exact hP h1

/-- Exact cofactor-1 group order via Hasse's bound
(`Cslib.ForMathlib.WeierstrassCurve.hasse_bound`): if an elliptic curve `W` over `ZMod p` has a
point `G ≠ 0` of prime order `n` and both `0` and `2 * n` violate Hasse's interval
`[p + 1 - 2√p, p + 1 + 2√p]`, then `Nat.card W.toAffine.Point = n`. -/
theorem natCard_eq_of_hasse_cofactor_one {p n : ℕ} [Fact p.Prime] [Fact n.Prime]
    (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {G : W.toAffine.Point}
    (hG : G ≠ 0) (hord : n • G = 0)
    (h0 : 4 * (p : ℤ) < ((p : ℤ) + 1) ^ 2)
    (hpos2 : (p : ℤ) + 1 ≤ ((n * 2 : ℕ) : ℤ))
    (h2 : 4 * (p : ℤ) < (((n * 2 : ℕ) : ℤ) - ((p : ℤ) + 1)) ^ 2) :
    Nat.card W.toAffine.Point = n := by
  have hdvd : n ∣ Nat.card W.toAffine.Point :=
    addOrderOf_eq_prime hord hG ▸ addOrderOf_dvd_natCard G
  obtain ⟨k, hk⟩ := hdvd
  have hhasse := Cslib.ForMathlib.WeierstrassCurve.hasse_bound W
  rw [ZMod.card, hk] at hhasse
  rcases k with _ | _ | k'
  · simp only [mul_zero, Nat.cast_zero, zero_sub, neg_sq] at hhasse
    exact absurd hhasse (not_le_of_gt h0)
  · simpa using hk
  · exfalso
    have hle : ((n * 2 : ℕ) : ℤ) - ((p : ℤ) + 1) ≤ ((n * (k' + 2) : ℕ) : ℤ) - ((p : ℤ) + 1) := by
      have : n * 2 ≤ n * (k' + 2) := Nat.mul_le_mul_left n (by omega)
      omega
    have hsq : (((n * 2 : ℕ) : ℤ) - ((p : ℤ) + 1)) ^ 2 ≤
        (((n * (k' + 2) : ℕ) : ℤ) - ((p : ℤ) + 1)) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; exact hle)
    exact not_le_of_gt h2 (le_trans hsq hhasse)

/-- If `G` generates a subgroup of order `n` (`n > 0`) inside an additive group of total
cardinality `n`, then every element belongs to `AddSubgroup.zmultiples G`. -/
theorem mem_zmultiples_of_natCard_eq {A : Type*} [AddCommGroup A] {G : A} {n : ℕ}
    (hn : n ≠ 0) (hcardA : Nat.card A = n) (hcardG : Nat.card (AddSubgroup.zmultiples G) = n)
    (P : A) : P ∈ AddSubgroup.zmultiples G := by
  have _ : Finite A := Nat.finite_of_card_ne_zero (hcardA ▸ hn)
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype (AddSubgroup.zmultiples G) := Fintype.ofFinite _
  have hbij : Function.Bijective (Subtype.val : AddSubgroup.zmultiples G → A) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardG, hcardA]⟩
  obtain ⟨⟨Q, hQ⟩, hQP⟩ := hbij.2 P
  exact hQP ▸ hQ

/-! ### Strict Uncompressed SEC 1 Subgroup Decoding -/

/-- Strict `(2 * coordLen + 1)`-byte uncompressed SEC 1 decoder into a cofactor-1 subgroup
`AddSubgroup.zmultiples G`: rejects wrong lengths (including `[0x00]` and compressed encodings),
non-canonical coordinates, off-curve points, and the point at infinity `0`. -/
@[expose] def deserializeUncompressedSubgroup (coordLen : ℕ) {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (hmem : ∀ P, P ∈ AddSubgroup.zmultiples G) (bs : List Byte) :
    Option (AddSubgroup.zmultiples G) :=
  if bs.length == 2 * coordLen + 1 then
    match ShortWeierstrassSEC1.decodeSEC1 coordLen bs with
    | none => none
    | some P => if P = 0 then none else some ⟨P, hmem P⟩
  else none

/-- Every non-identity subgroup element has a `(2 * coordLen + 1)`-byte uncompressed SEC 1
encoding. -/
theorem encodeUncompressed_length_of_ne_zero (coordLen : ℕ) {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    {e : AddSubgroup.zmultiples G} (he : e ≠ 0) :
    (ShortWeierstrassSEC1.encodeUncompressed coordLen e.val).length = 2 * coordLen + 1 := by
  have hne : e.val ≠ 0 := fun h => he (Subtype.ext h)
  simp only [ShortWeierstrassSEC1.encodeUncompressed_length, hne, ↓reduceIte]

/-- `deserializeUncompressedSubgroup` is a left inverse of `encodeUncompressed` on non-identity
subgroup elements. -/
theorem deserializeUncompressedSubgroup_encodeUncompressed (coordLen : ℕ) {p : ℕ} [Fact p.Prime]
    (hple : p ≤ 256 ^ coordLen) {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (hmem : ∀ P, P ∈ AddSubgroup.zmultiples G) {e : AddSubgroup.zmultiples G} (he : e ≠ 0) :
    deserializeUncompressedSubgroup coordLen hmem
      (ShortWeierstrassSEC1.encodeUncompressed coordLen e.val) = some e := by
  have hne : e.val ≠ 0 := fun h => he (Subtype.ext h)
  simp only [deserializeUncompressedSubgroup, encodeUncompressed_length_of_ne_zero coordLen he,
    beq_self_eq_true, ↓reduceIte, ShortWeierstrassSEC1.decodeSEC1_encodeUncompressed coordLen hple,
    hne]

/-- Every element returned by `deserializeUncompressedSubgroup` is nonzero (`validElem`). -/
theorem deserializeUncompressedSubgroup_ne_zero {coordLen p : ℕ} [Fact p.Prime] {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    {hmem : ∀ P, P ∈ AddSubgroup.zmultiples G} {bs : List Byte} {e : AddSubgroup.zmultiples G}
    (h : deserializeUncompressedSubgroup coordLen hmem bs = some e) : e ≠ 0 := by
  dsimp only [deserializeUncompressedSubgroup] at h
  split_ifs at h
  cases hdec : ShortWeierstrassSEC1.decodeSEC1 coordLen bs with
  | none =>
    rw [hdec] at h
    cases h
  | some P =>
    rw [hdec] at h
    dsimp only at h
    split_ifs at h with h0
    cases h
    exact fun heq => h0 (congrArg Subtype.val heq)

/-- `deserializeUncompressedSubgroup` accepts only `(2 * coordLen + 1)`-byte wire strings. -/
theorem length_of_deserializeUncompressedSubgroup_eq_some {coordLen p : ℕ} [Fact p.Prime]
    {a b : ZMod p} {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    {hmem : ∀ P, P ∈ AddSubgroup.zmultiples G} {bs : List Byte} {e : AddSubgroup.zmultiples G}
    (h : deserializeUncompressedSubgroup coordLen hmem bs = some e) :
    bs.length = 2 * coordLen + 1 := by
  dsimp only [deserializeUncompressedSubgroup] at h
  split_ifs at h with hlen
  exact beq_iff_eq.mp hlen

/-- Construct `NominalGroup.Lawful` for a prime-order additive group `E` with `ZMod n` action,
`validElem := (· ≠ 0)`, `validScalar := (· ≠ 0)`, and `sampleScalar := sampleNonzeroZMod`. -/
theorem lawful_primeOrderNominalGroup {E : Type} {n : ℕ} [AddCommGroup E] [Fact n.Prime]
    [Module (ZMod n) E]
    {NG : NominalGroup E (ZMod n) (List Byte) (List Byte) (List Byte)}
    (hgen : NG.generator ≠ 0)
    (hdes_ser : ∀ e, e ≠ 0 → NG.deserializeElement (NG.serializeElement e) = some e)
    (hdes_ne : ∀ bs e, NG.deserializeElement bs = some e → e ≠ 0)
    (hexp : ∀ e x, NG.expElem e x = x • e)
    (hsamp : NG.sampleScalar = sampleNonzeroZMod n (Fact.out : n.Prime).one_lt)
    (hrand : ∀ seed x, NG.randomScalar seed = some x → x ≠ 0)
    (hss_ne : ∀ e, e ≠ 0 → NG.elementToSharedSecret e ≠ none)
    (hvalS : ∀ x, NG.validScalar x ↔ x ≠ 0)
    (hvalE : ∀ e, NG.validElem e ↔ e ≠ 0) :
    NG.Lawful := by
  refine NominalGroup.Lawful.of_mulAction (R := ZMod n) hexp
    (fun e he => hdes_ser e ((hvalE e).mp he))
    (fun bs e h => (hvalE e).mpr (hdes_ne bs e h))
    (fun _ hx => (hvalE _).mpr (smul_ne_zero_of_prime ((hvalS _).mp hx) hgen))
    (fun x hx => (hvalS x).mpr
      ((mem_support_sampleNonzeroZMod_iff n (Fact.out : n.Prime).one_lt x).mp (hsamp ▸ hx)))
    (fun seed x h => (hvalS x).mpr (hrand seed x h))
    (fun x y hx hy => ?_)
  have hne : (y * x) • NG.generator ≠ 0 :=
    smul_ne_zero_of_prime (mul_ne_zero ((hvalS y).mp hy) ((hvalS x).mp hx)) hgen
  cases h : NG.elementToSharedSecret ((y * x) • NG.generator) with
  | none => exact absurd h (hss_ne _ hne)
  | some _ => rfl

/-! ### Polymorphic Polynomial-Time `x`-Coordinate Lifter (`k = 2`) -/

/-- Polymorphic big-endian `x`-coordinate lifter for cofactor-1 `p ≡ 3 (mod 4)` short-Weierstrass
curves: given an `8 * byteLen`-bit big-endian `x`-coordinate, computes
`rhs = (x³ + aNat * x + bNat) % p`, extracts candidate `y = Nat.powMod rhs ((p + 1) / 4) p`,
verifies `y² % p = rhs`, and returns `some (encRawPoint ℕ encNat (some ⟨x, y⟩))`. -/
@[expose] def liftXCoordRaw (byteLen p aNat bNat : ℕ) (q : Unit × List Bool) : Option (List Bool) :=
  let z := q.2
  if z.length == 8 * byteLen then
    let xNat := Cslib.BitString.binaryValue z
    if xNat < p then
      let rhs := (xNat * xNat * xNat + aNat * xNat + bNat) % p
      let yNat := Nat.powMod rhs (sqrtExp3Mod4 p) p
      if yNat * yNat % p == rhs then
        some (encRawPoint ℕ encNat (some ⟨xNat, yNat⟩))
      else none
    else none
  else none

private theorem liftXCoordRaw_eq_ite (byteLen p aNat bNat : ℕ) (q : Unit × List Bool) :
    let x := Cslib.BitString.binaryValue q.2
    let rhs := (x * x * x + aNat * x + bNat) % p
    let y := Nat.powMod rhs (sqrtExp3Mod4 p) p
    let w := encRawPoint ℕ encNat (some ⟨x, y⟩)
    liftXCoordRaw byteLen p aNat bNat q =
      if ((q.2.length == 8 * byteLen) && decide (x < p) && (y * y % p == rhs))
      then some w else none := by
  intro x rhs y w
  dsimp only [liftXCoordRaw]
  change (if (q.2.length == 8 * byteLen) = true then
      if x < p then
        if (y * y % p == rhs) = true then some w else none
      else none
    else none) = _
  split_ifs <;> grind

/-- `liftXCoordRaw` is computable in polynomial time whenever `0 < p`. -/
theorem computableInPolyTime_liftXCoordRaw (byteLen : ℕ) {p : ℕ} (hp : 0 < p) (aNat bNat : ℕ) :
    ComputableInPolyTime (liftXCoordRaw byteLen p aNat bNat)
      (encProd encUnit encBits) (encSilentOption encBits) := by
  let xFn : Unit × List Bool → ℕ := fun q => Cslib.BitString.binaryValue q.2
  let rhsFn : Unit × List Bool → ℕ := fun q =>
    (xFn q * xFn q * xFn q + aNat * xFn q + bNat) % p
  let yFn : Unit × List Bool → ℕ := fun q => Nat.powMod (rhsFn q) (sqrtExp3Mod4 p) p
  let wFn : Unit × List Bool → List Bool := fun q => encRawPoint ℕ encNat (some ⟨xFn q, yFn q⟩)
  have hx : ComputableInPolyTime xFn (encProd encUnit encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp (by realize_ppt)
  have hrhs : ComputableInPolyTime rhsFn (encProd encUnit encBits) encNat := by
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => p)
        (encProd encUnit encBits) encNat := .const p
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => aNat)
        (encProd encUnit encBits) encNat := .const aNat
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => bNat)
        (encProd encUnit encBits) encNat := .const bNat
    realize_ppt [rhsFn]
  have hy : ComputableInPolyTime yFn (encProd encUnit encBits) encNat :=
    (ComputableInPolyTime.binary_powMod hrhs (.const (sqrtExp3Mod4 p)) (.const p)
      fun _ => hp).of_enc_eq fun q => congrArg encNat (by simp [yFn, Nat.powMod_def])
  have hw : ComputableInPolyTime wFn (encProd encUnit encBits) encBits := by
    have hpt : ComputableInPolyTime
        (fun q : Unit × List Bool => (some ⟨xFn q, yFn q⟩ : Option (RawAffine ℕ)))
        (encProd encUnit encBits) (encRawPoint ℕ encNat) := by
      have _ := hx
      have _ := hy
      realize_ppt
    exact hpt.of_enc_eq fun _ => rfl
  have hcond : ComputableInPolyTime
      (fun q : Unit × List Bool =>
        (q.2.length == 8 * byteLen) && decide (xFn q < p) && (yFn q * yFn q % p == rhsFn q))
      (encProd encUnit encBits) encBool := by
    have _ := hx
    have _ := hrhs
    have _ := hy
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => 8 * byteLen)
        (encProd encUnit encBits) encUnary := .const (8 * byteLen)
    have _ : ComputableInPolyTime (fun _ : Unit × List Bool => p)
        (encProd encUnit encBits) encNat := .const p
    realize_ppt
  have hres : ComputableInPolyTime
      (fun q : Unit × List Bool =>
        if ((q.2.length == 8 * byteLen) && decide (xFn q < p) && (yFn q * yFn q % p == rhsFn q))
        then some (wFn q) else none)
      (encProd encUnit encBits) (encSilentOption encBits) := by
    have _ := hcond
    have _ := hw
    realize_ppt
  exact hres.of_enc_eq fun q =>
    congrArg (encSilentOption encBits) (liftXCoordRaw_eq_ite byteLen p aNat bNat q)

/-- Characterization of `liftXCoordRaw byteLen p aNat bNat ((), z) = some w`. -/
theorem liftXCoordRaw_eq_some_iff {byteLen p aNat bNat : ℕ} {z w : List Bool} :
    liftXCoordRaw byteLen p aNat bNat ((), z) = some w ↔
      z.length = 8 * byteLen ∧
        let x := Cslib.BitString.binaryValue z
        let rhs := (x * x * x + aNat * x + bNat) % p
        let y := Nat.powMod rhs (sqrtExp3Mod4 p) p
        x < p ∧ y * y % p = rhs ∧ w = encRawPoint ℕ encNat (some ⟨x, y⟩) := by
  rw [liftXCoordRaw_eq_ite]
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Option.some.injEq]
  grind

/-- Big-endian bit serialization of a `byteLen`-byte coordinate `< 256 ^ byteLen` matches a bit
string `z` iff `z` has length `8 * byteLen` and big-endian `binaryValue z = x`. -/
theorem bytesToBitsBE_natToFixedBytesBE_eq_iff {byteLen x : ℕ} (hx : x < 256 ^ byteLen)
    (z : List Bool) :
    bytesToBitsBE (natToFixedBytesBE byteLen x).toList = z ↔
      z.length = 8 * byteLen ∧ Cslib.BitString.binaryValue z = x := by
  have hx2 : x < 2 ^ (8 * byteLen) := by simpa only [Nat.pow_mul] using hx
  rw [bytesToBitsBE_natToFixedBytesBE, Nat.mod_eq_of_lt hx2]
  constructor
  · rintro rfl
    exact ⟨Cslib.BitString.length_binaryWord hx2, Cslib.BitString.binaryValue_binaryWord _ _⟩
  · rintro ⟨hlen, hval⟩
    exact Cslib.BitString.binaryValue_injective_of_length_eq
      ((Cslib.BitString.length_binaryWord hx2).trans hlen.symm)
      ((Cslib.BitString.binaryValue_binaryWord _ _).trans hval.symm)

/-- Every word returned by `liftXCoordRaw` passes `ShortWeierstrassRaw.isOnShortWeierstrassRaw`. -/
theorem liftXCoordRaw_isOnShortWeierstrassRaw {byteLen p aNat bNat : ℕ} [Fact p.Prime]
    {z w : List Bool} (h : liftXCoordRaw byteLen p aNat bNat ((), z) = some w) :
    isOnShortWeierstrassRaw p aNat bNat ((), w) = true := by
  obtain ⟨_, hxlt, hyEq, rfl⟩ := liftXCoordRaw_eq_some_iff.mp h
  set x := Cslib.BitString.binaryValue z
  set rhs := (x * x * x + aNat * x + bNat) % p
  set y := Nat.powMod rhs (sqrtExp3Mod4 p) p
  have hylt : y < p := by
    rw [show y = rhs ^ sqrtExp3Mod4 p % p from Nat.powMod_def ..]
    exact Nat.mod_lt _ (Fact.out : p.Prime).pos
  simp only [isOnShortWeierstrassRaw, (decRawPoint Decoder.nat).decode_enc, beq_self_eq_true,
    Bool.true_and, decide_eq_true_eq]
  exact ⟨hxlt, hylt, hyEq⟩

/-- Polymorphic completeness of `liftXCoordRaw` for any `p ≡ 3 (mod 4)` short-Weierstrass curve
`y² = x³ + a x + b` over `ZMod p` with `p ≤ 256 ^ byteLen`. -/
theorem liftXCoordRaw_complete_shortWeierstrass {byteLen p aNat bNat : ℕ} [Fact p.Prime]
    (hp3 : p % 4 = 3) (hp_le : p ≤ 256 ^ byteLen) {a b : ZMod p}
    (ha : a = (aNat : ZMod p)) (hb : b = (bNat : ZMod p))
    (hEll : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).IsElliptic)
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (P : AddSubgroup.zmultiples G) (z : List Bool)
    (h : (ShortWeierstrassSEC1.encodeXCoord byteLen P.val).map bytesToBitsBE = some z) :
    ∃ Q : AddSubgroup.zmultiples G,
      liftXCoordRaw byteLen p aNat bNat ((), z) =
        some (encRawPoint ℕ encNat
          (ShortWeierstrassRaw.toRaw (W := ⟨0, 0, 0, a, b⟩) ZMod.val Q.val)) ∧
      (P = Q ∨ P = -Q) := by
  have _ : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).IsElliptic := hEll
  rcases P with ⟨pt, hPmem⟩
  cases pt with
  | zero => simp only [encodeXCoord, Option.map_none, reduceCtorEq] at h
  | some x y hns =>
    simp only [encodeXCoord, Option.map_some, Option.some.injEq] at h
    have hxlt256 : x.val < 256 ^ byteLen := lt_of_lt_of_le (ZMod.val_lt x) hp_le
    obtain ⟨hzlen, hzval⟩ := (bytesToBitsBE_natToFixedBytesBE_eq_iff hxlt256 z).mp h
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, a, b⟩
    have heq_iff : ∀ u v : ZMod p, W.toAffine.Equation u v ↔
        v ^ 2 = u ^ 3 + (aNat : ZMod p) * u + (bNat : ZMod p) := fun u v => by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [W, ha, hb, zero_mul, add_zero]
    have heq : y ^ 2 = x ^ 3 + (aNat : ZMod p) * x + (bNat : ZMod p) := (heq_iff x y).mp hns.1
    set rhs := (x.val * x.val * x.val + aNat * x.val + bNat) % p
    have hrhs_cast : ((x.val * x.val * x.val + aNat * x.val + bNat : ℕ) : ZMod p) =
        x ^ 3 + (aNat : ZMod p) * x + (bNat : ZMod p) := by
      simp [pow_succ]
    have hrhs_val : (x ^ 3 + (aNat : ZMod p) * x + (bNat : ZMod p)).val = rhs := by
      rw [← hrhs_cast, ZMod.val_natCast]
    set yNat := Nat.powMod rhs (sqrtExp3Mod4 p) p
    have hyNat_lt : yNat < p := by
      rw [show yNat = rhs ^ sqrtExp3Mod4 p % p from Nat.powMod_def ..]
      exact Nat.mod_lt _ (Fact.out : p.Prime).pos
    have hysq : ((yNat : ZMod p)) ^ 2 = x ^ 3 + (aNat : ZMod p) * x + (bNat : ZMod p) := by
      have hsq := sqrt3Mod4_sq_of_isSquare hp3 ⟨y, by rw [← pow_two, heq]⟩
      rw [sqrt3Mod4, hrhs_val] at hsq
      exact hsq
    have hqns : W.toAffine.Nonsingular x (yNat : ZMod p) :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp ((heq_iff _ _).mpr hysq)
    let qPt : W.toAffine.Point := .some x (yNat : ZMod p) hqns
    have hpm : (.some x y hns : W.toAffine.Point) = qPt ∨
        (.some x y hns : W.toAffine.Point) = -qPt := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq.trans hysq.symm) with rfl | hyneg
      · exact Or.inl rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
        refine ⟨rfl, ?_⟩
        simp [W, WeierstrassCurve.Affine.negY, hyneg]
    have hqmem : qPt ∈ AddSubgroup.zmultiples G :=
      hpm.elim (fun h1 => h1 ▸ hPmem) fun h2 =>
        (show -(.some x y hns : W.toAffine.Point) = qPt by rw [h2, neg_neg]) ▸ neg_mem hPmem
    refine ⟨⟨qPt, hqmem⟩, liftXCoordRaw_eq_some_iff.mpr ⟨hzlen, ?_, ?_, ?_⟩,
      hpm.imp Subtype.ext Subtype.ext⟩
    · rw [hzval]
      exact ZMod.val_lt x
    · rw [hzval, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, ← sq, hysq, ← hrhs_cast]
    · simp only [qPt, ShortWeierstrassRaw.toRaw_some, ZMod.val_natCast_of_lt hyNat_lt, hzval]
      rfl

/-- Polymorphic soundness of `liftXCoordRaw` for any short-Weierstrass curve over `ZMod p` with
`p ≤ 256 ^ byteLen`. -/
theorem liftXCoordRaw_sound_shortWeierstrass {byteLen p aNat bNat : ℕ} [Fact p.Prime]
    (hp_le : p ≤ 256 ^ byteLen) {a b : ZMod p}
    {G : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point}
    (Q : AddSubgroup.zmultiples G) (z : List Bool)
    (h : liftXCoordRaw byteLen p aNat bNat ((), z) =
      some (encRawPoint ℕ encNat
        (ShortWeierstrassRaw.toRaw (W := ⟨0, 0, 0, a, b⟩) ZMod.val Q.val))) :
    (ShortWeierstrassSEC1.encodeXCoord byteLen Q.val).map bytesToBitsBE = some z ∧
      (ShortWeierstrassSEC1.encodeXCoord byteLen (-Q).val).map bytesToBitsBE = some z := by
  obtain ⟨hzlen, _, _, henc⟩ := liftXCoordRaw_eq_some_iff.mp h
  have hraw : ShortWeierstrassRaw.toRaw (W := ⟨0, 0, 0, a, b⟩) ZMod.val Q.val =
      some ⟨Cslib.BitString.binaryValue z, _⟩ := (encRawPoint ℕ encNat).injective henc
  rcases Q with ⟨pt, hQmem⟩
  cases pt with
  | zero => simp [ShortWeierstrassRaw.toRaw] at hraw
  | some x y hns =>
    simp only [ShortWeierstrassRaw.toRaw_some, Option.some.injEq, RawAffine.mk.injEq] at hraw
    have hxlt256 : x.val < 256 ^ byteLen := lt_of_lt_of_le (ZMod.val_lt x) hp_le
    have hbits : bytesToBitsBE (natToFixedBytesBE byteLen x.val).toList = z :=
      (bytesToBitsBE_natToFixedBytesBE_eq_iff hxlt256 z).mpr ⟨hzlen, hraw.1.symm⟩
    have hQ : (ShortWeierstrassSEC1.encodeXCoord byteLen
        (.some x y hns : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point)).map
        bytesToBitsBE = some z := by
      simp only [encodeXCoord, Option.map_some, hbits]
    refine ⟨hQ, ?_⟩
    simpa only [AddSubgroup.coe_neg, encodeXCoord_neg] using hQ

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
