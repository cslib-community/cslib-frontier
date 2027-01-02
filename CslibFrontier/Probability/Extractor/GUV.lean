/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.BitString.ToeplitzHash
public import CslibFrontier.Probability.Condenser.Basic
public import CslibFrontier.Probability.Condenser.ParvareshVardy
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.LinearStrongExtractor
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Data.List.GetD
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit optimal-seed strong seeded extractors (GUV09)

Constructs the explicit optimal-seed strong seeded extractor of Guruswami, Umans, and Vadhan
([GuruswamiUmansVadhan2009], Thm. 1.5; [Vadhan2012], §6.3.4, pp. 195-199;
[ChattopadhyayZuckerman2019], Thm. 2.11), its `(1 - α) * k` output-rate amplification
([Vadhan2012], Cor. 6.39), Zuckerman's two-sided averaging sampler ([ChattopadhyayZuckerman2019],
Thm. 2.12), and an executable evaluator `guvExtBits` proved bit-for-bit equal to `guvExt`.
Multi-tape TM `ComputableInPolyTime` certificates live in
`CslibFrontier.Computability.PolyTime.BitString.GUVExtractor`.

## Main definitions and results

* `Cslib.Probability.pvParamsNat`, `Cslib.Probability.pvParamsNat_isStrongLosslessCondenser`:
  computable Parvaresh-Vardy lossless strong condenser parameters.
* `Cslib.Probability.guvBlockExt`, `Cslib.Probability.guvBlockExtBits`,
  `Cslib.Probability.isStrongExtractor_guvBlockExt`, `Cslib.Probability.guvBlockSeedLen_le`:
  building-block strong extractor (`d ≤ k / t + O(t ^ 2 * log(n / ε))`, [Vadhan2012], L. 6.37).
* `Cslib.Probability.GUVParams`, `Cslib.Probability.guvExt`, `Cslib.Probability.guvExtBits`,
  `Cslib.Probability.isStrongExtractor_guvExt`, `Cslib.Probability.isStrongExtractor_guvParamsFor`,
  `Cslib.Probability.guvExtBits_eq`: `O(log(n / ε))`-seed strong extractor (`m ≥ k / 2`).
* `Cslib.Probability.guvRateExt`, `Cslib.Probability.isStrongExtractor_guvExt_rate`,
  `Cslib.Probability.IsExtractor.card_bad_avgSampler_lt`, `Cslib.Probability.guvExt_avgSampler`:
  `(1 - α) * k` output-rate amplification and Zuckerman's two-sided averaging sampler.

## References

* [GuruswamiUmansVadhan2009], Thm. 1.5; [Vadhan2012], §6.3.4, Thm. 6.36, Lemmas 6.37-6.38,
  Cor. 6.39, Prob. 6.9 (pp. 195-199, 207); [ChattopadhyayZuckerman2019], Thms. 2.11-2.12
  (pp. 669-670).
* Direct-import infrastructure: `Probability.Extractor.Basic` (Samuel Schlesinger,
  Christian Reitwiessner), `Probability.BitString.ToeplitzHash` (Karn Seth, Samuel Schlesinger),
  `Foundations.Data.BitString.List` and `Foundations.Data.Nat.Log` (Bolton Bailey,
  Samuel Schlesinger), `Foundations.Data.BitString.Prefix` (Renfei Zhou, Samuel Schlesinger),
  `Probability.KWiseIndependent.Trinomial` (Renfei Zhou), `Probability.PMF.Event` (Josha Dekker,
  Devon Tuma, Kexing Ying, Samuel Schlesinger, Renfei Zhou), `Probability.PMF.Uniform` (Josha
  Dekker, Devon Tuma, Kexing Ying, Samuel Schlesinger, Karn Seth, Renfei Zhou).
-/

public section

namespace Cslib.Probability

open Finset Cslib.Probability.PMF Cslib.BitString
open scoped BigOperators NNReal

/-! ### Strong-extractor transport and bit-slice / Toeplitz utilities -/
private def bitsSlice (off len : ℕ) {n : ℕ} (x : BitString n) : BitString len :=
  fun i => if h : off + i.val < n then x ⟨off + i.val, h⟩ else false
private theorem ofList_ofFn_eq_zeroExtend {n m : ℕ} (x : BitString n) :
    ofList m (List.ofFn x) = zeroExtend (d' := m) x :=
  funext fun i => by by_cases h : i.val < n <;> simp [ofList, zeroExtend, h]
private theorem listRow_zero_ofFn {n m : ℕ} (x : BitString n) :
    listRow m 0 (List.ofFn x) = List.ofFn (zeroExtend (d' := m) x) := by
  rw [listRow_zero, ofList_ofFn_eq_zeroExtend]
private theorem listRow_drop_ofFn {n : ℕ} (x : BitString n) (off len : ℕ) :
    listRow len 0 ((List.ofFn x).drop off) = List.ofFn (bitsSlice off len x) := by
  rw [listRow_zero]
  refine congrArg List.ofFn (funext fun i => ?_)
  by_cases hlt : off + i.val < n <;>
    simp [ofList, bitsSlice, List.getD_eq_getElem?_getD, hlt]
private def seedSplitEquiv {a b d : ℕ} (h : d = a + b) :
    BitString d ≃ BitString a × BitString b where
  toFun y := (zeroExtend y, bitsSlice a b y)
  invFun p i := if hlt : i.val < a then p.1 ⟨i.val, hlt⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv y := funext fun i => by
    by_cases hlt : i.val < a
    · simp [zeroExtend, hlt, i.isLt]
    · simp [bitsSlice, hlt, show a + (i.val - a) = i.val by omega, i.isLt]
  right_inv p := Prod.ext
    (funext fun i => by simp [zeroExtend, i.isLt, show i.val < d by omega])
    (funext fun i => by
      simp [bitsSlice, show a + i.val < d by omega, show ¬ a + i.val < a by omega])
private theorem IsStrongExtractor.comp_equiv {Input Input' Seed Seed' Output Output' : Type*}
    [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    [Fintype Seed'] [Nonempty Seed'] [Fintype Output'] [Nonempty Output']
    {ext : Input → Seed → Output} {k ε : ℝ} (h : IsStrongExtractor ext k ε)
    (eIn : Input' → Input) (heIn : Function.Injective eIn)
    (eSeed : Seed' ≃ Seed) (eOut : Output ≃ Output') :
    IsStrongExtractor (fun x s => eOut (ext (eIn x) (eSeed s))) k ε := by
  intro source hsource
  let ePair : Seed × Output ≃ Seed' × Output' := Equiv.prodCongr eSeed.symm eOut
  have hlaw : (source.bind fun x => (PMF.uniformOfFintype Seed').map fun s =>
      (s, eOut (ext (eIn x) (eSeed s)))) =
      ((source.map eIn).bind fun x =>
        (PMF.uniformOfFintype Seed).map fun s => (s, ext x s)).map ePair := by
    rw [PMF.map_bind, PMF.bind_map]
    refine congrArg source.bind (funext fun x => ?_)
    rw [Function.comp_apply, PMF.map_comp, ← uniformOfFintype_map_equiv eSeed, PMF.map_comp]
    exact congrArg (PMF.uniformOfFintype Seed').map (funext fun s => by simp [ePair])
  rw [hlaw, ← uniformOfFintype_map_equiv ePair, dist_map_of_injective _ _ ePair.injective]
  exact h (source.map eIn) (le_minEntropy_map_of_injOn source heIn.injOn hsource)
private theorem IsStrongExtractor.comp_seedPrefix {Input Output : Type*} [Fintype Output]
    [Nonempty Output] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {ext : Input → BitString d₁ → Output} {k ε : ℝ}
    (h : IsStrongExtractor ext k ε) :
    IsStrongExtractor (fun x (s : BitString d₂) => ext x (zeroExtend s)) k ε := by
  intro source hsource
  let eS := (seedSplitEquiv (Nat.add_sub_of_le hd).symm).symm
  let eP : (BitString d₁ × Output) × BitString (d₂ - d₁) ≃ BitString d₂ × Output :=
    ⟨fun p => (eS (p.1.1, p.2), p.1.2), fun q => (((eS.symm q.1).1, q.2), (eS.symm q.1).2),
      fun ⟨⟨_, _⟩, _⟩ => by simp, fun ⟨_, _⟩ => by simp⟩
  have hpref (u : BitString d₁) (v : BitString (d₂ - d₁)) : zeroExtend (eS (u, v)) = u :=
    congrArg Prod.fst ((seedSplitEquiv (Nat.add_sub_of_le hd).symm).right_inv (u, v))
  have hlaw : (source.bind fun x => (PMF.uniformOfFintype (BitString d₂)).map fun s =>
      (s, ext x (zeroExtend s))) = ((source.bind fun x => (PMF.uniformOfFintype (BitString d₁)).map
        fun u => (u, ext x u)).bind fun q =>
          (PMF.uniformOfFintype (BitString (d₂ - d₁))).map fun v => eP (q, v)) := by
    rw [← uniformOfFintype_map_equiv eS, ← uniformOfFintype_prod]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, hpref,
      eP, Equiv.coe_fn_mk]
  have hunif : PMF.uniformOfFintype (BitString d₂ × Output) =
      (PMF.uniformOfFintype (BitString d₁ × Output)).bind fun q =>
        (PMF.uniformOfFintype (BitString (d₂ - d₁))).map fun v => eP (q, v) := by
    rw [← uniformOfFintype_map_equiv eP, ← uniformOfFintype_prod]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hlaw, hunif]
  exact (dist_bind_le _ _ _).trans (h source hsource)
private theorem IsStrongExtractor.comp_outPrefix {Input Seed : Type*} [Fintype Seed]
    [Nonempty Seed] {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁) {ext : Input → Seed → BitString m₁} {k ε : ℝ}
    (h : IsStrongExtractor ext k ε) :
    IsStrongExtractor (fun x s => zeroExtend (d' := m₂) (ext x s)) k ε := by
  intro source hsource
  let proj : Seed × BitString m₁ → Seed × BitString m₂ := fun p => (p.1, restrictBitsAddHom hm p.2)
  have hlaw : (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s =>
      (s, zeroExtend (d' := m₂) (ext x s))) =
      (source.bind fun x => (PMF.uniformOfFintype Seed).map fun s => (s, ext x s)).map proj := by
    simp only [proj, restrictBitsAddHom_eq_zeroExtend, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  have hunif : (PMF.uniformOfFintype (Seed × BitString m₁)).map proj =
      PMF.uniformOfFintype (Seed × BitString m₂) := by
    rw [← uniformOfFintype_prod, ← uniformOfFintype_prod, PMF.map_bind]
    refine congrArg (PMF.uniformOfFintype Seed).bind (funext fun s => ?_)
    rw [← uniformOfFintype_pi_map_comp_embedding (Fin.castLEEmb hm), PMF.map_comp, PMF.map_comp]
    rfl
  rw [hlaw, ← hunif]
  exact (dist_map_le _ _ proj).trans (h source hsource)
/-- Executable bit-list linear Toeplitz product matching `Cslib.BitString.toeplitzMul`. -/
@[expose] def toeplitzMulBits (L M : ℕ) (aBits wBits : List Bool) : List Bool :=
  (List.range L).map fun i => (List.range M).foldl
    (fun acc j => acc ^^ (aBits.getD (i + (M - 1 - j)) false && wBits.getD j false)) false
/-- `toeplitzMulBits L M aBits wBits` always has length `L`. -/
@[simp, scoped grind =] theorem length_toeplitzMulBits (L M : ℕ) (aBits wBits : List Bool) :
    (toeplitzMulBits L M aBits wBits).length = L := by simp [toeplitzMulBits]
/-- Bit-for-bit equality between `toeplitzMulBits` and `Cslib.BitString.toeplitzMul`. -/
theorem toeplitzMulBits_eq {L M : ℕ} (a : BitString (L + M - 1)) (w : BitString M) :
    toeplitzMulBits L M (List.ofFn a) (List.ofFn w) = List.ofFn (toeplitzMul a w) := by
  have hfold : ∀ (i : Fin L) (r : ℕ) (hr : r ≤ M),
      (List.range r).foldl (fun acc j => acc ^^ ((List.ofFn a).getD (i.val + (M - 1 - j)) false &&
        (List.ofFn w).getD j false)) false =
        ∑ j : Fin r, a ⟨i.val + (M - 1 - j.val), by omega⟩ * w ⟨j.val, by omega⟩ := by
    intro i r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        Fin.sum_univ_castSucc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left (by omega), dite_eq_left (by omega)]
      rfl
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [toeplitzMulBits, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    toeplitzMul_apply, Matrix.mulVec, dotProduct, Matrix.toeplitz_apply]
  exact hfold ⟨i, by simpa using hi⟩ M le_rfl
private theorem ceilDiv_bounds (a : ℕ) {b : ℕ} (hb : 0 < b) :
    a ≤ b * ((a + b - 1) / b) ∧ b * ((a + b - 1) / b) ≤ a + b - 1 := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  exact ⟨by omega, by omega⟩
/-! ### Computable integer Parvaresh-Vardy parameter selection -/
/-- Pure-integer logarithmic degree/error term for `pvParamsNat`. -/
@[expose] def pvLogTerm (n ℓ : ℕ) : ℕ := Nat.clog 2 ((2 * n + 8) * (n + 1)) + ℓ
/-- Explicit upper bound `pvLogTerm n ℓ ≤ 2 * Nat.clog 2 n + ℓ + 5`. -/
theorem pvLogTerm_le (n ℓ : ℕ) :
    pvLogTerm n ℓ ≤ 2 * Nat.clog 2 n + ℓ + 5 := by
  unfold pvLogTerm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Nat.clog 2 ((2 * 0 + 8) * (0 + 1)) = 3 := by decide
    omega
  · have hclog : Nat.clog 2 ((2 * n + 8) * (n + 1)) ≤ 2 * Nat.clog 2 n + 5 :=
      Nat.clog_le_of_le_pow ((show (2 * n + 8) * (n + 1) ≤ 2 ^ 5 * n ^ 2 by nlinarith).trans
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two n) 2)).trans_eq
          (by rw [← pow_mul, ← pow_add, mul_comm 2, add_comm])))
    omega
/-- Purely computable `TrinomialField` Parvaresh-Vardy parameter bundle for rate `α = 1 / invAlpha`
and error `2 ^ (-ℓ)`. -/
@[expose] def pvParamsNat (invAlpha n k ℓ : ℕ) : PVTrinomialParams :=
  let s : ℕ := trinomialStepAux ((invAlpha + 1) * (pvLogTerm n ℓ + 2))
  let w : ℕ := 2 * 3 ^ s
  let b : ℕ := (w * invAlpha + invAlpha) / (invAlpha + 1)
  ⟨n, s, Nat.findGreatest Nat.Prime (2 * max 4 (n / w)), b, max 1 ((k + b - 1) / b)⟩
@[simp, scoped grind =] theorem pvParamsNat_inLen (a n k ℓ : ℕ) : (pvParamsNat a n k ℓ).inLen = n :=
  rfl
@[simp, scoped grind =] theorem pvParamsNat_fieldLevel (invAlpha n k ℓ : ℕ) :
    (pvParamsNat invAlpha n k ℓ).fieldLevel =
      trinomialStepAux ((invAlpha + 1) * (pvLogTerm n ℓ + 2)) := rfl
/-- Seed-length upper bound for `pvParamsNat`. -/
theorem pvParamsNat_seedLen_le (invAlpha n k ℓ : ℕ) :
    (pvParamsNat invAlpha n k ℓ).seedLen ≤ 3 * (invAlpha + 1) * (pvLogTerm n ℓ + 2) := by
  have hle := two_mul_three_pow_trinomialStepAux_le ((invAlpha + 1) * (pvLogTerm n ℓ + 2))
  rw [max_eq_left (by nlinarith : 1 ≤ (invAlpha + 1) * (pvLogTerm n ℓ + 2))] at hle
  simpa [PVTrinomialParams.seedLen, mul_assoc] using hle
private theorem pvParamsNat_core_bounds {invAlpha : ℕ} (hα : 1 ≤ invAlpha) (n k ℓ : ℕ) :
    let p := pvParamsNat invAlpha n k ℓ
    (invAlpha + 1) * (pvLogTerm n ℓ + 2) ≤ p.seedLen ∧
      1 ≤ p.powerBits ∧ p.powerBits ≤ p.seedLen ∧ pvLogTerm n ℓ + 1 + p.powerBits ≤ p.seedLen ∧
      p.seedLen * invAlpha ≤ p.powerBits * (invAlpha + 1) ∧ k ≤ p.powerBits * p.outCoords := by
  let p := pvParamsNat invAlpha n k ℓ
  have hw_ge : (invAlpha + 1) * (pvLogTerm n ℓ + 2) ≤ p.seedLen :=
    le_two_mul_three_pow_trinomialStepAux _
  have hdiv := Nat.div_add_mod (p.seedLen * invAlpha + invAlpha) (invAlpha + 1)
  have hmod := Nat.mod_lt (p.seedLen * invAlpha + invAlpha) (show 0 < invAlpha + 1 by omega)
  have hb_le : p.powerBits * (invAlpha + 1) ≤ p.seedLen * invAlpha + invAlpha :=
    (mul_comm _ _).trans_le (Nat.mul_div_le _ _)
  have hb_ge : p.seedLen * invAlpha ≤ p.powerBits * (invAlpha + 1) := by
    change _ ≤ ((p.seedLen * invAlpha + invAlpha) / (invAlpha + 1)) * (invAlpha + 1)
    nlinarith
  have hb_pos : 1 ≤ p.powerBits := by nlinarith [p.seedLen_pos]
  exact ⟨hw_ge, hb_pos, by nlinarith, by nlinarith, hb_ge,
    (ceilDiv_bounds k hb_pos).1.trans (Nat.mul_le_mul_left _ (le_max_right 1 _))⟩
/-- Exact integer output-rate bound `invAlpha * outBitLen ≤ (invAlpha + 1) * k + invAlpha * d`. -/
theorem pvParamsNat_outBitLen_le (invAlpha n k ℓ : ℕ) :
    invAlpha * (pvParamsNat invAlpha n k ℓ).outBitLen ≤
      (invAlpha + 1) * k + invAlpha * (pvParamsNat invAlpha n k ℓ).seedLen := by
  rcases Nat.eq_zero_or_pos invAlpha with rfl | hα
  · simp
  · let p := pvParamsNat invAlpha n k ℓ
    obtain ⟨_, hb_pos, _, _, hwb, _⟩ := pvParamsNat_core_bounds hα n k ℓ
    have hbm : p.powerBits * (p.outCoords - 1) ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · change p.powerBits * (max 1 ((0 + p.powerBits - 1) / p.powerBits) - 1) ≤ 0
        rw [zero_add, Nat.div_eq_of_lt (Nat.sub_lt hb_pos one_pos), max_eq_left (Nat.zero_le 1)]
        simp
      · change p.powerBits * (max 1 ((k + p.powerBits - 1) / p.powerBits) - 1) ≤ k
        rw [show k + p.powerBits - 1 = k - 1 + p.powerBits by omega, Nat.add_div_right _ hb_pos,
          max_eq_right (Nat.le_add_left 1 _), Nat.add_sub_cancel]
        exact (Nat.mul_div_le (k - 1) p.powerBits).trans (Nat.sub_le k 1)
    change invAlpha * (p.outCoords * p.seedLen) ≤ (invAlpha + 1) * k + invAlpha * p.seedLen
    rw [show p.outCoords = (p.outCoords - 1) + 1 from (Nat.sub_add_cancel (le_max_left 1 _)).symm,
      Nat.add_mul, one_mul, Nat.mul_add]
    nlinarith
/-- Input min-entropy `k` never exceeds `outBitLen` for `pvParamsNat`. -/
theorem le_pvParamsNat_outBitLen {invAlpha : ℕ} (hα : 1 ≤ invAlpha) (n k ℓ : ℕ) :
    k ≤ (pvParamsNat invAlpha n k ℓ).outBitLen := by
  obtain ⟨_, _, hb_le, _, _, hk_bm⟩ := pvParamsNat_core_bounds hα n k ℓ
  exact hk_bm.trans ((Nat.mul_le_mul_right _ hb_le).trans_eq (mul_comm _ _))
/-- **Computable Parvaresh-Vardy strong lossless condenser**: `pvParamsNat invAlpha n k ℓ` yields
a strong lossless `(k', 2 ^ (-ℓ))`-condenser for all `k' ≤ k`, with `5 ≤ polyDeg ≤ 2 * n + 8`. -/
theorem pvParamsNat_isStrongLosslessCondenser {invAlpha : ℕ} (hα : 1 ≤ invAlpha)
    {n k : ℕ} (hk : k ≤ n) (ℓ : ℕ) :
    let p := pvParamsNat invAlpha n k ℓ
    p.polyDeg.Prime ∧ 5 ≤ p.polyDeg ∧ p.polyDeg ≤ 2 * n + 8 ∧
      (∀ k' ≤ k, IsStrongLosslessCondenser (pvCondenserBitString p) k' ((2 : ℝ≥0)⁻¹ ^ ℓ)) := by
  let p := pvParamsNat invAlpha n k ℓ
  obtain ⟨_, hb_pos, hb_le, hgap, _, hk_bm⟩ := pvParamsNat_core_bounds hα n k ℓ
  have hb_pos' : 1 ≤ p.powerBits := hb_pos
  have hgap' : pvLogTerm n ℓ + 1 + p.powerBits ≤ p.seedLen := hgap
  obtain ⟨q, hqp, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (max 4 (n / p.seedLen)) (by omega)
  have hr_prime : p.polyDeg.Prime := Nat.findGreatest_spec hq_le hqp
  have hr_gt : max 4 (n / p.seedLen) < p.polyDeg := hq_gt.trans_le (Nat.le_findGreatest hq_le hqp)
  have hr5 : 5 ≤ p.polyDeg := Nat.succ_le_of_lt ((le_max_left 4 _).trans_lt hr_gt)
  have hmax : max 4 (n / p.seedLen) ≤ n + 4 :=
    max_le (by omega) ((Nat.div_le_self n p.seedLen).trans (by omega))
  have hr_ub : p.polyDeg ≤ 2 * n + 8 :=
    (Nat.findGreatest_le (2 * max 4 (n / p.seedLen))).trans (by omega)
  have hn_le : p.inLen ≤ p.polyDeg * p.seedLen := by
    have h2 := Nat.mul_le_mul_right p.seedLen
      (Nat.succ_le_of_lt ((le_max_right 4 _).trans_lt hr_gt))
    rw [Nat.succ_mul] at h2
    exact (Nat.lt_div_mul_add (a := n) p.seedLen_pos).le.trans h2
  have hm_le : p.outCoords ≤ n + 1 :=
    max_le (by omega) ((Nat.div_le_of_le_mul (show k + p.powerBits - 1 ≤ p.powerBits * (k + 1) by
      have := Nat.le_mul_of_pos_left k hb_pos'
      rw [Nat.mul_add, Nat.mul_one]
      omega)).trans (by omega))
  have hε_nat : 2 ^ ℓ * (p.outCoords * (p.powerBase - 1) * (p.polyDeg - 1)) ≤ 2 ^ p.seedLen := by
    have h1 : p.outCoords * (p.powerBase - 1) * (p.polyDeg - 1) ≤
        (2 * n + 8) * (n + 1) * 2 ^ p.powerBits :=
      (Nat.mul_le_mul (Nat.mul_le_mul hm_le (Nat.sub_le _ 1))
        ((Nat.sub_le _ 1).trans hr_ub)).trans_eq (by ring)
    exact (Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_right _
      (Nat.le_pow_clog one_lt_two _)))).trans ((show _ = 2 ^ (pvLogTerm n ℓ + p.powerBits) by
        rw [pvLogTerm, pow_add, pow_add]
        ring).trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  have hε_real : ((p.outCoords * (p.powerBase - 1) * (p.polyDeg - 1) : ℕ) : ℝ) ≤
      (((2 : ℝ≥0)⁻¹ ^ ℓ : ℝ≥0) : ℝ) * (2 ^ p.seedLen : ℕ) := by
    push_cast
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hε_nat
  exact ⟨hr_prime, hr5, hr_ub, fun k' hk' =>
    isStrongLosslessCondenser_pvCondenserBitString p hr_prime hr5 hn_le hb_le (hk'.trans hk_bm)
      hε_real⟩
private theorem pvCondenserBits_ofFn_zeroExtend {invAlpha n k ℓ d : ℕ}
    (x : BitString n) (y : BitString d) :
    pvCondenserBits (pvParamsNat invAlpha n k ℓ) (List.ofFn x)
        (listRow (pvParamsNat invAlpha n k ℓ).seedLen 0 (List.ofFn y)) =
      List.ofFn (pvCondenserBitString (pvParamsNat invAlpha n k ℓ) x (zeroExtend y)) := by
  let p := pvParamsNat invAlpha n k ℓ
  obtain ⟨q, hqp, hq_gt, hq_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (max 4 (n / p.seedLen)) (by omega)
  have hr : p.polyDeg.Prime := Nat.findGreatest_spec hq_le hqp
  have hr4 : 4 < p.polyDeg :=
    (le_max_left 4 _).trans_lt (hq_gt.trans_le (Nat.le_findGreatest hq_le hqp))
  rw [listRow_zero_ofFn]
  exact pvCondenserBits_eq_pvCondenserBitString p hr (by omega) x (zeroExtend y)
/-! ### Strong building-block extractor (Vadhan 2012, Lemma 6.37 / Problem 6.9) -/
/-- Parvaresh-Vardy condenser parameters for `guvBlockExt` at rate `1 / (16 * t)`. -/
abbrev guvBlockPV (n k t ℓ : ℕ) : PVTrinomialParams := pvParamsNat (8 * (2 * t)) n k (ℓ + 2)
/-- Block length `L = ⌈n_c / (2 * t)⌉` in `guvBlockExt`. -/
abbrev guvBlockLen (n k t ℓ : ℕ) : ℕ := ((guvBlockPV n k t ℓ).outBitLen + 2 * t - 1) / (2 * t)
/-- Per-block output length `m_blk = ⌈m / (2 * t)⌉` in `guvBlockExt`. -/
abbrev guvBlockOutPer (m t : ℕ) : ℕ := (m + 2 * t - 1) / (2 * t)
/-- Whether `guvBlockExt` uses `2 * t`-block shared-seed Toeplitz hashing or 1-block Toeplitz. -/
@[expose] def guvBlockUseMulti (n k m t ℓ : ℕ) : Bool :=
  decide (guvBlockOutPer m t + (2 * t * guvBlockLen n k t ℓ - k) +
    3 * (ℓ + 2 + Nat.clog 2 (2 * t)) ≤ guvBlockLen n k t ℓ)
/-- Seed length of `guvBlockExt n k m t ℓ`. -/
@[expose] def guvBlockSeedLen (n k m t ℓ : ℕ) : ℕ :=
  (guvBlockPV n k t ℓ).seedLen +
    if guvBlockUseMulti n k m t ℓ then guvBlockOutPer m t + guvBlockLen n k t ℓ - 1
    else m + (guvBlockPV n k t ℓ).outBitLen - 1
/-- Closed-form logarithmic seed-length overhead for `guvBlockExt`. -/
@[expose] def guvBlockSeedSlack (n t ℓ : ℕ) : ℕ := 1100 * t ^ 2 * (pvLogTerm n (ℓ + 2) + 2)
/-- Strong building-block extractor ([Vadhan2012], Lemma 6.37 / Problem 6.9): composes M1's
Parvaresh-Vardy lossless strong condenser with `2 * t`-block shared-seed Toeplitz hashing
(falling back to 1-block Toeplitz when `k = O(t ^ 2 * log(n / ε))`). -/
noncomputable def guvBlockExt (n k m t ℓ : ℕ) (x : BitString n)
    (y : BitString (guvBlockSeedLen n k m t ℓ)) : BitString m :=
  let p := guvBlockPV n k t ℓ
  let z := pvCondenserBitString p x (zeroExtend y)
  if guvBlockUseMulti n k m t ℓ then
    let L := guvBlockLen n k t ℓ
    let mBlk := guvBlockOutPer m t
    let y2 := bitsSlice p.seedLen (mBlk + L - 1) y
    zeroExtend (d' := m) (blocksEquiv.symm fun i : Fin (2 * t) =>
      toeplitzMul y2 (block (zeroExtend (d' := 2 * t * L) z) i))
  else
    toeplitzMul (bitsSlice p.seedLen (m + p.outBitLen - 1) y) z
/-- Executable bit-list evaluator for `guvBlockExt`. -/
@[expose] def guvBlockExtBits (n k m t ℓ : ℕ) (xBits yBits : List Bool) : List Bool :=
  let p := guvBlockPV n k t ℓ
  let zBits := pvCondenserBits p xBits (listRow p.seedLen 0 yBits)
  if guvBlockUseMulti n k m t ℓ then
    let L := guvBlockLen n k t ℓ
    let mBlk := guvBlockOutPer m t
    let y2 := listRow (mBlk + L - 1) 0 (yBits.drop p.seedLen)
    listRow m 0 (((listRows (2 * t) L zBits).map fun blk => toeplitzMulBits mBlk L y2 blk).flatten)
  else
    toeplitzMulBits m p.outBitLen (listRow (m + p.outBitLen - 1) 0 (yBits.drop p.seedLen)) zBits
/-- `guvBlockExtBits` always returns a list of length `m`. -/
@[simp, scoped grind =] theorem length_guvBlockExtBits (n k m t ℓ : ℕ) (xBits yBits : List Bool) :
    (guvBlockExtBits n k m t ℓ xBits yBits).length = m := by
  unfold guvBlockExtBits
  split_ifs <;> simp
/-- Bit-for-bit equality between `guvBlockExtBits` and `guvBlockExt`. -/
theorem guvBlockExtBits_eq {n k m t ℓ : ℕ}
    (x : BitString n) (y : BitString (guvBlockSeedLen n k m t ℓ)) :
    guvBlockExtBits n k m t ℓ (List.ofFn x) (List.ofFn y) =
      List.ofFn (guvBlockExt n k m t ℓ x y) := by
  unfold guvBlockExtBits guvBlockExt
  dsimp only
  rw [pvCondenserBits_ofFn_zeroExtend x y]
  split_ifs
  · rw [listRow_drop_ofFn, listRows_eq_ofFn, ofList_ofFn_eq_zeroExtend, List.map_ofFn]
    simp only [Function.comp_def, toeplitzMulBits_eq, ← ofFn_blocksEquiv_symm, listRow_zero_ofFn]
  · rw [listRow_drop_ofFn, toeplitzMulBits_eq]
/-- Seed bound `d ≤ k / t + guvBlockSeedSlack n t ℓ` for `guvBlockExt` ([Vadhan2012], L. 6.37). -/
theorem guvBlockSeedLen_le {n k m t ℓ : ℕ} (hm : 2 * m ≤ k + 1) (ht : 1 ≤ t) :
    guvBlockSeedLen n k m t ℓ ≤ k / t + guvBlockSeedSlack n t ℓ := by
  let B := 2 * t
  let p := guvBlockPV n k t ℓ
  let L := guvBlockLen n k t ℓ
  let mBlk := guvBlockOutPer m t
  let L_p := pvLogTerm n (ℓ + 2)
  let T := t ^ 2 * (L_p + 2)
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have hT : 2 ≤ T := Nat.mul_le_mul (show 1 ≤ t ^ 2 by nlinarith) (Nat.le_add_left 2 _)
  have hdpv : p.seedLen ≤ 51 * t * (L_p + 2) :=
    (pvParamsNat_seedLen_le (8 * B) n k (ℓ + 2)).trans (by
      change 3 * (8 * (2 * t) + 1) * (L_p + 2) ≤ _
      nlinarith)
  have hdpvT : p.seedLen ≤ 51 * T := by
    dsimp only [T]
    nlinarith
  have hnc := pvParamsNat_outBitLen_le (8 * B) n k (ℓ + 2)
  have hmBlk : B * mBlk ≤ m + B - 1 := (ceilDiv_bounds m (by omega)).2
  have hBL : p.outBitLen ≤ B * L ∧ B * L ≤ p.outBitLen + B - 1 :=
    ceilDiv_bounds p.outBitLen (by omega)
  have hk_BL : k ≤ B * L := (le_pvParamsNat_outBitLen (by omega) n k (ℓ + 2)).trans hBL.1
  have h8BL : 8 * B * (B * L) ≤ (8 * B + 1) * k + 8 * B * p.seedLen + 8 * B ^ 2 := by
    nlinarith [show B * L ≤ p.outBitLen + B by omega]
  unfold guvBlockSeedLen guvBlockSeedSlack
  rw [mul_assoc]
  split_ifs with hmulti
  · change p.seedLen + (mBlk + L - 1) ≤ k / t + 1100 * T
    have hkt : k ≤ t * (k / t) + t :=
      (Nat.div_add_mod k t).symm.le.trans (Nat.add_le_add_left (Nat.mod_lt k ht).le _)
    have h16k : 16 * B * k ≤ 8 * B ^ 2 * (k / t) + 8 * B ^ 2 := by
      dsimp only [B] at hkt ⊢
      nlinarith
    have hps := Nat.mul_le_mul_right p.seedLen
      (Nat.mul_le_mul_left 8 (show B ≤ B ^ 2 by nlinarith))
    have hsum : mBlk + L ≤ k / t + p.seedLen + 3 := by
      nlinarith [show 2 * (B * mBlk) ≤ k + 2 * B by omega, show 0 < 8 * B ^ 2 by positivity,
        show 2 ≤ B by omega]
    have := Nat.sub_le (mBlk + L) 1
    omega
  · change p.seedLen + (m + p.outBitLen - 1) ≤ k / t + 1100 * T
    have hlt : L < mBlk + (B * L - k) + 3 * (ℓ + 2 + Nat.clog 2 B) := by
      simpa [guvBlockUseMulti, B, L, mBlk] using hmulti
    have hℓb : ℓ + 2 + Nat.clog 2 B ≤ L_p + B := by
      have := (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_two_pow_self (n := B)).le
      have : ℓ + 2 ≤ L_p := Nat.le_add_left _ _
      omega
    have hk3 : 3 * k ≤ 976 * T := by
      have : 8 * B * (B * L - k) + 8 * B * k = 8 * B * (B * L) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hk_BL]
      have h3k : 3 * k ≤ 8 * B ^ 2 + 8 * B * p.seedLen + 24 * B * (L_p + B) := by
        nlinarith [show 2 * (B * mBlk) ≤ k + 2 * B by omega]
      dsimp only [B, T] at h3k hdpv ⊢
      nlinarith
    have hout_le : p.outBitLen ≤ 2 * k + p.seedLen := by
      dsimp only [B] at hnc
      nlinarith
    exact (show p.seedLen + (m + p.outBitLen - 1) ≤ 1100 * T by
      linarith only [hm, hk3, hout_le, hdpvT, Nat.sub_le (m + p.outBitLen) 1, hT]).trans
      (Nat.le_add_left _ _)
private theorem isStrongExtractor_multiBlockToeplitz {n_c k m B L ℓ ℓBlk : ℕ}
    (hn : n_c ≤ B * L) (hm_le : m ≤ B * ((m + B - 1) / B))
    (hcond : (m + B - 1) / B + (B * L - k) + 3 * ℓBlk ≤ L)
    (hℓBlk : ℓ + 2 + Nat.clog 2 B ≤ ℓBlk) :
    let mBlk := (m + B - 1) / B
    IsStrongExtractor (fun (z : BitString n_c) (s : BitString (mBlk + L - 1)) =>
        zeroExtend (d' := m) (blocksEquiv.symm fun i : Fin B =>
          toeplitzMul s (block (zeroExtend (d' := B * L) z) i)))
      k (2 * (2 : ℝ)⁻¹ ^ (ℓ + 2)) := by
  intro mBlk
  have hεsp_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ℓBlk := by positivity
  have hB_pow : (B : ℝ) * (2 : ℝ)⁻¹ ^ ℓBlk ≤ (2 : ℝ)⁻¹ ^ (ℓ + 2) :=
    (mul_le_mul (show (B : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 B by
        exact_mod_cast Nat.le_pow_clog one_lt_two B)
      (pow_le_pow_of_le_one (by positivity) (by norm_num) hℓBlk) (by positivity)
      (by positivity)).trans_eq (by
        rw [pow_add, inv_pow, inv_pow]
        field_simp)
  have htoep : IsStrongExtractor
      (fun (x : BitString L) (a : BitString (mBlk + L - 1)) => toeplitzMul a x)
      (Real.logb 2 (Fintype.card (BitString L)) - ((B * L - k : ℕ) : ℝ) -
        Real.logb 2 (((2 : ℝ)⁻¹ ^ ℓBlk)⁻¹)) ((2 : ℝ)⁻¹ ^ ℓBlk) := by
    have hk_toep : (mBlk : ℝ) + 2 * Real.logb 2 ((2 * (2 : ℝ)⁻¹ ^ ℓBlk)⁻¹) ≤
        Real.logb 2 (Fintype.card (BitString L)) - ((B * L - k : ℕ) : ℝ) -
          Real.logb 2 (((2 : ℝ)⁻¹ ^ ℓBlk)⁻¹) := by
      rw [BitString.logb_card, mul_inv, inv_pow, inv_inv, Real.logb_two_pow,
        Real.logb_mul (by norm_num) (by positivity), Real.logb_inv,
        Real.logb_self_eq_one one_lt_two, Real.logb_two_pow]
      linarith [show (mBlk : ℝ) + ((B * L - k : ℕ) : ℝ) + 3 * (ℓBlk : ℝ) ≤ L by
        exact_mod_cast hcond]
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
      (Cslib.AffineDisperser.Li.isLinearStrongExtractor_toeplitz L mBlk (by positivity) hk_toep).1
  refine IsStrongExtractor.comp_outPrefix hm_le (fun source hsource => ?_)
  have hkn : (k : ℝ) ≤ (n_c : ℝ) := by
    have := hsource.trans (minEntropy_le_logb_card source)
    rwa [BitString.logb_card] at this
  have hBLk : k ≤ B * L := (by exact_mod_cast hkn : k ≤ n_c).trans hn
  let splitB : BitString n_c → Fin B → BitString L := fun z => block (zeroExtend (d' := B * L) z)
  have hblk_ent : (B : ℝ) * Real.logb 2 (Fintype.card (BitString L)) - ((B * L - k : ℕ) : ℝ) ≤
      minEntropy (source.map splitB) := by
    have hinj : (k : ℝ) ≤ minEntropy (source.map splitB) := le_minEntropy_map_of_injOn source
      (blocksEquiv.injective.comp (zeroExtend_injective hn)).injOn hsource
    rw [BitString.logb_card, Nat.cast_sub hBLk, Nat.cast_mul]
    linarith
  obtain ⟨joint', hmb, hdist_sp⟩ := exists_isMultiBlockSource_close (source.map splitB) hblk_ent
    hεsp_pos (pow_le_one₀ (by positivity) (by norm_num))
  let eOut := Equiv.prodCongr (Equiv.refl (BitString (mBlk + L - 1)))
    (blocksEquiv (α := Bool) (m := B) (k := mBlk)).symm
  have hlaw : (source.bind fun z => (PMF.uniformOfFintype (BitString (mBlk + L - 1))).map fun s =>
      (s, blocksEquiv.symm fun i => toeplitzMul s (splitB z i))) =
      ((source.map splitB).bind fun x =>
        (PMF.uniformOfFintype (BitString (mBlk + L - 1))).map fun s =>
          (s, fun i => toeplitzMul s (x i))).map eOut := by
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, eOut]
    rfl
  rw [hlaw, ← uniformOfFintype_map_equiv eOut, dist_map_of_injective _ _ eOut.injective]
  have htri := (dist_triangle _ (joint'.bind fun x =>
    (PMF.uniformOfFintype (BitString (mBlk + L - 1))).map fun s =>
      (s, fun i => toeplitzMul s (x i))) _).trans (add_le_add ((dist_bind_le _ _ _).trans hdist_sp)
      (hmb.dist_strongExtractor_sharedSeed_le (ext := fun _ x a => toeplitzMul a x) fun _ => htoep))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htri
  nlinarith [mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.sub_le B 1 : ((B - 1 : ℕ) : ℝ) ≤ B) hεsp_pos.le]
/-- **Strong building-block extractor** ([Vadhan2012], Lemma 6.37 / Problem 6.9): for `k ≤ n`,
`1 ≤ t`, and `m + 2 * ℓ ≤ k`, `guvBlockExt n k m t ℓ` is a strong `(k, 2 ^ (-ℓ))` extractor. -/
theorem isStrongExtractor_guvBlockExt {n k m t ℓ : ℕ} (hk : k ≤ n) (ht : 1 ≤ t)
    (hm : m + 2 * ℓ ≤ k) :
    IsStrongExtractor (guvBlockExt n k m t ℓ) k ((2 : ℝ)⁻¹ ^ ℓ) := by
  let p := guvBlockPV n k t ℓ
  let B := 2 * t
  have hcond_pv :=
    (pvParamsNat_isStrongLosslessCondenser (invAlpha := 8 * B) (by omega) hk (ℓ + 2)).2.2.2 k
      le_rfl
  have hcast : (((2 : ℝ≥0)⁻¹ ^ (ℓ + 2) : ℝ≥0) : ℝ) = (2 : ℝ)⁻¹ ^ (ℓ + 2) := by simp
  have h2pow : (2 : ℝ)⁻¹ ^ (ℓ + 2) = (2 : ℝ)⁻¹ ^ ℓ / 4 := by ring
  have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ ℓ := by positivity
  by_cases hmulti : guvBlockUseMulti n k m t ℓ = true
  · let L := guvBlockLen n k t ℓ
    let mBlk := guvBlockOutPer m t
    have hmid := isStrongExtractor_multiBlockToeplitz (n_c := p.outBitLen) (k := k) (m := m)
      (B := B) (L := L) (ℓ := ℓ) (ℓBlk := ℓ + 2 + Nat.clog 2 B)
      (ceilDiv_bounds p.outBitLen (by omega)).1 (ceilDiv_bounds m (by omega)).1
      (of_decide_eq_true hmulti) le_rfl
    have hlen : guvBlockSeedLen n k m t ℓ = p.seedLen + (mBlk + L - 1) := by
      simp [guvBlockSeedLen, hmulti, p, L, mBlk]
    rw [show guvBlockExt n k m t ℓ = fun x y => zeroExtend (d' := m) (blocksEquiv.symm fun i :
        Fin B => toeplitzMul (bitsSlice p.seedLen (mBlk + L - 1) y)
          (block (zeroExtend (d' := B * L) (pvCondenserBitString p x (zeroExtend y))) i)) from
      funext fun x => funext fun y => by simp [guvBlockExt, hmulti, p, B, L, mBlk]]
    exact ((hcond_pv.comp_isStrongExtractor hmid).comp_equiv id Function.injective_id
      (seedSplitEquiv hlen) (Equiv.refl _)).mono le_rfl (by linarith)
  · have hk_toep : (m : ℝ) + 2 * Real.logb 2 (((2 : ℝ)⁻¹ ^ ℓ)⁻¹) ≤ (k : ℝ) := by
      rw [inv_pow, inv_inv, Real.logb_two_pow]
      exact_mod_cast hm
    have hmid := (Cslib.AffineDisperser.Li.isLinearStrongExtractor_toeplitz p.outBitLen m
      (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ℓ) hk_toep).1
    have hlen : guvBlockSeedLen n k m t ℓ = p.seedLen + (m + p.outBitLen - 1) := by
      simp [guvBlockSeedLen, hmulti, p]
    rw [show guvBlockExt n k m t ℓ = fun x y => toeplitzMul (bitsSlice p.seedLen
        (m + p.outBitLen - 1) y) (pvCondenserBitString p x (zeroExtend y)) from
      funext fun x => funext fun y => by simp [guvBlockExt, hmulti, p]]
    exact ((hcond_pv.comp_isStrongExtractor hmid).comp_equiv id Function.injective_id
      (seedSplitEquiv hlen) (Equiv.refl _)).mono le_rfl (by linarith)
/-! ### Recursive optimal-seed GUV09 strong extractor (Vadhan 2012, Theorem 6.36) -/
/-- Base seed length `d` shared across all recursion levels of `guvRecExtAux`. -/
@[expose] def guvBaseSeedLen (n ℓ₀ : ℕ) : ℕ := 9 * guvBlockSeedSlack n 18 ℓ₀ + 64
/-- Error precision bits `ℓ₀ = ℓ + 2 * ⌈log₂ n⌉ + 3` used inside the recursion. -/
@[expose] def guvBaseErrBits (n ℓ : ℕ) : ℕ := ℓ + 2 * Nat.clog 2 n + 3
/-- Seed length of the GUV09 strong extractor for input length `n` and error `2 ^ (-ℓ)`. -/
@[expose] def guvSeedLen (n ℓ : ℕ) : ℕ := guvBaseSeedLen n (guvBaseErrBits n ℓ)
/-- Recursion level `i(k)`: smallest `i` such that `k ≤ 2 ^ i * (16 * d)`. -/
@[expose] def guvLevel (d k : ℕ) : ℕ :=
  if k ≤ 16 * d then 0 else Nat.clog 2 ((k + 16 * d - 1) / (16 * d))
/-- Named parameter bundle for the GUV09 strong seeded extractor ([Vadhan2012], Thm. 6.36). -/
structure GUVParams where
  /-- Input bit-length `n`. -/
  inLen : ℕ
  /-- Target min-entropy threshold `k`. -/
  minEnt : ℕ
  /-- Error precision bits `ℓ` (statistical error `2 ^ (-ℓ)`). -/
  errBits : ℕ
  deriving DecidableEq
namespace GUVParams
/-- Output bit-length `⌈k / 2⌉ = (k + 1) / 2 ≥ k / 2`. -/
@[expose] def outLen (p : GUVParams) : ℕ := (p.minEnt + 1) / 2
/-- Internal base error precision bits `ℓ₀`. -/
@[expose] def baseErrBits (p : GUVParams) : ℕ := guvBaseErrBits p.inLen p.errBits
/-- Seed length `d = O(log(n / ε))` in bits. -/
@[expose] def seedLen (p : GUVParams) : ℕ := guvSeedLen p.inLen p.errBits
/-- Recursion level `i(k) ≤ ⌈log₂ k⌉`. -/
@[expose] def level (p : GUVParams) : ℕ := guvLevel p.seedLen p.minEnt
/-- Target statistical-distance error `2 ^ (-errBits)`. -/
@[expose] noncomputable def err (p : GUVParams) : ℝ := (2 : ℝ)⁻¹ ^ p.errBits
@[simp, scoped grind =] theorem outLen_eq (p : GUVParams) : p.outLen = (p.minEnt + 1) / 2 := rfl
@[scoped grind =] theorem baseErrBits_eq (p : GUVParams) :
    p.baseErrBits = p.errBits + 2 * Nat.clog 2 p.inLen + 3 := rfl
@[scoped grind =] theorem seedLen_eq (p : GUVParams) : p.seedLen = guvSeedLen p.inLen p.errBits :=
  rfl
@[scoped grind =] theorem level_eq (p : GUVParams) : p.level = guvLevel p.seedLen p.minEnt := rfl
@[simp, scoped grind =] theorem err_eq (p : GUVParams) : p.err = (2 : ℝ)⁻¹ ^ p.errBits := rfl
/-- Output length satisfies `minEnt ≤ 2 * outLen` (i.e. `k / 2 ≤ m`). -/
theorem minEnt_le_two_mul_outLen (p : GUVParams) : p.minEnt ≤ 2 * p.outLen := by
  simp only [outLen]
  omega
scoped grind_pattern minEnt_le_two_mul_outLen => p.outLen
end GUVParams
/-- `guvBaseSeedLen n ℓ₀` is always at least `64`. -/
theorem le_guvBaseSeedLen (n ℓ₀ : ℕ) : 64 ≤ guvBaseSeedLen n ℓ₀ := Nat.le_add_left 64 _
scoped grind_pattern le_guvBaseSeedLen => guvBaseSeedLen n ℓ₀
/-- `guvLevel d k = 0` whenever `k ≤ 16 * d`. -/
@[simp, scoped grind =] theorem guvLevel_of_le {d k : ℕ} (hk : k ≤ 16 * d) : guvLevel d k = 0 := by
  simp [guvLevel, hk]
private theorem le_two_pow_guvLevel {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    k ≤ 2 ^ guvLevel d k * (16 * d) := by
  unfold guvLevel
  split_ifs with hle
  · simpa using hle
  · exact (ceilDiv_bounds k (by omega)).1.trans ((mul_comm _ _).trans_le
      (Nat.mul_le_mul_right (16 * d) (Nat.le_pow_clog one_lt_two _)))
private theorem guvLevel_lt_of_two_mul_le {d k k' : ℕ} (hd : 1 ≤ d) (hk : 16 * d < k)
    (hk' : 2 * k' ≤ k) : guvLevel d k' < guvLevel d k := by
  have hi_pos : 1 ≤ guvLevel d k := by
    rw [guvLevel, ite_eq_right (not_le.mpr hk)]
    exact Nat.clog_pos one_lt_two ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  by_cases hk'0 : k' ≤ 16 * d
  · rw [guvLevel_of_le hk'0]
    omega
  · have hle_k := le_two_pow_guvLevel hd k
    have hpow : 2 ^ guvLevel d k = 2 * 2 ^ (guvLevel d k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hi_pos, pow_succ']
    have hk'_le : k' ≤ 16 * d * 2 ^ (guvLevel d k - 1) := by nlinarith
    have hle' : guvLevel d k' ≤ guvLevel d k - 1 := by
      rw [guvLevel, ite_eq_right hk'0]
      exact Nat.clog_le_of_le_pow (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by
        rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one]
        omega)))
    omega
private theorem guvLevel_le_clog {d k n : ℕ} (hk : k ≤ n) : guvLevel d k ≤ Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [guvLevel]
  · unfold guvLevel
    split_ifs with hle
    · exact Nat.zero_le _
    · refine Nat.clog_mono_right 2 ?_
      have hdiv := (ceilDiv_bounds k (show 0 < 16 * d by omega)).2
      have h16 := Nat.mul_le_mul_right ((k + 16 * d - 1) / (16 * d)) (show 16 ≤ 16 * d by omega)
      omega
/-- Work-tree upper bound `2 ^ guvLevel d k ≤ max 1 k` (so `4 ^ guvLevel d k ≤ (max 1 k) ^ 2`). -/
theorem two_pow_guvLevel_le (d k : ℕ) : 2 ^ guvLevel d k ≤ max 1 k := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [guvLevel]
  · unfold guvLevel
    split_ifs with hle
    · simp
    · have hq_gt : 1 < (k + 16 * d - 1) / (16 * d) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdiv := (ceilDiv_bounds k (show 0 < 16 * d by omega)).2
      have h16 := Nat.mul_le_mul_right ((k + 16 * d - 1) / (16 * d)) (show 16 ≤ 16 * d by omega)
      exact (Nat.pow_clog_le_mul one_lt_two (by omega)).trans
        ((show 2 * ((k + 16 * d - 1) / (16 * d)) ≤ k by omega).trans (le_max_right 1 k))
scoped grind_pattern two_pow_guvLevel_le => guvLevel d k
/-- Logarithmic seed-length upper bound for `guvSeedLen n ℓ` in `ℕ`. -/
theorem guvSeedLen_le (n ℓ : ℕ) :
    guvSeedLen n ℓ ≤ 3207600 * (4 * Nat.clog 2 n + ℓ + 12) + 64 := by
  unfold guvSeedLen guvBaseSeedLen guvBlockSeedSlack guvBaseErrBits
  nlinarith [pvLogTerm_le n (ℓ + 2 * Nat.clog 2 n + 3 + 2)]
/-- Half-block length `L = ⌈n_c / 2⌉` of the `α = 1/8` PV condenser output in `guvStepExtBits`. -/
abbrev guvHalfLen (n k ℓ₀ : ℕ) : ℕ := ((pvParamsNat 8 n k ℓ₀).outBitLen + 1) / 2
/-- Sub-problem min-entropy `k' = k - L - ℓ₀` passed to the recursive extractor. -/
abbrev guvSubK (n k ℓ₀ : ℕ) : ℕ := k - guvHalfLen n k ℓ₀ - ℓ₀
/-- Output length `⌈k' / 2⌉` of one block-source step at min-entropy `k`. -/
abbrev guvStepOutLen (n k ℓ₀ : ℕ) : ℕ := (guvSubK n k ℓ₀ + 1) / 2
/-- Seed length of one block-source step (independent of `k`). -/
@[expose] def guvStepSeedLen (n d ℓ₀ : ℕ) : ℕ :=
  (pvParamsNat 8 n 0 ℓ₀).seedLen + guvBlockSeedLen n (2 * d) d 16 ℓ₀
private noncomputable def guvStepExt (n d ℓ₀ k : ℕ)
    (subExt : (k' : ℕ) → BitString n → BitString d → BitString ((k' + 1) / 2))
    (x : BitString n) (y : BitString (guvStepSeedLen n d ℓ₀)) : BitString (guvStepOutLen n k ℓ₀) :=
  let p := pvParamsNat 8 n k ℓ₀
  let L := guvHalfLen n k ℓ₀
  let z := pvCondenserBitString p x (zeroExtend y)
  subExt (guvSubK n k ℓ₀) (zeroExtend (d' := n) (zeroExtend (d' := L) z))
    (guvBlockExt n (2 * d) d 16 ℓ₀ (zeroExtend (d' := n) (bitsSlice L L z))
      (bitsSlice p.seedLen _ y))
/-- Executable bit-list version of one block-source amplification step. -/
@[expose] def guvStepExtBits (n d ℓ₀ k : ℕ) (subExtBits : ℕ → List Bool → List Bool → List Bool)
    (xBits yBits : List Bool) : List Bool :=
  let p := pvParamsNat 8 n k ℓ₀
  let L := guvHalfLen n k ℓ₀
  let zBits := pvCondenserBits p xBits (listRow p.seedLen 0 yBits)
  let sBits := guvBlockExtBits n (2 * d) d 16 ℓ₀ (listRow n 0 (listRow L 0 (zBits.drop L)))
    (listRow (guvBlockSeedLen n (2 * d) d 16 ℓ₀) 0 (yBits.drop p.seedLen))
  subExtBits (guvSubK n k ℓ₀) (listRow n 0 (listRow L 0 zBits)) sBits
/-- `j`-th min-entropy threshold in the 4x strong output amplification step. -/
@[expose] def guvStageK (n ℓ₀ k j : ℕ) : ℕ := (fun k' => k' - guvStepOutLen n k' ℓ₀ - ℓ₀)^[j] k
private noncomputable def guvFourStageExt (n d ℓ₀ k : ℕ)
    (subExt : (k' : ℕ) → BitString n → BitString d → BitString ((k' + 1) / 2))
    (x : BitString n) (y : BitString d) : BitString ((k + 1) / 2) :=
  let ds := guvStepSeedLen n d ℓ₀
  let w (j : ℕ) := guvStepExt n d ℓ₀ (guvStageK n ℓ₀ k j) subExt x (bitsSlice (j * ds) ds y)
  zeroExtend (d' := (k + 1) / 2) (Fin.append (Fin.append (Fin.append (w 0) (w 1)) (w 2)) (w 3))
/-- Executable bit-list version of 4x strong output-length amplification. -/
@[expose] def guvFourStageExtBits (n d ℓ₀ k : ℕ)
    (subExtBits : ℕ → List Bool → List Bool → List Bool) (xBits yBits : List Bool) : List Bool :=
  let ds := guvStepSeedLen n d ℓ₀
  let w (j : ℕ) := guvStepExtBits n d ℓ₀ (guvStageK n ℓ₀ k j) subExtBits xBits
    (listRow ds 0 (yBits.drop (j * ds)))
  listRow ((k + 1) / 2) 0 (((w 0 ++ w 1) ++ w 2) ++ w 3)
private noncomputable def guvBaseExt (n d ℓ k : ℕ) (x : BitString n) (y : BitString d) :
    BitString ((k + 1) / 2) := guvBlockExt n k ((k + 1) / 2) 18 ℓ x (zeroExtend y)
/-- Executable bit-list version of the base-case extractor (`k ≤ 16 * d`). -/
@[expose] def guvBaseExtBits (n d ℓ k : ℕ) (xBits yBits : List Bool) : List Bool :=
  guvBlockExtBits n k ((k + 1) / 2) 18 ℓ xBits
    (listRow (guvBlockSeedLen n k ((k + 1) / 2) 18 ℓ) 0 (listRow d 0 yBits))
private noncomputable def guvRecExtAux (n d ℓ₀ : ℕ) :
    (fuel k : ℕ) → BitString n → BitString d → BitString ((k + 1) / 2)
  | 0, k, x, y => guvBaseExt n d ℓ₀ k x y
  | fuel + 1, k, x, y =>
      if k ≤ 16 * d then guvBaseExt n d ℓ₀ k x y
      else guvFourStageExt n d ℓ₀ k (guvRecExtAux n d ℓ₀ fuel) x y
/-- Executable fuel-indexed bit-list evaluator for the GUV09 recursion. -/
@[expose] def guvRecExtBitsAux (n d ℓ₀ : ℕ) : (fuel k : ℕ) → List Bool → List Bool → List Bool
  | 0, k, xBits, yBits => guvBaseExtBits n d ℓ₀ k xBits yBits
  | fuel + 1, k, xBits, yBits =>
      if k ≤ 16 * d then guvBaseExtBits n d ℓ₀ k xBits yBits
      else guvFourStageExtBits n d ℓ₀ k (guvRecExtBitsAux n d ℓ₀ fuel) xBits yBits
/-- `guvRecExtBitsAux` always returns a list of length `(k + 1) / 2`. -/
@[simp, scoped grind =] theorem length_guvRecExtBitsAux (n d ℓ₀ fuel k : ℕ) (x y : List Bool) :
    (guvRecExtBitsAux n d ℓ₀ fuel k x y).length = (k + 1) / 2 := by
  cases fuel with
  | zero => simp [guvRecExtBitsAux, guvBaseExtBits]
  | succ fuel =>
    unfold guvRecExtBitsAux
    split_ifs <;> simp [guvBaseExtBits, guvFourStageExtBits]
/-- **Explicit GUV09 strong seeded extractor** ([GuruswamiUmansVadhan2009], Thm. 1.5;
[Vadhan2012], Thm. 6.36): uses the `t = 18` building block when `k ≤ 16 * d`, and 4-stage
recursion over `p.level` otherwise. -/
noncomputable def guvExt (p : GUVParams) (x : BitString p.inLen) (y : BitString p.seedLen) :
    BitString p.outLen :=
  if p.minEnt ≤ 16 * p.seedLen then guvBaseExt p.inLen p.seedLen p.errBits p.minEnt x y
  else guvRecExtAux p.inLen p.seedLen p.baseErrBits p.level p.minEnt x y
/-- Executable bit-list evaluator matching `guvExt` bit-for-bit. -/
@[expose] def guvExtBits (p : GUVParams) (xBits yBits : List Bool) : List Bool :=
  if p.minEnt ≤ 16 * p.seedLen then guvBaseExtBits p.inLen p.seedLen p.errBits p.minEnt xBits yBits
  else guvRecExtBitsAux p.inLen p.seedLen p.baseErrBits (guvLevel p.seedLen (min p.minEnt p.inLen))
    p.minEnt xBits yBits
/-- `guvExtBits p xBits yBits` always has length `p.outLen`. -/
@[simp, scoped grind =] theorem length_guvExtBits (p : GUVParams) (xBits yBits : List Bool) :
    (guvExtBits p xBits yBits).length = p.outLen := by
  unfold guvExtBits
  split_ifs <;> simp [guvBaseExtBits, GUVParams.outLen]
/-! ### Abstract-`d` parameter bounds and soundness of `guvRecExtAux` and `guvExt` -/
private structure GUVSeedBudget (n d ℓ₀ : ℕ) : Prop where
  d_ge : 64 ≤ d
  ℓ_bound : 1000 * ℓ₀ + 64 ≤ d
  pv_bound : 8 * (pvParamsNat 8 n 0 ℓ₀).seedLen + 16 * ℓ₀ + 8 ≤ d
  step_seed : 4 * guvStepSeedLen n d ℓ₀ ≤ d
  base_seed : ∀ k, k ≤ 16 * d → guvBlockSeedLen n k ((k + 1) / 2) 18 ℓ₀ ≤ d
private theorem guvBaseSeedLen_budget (n ℓ₀ : ℕ) :
    GUVSeedBudget n (guvBaseSeedLen n ℓ₀) ℓ₀ := by
  let S := pvLogTerm n (ℓ₀ + 2) + 2
  have hℓ : ℓ₀ + 2 ≤ pvLogTerm n (ℓ₀ + 2) := Nat.le_add_left _ _
  have hslack (t : ℕ) : guvBlockSeedSlack n t ℓ₀ = 1100 * t ^ 2 * S := rfl
  have hd : guvBaseSeedLen n ℓ₀ = 3207600 * S + 64 := by
    rw [guvBaseSeedLen, hslack]
    ring
  have hdpv : (pvParamsNat 8 n 0 ℓ₀).seedLen ≤ 27 * S :=
    (pvParamsNat_seedLen_le 8 n 0 ℓ₀).trans (by
      have := Nat.add_le_add_left (show ℓ₀ ≤ ℓ₀ + 2 by omega) (Nat.clog 2 ((2 * n + 8) * (n + 1)))
      dsimp only [S, pvLogTerm] at this ⊢
      nlinarith)
  have hblk16 := guvBlockSeedLen_le (n := n) (k := 2 * guvBaseSeedLen n ℓ₀)
    (m := guvBaseSeedLen n ℓ₀) (t := 16) (ℓ := ℓ₀) (by omega) (by decide)
  rw [hslack] at hblk16
  refine ⟨by omega, by omega, by omega, ?_, fun k hk16 => ?_⟩
  · unfold guvStepSeedLen
    omega
  · have hblk18 := guvBlockSeedLen_le (n := n) (k := k) (m := (k + 1) / 2) (t := 18) (ℓ := ℓ₀)
      (by omega) (by decide)
    rw [hslack] at hblk18
    omega
private theorem guvSubK_bounds {n d ℓ₀ k : ℕ} (hb : GUVSeedBudget n d ℓ₀) (hk : k ≤ n)
    (h2d : 2 * d ≤ n) :
    guvHalfLen n k ℓ₀ ≤ n ∧ 2 * guvSubK n k ℓ₀ ≤ k ∧
      7 * k ≤ 16 * guvSubK n k ℓ₀ + d ∧ 4 * guvStepOutLen n k ℓ₀ ≤ k + 3 := by
  have hseed : (pvParamsNat 8 n k ℓ₀).seedLen = (pvParamsNat 8 n 0 ℓ₀).seedLen := rfl
  have hout := pvParamsNat_outBitLen_le 8 n k ℓ₀
  have hge := le_pvParamsNat_outBitLen (invAlpha := 8) (by decide) n k ℓ₀
  have hdpv := hb.pv_bound
  dsimp only [guvHalfLen, guvSubK, guvStepOutLen]
  exact ⟨by omega, by omega, by omega, by omega⟩
private theorem guvStageK_bounds {n d ℓ₀ k : ℕ} (hb : GUVSeedBudget n d ℓ₀) (hk : k ≤ n)
    (hk16 : 16 * d < k) :
    (∀ j < 4, 5 * d ≤ guvStageK n ℓ₀ k j ∧ guvStageK n ℓ₀ k j ≤ k ∧
      2 * d ≤ guvSubK n (guvStageK n ℓ₀ k j) ℓ₀ ∧
      guvStepOutLen n (guvStageK n ℓ₀ k j) ℓ₀ + ℓ₀ ≤ guvStageK n ℓ₀ k j) ∧
    (k + 1) / 2 ≤ guvStepOutLen n (guvStageK n ℓ₀ k 0) ℓ₀ +
      guvStepOutLen n (guvStageK n ℓ₀ k 1) ℓ₀ + guvStepOutLen n (guvStageK n ℓ₀ k 2) ℓ₀ +
      guvStepOutLen n (guvStageK n ℓ₀ k 3) ℓ₀ := by
  have hℓ := hb.ℓ_bound
  have hd := hb.d_ge
  have hstep (k' : ℕ) (hk'le : k' ≤ n) (hk'5 : 5 * d ≤ k') :
      2 * d ≤ guvSubK n k' ℓ₀ ∧ k' ≤ 6 * guvStepOutLen n k' ℓ₀ ∧
      4 * guvStepOutLen n k' ℓ₀ ≤ k' + 3 ∧ guvStepOutLen n k' ℓ₀ + ℓ₀ ≤ k' := by
    obtain ⟨_, _, h16, h4⟩ := guvSubK_bounds hb hk'le (by omega)
    dsimp only [guvStepOutLen] at h4 ⊢
    exact ⟨by omega, by omega, h4, by omega⟩
  let k₀ := guvStageK n ℓ₀ k 0
  let k₁ := guvStageK n ℓ₀ k 1
  let k₂ := guvStageK n ℓ₀ k 2
  let k₃ := guvStageK n ℓ₀ k 3
  have hk₀ : k₀ = k := rfl
  have hk₁ : k₁ = k₀ - guvStepOutLen n k₀ ℓ₀ - ℓ₀ := rfl
  have hk₂ : k₂ = k₁ - guvStepOutLen n k₁ ℓ₀ - ℓ₀ := rfl
  have hk₃ : k₃ = k₂ - guvStepOutLen n k₂ ℓ₀ - ℓ₀ := rfl
  have h0 := hstep k₀ (by omega) (by omega)
  have h1 := hstep k₁ (by omega) (by omega)
  have h2 := hstep k₂ (by omega) (by omega)
  have h3 := hstep k₃ (by omega) (by omega)
  refine ⟨fun j hj => ?_, ?_⟩
  · interval_cases j
    · exact ⟨by omega, by omega, h0.1, h0.2.2.2⟩
    · exact ⟨by omega, by omega, h1.1, h1.2.2.2⟩
    · exact ⟨by omega, by omega, h2.1, h2.2.2.2⟩
    · exact ⟨by omega, by omega, h3.1, h3.2.2.2⟩
  · change (k + 1) / 2 ≤ guvStepOutLen n k₀ ℓ₀ + guvStepOutLen n k₁ ℓ₀ +
      guvStepOutLen n k₂ ℓ₀ + guvStepOutLen n k₃ ℓ₀
    have hr0 : 6 * (k₀ - guvStepOutLen n k₀ ℓ₀) ≤ 5 * k := by omega
    have hr1 : 36 * (k₁ - guvStepOutLen n k₁ ℓ₀) ≤ 25 * k := by omega
    have hr2 : 216 * (k₂ - guvStepOutLen n k₂ ℓ₀) ≤ 125 * k := by omega
    have hr3 : 1296 * (k₃ - guvStepOutLen n k₃ ℓ₀) ≤ 625 * k := by omega
    omega
private def prodUnitEquiv (α : Type*) : α × Unit ≃ α :=
  ⟨Prod.fst, fun a => (a, ()), fun ⟨_, ()⟩ => rfl, fun _ => rfl⟩
private theorem isStrongExtractor_twoBlockSplit {n d d₂ ℓ₀ k n_c L : ℕ} {εSub : ℝ}
    (hd : 1 ≤ d) (hL_le_n : L ≤ n) (hk_2L : k ≤ 2 * L) (hL_ge : n_c ≤ 2 * L)
    (hsub_ge : 2 * d ≤ k - L - ℓ₀)
    {ext₁ : BitString n → BitString d → BitString ((k - L - ℓ₀ + 1) / 2)}
    {ext₂ : BitString n → BitString d₂ → BitString d}
    (hext₁ : IsStrongExtractor ext₁ ((k - L - ℓ₀ : ℕ) : ℝ) εSub)
    (hext₂ : IsStrongExtractor ext₂ (2 * d) ((2 : ℝ)⁻¹ ^ ℓ₀)) :
    IsStrongExtractor
      (fun (z : BitString n_c) s =>
        ext₁ (zeroExtend (zeroExtend (d' := L) z)) (ext₂ (zeroExtend (bitsSlice L L z)) s))
      k (εSub + 2 * (2 : ℝ)⁻¹ ^ ℓ₀) := by
  let splitHalf : BitString n_c → BitString L × BitString L := fun z =>
    (zeroExtend z, bitsSlice L L z)
  have hhalf_inj : Function.Injective splitHalf := fun a b h => funext fun i => by
    by_cases hi : i.val < L
    · simpa [splitHalf, zeroExtend, hi, i.isLt] using congrFun (congrArg Prod.fst h) ⟨i.val, hi⟩
    · simpa [splitHalf, bitsSlice, show L + (i.val - L) = i.val by omega, i.isLt] using
        congrFun (congrArg Prod.snd h) ⟨i.val - L, by omega⟩
  intro src hsrc
  have hε0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ℓ₀ := by positivity
  have hent : Real.logb 2 (Fintype.card (BitString L)) +
      Real.logb 2 (Fintype.card (BitString L)) - ((2 * L - k : ℕ) : ℝ) ≤
      minEntropy (src.map splitHalf) := by
    have := le_minEntropy_map_of_injOn src hhalf_inj.injOn hsrc
    rw [BitString.logb_card, Nat.cast_sub hk_2L, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨J', hJ'_blk, hJ'_dist, _⟩ := exists_isBlockSource_close (src.map splitHalf) hent
    hε0 (pow_le_one₀ (by positivity) (by norm_num))
  have hk_sub : ((k - L - ℓ₀ : ℕ) : ℝ) ≤ (L : ℝ) - ((2 * L - k : ℕ) : ℝ) - (ℓ₀ : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hk_2L, Nat.cast_mul,
      Nat.cast_ofNat]
    linarith
  let e1 (x₁ : BitString L) (s : BitString d) := ext₁ (zeroExtend x₁) s
  let e2 (x₂ : BitString L) (s : BitString d₂) :=
    (prodUnitEquiv (BitString d)).symm (ext₂ (zeroExtend x₂) s)
  have hext₁' : IsStrongExtractor e1
      (Real.logb 2 (Fintype.card (BitString L)) - ((2 * L - k : ℕ) : ℝ)) εSub :=
    (hext₁.comp_equiv zeroExtend (zeroExtend_injective hL_le_n) (Equiv.refl _) (Equiv.refl _)).mono
      (by
        rw [BitString.logb_card]
        linarith [Nat.cast_nonneg (α := ℝ) ℓ₀]) le_rfl
  have hext₂' : IsStrongExtractor e2
      (Real.logb 2 (Fintype.card (BitString L)) - ((2 * L - k : ℕ) : ℝ) -
        Real.logb 2 (((2 : ℝ)⁻¹ ^ ℓ₀)⁻¹)) ((2 : ℝ)⁻¹ ^ ℓ₀) :=
    (hext₂.comp_equiv zeroExtend (zeroExtend_injective hL_le_n) (Equiv.refl _)
      (prodUnitEquiv (BitString d)).symm).mono (by
        rw [BitString.logb_card, inv_pow, inv_inv, Real.logb_two_pow]
        linarith [show 2 * (d : ℝ) ≤ ((k - L - ℓ₀ : ℕ) : ℝ) by exact_mod_cast hsub_ge]) le_rfl
  let eU := Equiv.prodCongr (Equiv.refl (BitString d₂))
    (prodUnitEquiv (BitString ((k - L - ℓ₀ + 1) / 2)))
  let ker : BitString L × BitString L →
      PMF (BitString d₂ × BitString ((k - L - ℓ₀ + 1) / 2) × Unit) := fun x =>
    (PMF.uniformOfFintype (BitString d₂)).map fun s => (s, e1 x.1 (e2 x.2 s).1, (e2 x.2 s).2)
  have hlaw : (src.bind fun z => (PMF.uniformOfFintype (BitString d₂)).map fun s =>
      (s, ext₁ (zeroExtend (d' := n) (zeroExtend (d' := L) z))
        (ext₂ (zeroExtend (bitsSlice L L z)) s))) = ((src.map splitHalf).bind ker).map eU := by
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, eU, ker]
    rfl
  rw [hlaw, ← uniformOfFintype_map_equiv eU, dist_map_of_injective _ _ eU.injective]
  exact ((dist_triangle _ (J'.bind ker) _).trans
    (add_le_add ((dist_bind_le (src.map splitHalf) J' ker).trans hJ'_dist)
      (hJ'_blk.dist_strongExtractor_comp_le hext₁'.isExtractor hext₂'))).trans_eq (by ring)
private theorem isStrongExtractor_guvStepExt {n d ℓ₀ k : ℕ} {εSub : ℝ}
    (hb : GUVSeedBudget n d ℓ₀) (hk : k ≤ n) (h2d : 2 * d ≤ n)
    (hsub_ge : 2 * d ≤ guvSubK n k ℓ₀)
    {subExt : (k' : ℕ) → BitString n → BitString d → BitString ((k' + 1) / 2)}
    (hsub : IsStrongExtractor (subExt (guvSubK n k ℓ₀)) (guvSubK n k ℓ₀) εSub) :
    IsStrongExtractor (guvStepExt n d ℓ₀ k subExt) k (εSub + 3 * (2 : ℝ)⁻¹ ^ ℓ₀) := by
  let p := pvParamsNat 8 n k ℓ₀
  obtain ⟨hL_le_n, _, _, _⟩ := guvSubK_bounds hb hk h2d
  have hcond_pv :=
    (pvParamsNat_isStrongLosslessCondenser (invAlpha := 8) (by decide) hk ℓ₀).2.2.2 k le_rfl
  have hℓb := hb.ℓ_bound
  have hext₂ := isStrongExtractor_guvBlockExt (n := n) (k := 2 * d) (m := d) (t := 16) (ℓ := ℓ₀)
    h2d (by decide) (by omega)
  have hL_ge : p.outBitLen ≤ 2 * guvHalfLen n k ℓ₀ := by
    dsimp only [guvHalfLen, p]
    omega
  have hmid := isStrongExtractor_twoBlockSplit (k := k) (L := guvHalfLen n k ℓ₀)
    ((show 1 ≤ 64 by decide).trans hb.d_ge) hL_le_n
    ((le_pvParamsNat_outBitLen (by decide) n k ℓ₀).trans hL_ge) hL_ge hsub_ge hsub
    (by simpa using hext₂)
  refine ((hcond_pv.comp_isStrongExtractor hmid).comp_equiv id Function.injective_id
    (seedSplitEquiv (show guvStepSeedLen n d ℓ₀ = p.seedLen + guvBlockSeedLen n (2 * d) d 16 ℓ₀
      from rfl)) (Equiv.refl _)).mono le_rfl ?_
  push_cast
  linarith
private def seedFourEquiv (ds : ℕ) :
    BitString (4 * ds) ≃ BitString ds × BitString ds × BitString ds × BitString ds :=
  (seedSplitEquiv (a := ds) (b := 3 * ds) (by omega)).trans
    (Equiv.prodCongr (Equiv.refl _) ((seedSplitEquiv (a := ds) (b := 2 * ds) (by omega)).trans
      (Equiv.prodCongr (Equiv.refl _) (seedSplitEquiv (a := ds) (b := ds) (by omega)))))
private theorem seedFourEquiv_zeroExtend {ds d : ℕ} (h4 : 4 * ds ≤ d) (y : BitString d) :
    seedFourEquiv ds (zeroExtend y) =
      (bitsSlice (0 * ds) ds y, bitsSlice (1 * ds) ds y,
        bitsSlice (2 * ds) ds y, bitsSlice (3 * ds) ds y) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
  · funext b
    simp only [seedFourEquiv, seedSplitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.coe_fn_mk, Equiv.refl_apply, Prod.map_apply, bitsSlice, zeroExtend]
    split_ifs <;> try omega
    exact congrArg y (Fin.ext (by
      dsimp only
      omega))
private def appendFourEquiv (a b c d : ℕ) :
    BitString a × BitString b × BitString c × BitString d ≃ BitString (((a + b) + c) + d) where
  toFun p := Fin.append (Fin.append (Fin.append p.1 p.2.1) p.2.2.1) p.2.2.2
  invFun v := (fstBits (fstBits (fstBits v)), sndBits (fstBits (fstBits v)),
    sndBits (fstBits v), sndBits v)
  left_inv := fun ⟨_, _, _, _⟩ => by simp
  right_inv _ := by simp
private theorem isStrongExtractor_fourStage {n d ℓ₀ k : ℕ} {εSub : ℝ}
    (hb : GUVSeedBudget n d ℓ₀) (hk : k ≤ n) (hk16 : 16 * d < k)
    {subExt : (k' : ℕ) → BitString n → BitString d → BitString ((k' + 1) / 2)}
    (hsub : ∀ j < 4, IsStrongExtractor (subExt (guvSubK n (guvStageK n ℓ₀ k j) ℓ₀))
      (guvSubK n (guvStageK n ℓ₀ k j) ℓ₀) εSub) :
    IsStrongExtractor (guvFourStageExt n d ℓ₀ k subExt) k (4 * εSub + 15 * (2 : ℝ)⁻¹ ^ ℓ₀) := by
  obtain ⟨hstages, hsum_out⟩ := guvStageK_bounds hb hk hk16
  have hs (j : ℕ) (hj : j < 4) := isStrongExtractor_guvStepExt hb
    ((hstages j hj).2.1.trans hk) (by omega) (hstages j hj).2.2.1 (hsub j hj)
  have hε0 : (0 : ℝ) < (2 : ℝ)⁻¹ ^ ℓ₀ := by positivity
  have hε1 : (2 : ℝ)⁻¹ ^ ℓ₀ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hchain (j : ℕ) (hj : j < 3) :
      (guvStageK n ℓ₀ k (j + 1) : ℝ) ≤ (guvStageK n ℓ₀ k j : ℝ) -
        Real.logb 2 (Fintype.card (BitString (guvStepOutLen n (guvStageK n ℓ₀ k j) ℓ₀))) -
        Real.logb 2 (((2 : ℝ)⁻¹ ^ ℓ₀)⁻¹) := by
    have hle := (hstages j (by omega)).2.2.2
    rw [BitString.logb_card, inv_pow, inv_inv, Real.logb_two_pow, guvStageK,
      Function.iterate_succ_apply', ← guvStageK, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have h0123 := isStrongExtractor_prod_of_chainRule hε0 hε1 (hs 0 (by omega))
    ((isStrongExtractor_prod_of_chainRule hε0 hε1 (hs 1 (by omega))
      ((isStrongExtractor_prod_of_chainRule hε0 hε1 (hs 2 (by omega))
        ((hs 3 (by omega)).mono (hchain 2 (by omega)) le_rfl)).mono
          (hchain 1 (by omega)) le_rfl)).mono (hchain 0 (by omega)) le_rfl)
  have hpad : IsStrongExtractor _ (k : ℝ) (4 * εSub + 15 * (2 : ℝ)⁻¹ ^ ℓ₀) :=
    (((h0123.comp_equiv id Function.injective_id (seedFourEquiv (guvStepSeedLen n d ℓ₀))
      (appendFourEquiv _ _ _ _)).comp_outPrefix hsum_out).comp_seedPrefix hb.step_seed).mono
        le_rfl (by linarith)
  convert hpad using 1
  funext x y
  rw [seedFourEquiv_zeroExtend hb.step_seed y]
  rfl
private theorem isStrongExtractor_guvRecExtAux {n ℓ₀ : ℕ} :
    ∀ (fuel k : ℕ), 2 * guvBaseSeedLen n ℓ₀ ≤ k → k ≤ n →
      guvLevel (guvBaseSeedLen n ℓ₀) k ≤ fuel →
      IsStrongExtractor (guvRecExtAux n (guvBaseSeedLen n ℓ₀) ℓ₀ fuel k) k
        (((6 * 4 ^ fuel - 5 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ ℓ₀) := by
  have hb := guvBaseSeedLen_budget n ℓ₀
  generalize guvBaseSeedLen n ℓ₀ = d at hb ⊢
  have hd_pos : 1 ≤ d := (show 1 ≤ 64 by decide).trans hb.d_ge
  have hℓb := hb.ℓ_bound
  have hbase (k : ℕ) (hk2 : 2 * d ≤ k) (hkn : k ≤ n) (hk16 : k ≤ 16 * d) :
      IsStrongExtractor (guvBaseExt n d ℓ₀ k) k ((2 : ℝ)⁻¹ ^ ℓ₀) :=
    (isStrongExtractor_guvBlockExt (m := (k + 1) / 2) (t := 18) hkn (by decide)
      (by omega)).comp_seedPrefix (hb.base_seed k hk16)
  intro fuel
  induction fuel with
  | zero =>
    intro k hk2 hkn hlev
    simpa [guvRecExtAux] using hbase k hk2 hkn
      (by simpa [Nat.le_zero.mp hlev] using le_two_pow_guvLevel hd_pos k)
  | succ fuel ih =>
    intro k hk2 hkn hlev
    by_cases hk16 : k ≤ 16 * d
    · rw [show guvRecExtAux n d ℓ₀ (fuel + 1) k = guvBaseExt n d ℓ₀ k from
        funext fun x => funext fun y => by simp [guvRecExtAux, hk16]]
      have := Nat.one_le_pow (fuel + 1) 4 (by decide)
      have h1 : (1 : ℝ) ≤ ((6 * 4 ^ (fuel + 1) - 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ _)
      exact (hbase k hk2 hkn hk16).mono le_rfl (by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) ℓ₀])
    · rw [show guvRecExtAux n d ℓ₀ (fuel + 1) k =
          guvFourStageExt n d ℓ₀ k (guvRecExtAux n d ℓ₀ fuel) from
        funext fun x => funext fun y => by simp [guvRecExtAux, hk16]]
      push Not at hk16
      obtain ⟨hstages, _⟩ := guvStageK_bounds hb hkn hk16
      have hsub (j : ℕ) (hj : j < 4) := by
        obtain ⟨_, hkj_le, hsub_2d, _⟩ := hstages j hj
        obtain ⟨_, h2sub, _, _⟩ := guvSubK_bounds hb (hkj_le.trans hkn) (hk2.trans hkn)
        have := guvLevel_lt_of_two_mul_le hd_pos hk16 (h2sub.trans hkj_le)
        exact ih _ hsub_2d (by omega) (by omega)
      refine (isStrongExtractor_fourStage hb hkn hk16 hsub).mono le_rfl ?_
      have hrec : 4 * (6 * 4 ^ fuel - 5) + 15 = 6 * 4 ^ (fuel + 1) - 5 := by
        have := Nat.one_le_pow fuel 4 (by decide)
        rw [pow_succ']
        omega
      rw [← hrec]
      push_cast
      linarith
/-- **Main GUV09 strong seeded extractor theorem** ([Vadhan2012], Theorem 6.36, pp. 195-198;
[GuruswamiUmansVadhan2009], Theorem 1.5): for every `p : GUVParams` with `p.minEnt ≤ p.inLen`
and `4 * p.errBits + 2 ≤ p.minEnt`, `guvExt p` is a strong `(p.minEnt, 2 ^ (-p.errBits))`-extractor
with output `p.outLen ≥ p.minEnt / 2` and seed `p.seedLen = O(log(n / ε))`. -/
theorem isStrongExtractor_guvExt (p : GUVParams) (hk : p.minEnt ≤ p.inLen)
    (hk_lo : 4 * p.errBits + 2 ≤ p.minEnt) :
    IsStrongExtractor (guvExt p) p.minEnt p.err := by
  have hℓ_le : p.errBits ≤ p.baseErrBits := by
    simp only [GUVParams.baseErrBits, guvBaseErrBits]
    omega
  have hds : p.seedLen = guvBaseSeedLen p.inLen p.baseErrBits := rfl
  by_cases hk16 : p.minEnt ≤ 16 * p.seedLen
  · rw [show guvExt p = guvBaseExt p.inLen p.seedLen p.errBits p.minEnt from
      funext fun x => funext fun y => by simp [guvExt, hk16]]
    have h1 := guvBlockSeedLen_le (n := p.inLen) (k := p.minEnt) (m := (p.minEnt + 1) / 2)
      (t := 18) (ℓ := p.errBits) (by omega) (by decide)
    have h2 : guvBlockSeedSlack p.inLen 18 p.errBits ≤
        guvBlockSeedSlack p.inLen 18 p.baseErrBits :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left (by omega) _) 2)
    have hd : p.seedLen = 9 * guvBlockSeedSlack p.inLen 18 p.baseErrBits + 64 := rfl
    exact (isStrongExtractor_guvBlockExt (m := (p.minEnt + 1) / 2) (t := 18) hk (by decide)
      (by omega)).comp_seedPrefix (by omega)
  · rw [show guvExt p = guvRecExtAux p.inLen p.seedLen p.baseErrBits p.level p.minEnt from
      funext fun x => funext fun y => by simp [guvExt, hk16]]
    push Not at hk16
    have hlev : p.level ≤ Nat.clog 2 p.inLen := guvLevel_le_clog hk
    refine (isStrongExtractor_guvRecExtAux (n := p.inLen) (ℓ₀ := p.baseErrBits) p.level
      p.minEnt (by omega) hk le_rfl).mono le_rfl ?_
    have hpow : 6 * 4 ^ p.level - 5 ≤ 2 ^ (2 * Nat.clog 2 p.inLen + 3) :=
      (Nat.sub_le _ 5).trans ((Nat.mul_le_mul_right _ (by decide : 6 ≤ 8)).trans
        ((show 8 * 4 ^ p.level = 2 ^ (2 * p.level + 3) by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_add]
          ring).trans_le (Nat.pow_le_pow_right two_pos (by omega))))
    exact (mul_le_mul_of_nonneg_right
      (show ((6 * 4 ^ p.level - 5 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * Nat.clog 2 p.inLen + 3) by
        exact_mod_cast hpow) (by positivity)).trans_eq (by
      simp only [GUVParams.baseErrBits, guvBaseErrBits, GUVParams.err, add_assoc, pow_add, inv_pow]
      field_simp)
/-! ### Bit-for-bit equality of `guvExtBits` and `guvExt` -/
private theorem guvBaseExtBits_eq (n d ℓ k : ℕ) (x : BitString n) (y : BitString d) :
    guvBaseExtBits n d ℓ k (List.ofFn x) (List.ofFn y) = List.ofFn (guvBaseExt n d ℓ k x y) := by
  unfold guvBaseExtBits guvBaseExt
  rw [listRow_zero_ofFn, zeroExtend_self, listRow_zero_ofFn]
  exact guvBlockExtBits_eq x (zeroExtend y)
private theorem guvRecExtBitsAux_eq (n d ℓ₀ : ℕ) :
    ∀ (fuel k : ℕ) (x : BitString n) (y : BitString d),
      guvRecExtBitsAux n d ℓ₀ fuel k (List.ofFn x) (List.ofFn y) =
        List.ofFn (guvRecExtAux n d ℓ₀ fuel k x y)
  | 0, k, x, y => guvBaseExtBits_eq n d ℓ₀ k x y
  | fuel + 1, k, x, y => by
    unfold guvRecExtBitsAux guvRecExtAux
    split_ifs with hk16
    · exact guvBaseExtBits_eq n d ℓ₀ k x y
    · have hstep_eq (j : ℕ) :
          guvStepExtBits n d ℓ₀ (guvStageK n ℓ₀ k j) (guvRecExtBitsAux n d ℓ₀ fuel) (List.ofFn x)
              (listRow (guvStepSeedLen n d ℓ₀) 0
                ((List.ofFn y).drop (j * guvStepSeedLen n d ℓ₀))) =
            List.ofFn (guvStepExt n d ℓ₀ (guvStageK n ℓ₀ k j) (guvRecExtAux n d ℓ₀ fuel) x
              (bitsSlice (j * guvStepSeedLen n d ℓ₀) (guvStepSeedLen n d ℓ₀) y)) := by
        rw [listRow_drop_ofFn]
        unfold guvStepExtBits guvStepExt
        dsimp only
        rw [pvCondenserBits_ofFn_zeroExtend x _, listRow_zero_ofFn, listRow_zero_ofFn,
          listRow_drop_ofFn, listRow_zero_ofFn, listRow_drop_ofFn, guvBlockExtBits_eq]
        exact guvRecExtBitsAux_eq n d ℓ₀ fuel _ _ _
      unfold guvFourStageExtBits guvFourStageExt
      dsimp only
      rw [hstep_eq 0, hstep_eq 1, hstep_eq 2, hstep_eq 3, ← List.ofFn_fin_append,
        ← List.ofFn_fin_append, ← List.ofFn_fin_append, listRow_zero_ofFn]
/-- **Bit-for-bit equality of `guvExtBits` and `guvExt`** whenever `p.minEnt ≤ p.inLen`. -/
theorem guvExtBits_eq (p : GUVParams) (hk : p.minEnt ≤ p.inLen)
    (x : BitString p.inLen) (y : BitString p.seedLen) :
    guvExtBits p (List.ofFn x) (List.ofFn y) = List.ofFn (guvExt p x y) := by
  by_cases hk16 : p.minEnt ≤ 16 * p.seedLen
  · simp only [guvExtBits, guvExt, hk16, ↓reduceIte]
    exact guvBaseExtBits_eq p.inLen p.seedLen p.errBits p.minEnt x y
  · simp only [guvExtBits, guvExt, hk16, ↓reduceIte, min_eq_left hk]
    exact guvRecExtBitsAux_eq p.inLen p.seedLen p.baseErrBits p.level p.minEnt x y
/-! ### Real-error instantiation, `(1 - α) k` output rate, and Zuckerman averaging sampler -/
/-- Construct `GUVParams` from a real error tolerance `ε : ℝ≥0`. -/
@[expose] noncomputable def guvParamsFor (n k : ℕ) (ε : ℝ≥0) : GUVParams :=
  ⟨n, k, Nat.clog 2 (Nat.ceil (ε : ℝ)⁻¹)⟩
/-- Input bit-length of `guvParamsFor n k ε` is `n`. -/
@[simp, scoped grind =] theorem guvParamsFor_inLen (n k : ℕ) (ε : ℝ≥0) :
    (guvParamsFor n k ε).inLen = n := rfl
/-- Min-entropy threshold of `guvParamsFor n k ε` is `k`. -/
@[simp, scoped grind =] theorem guvParamsFor_minEnt (n k : ℕ) (ε : ℝ≥0) :
    (guvParamsFor n k ε).minEnt = k := rfl
/-- Error precision bits of `guvParamsFor n k ε`. -/
@[simp, scoped grind =] theorem guvParamsFor_errBits (n k : ℕ) (ε : ℝ≥0) :
    (guvParamsFor n k ε).errBits = Nat.clog 2 (Nat.ceil (ε : ℝ)⁻¹) := rfl
private theorem half_pow_clog_ceil_inv_le {ε : ℝ≥0} (hε : 0 < ε) :
    (2 : ℝ)⁻¹ ^ Nat.clog 2 (Nat.ceil (ε : ℝ)⁻¹) ≤ (ε : ℝ) := by
  rw [inv_pow, inv_le_comm₀ (by positivity) (show (0 : ℝ) < (ε : ℝ) from hε)]
  exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two (Nat.ceil (ε : ℝ)⁻¹))
private theorem clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · simp
  · have hlog := Real.logb_lt_logb one_lt_two (by positivity)
      (by exact_mod_cast Nat.pow_pred_clog_lt_self 2 hm1 : (2 : ℝ) ^ (Nat.clog 2 m - 1) < (m : ℝ))
    rw [Real.logb_two_pow, Nat.cast_sub (Nat.clog_pos one_lt_two hm1), Nat.cast_one] at hlog
    linarith
/-- **GUV09 optimal-seed strong extractor for real error `ε`** ([Vadhan2012], Theorem 6.36;
[GuruswamiUmansVadhan2009], Theorem 1.5): for `k ≤ n`, `0 < ε ≤ 1`, and
`4 * log₂(1/ε) + 10 ≤ k`, `guvParamsFor n k ε` gives a strong `(k, ε)`-extractor with output
`m ≥ k / 2` and seed `d ≤ 12830400 * log₂(n / ε) + 57736864`. -/
theorem isStrongExtractor_guvParamsFor {n k : ℕ} (hk : k ≤ n)
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hk_lo : 4 * Real.logb 2 (ε : ℝ)⁻¹ + 10 ≤ (k : ℝ)) :
    let p := guvParamsFor n k ε
    IsStrongExtractor (guvExt p) k (ε : ℝ) ∧ (k : ℝ) / 2 ≤ (p.outLen : ℝ) ∧
      (p.seedLen : ℝ) ≤ 12830400 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) + 57736864 := by
  let p := guvParamsFor n k ε
  have hinv1 : (1 : ℝ) ≤ (ε : ℝ)⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hlog_nn : 0 ≤ Real.logb 2 (ε : ℝ)⁻¹ := Real.logb_nonneg one_lt_two hinv1
  have hn : 1 ≤ n := (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ)) : 1 ≤ k).trans hk
  have hℓ_le : (p.errBits : ℝ) ≤ Real.logb 2 (ε : ℝ)⁻¹ + 2 := by
    have hcpos : (0 : ℝ) < Nat.ceil (ε : ℝ)⁻¹ :=
      (by positivity : (0 : ℝ) < (ε : ℝ)⁻¹).trans_le (Nat.le_ceil _)
    have hc1 : 1 ≤ Nat.ceil (ε : ℝ)⁻¹ := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hcpos.ne')
    have hlog := Real.logb_lt_logb one_lt_two hcpos
      (by linarith [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (ε : ℝ)⁻¹ by positivity)] :
        (Nat.ceil (ε : ℝ)⁻¹ : ℝ) < 2 * (ε : ℝ)⁻¹)
    rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two] at hlog
    change (Nat.clog 2 (Nat.ceil (ε : ℝ)⁻¹) : ℝ) ≤ _
    linarith [clog_two_le_logb_add_one hc1]
  have hk_nat : 4 * p.errBits + 2 ≤ p.minEnt := by
    exact_mod_cast (show (4 * (p.errBits : ℝ) + 2 : ℝ) ≤ (k : ℝ) by linarith)
  have hseed : (p.seedLen : ℝ) ≤ 12830400 * Real.logb 2 ((n : ℝ) / (ε : ℝ)) + 57736864 := by
    have hnat : (p.seedLen : ℝ) ≤ 3207600 * (4 * (Nat.clog 2 n : ℝ) + (p.errBits : ℝ) + 12) + 64 :=
      by exact_mod_cast guvSeedLen_le n p.errBits
    rw [div_eq_mul_inv, Real.logb_mul (by positivity) (by positivity)]
    linarith [clog_two_le_logb_add_one hn]
  exact ⟨(isStrongExtractor_guvExt p hk hk_nat).mono le_rfl (half_pow_clog_ceil_inv_le hε0),
    by linarith [show (k : ℝ) ≤ 2 * (p.outLen : ℝ) by exact_mod_cast p.minEnt_le_two_mul_outLen],
    hseed⟩
/-- Remaining min-entropy after `r` rounds of `guvExt` output amplification. -/
@[expose] def guvRateRemK (ℓ : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | r + 1, k => guvRateRemK ℓ r k - (guvRateRemK ℓ r k + 1) / 2 - ℓ
/-- After `0` rounds, remaining min-entropy is `k`. -/
@[simp, scoped grind =] theorem guvRateRemK_zero (ℓ k : ℕ) : guvRateRemK ℓ 0 k = k := rfl
/-- Remaining min-entropy step equation for `guvRateRemK`. -/
@[simp, scoped grind =] theorem guvRateRemK_succ (ℓ r k : ℕ) :
    guvRateRemK ℓ (r + 1) k = guvRateRemK ℓ r k - (guvRateRemK ℓ r k + 1) / 2 - ℓ := rfl
/-- Total output length of `(r + 1)`-round `guvRateExt`. -/
@[expose] def guvRateOutLen (ℓ : ℕ) : ℕ → ℕ → ℕ
  | 0, k => (k + 1) / 2
  | r + 1, k => guvRateOutLen ℓ r k + (guvRateRemK ℓ (r + 1) k + 1) / 2
/-- After `1` round (`r = 0`), `guvRateExt` outputs `(k + 1) / 2` bits. -/
@[simp, scoped grind =] theorem guvRateOutLen_zero (ℓ k : ℕ) :
    guvRateOutLen ℓ 0 k = (k + 1) / 2 := rfl
/-- Output length step equation for `guvRateOutLen`. -/
@[simp, scoped grind =] theorem guvRateOutLen_succ (ℓ r k : ℕ) :
    guvRateOutLen ℓ (r + 1) k = guvRateOutLen ℓ r k + (guvRateRemK ℓ (r + 1) k + 1) / 2 := rfl
/-- `(r + 1)`-round strong output-rate amplification of `guvExt` ([Vadhan2012], Corollary 6.39). -/
noncomputable def guvRateExt (n ℓ : ℕ) :
    (r k : ℕ) → BitString n → BitString ((r + 1) * guvSeedLen n ℓ) →
      BitString (guvRateOutLen ℓ r k)
  | 0, k, x, y => guvExt ⟨n, k, ℓ⟩ x (zeroExtend y)
  | r + 1, k, x, y =>
      Fin.append (guvRateExt n ℓ r k x (zeroExtend y))
        (guvExt ⟨n, guvRateRemK ℓ (r + 1) k, ℓ⟩ x
          (bitsSlice ((r + 1) * guvSeedLen n ℓ) (guvSeedLen n ℓ) y))
/-- Base (`r = 0`) evaluation equation for `guvRateExt`. -/
theorem guvRateExt_zero (n ℓ k : ℕ) (x : BitString n) (y : BitString (1 * guvSeedLen n ℓ)) :
    guvRateExt n ℓ 0 k x y = guvExt ⟨n, k, ℓ⟩ x (zeroExtend y) := by rfl
/-- Recursive (`r + 1`) evaluation equation for `guvRateExt`. -/
theorem guvRateExt_succ (n ℓ r k : ℕ) (x : BitString n)
    (y : BitString ((r + 2) * guvSeedLen n ℓ)) :
    guvRateExt n ℓ (r + 1) k x y =
      Fin.append (guvRateExt n ℓ r k x (zeroExtend y))
        (guvExt ⟨n, guvRateRemK ℓ (r + 1) k, ℓ⟩ x
          (sndBits (y ∘ Fin.cast (Nat.succ_mul (r + 1) (guvSeedLen n ℓ)).symm))) := by
  refine congrArg (Fin.append (guvRateExt n ℓ r k x (zeroExtend y)))
    (congrArg (guvExt ⟨n, guvRateRemK ℓ (r + 1) k, ℓ⟩ x) (funext fun i => ?_))
  have hlt : (r + 1) * guvSeedLen n ℓ + i.val < (r + 2) * guvSeedLen n ℓ := by
    have hi := i.isLt
    have hmul : (r + 2) * guvSeedLen n ℓ = (r + 1) * guvSeedLen n ℓ + guvSeedLen n ℓ := by ring
    omega
  simp only [bitsSlice, dite_eq_left hlt]
  rfl
private theorem guvRateRemK_bounds (ℓ : ℕ) :
    ∀ R k, guvRateRemK ℓ R k ≤ k ∧ 2 ^ R * guvRateRemK ℓ R k ≤ k ∧
      k ≤ 2 ^ R * guvRateRemK ℓ R k + (2 ^ R - 1) * (2 * ℓ + 2) := by
  intro R
  induction R with
  | zero => exact fun k => by simp [guvRateRemK]
  | succ R ih =>
    intro k
    obtain ⟨hle, hup, hlo⟩ := ih k
    let kr := guvRateRemK ℓ R k
    have hpow : 1 ≤ 2 ^ R := Nat.one_le_pow R 2 two_pos
    refine ⟨Nat.sub_le_of_le_add (by omega), ?_, ?_⟩
    · rw [guvRateRemK, pow_succ, mul_assoc]
      exact (Nat.mul_le_mul_left _ (by omega : 2 * (kr - (kr + 1) / 2 - ℓ) ≤ kr)).trans hup
    · have hsub : 2 ^ (R + 1) - 1 = 2 ^ R + (2 ^ R - 1) := by
        rw [pow_succ]
        omega
      rw [guvRateRemK, hsub, Nat.add_mul, pow_succ, mul_assoc]
      nlinarith [show kr ≤ 2 * (kr - (kr + 1) / 2 - ℓ) + (2 * ℓ + 2) by omega]
private theorem isStrongExtractor_guvRateExt {n ℓ : ℕ} :
    ∀ (r k : ℕ), k ≤ n → 2 ^ (r + 1) * (6 * ℓ + 4) ≤ k →
      IsStrongExtractor (guvRateExt n ℓ r k) k (((2 * (r + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ ℓ) ∧
        guvRateOutLen ℓ r k + guvRateRemK ℓ (r + 1) k + (r + 1) * ℓ = k := by
  intro r
  induction r with
  | zero =>
    intro k hkn hlo
    refine ⟨((isStrongExtractor_guvExt ⟨n, k, ℓ⟩ hkn (show 4 * ℓ + 2 ≤ k by omega)).comp_seedPrefix
      (show guvSeedLen n ℓ ≤ 1 * guvSeedLen n ℓ by omega)).mono le_rfl (by
        simp only [GUVParams.err]
        push_cast
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) ℓ]), by
      simp only [guvRateOutLen, guvRateRemK]
      omega⟩
  | succ r ih =>
    intro k hkn hlo
    obtain ⟨hext_prev, htel_prev⟩ := ih k hkn
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.le_succ _))).trans hlo)
    obtain ⟨hrem_le, _, hrem_lo⟩ := guvRateRemK_bounds ℓ (r + 1) k
    have hrem_ge : 4 * ℓ + 2 ≤ guvRateRemK ℓ (r + 1) k :=
      Nat.le_of_mul_le_mul_left (by
        have hsub := Nat.mul_le_mul_right (2 * ℓ + 2) (Nat.sub_le (2 ^ (r + 1)) 1)
        rw [pow_succ] at hlo
        nlinarith) (Nat.two_pow_pos _)
    have hchain_k : (guvRateRemK ℓ (r + 1) k : ℝ) ≤
        (k : ℝ) - Real.logb 2 (Fintype.card (BitString (guvRateOutLen ℓ r k))) -
          Real.logb 2 (((2 : ℝ)⁻¹ ^ ℓ)⁻¹) := by
      rw [BitString.logb_card, inv_pow, inv_inv, Real.logb_two_pow]
      have hcast : (guvRateOutLen ℓ r k : ℝ) + (guvRateRemK ℓ (r + 1) k : ℝ) +
          ((r + 1 : ℕ) : ℝ) * (ℓ : ℝ) = (k : ℝ) := by exact_mod_cast htel_prev
      nlinarith [show (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos r,
        Nat.cast_nonneg (α := ℝ) ℓ]
    have hprod := isStrongExtractor_prod_of_chainRule (ε₃ := (2 : ℝ)⁻¹ ^ ℓ) (by positivity)
      (pow_le_one₀ (by positivity) (by norm_num)) hext_prev
      ((isStrongExtractor_guvExt ⟨n, guvRateRemK ℓ (r + 1) k, ℓ⟩ (hrem_le.trans hkn)
        hrem_ge).mono hchain_k le_rfl)
    refine ⟨(hprod.comp_equiv id Function.injective_id
        (seedSplitEquiv (show (r + 2) * guvSeedLen n ℓ = (r + 1) * guvSeedLen n ℓ +
          guvSeedLen n ℓ by ring)) (Fin.appendEquiv _ _)).mono le_rfl (by
          change _ + (2 : ℝ)⁻¹ ^ ℓ + (2 : ℝ)⁻¹ ^ ℓ ≤ _
          push_cast
          linarith), ?_⟩
    change guvRateOutLen ℓ r k + (guvRateRemK ℓ (r + 1) k + 1) / 2 +
      (guvRateRemK ℓ (r + 1) k - (guvRateRemK ℓ (r + 1) k + 1) / 2 - ℓ) + (r + 2) * ℓ = k
    have : (r + 2) * ℓ = (r + 1) * ℓ + ℓ := by ring
    omega
/-- **`(1 - α) * k` output-rate strong extractor corollary** ([Vadhan2012], Corollary 6.39, p. 199;
[ChattopadhyayZuckerman2019], Theorem 2.11, p. 669): for every `α > 0`, `k ≤ n`,
`0 < ε`, and `k ≥ 2 ^ R * (R + 6) * (ℓ + 1)` (where `R = max 1 ⌈log₂ ⌈2 / α⌉⌉` and
`ℓ = ⌈log₂ ⌈1 / ε⌉⌉ + ⌈log₂ (2 * R)⌉`), `guvRateExt` achieves output `m ≥ (1 - α) * k` and seed
`O_α(log(n / ε))`. -/
theorem isStrongExtractor_guvExt_rate {α : ℝ} (hα0 : 0 < α)
    {n k : ℕ} (hk : k ≤ n) {ε : ℝ≥0} (hε0 : 0 < ε)
    (hk_lo : let R := max 1 (Nat.clog 2 (Nat.ceil (2 / α)))
      let ℓ := Nat.clog 2 (Nat.ceil (ε : ℝ)⁻¹) + Nat.clog 2 (2 * R)
      2 ^ R * (R + 6) * (ℓ + 1) ≤ k) :
    let R := max 1 (Nat.clog 2 (Nat.ceil (2 / α)))
    let ℓ := Nat.clog 2 (Nat.ceil (ε : ℝ)⁻¹) + Nat.clog 2 (2 * R)
    IsStrongExtractor (guvRateExt n ℓ (R - 1) k) k (ε : ℝ) ∧
      (1 - α) * (k : ℝ) ≤ (guvRateOutLen ℓ (R - 1) k : ℝ) ∧
      (((R - 1 + 1) * guvSeedLen n ℓ : ℕ) : ℝ) ≤
        (R : ℝ) * (3207600 * (4 * (Nat.clog 2 n : ℝ) + (ℓ : ℝ) + 12) + 64) := by
  let R := max 1 (Nat.clog 2 (Nat.ceil (2 / α)))
  let ℓ₀ := Nat.clog 2 (Nat.ceil (ε : ℝ)⁻¹)
  let ℓ := ℓ₀ + Nat.clog 2 (2 * R)
  have hRsub : R - 1 + 1 = R := Nat.sub_add_cancel (le_max_left 1 _)
  have h2R_ge : (2 : ℝ) / α ≤ (2 : ℝ) ^ R :=
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)).trans
      (pow_le_pow_right₀ one_le_two (le_max_right 1 _))
  obtain ⟨hext, htel⟩ := isStrongExtractor_guvRateExt (n := n) (ℓ := ℓ) (R - 1) k hk (by
    rw [hRsub]
    exact (Nat.mul_le_mul_left _ (show 6 * ℓ + 4 ≤ (R + 6) * (ℓ + 1) by nlinarith)).trans
      (by simpa [mul_assoc] using hk_lo))
  rw [hRsub] at htel
  have herr : ((2 * (R - 1 + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ ℓ ≤ (ε : ℝ) := by
    rw [hRsub]
    have hfrac : (2 * R : ℝ) * (2 : ℝ)⁻¹ ^ Nat.clog 2 (2 * R) ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast Nat.le_pow_clog one_lt_two (2 * R)
    exact (show ((2 * R : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ ℓ =
        (2 * R : ℝ) * (2 : ℝ)⁻¹ ^ Nat.clog 2 (2 * R) * (2 : ℝ)⁻¹ ^ ℓ₀ by
      push_cast [ℓ, pow_add]
      ring).trans_le ((mul_le_mul_of_nonneg_right hfrac (by positivity)).trans
        ((one_mul _).trans_le (half_pow_clog_ceil_inv_le hε0)))
  have hdiv_le {x : ℝ} (hx : 0 ≤ x) (h2x : (2 : ℝ) ^ R * x ≤ (k : ℝ)) : x ≤ (α / 2) * (k : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h2R_ge hx).trans h2x)
      (show (0 : ℝ) ≤ α / 2 by positivity)
    linarith [show (α / 2) * (2 / α * x) = x by field_simp]
  have hremR := hdiv_le (Nat.cast_nonneg _) (by exact_mod_cast (guvRateRemK_bounds ℓ R k).2.1)
  have hRℓ := hdiv_le (by positivity : (0 : ℝ) ≤ (R : ℝ) * (ℓ : ℝ)) (by
    exact_mod_cast ((Nat.mul_le_mul_left _ (show R * ℓ ≤ (R + 6) * (ℓ + 1) by nlinarith)).trans
      (by simpa [mul_assoc] using hk_lo)))
  have htelR : (guvRateOutLen ℓ (R - 1) k : ℝ) + (guvRateRemK ℓ R k : ℝ) + (R : ℝ) * (ℓ : ℝ) =
      (k : ℝ) := by exact_mod_cast htel
  refine ⟨hext.mono le_rfl herr, by linarith, ?_⟩
  rw [hRsub, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast guvSeedLen_le n ℓ) (Nat.cast_nonneg _)
private theorem IsExtractor.card_bad_avgSampler_oneSided_lt {Input Seed Output : Type*}
    [Fintype Input] [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    [DecidableEq Output] {ext : Input → Seed → Output} {k ε : ℝ} (h : IsExtractor ext k ε)
    (R : Finset Output) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let D : ℝ := (Fintype.card Seed : ℝ)
    let μR : ℝ := (#R : ℝ) / Fintype.card Output
    (#(Finset.univ.filter fun x : Input =>
      ε * D < sgn * ((#(Finset.univ.filter fun s : Seed => ext x s ∈ R) : ℝ) - μR * D)) : ℝ) <
      (2 : ℝ) ^ k := by
  classical
  intro D μR
  have hD : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  let cnt (x : Input) : ℝ := (#(Finset.univ.filter fun s : Seed => ext x s ∈ R) : ℝ)
  by_contra hge
  push Not at hge
  let B := Finset.univ.filter fun x : Input => ε * D < sgn * (cnt x - μR * D)
  have hB_pos : 0 < #B := by exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ k) hge
  have hB_ne : B.Nonempty := Finset.card_pos.mp hB_pos
  have hU_ent : k ≤ minEntropy (uniformOfFinset B hB_ne) := by
    rw [minEntropy_uniformOfFinset]
    simpa [Real.logb_rpow two_pos one_lt_two.ne'] using
      Real.logb_le_logb_of_le one_lt_two (by positivity) hge
  let P := (uniformOfFinset B hB_ne).bind fun x => (PMF.uniformOfFintype Seed).map fun s => ext x s
  have hP_R : (P.toOuterMeasure (R : Set Output)).toReal = (∑ x ∈ B, cnt x / D) / (#B : ℝ) := by
    rw [toOuterMeasure_toReal_eq_sum_ite, sum_bind_mul]
    simp_rw [sum_map_mul, PMF.sum_uniformOfFintype_toReal_mul_eq_div,
      uniformOfFinset_apply_toReal, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
      ← Finset.mul_sum, div_eq_inv_mul, Finset.sum_boole]
    simp only [cnt, Finset.mem_coe, D, inv_mul_eq_div]
  have hdiff : (∑ x ∈ B, cnt x / D) / (#B : ℝ) - μR =
      (∑ x ∈ B, (cnt x - μR * D) / D) / (#B : ℝ) := by
    have hsum : ∑ x ∈ B, (cnt x - μR * D) / D = (∑ x ∈ B, cnt x / D) - (#B : ℝ) * μR := by
      rw [show (fun x => (cnt x - μR * D) / D) = fun x => cnt x / D - μR from funext fun x => by
            rw [sub_div, mul_div_cancel_right₀ _ hD.ne'],
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hB_pos.ne')]
  have havg : ε < sgn * ((P.toOuterMeasure (R : Set Output)).toReal - μR) := by
    rw [hP_R, hdiff, mul_div_assoc', lt_div_iff₀ (Nat.cast_pos.mpr hB_pos), Finset.mul_sum]
    calc ε * (#B : ℝ) = ∑ _x ∈ B, ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ < ∑ x ∈ B, sgn * ((cnt x - μR * D) / D) :=
        Finset.sum_lt_sum_of_nonempty hB_ne fun x hx => by
          rw [← mul_div_assoc, lt_div_iff₀ hD]
          exact (Finset.mem_filter.mp hx).2
  have hdist := abs_toOuterMeasure_toReal_sub_le_dist P (PMF.uniformOfFintype Output)
    (R : Set Output)
  rw [toOuterMeasure_uniformOfFintype_toReal,
    show (#(Finset.univ.filter fun x => x ∈ (R : Set Output)) : ℝ) / Fintype.card Output = μR by
      simp [μR]] at hdist
  have habs : sgn * ((P.toOuterMeasure (R : Set Output)).toReal - μR) ≤
      |(P.toOuterMeasure (R : Set Output)).toReal - μR| := by
    rcases hsgn with rfl | rfl
    · exact (one_mul _).trans_le (le_abs_self _)
    · exact (neg_one_mul _).trans_le (neg_le_abs _)
  linarith [h (uniformOfFinset B hB_ne) hU_ent]
/-- **Zuckerman's two-sided weak-source averaging sampler** ([ChattopadhyayZuckerman2019],
Theorem 2.12, p. 670): for any `(k, ε)`-extractor `ext` and target `R : Finset Output` with
density `μ_R = #R / |Output|`, fewer than `2 ^ (k + 1)` inputs deviate from `μ_R * |Seed|` by
strictly more than `ε * |Seed|`. -/
theorem IsExtractor.card_bad_avgSampler_lt {Input Seed Output : Type*}
    [Fintype Input] [Fintype Seed] [Nonempty Seed] [Fintype Output] [Nonempty Output]
    [DecidableEq Output] {ext : Input → Seed → Output} {k ε : ℝ} (h : IsExtractor ext k ε)
    (R : Finset Output) :
    let D : ℝ := (Fintype.card Seed : ℝ)
    let μR : ℝ := (#R : ℝ) / Fintype.card Output
    (#(Finset.univ.filter fun x : Input =>
      ε * D < |(#(Finset.univ.filter fun s : Seed => ext x s ∈ R) : ℝ) - μR * D|) : ℝ) <
      (2 : ℝ) ^ (k + 1) := by
  classical
  intro D μR
  let cnt (x : Input) : ℝ := (#(Finset.univ.filter fun s : Seed => ext x s ∈ R) : ℝ)
  have hsub : (Finset.univ.filter fun x : Input => ε * D < |cnt x - μR * D|) ⊆
      (Finset.univ.filter fun x : Input => ε * D < (1 : ℝ) * (cnt x - μR * D)) ∪
        (Finset.univ.filter fun x : Input => ε * D < (-1 : ℝ) * (cnt x - μR * D)) := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    rcases lt_abs.mp hx with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hcard : (#(Finset.univ.filter fun x : Input => ε * D < |cnt x - μR * D|) : ℝ) ≤
      (#(Finset.univ.filter fun x : Input => ε * D < (1 : ℝ) * (cnt x - μR * D)) : ℝ) +
        (#(Finset.univ.filter fun x : Input => ε * D < (-1 : ℝ) * (cnt x - μR * D)) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    ring
  linarith [h.card_bad_avgSampler_oneSided_lt R 1 (Or.inl rfl),
    h.card_bad_avgSampler_oneSided_lt R (-1) (Or.inr rfl)]
/-- **Explicit GUV09 weak-source averaging sampler**: instantiating Zuckerman's Theorem 2.12 with
`guvExt p` yields an explicit two-sided averaging sampler with logarithmic seed `p.seedLen`. -/
theorem guvExt_avgSampler (p : GUVParams) (hk : p.minEnt ≤ p.inLen)
    (hk_lo : 4 * p.errBits + 2 ≤ p.minEnt) (R : Finset (BitString p.outLen)) :
    let D : ℝ := (2 : ℝ) ^ p.seedLen
    let μR : ℝ := (#R : ℝ) / (2 : ℝ) ^ p.outLen
    (#(Finset.univ.filter fun x : BitString p.inLen =>
      p.err * D < |(#(Finset.univ.filter fun s : BitString p.seedLen =>
        guvExt p x s ∈ R) : ℝ) - μR * D|) : ℝ) < (2 : ℝ) ^ (p.minEnt + 1) := by
  have h := (isStrongExtractor_guvExt p hk hk_lo).isExtractor.card_bad_avgSampler_lt R
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_add_one,
    Real.rpow_natCast] using h
/-! ### Non-vacuity and boundary witnesses -/
/-- Non-vacuity witness: concrete GUV09 strong extractor at `n = 16`, `k = 10`, `ε = 1 / 4 < 1 / 2`
(`errBits = 2`), yielding output `5 ≥ 10 / 2`, explicit logarithmic seed bound, and bit-for-bit
agreement with `guvExtBits`. -/
private example :
    let p : GUVParams := ⟨16, 10, 2⟩
    IsStrongExtractor (guvExt p) 10 (1 / 4 : ℝ) ∧ 5 ≤ p.outLen ∧
      p.seedLen ≤ 3207600 * (4 * 4 + 2 + 12) + 64 ∧
      ∀ (x : BitString p.inLen) (y : BitString p.seedLen),
        guvExtBits p (List.ofFn x) (List.ofFn y) = List.ofFn (guvExt p x y) :=
  ⟨(isStrongExtractor_guvExt ⟨16, 10, 2⟩ (by decide) (by decide)).mono le_rfl
      (by norm_num [GUVParams.err]), by decide,
    by simpa [GUVParams.seedLen, show Nat.clog 2 16 = 4 by decide] using guvSeedLen_le 16 2,
    guvExtBits_eq ⟨16, 10, 2⟩ (by decide)⟩
/-- Real-error `guvParamsFor` witness at `n = 32`, `k = 20`, `ε = 1 / 4` (nontrivial error
`1 / 4 < 1 / 2`, exposed `inLen = 32`, output `≥ 10`, explicit logarithmic seed bound). -/
private example :
    let p := guvParamsFor 32 20 (1 / 4 : ℝ≥0)
    p.inLen = 32 ∧ IsStrongExtractor (guvExt p) 20 (1 / 4 : ℝ) ∧ (10 : ℝ) ≤ (p.outLen : ℝ) ∧
      (p.seedLen : ℝ) ≤ 12830400 * Real.logb 2 ((32 : ℝ) / (1 / 4 : ℝ)) + 57736864 := by
  have hk_lo : 4 * Real.logb 2 (((1 / 4 : ℝ≥0) : ℝ)⁻¹) + 10 ≤ (20 : ℝ) := by
    have h4 : (((1 / 4 : ℝ≥0) : ℝ)⁻¹) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb_two_pow]
    norm_num
  have h := isStrongExtractor_guvParamsFor (n := 32) (k := 20) (by decide) (ε := (1 / 4 : ℝ≥0))
    (NNReal.coe_pos.mp (by norm_num)) (NNReal.coe_le_coe.mp (by norm_num)) hk_lo
  exact ⟨guvParamsFor_inLen 32 20 (1 / 4), by simpa using h.1, by linarith [h.2.1], h.2.2⟩
/-- Averaging-sampler witness for `guvExt_avgSampler` at `n = 16`, `k = 10`, `errBits = 2`. -/
private example (R : Finset (BitString (GUVParams.mk 16 10 2).outLen)) :
    let p : GUVParams := ⟨16, 10, 2⟩
    let D : ℝ := (2 : ℝ) ^ p.seedLen
    let μR : ℝ := (#R : ℝ) / (2 : ℝ) ^ p.outLen
    (#(Finset.univ.filter fun x : BitString p.inLen =>
      p.err * D < |(#(Finset.univ.filter fun s : BitString p.seedLen =>
        guvExt p x s ∈ R) : ℝ) - μR * D|) : ℝ) < (2 : ℝ) ^ 11 :=
  guvExt_avgSampler ⟨16, 10, 2⟩ (by decide) (by decide) R
/-- Negative boundary witness: with a singleton seed, no positive-length map on `BitString 16` can
match `guvExt`'s error `1 / 4 < 1 / 2` even at min-entropy `15`. -/
private example (f : BitString 16 → BitString 5) :
    ¬ IsStrongExtractor (fun x (_ : Unit) => f x) 15 (1 / 4 : ℝ) :=
  fun h => not_isExtractor_bitString (n := 16) (m := 5) (ε := 1 / 4) (by decide) (by decide) f
    (by norm_num) (by
      convert h.isExtractor using 1
      norm_num)
end Cslib.Probability
