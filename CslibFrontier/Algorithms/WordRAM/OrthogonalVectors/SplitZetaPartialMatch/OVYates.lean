/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch.Radix
import CslibFrontier.Algorithms.WordRAM.Yates
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native `Basis.standard` Word-RAM `#OV` solver via binary Yates zeta transform

Constructs a width-blind, random-free `Basis.standard` Word-RAM program
(`exists_sharpOV_zeta_program`) computing exact per-query orthogonal-vector counts `sharpOV` on
`encodeOVFlat` in `O(|A| (d + 1) + (d + 1) 2 ^ d + |B| (d + 1))` instructions, reusing the in-place
binary Yates subset-zeta butterfly `Cslib.Algorithms.WordRAM.Yates.natZetaAtProg`.

## Main results

* `Cslib.Algorithms.WordRAM.OrthogonalVectors.exists_sharpOV_zeta_program`: width-blind
  deterministic `Program .standard` computing `sharpOV` on `encodeOVFlat` under `OVFitsWidth`.
* `Cslib.Algorithms.WordRAM.OrthogonalVectors.sharpOV_zeta_time_le_rpow`: explicit
  `O((d + 1) · N ^ max 1 c)` subquadratic bound for `#OV` whenever `c < 2`.

## Implementation notes

* The solver executes three phases in flat memory: (1) scatter `A` into a zero-initialized `2 ^ d`
  frequency table (`ovScatterBody`), (2) apply `Yates.natZetaAtProg` in place to obtain subset sums
  over all submasks, and (3) for each `b ∈ B`, look up the complement `(2 ^ d - 1) - mask(b)`
  (`ovQueryBody`).
* All intermediate safety invariants (`OVScatterBodySafe`, `OVQueryBodySafe`, `OVZetaSafe`) are
  modeled as `Prop`-valued `structure`s with named fields so realization goals resolve directly by
  field name.

## References

* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Algorithms.WordRAM.OrthogonalVectors

open Cslib.Complexity Cslib.WordRAM Turing.MultiTapeTM

section OVYatesImpl

open Cslib.BitString Cslib.DataStructure Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.FramedLoop
open Cslib.Algorithms.Lean.Yates (maskSet maskIndex maskSet_maskIndex maskIndex_maskSet mem_maskSet)
open Cslib.Algorithms.WordRAM
open Cslib.Algorithms.WordRAM.OrthogonalVectors.Internal

attribute [local wram_arith] ovZetaWordBound

private def ovVecMask (d : ℕ) (a : List Bool) : ℕ :=
  packRadix 2 d fun k => (a.getD k false).toNat

private theorem ovVecMask_lt (d : ℕ) (a : List Bool) : ovVecMask d a < 2 ^ d :=
  packRadix_lt _ fun k _ => by cases a.getD k false <;> decide

private def ovFreq (A : List (List Bool)) (d : ℕ) (k : Fin (2 ^ d)) : ℕ :=
  A.countP fun a => decide (ovVecMask d a = k.val)

private theorem sum_ovFreq (A : List (List Bool)) (d : ℕ) :
    ∑ k : Fin (2 ^ d), ovFreq A d k = A.length := by
  induction A with
  | nil => simp [ovFreq]
  | cons a rest ih =>
    simp only [ovFreq] at ih ⊢
    simp only [List.countP_cons, Finset.sum_add_distrib, ih, List.length_cons]
    congr 1
    rw [Finset.sum_eq_single ⟨ovVecMask d a, ovVecMask_lt d a⟩]
    · simp
    · intro b _ hb
      have hne : ovVecMask d a ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem sum_powerset_ovFreq (A : List (List Bool)) (d : ℕ) (k : Fin (2 ^ d)) :
    ∑ S ∈ (maskSet d k.val).powerset, ovFreq A d (maskIndex S) =
      A.countP fun a => decide (maskSet d (ovVecMask d a) ⊆ maskSet d k.val) := by
  induction A with
  | nil => simp [ovFreq]
  | cons a rest ih =>
    simp only [ovFreq] at ih ⊢
    simp only [List.countP_cons, Finset.sum_add_distrib, ih]
    congr 1
    set Sa := maskSet d (ovVecMask d a)
    have hidx : (maskIndex Sa).val = ovVecMask d a :=
      congrArg Fin.val (maskIndex_maskSet ⟨ovVecMask d a, ovVecMask_lt d a⟩)
    by_cases hsub : Sa ⊆ maskSet d k.val
    · rw [decide_eq_true hsub, Finset.sum_eq_single Sa]
      · simp [hidx]
      · intro S _ hne
        have hval_ne : ovVecMask d a ≠ (maskIndex S).val := by
          intro heq
          apply hne
          have h1 := congrArg (maskSet d) heq
          simpa [Sa] using h1.symm
        simp [hval_ne]
      · intro hnot
        exact absurd (Finset.mem_powerset.mpr hsub) hnot
    · simp only [decide_eq_false hsub, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hval_ne : ovVecMask d a ≠ (maskIndex S).val := by
        intro heq
        apply hsub
        have h1 := congrArg (maskSet d) heq
        rw [maskSet_maskIndex] at h1
        dsimp only [Sa]
        rw [h1]
        exact Finset.mem_powerset.mp hS
      simp [hval_ne]

/-! ### Scatter, Yates, and complement-lookup `Memory.Prog` subroutines -/

private structure OVScatterEnv where
  d : ℕ
  baseF : ℕ

private word_enc_structure encOVScatterEnv : OVScatterEnv where
  d : wordWords, baseF : wordWords

private instance : WordEncoding OVScatterEnv := ⟨2, encOVScatterEnv⟩

private def ovScatterBody (x : OVScatterEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let i := Prod.snd x
  let _ ← Memory.read 0
  let mask ← radixEncodeProg ⟨2, env.d, 4 + i * env.d⟩
  let cell := env.baseF + mask
  let cur ← Memory.read cell
  Memory.write cell (cur + 1)

private structure OVScatterBodySafe (w : ℕ) (x : OVScatterEnv × ℕ) (s : Memory.State) : Prop where
  fitsTwo : Fits w 2
  vecBaseFits : Fits w (4 + x.2 * x.1.d)
  radixSafe : RadixEncodeSafe w ⟨2, x.1.d, 4 + x.2 * x.1.d⟩ s
  cellFits : Fits w (x.1.baseF +
    (Memory.spec 0).clientResult s (radixEncodeProg ⟨2, x.1.d, 4 + x.2 * x.1.d⟩))
  incFits : Fits w (((Memory.spec 0).clientState s
    (radixEncodeProg ⟨2, x.1.d, 4 + x.2 * x.1.d⟩)).mem (x.1.baseF +
      (Memory.spec 0).clientResult s (radixEncodeProg ⟨2, x.1.d, 4 + x.2 * x.1.d⟩)) + 1)

private theorem ovScatterBody_realizes :
    Realizes .exact ovScatterBody WordEncoding.encode WordEncoding.encode
      OVScatterBodySafe (fun _ _ => 0) := by
  unfold ovScatterBody
  realize [radixEncodeProg_realizes]
  · exact h.fitsTwo
  · exact h.vecBaseFits
  · exact h.radixSafe
  · exact h.cellFits
  · exact h.incFits

private structure OVQueryEnv where
  d : ℕ
  qBase : ℕ
  twoPowD : ℕ
  baseF : ℕ
  outBase : ℕ

private word_enc_structure encOVQueryEnv : OVQueryEnv where
  d : wordWords, qBase : wordWords, twoPowD : wordWords, baseF : wordWords, outBase : wordWords

private instance : WordEncoding OVQueryEnv := ⟨5, encOVQueryEnv⟩

private def ovQueryBody (x : OVQueryEnv × ℕ) : Memory.Prog Unit := do
  let env := Prod.fst x
  let j := Prod.snd x
  let _ ← Memory.read 0
  let maskB ← radixEncodeProg ⟨2, env.d, env.qBase + j * env.d⟩
  let compB := (env.twoPowD - 1) - maskB
  let ans ← Memory.read (env.baseF + compB)
  Memory.write (env.outBase + 1 + j) ans

private structure OVQueryBodySafe (w : ℕ) (x : OVQueryEnv × ℕ) (s : Memory.State) : Prop where
  fitsTwo : Fits w 2
  vecBaseFits : Fits w (x.1.qBase + x.2 * x.1.d)
  radixSafe : RadixEncodeSafe w ⟨2, x.1.d, x.1.qBase + x.2 * x.1.d⟩ s
  twoPowPos : 1 ≤ x.1.twoPowD
  maskLe : (Memory.spec 0).clientResult s (radixEncodeProg ⟨2, x.1.d, x.1.qBase + x.2 * x.1.d⟩) ≤
    x.1.twoPowD - 1
  cellFits : Fits w (x.1.baseF +
    ((x.1.twoPowD - 1) -
      (Memory.spec 0).clientResult s (radixEncodeProg ⟨2, x.1.d, x.1.qBase + x.2 * x.1.d⟩)))
  outAddrFits : Fits w (x.1.outBase + 1 + x.2)

private theorem ovQueryBody_realizes :
    Realizes .exact ovQueryBody WordEncoding.encode WordEncoding.encode
      OVQueryBodySafe (fun _ _ => 0) := by
  unfold ovQueryBody
  realize [radixEncodeProg_realizes]
  · exact h.fitsTwo
  · exact h.vecBaseFits
  · exact h.radixSafe
  · exact h.twoPowPos
  · exact h.maskLe
  · exact h.cellFits
  · exact h.outAddrFits

private def ovZetaProg (hdr : OVHeader) : Memory.Prog ℕ := do
  let twoPowD ← Yates.pow2Prog hdr.d
  let baseF ← Memory.alloc twoPowD
  forRangeProg ovScatterBody ⟨hdr.d, baseF⟩ hdr.nA
  let half ← pure (twoPowD / 2)
  let _ ← Yates.natZetaAtProg ⟨baseF, hdr.d, half⟩
  let outLen ← pure (hdr.nB + 1)
  let outBase ← Memory.allocDirty outLen
  Memory.write outBase hdr.nB
  let qBase ← pure (4 + hdr.nA * hdr.d)
  forRangeProg ovQueryBody ⟨hdr.d, qBase, twoPowD, baseF, outBase⟩ hdr.nB
  pure outBase

private abbrev ovZetaTwoPow (hdr : OVHeader) (s : Memory.State) : ℕ :=
  (Memory.spec 0).clientResult s (Yates.pow2Prog hdr.d)

private abbrev ovZetaS1 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState s (Yates.pow2Prog hdr.d)

private abbrev ovZetaS2 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  ⟨clear (ovZetaS1 hdr s).mem (ovZetaS1 hdr s).frontier (ovZetaTwoPow hdr s),
    (ovZetaS1 hdr s).frontier + ovZetaTwoPow hdr s⟩

private abbrev ovZetaS3 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ovZetaS2 hdr s)
    (forRangeProg ovScatterBody ⟨hdr.d, (ovZetaS1 hdr s).frontier⟩ hdr.nA)

private abbrev ovZetaS4 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  (Memory.spec 0).clientState (ovZetaS3 hdr s)
    (Yates.natZetaAtProg ⟨(ovZetaS1 hdr s).frontier, hdr.d, ovZetaTwoPow hdr s / 2⟩)

private abbrev ovZetaS6 (hdr : OVHeader) (s : Memory.State) : Memory.State :=
  ⟨Function.update (ovZetaS4 hdr s).mem (ovZetaS4 hdr s).frontier hdr.nB,
    (ovZetaS4 hdr s).frontier + (hdr.nB + 1)⟩

private structure OVZetaSafe (w : ℕ) (hdr : OVHeader) (s : Memory.State) : Prop where
  fitsFour : Fits w 4
  pow2Safe : Yates.Pow2ProgSafe w hdr.d s
  scatterSafe : forRangeSafe ovScatterBody OVScatterBodySafe w
    ⟨hdr.d, (ovZetaS1 hdr s).frontier⟩ hdr.nA (ovZetaS2 hdr s)
  yatesSafe : Yates.NatZetaAtSafe w
    ⟨(ovZetaS1 hdr s).frontier, hdr.d, ovZetaTwoPow hdr s / 2⟩ (ovZetaS3 hdr s)
  outLenFits : Fits w (hdr.nB + 1)
  qBaseFits : Fits w (4 + hdr.nA * hdr.d)
  querySafe : forRangeSafe ovQueryBody OVQueryBodySafe w
    ⟨hdr.d, 4 + hdr.nA * hdr.d, ovZetaTwoPow hdr s, (ovZetaS1 hdr s).frontier,
      (ovZetaS4 hdr s).frontier⟩ hdr.nB (ovZetaS6 hdr s)

private theorem ovZetaProg_realizes :
    Realizes .exact ovZetaProg encOVHeader wordWords OVZetaSafe (fun hdr _ => 2 * hdr.d) := by
  unfold ovZetaProg
  realize [Yates.pow2Prog_realizes,
    realizes_forRangeProg ovScatterBody_realizes (fun _ _ => by prog_cost [ovScatterBody]),
    Yates.natZetaAtProg_realizes,
    realizes_forRangeProg ovQueryBody_realizes (fun _ _ => by prog_cost [ovQueryBody])]
  all_goals
    first
    | exact h.fitsFour.of_le (by omega)
    | exact h.pow2Safe
    | exact h.scatterSafe
    | exact by omega
    | exact h.yatesSafe
    | exact h.outLenFits
    | exact h.qBaseFits
    | exact h.querySafe

/-! ### Bit-complement arithmetic and `FramedTriple` specifications -/

private theorem geom_sum_two_pow (d : ℕ) :
    packRadix 2 d (fun _ => 1) = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hsucc : packRadix 2 (d + 1) (fun _ => 1) = packRadix 2 d (fun _ => 1) + 1 * 2 ^ d :=
      Finset.sum_range_succ _ _
    rw [hsucc, ih, one_mul, pow_succ']
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega

private theorem comp_vecBitMask_eq (d : ℕ) (b : List Bool) :
    (2 ^ d - 1) - ovVecMask d b = packRadix 2 d (fun k => 1 - (b.getD k false).toNat) := by
  have hsum : ovVecMask d b + packRadix 2 d (fun k => 1 - (b.getD k false).toNat) = 2 ^ d - 1 := by
    rw [← geom_sum_two_pow d]
    unfold ovVecMask packRadix
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    cases hb : b.getD k false
    · simp
    · simp
  omega

private theorem ovScatter_spec (A : List (List Bool)) (d baseF : ℕ) {w : ℕ} (s₂ : Memory.State)
    (hs₂_fr : s₂.frontier = baseF + 2 ^ d)
    (hbaseF_ge : 4 + A.length * d ≤ baseF)
    (hs₂_zero : ∀ m < 2 ^ d, s₂.mem (baseF + m) = 0)
    (hmemA : ∀ i (hi : i < A.length), ∀ k < d,
      s₂.mem (4 + i * d + k) = (A[i].getD k false).toNat)
    (hfit_baseF : Fits w (baseF + 2 ^ d)) (hfit_nA : Fits w (A.length + 2)) :
    forRangeSafe ovScatterBody OVScatterBodySafe w ⟨d, baseF⟩ A.length s₂ ∧
      Memory.FramedTriple w s₂ (forRangeProg ovScatterBody ⟨d, baseF⟩ A.length)
        ((d + 3) * A.length) (Set.Ico baseF (baseF + 2 ^ d)) fun _ t =>
          t.frontier = s₂.frontier ∧
          ∀ k : Fin (2 ^ d), t.mem (baseF + k.val) = ovFreq A d k := by
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine forRangeProg_framed
    (fun i t => t.frontier = s₂.frontier ∧
      ∀ k : Fin (2 ^ d), t.mem (baseF + k.val) = ovFreq (A.take i) d k)
    ⟨rfl, fun k => by simp [ovFreq, hs₂_zero k.val k.isLt]⟩
    (fun i hi t ⟨ht_fr, ht_arr⟩ ⟨_, hframe⟩ => ?_)
    fun t ⟨ht_fr, harr⟩ _ =>
      ⟨ht_fr, fun k => by rw [harr k, List.take_of_length_le le_rfl]⟩
  -- Phase 1: read `A[i]` from the unframed input region and pack its binary mask.
  have hi_mul : i * d + d ≤ A.length * d := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right d hi
  have hvec_mem : ∀ k < d, t.mem (4 + i * d + k) = (A[i].getD k false).toNat := by
    intro k hk
    rw [hframe (4 + i * d + k) (by omega) (by region_omega)]
    exact hmemA i hi k hk
  obtain ⟨hr_safe, hr_ft', hr_res, hr_st⟩ := radixEncode_from_mem (w := w) (mult := 2)
    (len := d) (base := 4 + i * d) (fun k => (A[i].getD k false).toNat) t Nat.zero_lt_two (by omega)
    hvec_mem (fun k _ => by cases A[i].getD k false <;> decide)
    (hfit_baseF.of_le (by omega)) (by fits)
  let mask := ovVecMask d A[i]
  change Memory.FramedTriple w t (radixEncodeProg ⟨2, d, 4 + i * d⟩) d ∅
    (fun r t' => r = mask ∧ t' = t) at hr_ft'
  have hmask_lt : mask < 2 ^ d := ovVecMask_lt d A[i]
  have hcur_le : t.mem (baseF + mask) ≤ i := by
    rw [ht_arr ⟨mask, hmask_lt⟩]
    exact List.countP_le_length.trans (by simp [hi.le])
  -- Phase 2: verify `OVScatterBodySafe` and step `ovScatterBody` to update frequency cell `mask`.
  have hs_step : OVScatterBodySafe w (⟨d, baseF⟩, i) t := by
    constructor
    · fits
    · dsimp only
      exact hfit_baseF.of_le (by omega)
    · exact hr_safe
    · dsimp only
      rw [hr_res]
      change Fits w (baseF + mask)
      fits
    · dsimp only
      rw [hr_res, hr_st]
      change Fits w (t.mem (baseF + mask) + 1)
      fits
  refine ⟨hs_step, ?_⟩
  have hfr0_pos : 0 < t.frontier := by omega
  have hcell_lt : baseF + mask < t.frontier := by omega
  have hfit_inc : Fits w (t.mem (baseF + mask) + 1) := by fits
  unfold ovScatterBody
  framed_triple
  refine ⟨ht_fr, fun k => ?_⟩
  dsimp only [ovFreq]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append,
    List.countP_singleton]
  by_cases hm_eq : k.val = mask
  · rw [hm_eq, Function.update_self, ht_arr ⟨mask, hmask_lt⟩]
    simp [ovFreq, mask]
  · rw [Function.update_of_ne (by omega), ht_arr k]
    have hne : mask ≠ k.val := Ne.symm hm_eq
    simp [ovFreq, mask, hne]

private theorem maskSet_subset_comp_countP_eq (p : List (List Bool) × List (List Bool))
    {j : ℕ} (hj : j < p.snd.length) :
    (p.fst.countP fun a => decide (maskSet (OV.dim p) (ovVecMask (OV.dim p) a) ⊆
        maskSet (OV.dim p) ((2 ^ OV.dim p - 1) - ovVecMask (OV.dim p) p.snd[j]))) =
      (sharpOV p).getD j 0 := by
  set d := OV.dim p
  set compB := (2 ^ d - 1) - ovVecMask d p.snd[j]
  have hj_len : j < (sharpOV p).length := by simp [sharpOV, hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_len]
  dsimp only [Option.getD]
  simp only [sharpOV, List.getElem_map]
  refine List.countP_congr fun a ha => ?_
  simp only [decide_eq_true_eq]
  have ha_len : a.length ≤ d := le_listMax (f := List.length) (List.mem_append_left _ ha)
  -- Match bit `r` of `ovVecMask d a` with `a.getD r false` and of `compB` with `¬p.snd[j].getD r`.
  have hbit_a : ∀ r < d, (ovVecMask d a).testBit r = true ↔ a.getD r false = true := by
    intro r hr
    have hdig := packRadix_field (base := 2) (by decide) (fun k => (a.getD k false).toNat)
      (fun k _ => by cases a.getD k false <;> decide) hr
    have ht : ((ovVecMask d a).testBit r).toNat = (a.getD r false).toNat := by
      rw [Nat.toNat_testBit]
      exact hdig
    cases h1 : (ovVecMask d a).testBit r <;> cases h2 : a.getD r false <;>
      rw [h1, h2] at ht <;> simp at ht ⊢
  have hbit_comp : ∀ r < d, compB.testBit r = true ↔ p.snd[j].getD r false = false := by
    intro r hr
    have hdig : compB / 2 ^ r % 2 = 1 - (p.snd[j].getD r false).toNat := by
      dsimp only [compB]
      rw [comp_vecBitMask_eq]
      exact packRadix_field (base := 2) (by decide) _
        (fun k _ => by cases p.snd[j].getD k false <;> decide) hr
    have ht : (compB.testBit r).toNat = 1 - (p.snd[j].getD r false).toNat := by
      rw [Nat.toNat_testBit]
      exact hdig
    cases h1 : compB.testBit r <;> cases h2 : p.snd[j].getD r false <;>
      rw [h1, h2] at ht <;> simp at ht ⊢
  rw [Finset.subset_iff, OV.orthogonal_iff_forall_lt]
  constructor
  · intro h r hr
    have hr_d : r < d := lt_of_lt_of_le hr ha_len
    rcases Bool.dichotomy (a.getD r false) with ha0 | ha1
    · exact Or.inl ha0
    · right
      have hmem : (⟨r, hr_d⟩ : Fin d) ∈ maskSet d (ovVecMask d a) :=
        mem_maskSet.mpr ((hbit_a r hr_d).mpr ha1)
      exact (hbit_comp r hr_d).mp (mem_maskSet.mp (h hmem))
  · intro h r hr_mem
    have ha1 : a.getD r.val false = true := (hbit_a r.val r.isLt).mp (mem_maskSet.mp hr_mem)
    rcases lt_or_ge r.val a.length with hr_a | hr_ge
    · rcases h r.val hr_a with ha0 | hb0
      · rw [ha0] at ha1
        cases ha1
      · exact mem_maskSet.mpr ((hbit_comp r.val r.isLt).mpr hb0)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hr_ge] at ha1
      cases ha1

private theorem ovQuery_spec (p : List (List Bool) × List (List Bool)) (baseF outBase : ℕ) {w : ℕ}
    (s₆ : Memory.State)
    (hout_eq : outBase = baseF + 2 ^ OV.dim p)
    (hs₆_fr : s₆.frontier = outBase + (p.snd.length + 1))
    (hs₆_out0 : s₆.mem outBase = p.snd.length)
    (hbaseF_ge : 4 + (p.fst.length + p.snd.length) * OV.dim p ≤ baseF)
    (hs₆_memB : ∀ j (hj : j < p.snd.length), ∀ k < OV.dim p,
      s₆.mem (4 + p.fst.length * OV.dim p + j * OV.dim p + k) = (p.snd[j].getD k false).toNat)
    (hs₆_freq : ∀ k : Fin (2 ^ OV.dim p),
      s₆.mem (baseF + k.val) =
        p.fst.countP fun a => decide (maskSet (OV.dim p) (ovVecMask (OV.dim p) a) ⊆
          maskSet (OV.dim p) k.val))
    (hfit_out : Fits w (outBase + (p.snd.length + 1))) (hfit_nA : Fits w p.fst.length) :
    forRangeSafe ovQueryBody OVQueryBodySafe w
      ⟨OV.dim p, 4 + p.fst.length * OV.dim p, 2 ^ OV.dim p, baseF, outBase⟩ p.snd.length s₆ ∧
      Memory.FramedTriple w s₆
        (forRangeProg ovQueryBody
          ⟨OV.dim p, 4 + p.fst.length * OV.dim p, 2 ^ OV.dim p, baseF, outBase⟩ p.snd.length)
        ((OV.dim p + 3) * p.snd.length) (Set.Ico (outBase + 1) (outBase + 1 + p.snd.length))
        fun _ t =>
          t.mem outBase = p.snd.length ∧
          ∀ j, j < p.snd.length → t.mem (outBase + 1 + j) = (sharpOV p).getD j 0 := by
  set d := OV.dim p
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  refine forRangeProg_framed
    (fun j t => t.frontier = s₆.frontier ∧ t.mem outBase = p.snd.length ∧
      ∀ r, r < j → t.mem (outBase + 1 + r) = (sharpOV p).getD r 0)
    ⟨rfl, hs₆_out0, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    (fun j hj t ⟨ht_fr, ht_out0, ht_prev⟩ ⟨_, hframe⟩ => ?_)
    fun t ⟨_, ht_out0, ht_prev⟩ _ => ⟨ht_out0, ht_prev⟩
  -- Phase 1: pack query vector `p.snd[j]` into its binary mask `maskB`.
  have hmul_split : (p.fst.length + p.snd.length) * d = p.fst.length * d + p.snd.length * d :=
    Nat.add_mul _ _ _
  have hj_end : (j + 1) * d ≤ p.snd.length * d := Nat.mul_le_mul_right d hj
  have hvecB : ∀ k < d,
      t.mem (4 + p.fst.length * d + j * d + k) = (p.snd[j].getD k false).toNat := by
    intro k hk
    have hlt_out : 4 + p.fst.length * d + j * d + k < outBase := by
      have : j * d + k < p.snd.length * d :=
        Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hk
      omega
    rw [hframe (4 + p.fst.length * d + j * d + k) (by omega) (by region_omega)]
    exact hs₆_memB j hj k hk
  obtain ⟨hr_safe, hr_ft', hr_res, _⟩ := radixEncode_from_mem (w := w) (mult := 2)
    (len := d) (base := 4 + p.fst.length * d + j * d)
    (fun k => (p.snd[j].getD k false).toNat) t Nat.zero_lt_two (by linarith) hvecB
    (fun k _ => by cases p.snd[j].getD k false <;> decide)
    (hfit_out.of_le (by linarith)) (hfit_out.of_le (by omega))
  let maskB := ovVecMask d p.snd[j]
  change Memory.FramedTriple w t (radixEncodeProg ⟨2, d, 4 + p.fst.length * d + j * d⟩) d ∅
    (fun r t' => r = maskB ∧ t' = t) at hr_ft'
  have hmask_lt : maskB < 2 ^ d := ovVecMask_lt d p.snd[j]
  let compB := (2 ^ d - 1) - maskB
  have hcomp_lt : compB < 2 ^ d := by omega
  -- Phase 2: read the Yates table entry at `baseF + compB` and match it to `sharpOV p`.
  have hfreq_val : t.mem (baseF + compB) =
      p.fst.countP fun a => decide (maskSet d (ovVecMask d a) ⊆ maskSet d compB) := by
    rw [hframe (baseF + compB) (by omega) (by region_omega)]
    exact hs₆_freq ⟨compB, hcomp_lt⟩
  have horth_eq := maskSet_subset_comp_countP_eq p hj
  have hcnt_le : t.mem (baseF + compB) ≤ p.fst.length := hfreq_val ▸ List.countP_le_length
  have hj_le_mul : j * d ≤ p.snd.length * d := Nat.mul_le_mul_right d hj.le
  have hs_q : OVQueryBodySafe w
      (⟨d, 4 + p.fst.length * d, 2 ^ d, baseF, outBase⟩, j) t := by
    constructor
    · exact hfit_out.of_le (by omega)
    · dsimp only
      exact hfit_out.of_le (by omega)
    · exact hr_safe
    · exact hpow2_pos
    · dsimp only
      rw [hr_res]
      change maskB ≤ 2 ^ d - 1
      omega
    · dsimp only
      rw [hr_res]
      change Fits w (baseF + compB)
      exact hfit_out.of_le (by omega)
    · dsimp only
      exact hfit_out.of_le (by omega)
  refine ⟨hs_q, ?_⟩
  have hfr0_pos : 0 < t.frontier := by omega
  have hread_fr : baseF + compB < t.frontier := by omega
  have hwrite_fr : outBase + 1 + j < t.frontier := by omega
  have hfit_ans : Fits w (t.mem (baseF + compB)) := hfit_nA.of_le hcnt_le
  unfold ovQueryBody
  framed_triple
  refine ⟨ht_fr, ?_, fun r hr => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (by omega), ht_out0]
  · dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact ht_prev r hlt
    · rw [Function.update_self, hfreq_val, horth_eq]

private theorem ovZetaProg_spec (p : List (List Bool) × List (List Bool)) {w : ℕ}
    (hfit : OVFitsWidth p w) :
    OVZetaSafe w ⟨OV.dim p, p.fst.length, p.snd.length⟩ (Memory.State.init (encodeOVFlat p)) ∧
      Memory.FramedTriple w (Memory.State.init (encodeOVFlat p))
        (ovZetaProg ⟨OV.dim p, p.fst.length, p.snd.length⟩)
        (5 * (p.fst.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
          p.snd.length * (OV.dim p + 1) + 1))
        Set.univ fun r t =>
          outputList t.mem r = sharpOV p ∧ Fits w (r + (sharpOV p).length) := by
  set d := OV.dim p
  set hdr : OVHeader := ⟨d, p.fst.length, p.snd.length⟩
  set s₀ := Memory.State.init (encodeOVFlat p)
  set budget := 5 * (p.fst.length * (d + 1) + (d + 1) * 2 ^ d + p.snd.length * (d + 1) + 1)
  have hpow2_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hlen_enc : (encodeOVFlat p).length = 3 + (p.fst.length + p.snd.length) * d :=
    length_encodeOVFlat p
  have hfr0 : s₀.frontier = 4 + (p.fst.length + p.snd.length) * d := by
    simp only [s₀, Memory.State.init, hlen_enc]
    omega
  have hmul_split : (p.fst.length + p.snd.length) * d = p.fst.length * d + p.snd.length * d :=
    Nat.add_mul _ _ _
  -- Phase 1: allocate the `2 ^ d` frequency array and scatter database vectors `p.fst`.
  let baseF := s₀.frontier
  have hbaseF : baseF = 4 + (p.fst.length + p.snd.length) * d := hfr0
  let s₂ : Memory.State := ⟨clear s₀.mem baseF (2 ^ d), baseF + 2 ^ d⟩
  have hwb_exp : (p.fst.length + p.snd.length + 1) * (d + 2) =
      p.fst.length * d + p.snd.length * d + 2 * p.fst.length + 2 * p.snd.length + d + 2 := by ring
  have hfit_raw : Fits w (8 * (2 ^ d + (p.fst.length + p.snd.length + 1) * (d + 2) + 32)) := hfit
  have hfit_allocF : Fits w (baseF + 2 ^ d) := hfit_raw.of_le (by omega)
  have hfit_2nA : Fits w (2 * p.fst.length + 2) := hfit_raw.of_le (by
    have h2 : 2 * p.fst.length + 2 ≤ (p.fst.length + p.snd.length + 1) * (d + 2) := by
      rw [hwb_exp]
      omega
    omega)
  obtain ⟨hmemA, hmemB⟩ := init_mem_flatBlock [d, p.fst.length, p.snd.length] p.fst p.snd d
    (fun a r => (a.getD r false).toNat) (fun b r => (b.getD r false).toNat)
  obtain ⟨hp_safe, hp⟩ := Yates.pow2Prog_spec (w := w) d s₀ (by fits)
  have hp_post := hp.post
  rw [clientResult_width, clientState_width] at hp_post
  obtain ⟨hsc_safe, hsc⟩ := ovScatter_spec p.fst d baseF s₂ rfl (by omega)
    (fun m hm => clear_of_owns (by wram_omega))
    (fun i hi k hk => by
      have hlt : 4 + i * d + k < baseF := by
        have := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hi hk
        omega
      exact (clear_of_not_owns (by wram_omega)).trans (hmemA i hi k hk))
    hfit_allocF (by fits)
  obtain ⟨_, s₃, -, hs₃_eq, hsc_eq, hsc_mod, hs₃_fr, hs₃_freq⟩ := hsc.exists_eq
  -- Phase 2: run in-place binary Yates subset-zeta transform over `baseF`.
  obtain ⟨hyt_safe, hyt⟩ := Yates.natZetaAtProg_spec (w := w) baseF d p.fst.length
    (ovFreq p.fst d) (sum_ovFreq p.fst d).le s₃ (by rw [hs₃_fr]) hfit_allocF (by fits) hs₃_freq
  obtain ⟨_, s₄, -, hs₄_eq, hyt_eq, hyt_mod, hs₄_fr, hs₄_freq⟩ := hyt.exists_eq
  -- Phase 3: allocate output list and answer all `p.snd` queries by complement lookup.
  let outBase := s₄.frontier
  have houtBase_eq : outBase = baseF + 2 ^ d := hs₄_fr.trans hs₃_fr
  let s₅ : Memory.State := ⟨s₄.mem, outBase + (p.snd.length + 1)⟩
  let s₆ : Memory.State := ⟨Function.update s₅.mem outBase p.snd.length, s₅.frontier⟩
  have hfit_allocOut : Fits w (outBase + (p.snd.length + 1)) :=
    hfit_raw.of_le (by omega)
  obtain ⟨hq_safe, hq_ft⟩ := ovQuery_spec p baseF outBase s₆ houtBase_eq rfl
    (Function.update_self _ _ _) hbaseF.ge
    (fun j hj k hk => by
      let addr := 4 + p.fst.length * d + j * d + k
      have hk_d : k < d := hk
      have hlt_base : addr < baseF := by
        have := Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hj hk_d
        omega
      have h0 : s₆.mem addr = s₄.mem addr := Function.update_of_ne (by omega) _ _
      have h1 := hyt_mod.2 addr (by region_omega) (by region_omega)
      have h2 := hsc_mod.2 addr (by region_omega) (by region_omega)
      exact (h0.trans (h1.trans h2)).trans
        ((clear_of_not_owns (by wram_omega)).trans (hmemB j hj k hk)))
    (fun k => (Function.update_of_ne (by region_omega) _ _).trans
      ((hs₄_freq k).trans (sum_powerset_ovFreq p.fst d k)))
    hfit_allocOut (by fits)
  obtain ⟨_, t_end, -, -, hq_eq, -, ht_out0, ht_elem⟩ := hq_ft.exists_eq
  -- Phase 4: discharge `OVZetaSafe` and assemble the total memory-cost bound.
  refine ⟨by
    constructor
    all_goals dsimp -failIfUnchanged only [ovZetaS6, ovZetaS4, ovZetaS3, ovZetaS2, ovZetaS1,
      ovZetaTwoPow, hdr]
    all_goals try rw [hp_post.1]
    all_goals try rw [hp_post.2]
    all_goals try rw [hs₃_eq]
    all_goals try rw [hs₄_eq]
    all_goals
      first
      | exact hp_safe | exact hsc_safe | exact hyt_safe | exact hq_safe | fits, ?_⟩
  have hstep_cost : (2 ^ OV.dim p + 1) + (OV.dim p + 3) * p.fst.length +
      3 * 2 ^ (OV.dim p - 1) * OV.dim p + 2 + (OV.dim p + 3) * p.snd.length ≤ budget := by
    have hpow_le : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1)
    dsimp only [d, budget] at hpow_le ⊢
    nlinarith [Nat.mul_le_mul_right (OV.dim p) hpow_le]
  unfold ovZetaProg
  simp only [pure_bind]
  refine Memory.FramedTriple.mono (hQ := fun _ _ => id) ?_ hstep_cost
  dsimp only [hdr]
  dsimp only [d] at hsc_eq hyt_eq hq_eq hp ⊢
  framed_walk
  refine ⟨outputList_eq_of_mem_getD (by simpa [sharpOV, outBase] using ht_out0)
    (fun j hj => ht_elem j (by simpa [sharpOV] using hj)), ?_⟩
  simp only [sharpOV, List.length_map]
  fits

end OVYatesImpl

/-- **Native width-blind deterministic `Basis.standard` Word-RAM `#OV` solver** via frequency
scatter, reusable binary Yates fast zeta passes (`Algorithms/WordRAM/Yates`), and complement lookup
(`O(|A|(d + 1) + (d + 1) 2^d + |B|(d + 1))` instructions, subquadratic for
`d ≤ (2 - ε) log_2 N`). -/
theorem exists_sharpOV_zeta_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ p => encodeOVFlat p)
        (fun p _ =>
          C * (p.fst.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
            p.snd.length * (OV.dim p + 1) + 1))
        OVFitsWidth
        sharpOV := by
  obtain ⟨r, C₀, prog, hnw, hrf, hcomp⟩ := Internal.exists_standard_list_program_of_realizes
    ovZetaProg_realizes
    (fun p : List (List Bool) × List (List Bool) =>
      (⟨OV.dim p, p.fst.length, p.snd.length⟩ : Internal.OVHeader))
    encodeOVFlat OVFitsWidth
    (fun p => 5 * (p.fst.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
      p.snd.length * (OV.dim p + 1) + 1))
    sharpOV
    (fun p j => by fin_cases j <;> rfl)
    (fun p => by simp)
    (fun p {w} hfit => hfit.of_le (by
      rw [length_encodeOVFlat, Nat.add_mul]
      have hmul : (p.fst.length + p.snd.length + 1) * (OV.dim p + 2) =
          p.fst.length * OV.dim p + p.snd.length * OV.dim p +
            2 * p.fst.length + 2 * p.snd.length + OV.dim p + 2 := by ring
      have hpow : 1 ≤ 2 ^ OV.dim p := Nat.one_le_two_pow
      unfold ovZetaWordBound
      omega))
    (fun _ => by omega)
    (fun p => by
      have h1 : 1 ≤ 2 ^ OV.dim p := Nat.one_le_two_pow
      have h2 : OV.dim p ≤ (OV.dim p + 1) * 2 ^ OV.dim p :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ h1)
      dsimp only
      omega)
    (fun p {w} {_} hfit hS => by
      subst hS
      exact ovZetaProg_spec p hfit)
  refine ⟨r, 5 * C₀, prog, hnw, hrf,
    hcomp.mono (fun _ _ => by rw [mul_left_comm, ← mul_assoc]) (fun _ _ h => h)⟩

/-- **Quantitative subquadratic `#OV` bound (`c < 2`):** whenever
`(OV.dim p : ℝ) ≤ c * Real.logb 2 ((p.fst.length + p.snd.length + 2 : ℕ) : ℝ)`, the Yates `#OV`
work factor is at most `3 * (OV.dim p + 1) * ⌈N ^ max 1 c⌉₊` where `N = |A| + |B| + 2` (and
`max 1 c < 2` whenever `c < 2`). -/
theorem sharpOV_zeta_time_le_rpow (p : List (List Bool) × List (List Bool)) {c : ℝ}
    (hd : (OV.dim p : ℝ) ≤ c * Real.logb 2 ((p.fst.length + p.snd.length + 2 : ℕ) : ℝ)) :
    p.fst.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
        p.snd.length * (OV.dim p + 1) + 1 ≤
      3 * (OV.dim p + 1) * ⌈((p.fst.length + p.snd.length + 2 : ℕ) : ℝ) ^ max (1 : ℝ) c⌉₊ := by
  set d := OV.dim p
  set N := p.fst.length + p.snd.length + 2
  set α : ℝ := max (1 : ℝ) c
  set M : ℕ := ⌈(N : ℝ) ^ α⌉₊
  have hN_ge2 : 2 ≤ N := by omega
  have hN_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_le_M : N ≤ M := Internal.nat_le_ceil_rpow_of_one_le (by omega) (le_max_left _ _)
  have h2d_le_M : 2 ^ d ≤ M := by
    have hreal : ((2 ^ d : ℕ) : ℝ) ≤ (N : ℝ) ^ α :=
      (Internal.two_pow_le_rpow_of_le_logb hN_ge2 hd).trans
        (Real.rpow_le_rpow_of_exponent_le hN_one (le_max_right _ _))
    exact Nat.cast_le.mp (hreal.trans (Nat.le_ceil _))
  have hmul : (d + 1) * 2 ^ d ≤ (d + 1) * M := Nat.mul_le_mul_left _ h2d_le_M
  have hlin : N * (d + 1) ≤ M * (d + 1) := Nat.mul_le_mul_right _ hN_le_M
  have hexp : N * (d + 1) =
      p.fst.length * (d + 1) + p.snd.length * (d + 1) + 2 * d + 2 := by
    dsimp only [N]
    ring
  have hcomm : M * (d + 1) = (d + 1) * M := Nat.mul_comm _ _
  have h3 : 3 * (d + 1) * M = (d + 1) * M + (d + 1) * M + (d + 1) * M := by ring
  omega

end Cslib.Algorithms.WordRAM.OrthogonalVectors
