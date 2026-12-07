/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.Probability.KWiseIndependent.ReducedLimbs
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Computability.WordRAM.Realization.RandomLoop
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Realize

/-!
# Bit-Level Bitstream View and Uniform Bitstream Sampler on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.1, 5.4,
and 5.5, `arXiv:2310.20536v1`). Builds two composable layers directly over `Bitstream` and
`ReducedLimbs`:

1. **Universal bit-level view of `readBitsAt`**: identifies every `k`-bit bitstream read
   (`k ≤ w`) with `packLimbs 1 k` over single-bit reads (`readBitsAt_eq_packLimbs_one`), turns
   multi-limb bitstream reads into Mathlib's `finFunctionFinEquiv` over `extractBits`
   (`finFunctionFinEquiv_extractBits`, `packLimbs_extractBits_eq`,
   `appendEquiv_symm_extractBits`), and proves bit-range and word-range framing
   (`extractBits_congr_mem`, `extractBits_writeBitsAt_of_disjoint`).
2. **Uniform bitstream sampler**: compiles `sampleBitsLoopGenProg` to parameter-free
   (`¬ReadsWidth`) randomized Word-RAM code certified via `RealizesRand .exact`
   (`realizesRand_sampleBitsLoopGen` via `RealizesRand.iterate`), proving that drawing `B`
   independent uniform bits into `[bitOff, bitOff + B)` induces
   `PMF.uniformOfFintype (Fin B → Fin 2)` on `extractBits` (`sampleBitsLoop_law`) while preserving
   every word outside the bitstream and every bit outside `[bitOff, bitOff + B)`
   (`sampleBitsLoop_support`, `sampleBitsLoop_extractBits_of_disjoint`).

The bit-level extraction bridge and `ProbOracleComp` uniform bit sampler are original formalization
infrastructure over `Bitstream`, `ReducedLimbs`, and `RealizesRand.iterate`.

## Main definitions

* `extractBits`: bit-vector view `Fin B → Fin 2` of a bitstream slice.
* `SampleBitEnv`, `encSampleBitEnv`, `sampleBitsLoop`, `sampleBitsLoopGenProg`,
  `SampleBitsLoopPre`: register environment, safety domain, and opaque
  `ProbOracleComp Memory.Op.Result` uniform bit-sampling loop.

## Main results

* `readBitsAt_eq_packLimbs_one`, `finFunctionFinEquiv_extractBits`, `packLimbs_extractBits_eq`,
  `appendEquiv_symm_extractBits`, `extractBits_congr_mem`, `extractBits_writeBitsAt_of_disjoint`:
  bit-level `readBitsAt` decomposition and framing laws.
* `sampleBitsLoop_zero`, `sampleBitsLoopGenProg_apply`, `realizesRand_sampleBitsLoopGen`:
  opaque interface equations and uniform parameter-free `RealizesRand .exact` certificate.
* `sampleBitsLoop_support`, `sampleBitsLoop_extractBits_of_disjoint`, `sampleBitsLoop_law`:
  pathwise validity/frame invariants and exact product-uniformity law.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.Probability

/-! ## Section 1: Universal bit-level view of `readBitsAt` -/

/-- Extract `B` consecutive single bits starting at `bitOff` of `streamBase` as `Fin B → Fin 2`. -/
@[expose] def extractBits (streamBase bitOff B w : ℕ) (mem : ℕ → ℕ) : Fin B → Fin 2 :=
  fun i => ⟨readBitsAt streamBase (bitOff + i.val) 1 w mem, readBitsAt_lt _ _ 1 _ _⟩

private theorem testBit_packLimbs_one {k : ℕ} (f : ℕ → ℕ) (r : ℕ) :
    (packLimbs 1 k f).testBit r = (decide (r < k) && (f r).testBit 0) := by
  have hg := testBit_getLimb 1 (packLimbs 1 k f) r 0
  simp only [Nat.zero_lt_one, decide_true, Bool.true_and, Nat.mul_one, Nat.add_zero] at hg
  rw [← hg]
  by_cases hr : r < k
  · rw [getLimb_packLimbs 1 f hr, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [hr]
  · rw [getLimb_packLimbs_of_ge 1 _ (not_lt.mp hr)]
    simp [hr]

private theorem testBit_zero_readBitsAt_one {base pos w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) :
    (readBitsAt base pos 1 w mem).testBit 0 = (mem (base + pos / w)).testBit (pos % w) := by
  have hb : pos % w < w := Nat.mod_lt _ hw
  have hk0 : min 1 (w - pos % w) = 1 := Nat.min_eq_left (by omega)
  unfold readBitsAt readBitSlice
  simp [hk0]

private theorem finFunctionFinEquiv_val_eq_packLimbs_one {k : ℕ} (f : Fin k → Fin 2) :
    (finFunctionFinEquiv f).val =
      packLimbs 1 k (fun i => if h : i < k then (f ⟨i, h⟩).val else 0) := by
  let g : ℕ → ℕ := fun i => if h : i < k then (f ⟨i, h⟩).val else 0
  have hlt : packLimbs 1 k g < 2 ^ k := by
    simpa only [Nat.mul_one] using packLimbs_lt 1 k g
  suffices h : finFunctionFinEquiv f = ⟨packLimbs 1 k g, hlt⟩ from congrArg Fin.val h
  refine (Equiv.eq_symm_apply finFunctionFinEquiv).mp ?_
  funext b
  ext
  change (f b).val = (packLimbs 1 k g) / 2 ^ b.val % 2
  have hg := getLimb_packLimbs_of_lt 1 (f := g) b.isLt (by simp [g, b.isLt, (f b).isLt])
  rw [getLimb, Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    pow_one] at hg
  dsimp only [g] at hg
  rw [dite_eq_left b.isLt] at hg
  exact hg.symm

/-- Every `k`-bit bitstream read (`k ≤ w`) equals `packLimbs 1 k` over single-bit reads
`readBitsAt base (bitPos + r) 1 w mem`. -/
theorem readBitsAt_eq_packLimbs_one {base bitPos k w : ℕ} (hkw : k ≤ w) (mem : ℕ → ℕ) :
    readBitsAt base bitPos k w mem =
      packLimbs 1 k (fun r => readBitsAt base (bitPos + r) 1 w mem) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [readBitsAt, readBitSlice, packLimbs]
  have hw : 0 < w := lt_of_lt_of_le hk hkw
  refine Nat.eq_of_testBit_eq fun r => ?_
  rw [testBit_packLimbs_one]
  by_cases hr : r < k
  · have hdm : bitPos / w * w + bitPos % w = bitPos := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    simp only [hr, decide_true, Bool.true_and, testBit_zero_readBitsAt_one hw]
    have h := testBit_readBitSlice (base := base) (wOff := bitPos / w)
      (Nat.mod_lt bitPos hw) hkw mem hr
    rwa [hdm] at h
  · simp only [hr, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow ((readBitsAt_lt _ _ k _ _).trans_le
      (Nat.pow_le_pow_right two_pos (not_lt.mp hr)))

/-- Evaluating `finFunctionFinEquiv` on `extractBits streamBase bitOff k w mem` recovers
`readBitsAt streamBase bitOff k w mem` whenever `k ≤ w`. -/
theorem finFunctionFinEquiv_extractBits {streamBase bitOff k w : ℕ} (hkw : k ≤ w)
    (mem : ℕ → ℕ) :
    (finFunctionFinEquiv (extractBits streamBase bitOff k w mem)).val =
      readBitsAt streamBase bitOff k w mem := by
  rw [finFunctionFinEquiv_val_eq_packLimbs_one, readBitsAt_eq_packLimbs_one hkw]
  exact packLimbs_congr fun _ hi => dite_eq_left hi

/-- Packing `L` consecutive `c`-bit reads (`c ≤ w`) via `packLimbs c L` equals
`finFunctionFinEquiv` of the flat `(L * c)`-bit slice
`extractBits streamBase bitOff (L * c) w mem`. -/
theorem packLimbs_extractBits_eq {streamBase bitOff c L w : ℕ} (hc : c ≤ w) (mem : ℕ → ℕ) :
    packLimbs c L (fun m => readBitsAt streamBase (bitOff + m * c) c w mem) =
      (finFunctionFinEquiv (extractBits streamBase bitOff (L * c) w mem)).val := by
  induction L with
  | zero =>
    rw [packLimbs, finFunctionFinEquiv_val_eq_packLimbs_one]
    simp [packLimbs]
  | succ n ih =>
    dsimp only [packLimbs]
    rw [ih, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (readBitsAt_lt _ _ c _ _),
      ← finFunctionFinEquiv_extractBits hc]
    refine Nat.eq_of_testBit_eq fun r => ?_
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft,
      finFunctionFinEquiv_val_eq_packLimbs_one,
      finFunctionFinEquiv_val_eq_packLimbs_one,
      finFunctionFinEquiv_val_eq_packLimbs_one,
      testBit_packLimbs_one, testBit_packLimbs_one, testBit_packLimbs_one]
    by_cases h1 : r < n * c
    · have h2 : r < (n + 1) * c := by
        rw [Nat.succ_mul]
        omega
      simp [h1, h2, not_le.mpr h1, extractBits]
    · have hge : n * c ≤ r := not_lt.mp h1
      by_cases h2 : r < (n + 1) * c
      · have hsub : r - n * c < c := by
          rw [Nat.succ_mul] at h2
          omega
        have hadd : bitOff + n * c + (r - n * c) = bitOff + r := by omega
        simp [h1, hge, h2, hsub, hadd, extractBits]
      · have hsub : ¬ r - n * c < c := by
          rw [Nat.succ_mul] at h2
          omega
        simp [h1, hge, h2, hsub]

/-- Splitting `extractBits streamBase bitOff (A + B) w mem` via `(Fin.appendEquiv A B).symm`
yields the adjacent bit slices `[bitOff, bitOff + A)` and `[bitOff + A, bitOff + A + B)`. -/
theorem appendEquiv_symm_extractBits (streamBase bitOff A B w : ℕ) (mem : ℕ → ℕ) :
    (Fin.appendEquiv A B).symm (extractBits streamBase bitOff (A + B) w mem) =
      (extractBits streamBase bitOff A w mem, extractBits streamBase (bitOff + A) B w mem) := by
  refine Prod.ext (funext fun _ => rfl) (funext fun j => Fin.ext ?_)
  simp only [Fin.appendEquiv, Equiv.coe_fn_symm_mk, extractBits, Fin.val_natAdd, Nat.add_assoc]

/-- `extractBits` over `[bitOff, bitOff + B)` depends only on words in
`[streamBase, streamBase + packedWords totalBits 1 w)` when `bitOff + B ≤ totalBits`. -/
theorem extractBits_congr_mem {streamBase bitOff B w totalBits : ℕ} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (hbd : bitOff + B ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractBits streamBase bitOff B w mem' = extractBits streamBase bitOff B w mem := by
  funext i
  exact Fin.ext (readBitsAt_congr hw (by omega) heq)

/-- Writing `[pos, pos + k)` leaves `extractBits` unchanged on any disjoint bit range
`[bitOff, bitOff + B)`. -/
theorem extractBits_writeBitsAt_of_disjoint {streamBase bitOff B pos k w : ℕ}
    (hw : 0 < w) (hdisj : pos + k ≤ bitOff ∨ bitOff + B ≤ pos) (mem : ℕ → ℕ) (val : ℕ) :
    extractBits streamBase bitOff B w (writeBitsAt streamBase pos k w mem val) =
      extractBits streamBase bitOff B w mem := by
  funext i
  exact Fin.ext (readBitsAt_writeBitsAt_of_disjoint hw (by omega) mem val)

/-! ## Section 2: Uniform bitstream sampler (`sampleBitsLoopGenProg`) -/

/-- Runtime environment for uniform single-bit bitstream sampling. -/
structure SampleBitEnv where
  /-- Base word address of the bitstream. -/
  streamBase : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Upper bound passed to `ProbComp.unifFin` (`1` yields uniform bits in `Fin 2`). -/
  oneConst : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `SampleBitEnv`. -/
@[expose] def encSampleBitEnv : SampleBitEnv ↪ (Fin 3 → ℕ) where
  toFun e
    | ⟨0, _⟩ => e.streamBase
    | ⟨1, _⟩ => e.w
    | ⟨2, _⟩ => e.oneConst
  inj' a b h := by
    cases a
    cases b
    have := congrFun h
    simp only [SampleBitEnv.mk.injEq]
    exact ⟨this 0, this 1, this 2⟩

instance : WordEncoding SampleBitEnv := ⟨3, encSampleBitEnv⟩

private def writeSampledBitDetProg : (SampleBitEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, curBit), coinBit) => do
    writeBitsAtGenProg (⟨env.streamBase, curBit, 1, env.w⟩, coinBit)
    pure (curBit + 1)

private def SampleBitStepPre (w : ℕ) : SampleBitEnv × ℕ → Memory.State → Prop
  | (env, curBit), s =>
    ∃ totalBits,
      env.w = w ∧ curBit < totalBits ∧ Fits w (curBit + 1) ∧
      env.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem realizes_writeSampledBitDet :
    Realizes .exact writeSampledBitDetProg
      (WordEncoding.encode (α := (SampleBitEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (d, _) s => SampleBitStepPre w d s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals (
    rcases d with ⟨⟨env, curBit⟩, coinBit⟩
    obtain ⟨totalBits, hw_eq, hcb_lt, hfit_next, hfr_st⟩ := h
    have hw_pos : 0 < w := pos_of_packedWords_le hmem hfr_st
    dsimp only [BitAccessPre, Fits] at *
    subst hw_eq)
  all_goals first
    | exact Nat.one_lt_two_pow hw_pos.ne'
    | exact ⟨totalBits, rfl, hw_pos, hw_pos, hcb_lt, hfr_st⟩
    | exact hfit_next

private def sampleBitStepGenProg : SampleBitEnv × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (env, curBit) => do
    let coinBit ← Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin env.oneConst)
    OracleComp.liftRight (writeSampledBitDetProg ((env, curBit), coinBit))

private theorem realizesRand_sampleBitStepGen :
    RealizesRand .exact sampleBitStepGenProg
      (WordEncoding.encode (α := SampleBitEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      SampleBitStepPre (fun _ _ => 6) (fun _ _ => 1) := by
  have hcoin : RealizesRand .exact
      (fun (d : SampleBitEnv × ℕ) =>
        Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin d.1.oneConst))
      (WordEncoding.encode (α := SampleBitEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun _ _ _ => True) (fun _ _ => 1) (fun _ _ => 1) :=
    (RealizesRand.coin (WordEncoding.encode (α := SampleBitEnv × ℕ)) ⟨2, by decide⟩).congr
      fun ⟨_, _⟩ => rfl
  have hseq : RealizesRand .exact sampleBitStepGenProg
      (WordEncoding.encode (α := SampleBitEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) _ _ _ :=
    (RealizesRand.bind hcoin realizes_writeSampledBitDet.toRand (fun _ _ => 4) (fun _ _ => 0)).congr
      (p' := sampleBitStepGenProg) fun ⟨_, _⟩ => rfl
  refine hseq.consequence ?_
  intro w ⟨env, curBit⟩ s _ _ ⟨totalBits, hw_eq, hcb_lt, hfit_next, hfr_st⟩
  refine ⟨⟨trivial, fun coinBit s' hsup => ?_⟩, le_rfl, by omega⟩
  rw [RandomizedSpec.run_map, RandomizedSpec.withCoins_run_sample, ProbComp.eval_unifFin,
    PMF.map_comp] at hsup
  obtain ⟨c, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hsup
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨⟨totalBits, hw_eq, hcb_lt, hfit_next, hfr_st⟩, ?_, le_rfl⟩
  simp only [writeSampledBitDetProg, memoryCost_bind', memoryCost_writeBitsAtGenProg,
    memoryCost_pure, Nat.add_zero]
  exact le_rfl

/-- Runtime-bounded loop sampling `fuel` independent bits into `[curBit, curBit + fuel)`. -/
def sampleBitsLoop (env : SampleBitEnv) :
    ℕ → ℕ → ProbOracleComp Memory.Op.Result ℕ
  | 0, curBit => pure curBit
  | n + 1, curBit => sampleBitStepGenProg (env, curBit) >>= sampleBitsLoop env n

/-- Zero-iteration unfolding equation for `sampleBitsLoop`. -/
@[simp] theorem sampleBitsLoop_zero (env : SampleBitEnv) (curBit : ℕ) :
    sampleBitsLoop env 0 curBit = pure curBit := by
  unfold sampleBitsLoop
  rfl

/-- Flat wrapper `((env, bitOff₀), fuel) ↦ sampleBitsLoop env fuel bitOff₀`. -/
def sampleBitsLoopGenProg :
    ((SampleBitEnv × ℕ) × ℕ) → ProbOracleComp Memory.Op.Result ℕ
  | ((env, bitOff₀), fuel) => sampleBitsLoop env fuel bitOff₀

/-- Unfolding equation for `sampleBitsLoopGenProg`. -/
@[simp] theorem sampleBitsLoopGenProg_apply (env : SampleBitEnv) (bitOff₀ fuel : ℕ) :
    sampleBitsLoopGenProg ((env, bitOff₀), fuel) = sampleBitsLoop env fuel bitOff₀ := by
  unfold sampleBitsLoopGenProg
  rfl

/-- Safety domain for `sampleBitsLoopGenProg`. -/
@[expose] def SampleBitsLoopPre (w : ℕ) : (SampleBitEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, bitOff₀), fuel), s =>
    ∃ totalBits,
      env.w = w ∧ bitOff₀ + fuel ≤ totalBits ∧ Fits w (bitOff₀ + fuel) ∧
      env.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem sampleBitStep_run (w : ℕ) (env : SampleBitEnv) (bitOff₀ : ℕ) (s₀ : Memory.State) :
    ((Memory.spec w).toRandomized.withCoins.run (sampleBitStepGenProg (env, bitOff₀)) s₀) =
      (PMF.uniformOfFintype (Fin (env.oneConst + 1))).map fun c =>
        (bitOff₀ + 1,
         ({ mem := writeBitsAt env.streamBase bitOff₀ 1 env.w s₀.mem c.val,
            frontier := s₀.frontier } : Memory.State)) := by
  dsimp only [sampleBitStepGenProg]
  rw [RandomizedSpec.run_bind, RandomizedSpec.run_map, RandomizedSpec.withCoins_run_sample,
    ProbComp.eval_unifFin, PMF.map_comp, PMF.bind_map]
  change _ = (PMF.uniformOfFintype (Fin (env.oneConst + 1))).bind (PMF.pure ∘ _)
  congr 1
  funext c
  dsimp only [Function.comp_apply, writeSampledBitDetProg]
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized]
  unfold Cslib.DataStructure.eval
  rw [clientResult_width, clientState_width, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg]
  rfl

private theorem sampleBitStep_mem_support {w : ℕ} {env : SampleBitEnv} {bitOff₀ b₁ : ℕ}
    {s₀ s₁ : Memory.State}
    (hsup : (b₁, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitStepGenProg (env, bitOff₀)) s₀).support) :
    ∃ c : Fin (env.oneConst + 1),
      b₁ = bitOff₀ + 1 ∧
      s₁ = { mem := writeBitsAt env.streamBase bitOff₀ 1 env.w s₀.mem c.val,
             frontier := s₀.frontier } := by
  rw [sampleBitStep_run] at hsup
  obtain ⟨c, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hsup
  exact ⟨c, (Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩

private theorem sampleBitsLoop_succ_mem_support {w : ℕ} {env : SampleBitEnv} {m bitOff₀ b : ℕ}
    {s₀ s' : Memory.State}
    (hsup : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoop env (m + 1) bitOff₀) s₀).support) :
    ∃ c : Fin (env.oneConst + 1),
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env m (bitOff₀ + 1))
        { mem := writeBitsAt env.streamBase bitOff₀ 1 env.w s₀.mem c.val,
          frontier := s₀.frontier }).support := by
  dsimp only [sampleBitsLoop] at hsup
  rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hsup
  obtain ⟨⟨b₁, s₁⟩, hsup₁, hsup₂⟩ := hsup
  obtain ⟨c, rfl, rfl⟩ := sampleBitStep_mem_support hsup₁
  exact ⟨c, hsup₂⟩

private theorem sampleBitStep_demonicValid {w totalBits : ℕ} {env : SampleBitEnv}
    {bitOff₀ : ℕ} {s₀ : Memory.State} (hw_eq : env.w = w) (hwf₀ : Memory.WellFormed w s₀)
    (hcb_lt : bitOff₀ < totalBits)
    (hfr₀ : env.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (sampleBitStepGenProg (env, bitOff₀)) := by
  have hw_pos : 0 < w := pos_of_packedWords_le hwf₀ hfr₀
  dsimp only [sampleBitStepGenProg]
  rw [← bind_pure_comp, bind_assoc]
  refine (Memory.spec w).toRandomized.demonicValid_sample_bind fun c => ?_
  simp only [pure_bind]
  rw [RandomizedSpec.demonicValid_liftRight_iff, StateTransitionSpec.toRandomized_demonicValid_iff,
    (Memory.spec w).demonicValid_iff_validHistory_runClient]
  dsimp only [writeSampledBitDetProg]
  rw [validHistory_bind']
  exact ⟨(writeBitsAtGenProg_framedTriple (a := ⟨env.streamBase, bitOff₀, 1, env.w⟩) (val := c.val)
    hw_eq hw_pos hcb_lt hwf₀ hfr₀).validHistory, trivial⟩

private theorem sampleBitsLoop_outside_bits {w : ℕ} {env : SampleBitEnv} (hw_pos : 0 < env.w)
    (fuel bitOff₀ : ℕ) (s₀ : Memory.State) :
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env fuel bitOff₀) s₀).support →
      b = bitOff₀ + fuel ∧ s'.frontier = s₀.frontier ∧
      (∀ pos, (pos < bitOff₀ ∨ bitOff₀ + fuel ≤ pos) →
        readBitsAt env.streamBase pos 1 env.w s'.mem =
          readBitsAt env.streamBase pos 1 env.w s₀.mem) := by
  induction fuel generalizing bitOff₀ s₀ with
  | zero =>
    intro b s' hsup
    rw [sampleBitsLoop_zero, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsup
    exact ⟨by omega, rfl, fun _ _ => rfl⟩
  | succ m ih =>
    intro b s' hsup
    obtain ⟨c, hsup₂⟩ := sampleBitsLoop_succ_mem_support hsup
    obtain ⟨hb_eq, hfr_eq, hbits₂⟩ := ih (bitOff₀ + 1) _ b s' hsup₂
    refine ⟨by omega, hfr_eq, fun pos hpos => ?_⟩
    rw [hbits₂ pos (by omega)]
    exact readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega) s₀.mem c.val

private theorem sampleBitsLoop_valid_and_wf {w totalBits : ℕ} {env : SampleBitEnv}
    (hw_eq : env.w = w) (fuel bitOff₀ : ℕ) (s₀ : Memory.State)
    (hwf₀ : Memory.WellFormed w s₀) (hbd : bitOff₀ + fuel ≤ totalBits)
    (hfr₀ : env.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (sampleBitsLoop env fuel bitOff₀) ∧
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env fuel bitOff₀) s₀).support →
      Memory.WellFormed w s' ∧
      (∀ a, ¬(env.streamBase ≤ a ∧ a < env.streamBase + packedWords totalBits 1 w) →
        s'.mem a = s₀.mem a) := by
  have hw_pos : 0 < w := pos_of_packedWords_le hwf₀ hfr₀
  induction fuel generalizing bitOff₀ s₀ with
  | zero =>
    refine ⟨by rw [sampleBitsLoop_zero]; exact StateTransitionSpec.DemonicValid.pure _ _, ?_⟩
    intro b s' hsup
    rw [sampleBitsLoop_zero, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsup
    exact ⟨hwf₀, fun _ _ => rfl⟩
  | succ m ih =>
    have hcb_lt : bitOff₀ < totalBits := by omega
    have hdv_step := sampleBitStep_demonicValid hw_eq hwf₀ hcb_lt hfr₀
    have hstep_wf (c : Fin (env.oneConst + 1)) :
        Memory.WellFormed w
          { mem := writeBitsAt env.streamBase bitOff₀ 1 env.w s₀.mem c.val,
            frontier := s₀.frontier } :=
      ⟨hwf₀.frontier_fits, hw_eq.symm ▸ writeBitsAt_lt_two_pow hw_pos hwf₀.mem_fits c.val⟩
    refine ⟨?_, ?_⟩
    · dsimp only [sampleBitsLoop]
      refine StateTransitionSpec.DemonicValid.bind hdv_step fun b₁ s₁ _ hrun₁ => ?_
      have hsup₁ := (Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁
      obtain ⟨c, rfl, rfl⟩ := sampleBitStep_mem_support hsup₁
      exact (ih (bitOff₀ + 1) _ (hstep_wf c) (by omega) hfr₀).1
    · intro b s' hsup
      obtain ⟨c, hsup₂⟩ := sampleBitsLoop_succ_mem_support hsup
      obtain ⟨hwf', hout₂⟩ := (ih (bitOff₀ + 1) _ (hstep_wf c) (by omega) hfr₀).2 b s' hsup₂
      refine ⟨hwf', fun a ha => ?_⟩
      rw [hout₂ a ha, hw_eq]
      exact writeBitsAt_outside hw_pos hcb_lt s₀.mem c.val ha

/-- Pathwise `DemonicValid` and support invariants (final offset, frontier, well-formedness,
outside-bitstream memory frame, and outside-bit frame) for `sampleBitsLoop`. -/
theorem sampleBitsLoop_support {w totalBits : ℕ} {env : SampleBitEnv}
    (hw_eq : env.w = w) (fuel bitOff₀ : ℕ) (s₀ : Memory.State)
    (hwf₀ : Memory.WellFormed w s₀) (hbd : bitOff₀ + fuel ≤ totalBits)
    (hfr₀ : env.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (sampleBitsLoop env fuel bitOff₀) ∧
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env fuel bitOff₀) s₀).support →
      b = bitOff₀ + fuel ∧
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ a, ¬(env.streamBase ≤ a ∧ a < env.streamBase + packedWords totalBits 1 w) →
        s'.mem a = s₀.mem a) ∧
      (∀ pos, (pos < bitOff₀ ∨ bitOff₀ + fuel ≤ pos) →
        readBitsAt env.streamBase pos 1 w s'.mem =
          readBitsAt env.streamBase pos 1 w s₀.mem) := by
  have hw_pos : 0 < w := pos_of_packedWords_le hwf₀ hfr₀
  obtain ⟨hdv, hwf_out⟩ := sampleBitsLoop_valid_and_wf hw_eq fuel bitOff₀ s₀ hwf₀ hbd hfr₀
  refine ⟨hdv, fun b s' hsup => ?_⟩
  obtain ⟨hb_eq, hfr_eq, hbits⟩ :=
    sampleBitsLoop_outside_bits (hw_eq.symm ▸ hw_pos) fuel bitOff₀ s₀ b s' hsup
  obtain ⟨hwf', hout⟩ := hwf_out b s' hsup
  exact ⟨hb_eq, hfr_eq, hwf', hout, hw_eq ▸ hbits⟩

/-- Every supported outcome of `sampleBitsLoop env fuel bitOff₀` preserves `extractBits` on any
disjoint bit range `[otherOff, otherOff + B)`. -/
theorem sampleBitsLoop_extractBits_of_disjoint {w : ℕ} {env : SampleBitEnv}
    (hw_pos : 0 < env.w) {fuel bitOff₀ otherOff B : ℕ}
    (hdisj : bitOff₀ + fuel ≤ otherOff ∨ otherOff + B ≤ bitOff₀) (s₀ : Memory.State)
    {b : ℕ} {s' : Memory.State}
    (hsup : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoop env fuel bitOff₀) s₀).support) :
    extractBits env.streamBase otherOff B env.w s'.mem =
      extractBits env.streamBase otherOff B env.w s₀.mem := by
  have hkeep := (sampleBitsLoop_outside_bits hw_pos fuel bitOff₀ s₀ b s' hsup).2.2
  funext i
  exact Fin.ext (hkeep (otherOff + i.val) (by omega))

/-- Uniform parameter-free `RealizesRand .exact` certificate for `sampleBitsLoopGenProg`. -/
theorem realizesRand_sampleBitsLoopGen :
    RealizesRand .exact sampleBitsLoopGenProg
      (WordEncoding.encode (α := (SampleBitEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      SampleBitsLoopPre
      (fun ((_, _), fuel) _ => fuel * 7)
      (fun ((_, _), fuel) _ => fuel) := by
  have hloop := RealizesRand.iterate
    (WordEncoding.encode (α := SampleBitEnv))
    (WordEncoding.encode (α := ℕ))
    (loop := sampleBitsLoop)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => 6) (fun _ _ => 1)
    realizesRand_sampleBitStepGen
  refine hloop.consequence ?_
  intro w ⟨⟨env, bitOff₀⟩, fuel⟩ s₀ _ hwf₀ ⟨totalBits, hw_eq, hbd, hfit_end, hfr_st⟩
  refine ⟨fun j hj b s' hsup => ?_, le_rfl, by simp⟩
  obtain ⟨hb_eq, hfr_eq, _, _, _⟩ :=
    (sampleBitsLoop_support hw_eq j bitOff₀ s₀ hwf₀ (by omega) hfr_st).2 b s' hsup
  exact ⟨⟨totalBits, hw_eq, by omega, hfit_end.of_le (by omega), hfr_eq.symm ▸ hfr_st⟩,
    le_rfl, le_rfl⟩

/-- Exact product-uniformity law of `sampleBitsLoop`: sampling `fuel` bits into
`[bitOff₀, bitOff₀ + fuel)` induces `PMF.uniformOfFintype (Fin fuel → Fin 2)`. -/
theorem sampleBitsLoop_law {w : ℕ} {env : SampleBitEnv}
    (hw_pos : 0 < env.w) (hoc_eq : env.oneConst = 1) (fuel bitOff₀ : ℕ) (s₀ : Memory.State) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env fuel bitOff₀) s₀).map
      fun (_, s') => extractBits env.streamBase bitOff₀ fuel env.w s'.mem) =
      PMF.uniformOfFintype (Fin fuel → Fin 2) := by
  induction fuel generalizing bitOff₀ s₀ with
  | zero =>
    ext f
    have hf : f = default := Subsingleton.elim f default
    subst hf
    have hcard : Fintype.card (Fin 0 → Fin 2) = 1 := Fintype.card_unique
    rw [PMF.uniformOfFintype_apply, hcard, Nat.cast_one, inv_one, PMF.map_apply]
    convert ((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env 0 bitOff₀) s₀).tsum_coe
      using 1
    exact tsum_congr fun _ => ite_eq_left (Subsingleton.elim _ _)
  | succ m ih =>
    dsimp only [sampleBitsLoop]
    rw [RandomizedSpec.run_bind, PMF.map_bind, sampleBitStep_run, hoc_eq, PMF.bind_map]
    have hinner (c : Fin 2) :
        let s₁ : Memory.State :=
          { mem := writeBitsAt env.streamBase bitOff₀ 1 env.w s₀.mem c.val,
            frontier := s₀.frontier }
        (((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env m (bitOff₀ + 1)) s₁).map
          fun (_, s') => extractBits env.streamBase bitOff₀ (m + 1) env.w s'.mem) =
        (PMF.uniformOfFintype (Fin m → Fin 2)).map (fun tail => Fin.cases c tail) := by
      intro s₁
      have hcongr :
          (((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env m (bitOff₀ + 1)) s₁).map
            fun (_, s') => extractBits env.streamBase bitOff₀ (m + 1) env.w s'.mem) =
          (((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env m (bitOff₀ + 1)) s₁).map
            ((fun tail => Fin.cases c tail) ∘
              fun (_, s') => extractBits env.streamBase (bitOff₀ + 1) m env.w s'.mem)) := by
        refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ⟨b, s'⟩ hsup => ?_
        have hkeep := (sampleBitsLoop_outside_bits hw_pos m (bitOff₀ + 1) s₁ b s' hsup).2.2
        funext idx
        cases idx using Fin.cases with
        | zero =>
          refine Fin.ext ?_
          dsimp only [Function.comp_apply, Fin.cases_zero, extractBits, Fin.val_zero, Nat.add_zero]
          rw [hkeep bitOff₀ (Or.inl (Nat.lt_succ_self _))]
          exact readBitsAt_writeBitsAt_self _ _ 1 _ _ c.isLt
        | succ k =>
          dsimp only [Function.comp_apply, Fin.cases_succ, extractBits, Fin.val_succ]
          congr 2
          omega
      rw [hcongr, ← PMF.map_comp, ih (bitOff₀ + 1) s₁]
    have hbind_eq :
        ((PMF.uniformOfFintype (Fin 2)).bind fun c =>
          (((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env m (bitOff₀ + 1))
            { mem := writeBitsAt env.streamBase bitOff₀ 1 env.w s₀.mem c.val,
              frontier := s₀.frontier }).map
            fun (_, s') => extractBits env.streamBase bitOff₀ (m + 1) env.w s'.mem)) =
        ((PMF.uniformOfFintype (Fin 2)).bind fun c =>
          (PMF.uniformOfFintype (Fin m → Fin 2)).map (fun tail => Fin.cases c tail)) := by
      congr 1
      funext c
      exact hinner c
    dsimp only [Function.comp_def]
    rw [hbind_eq, Cslib.Probability.PMF.uniformOfFintype_bind_map]
    exact PMF.uniformOfFintype_map_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin 2)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample

end
