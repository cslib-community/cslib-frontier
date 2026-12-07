/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.DynamicMatching
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Computability.WordRAM.Realization.RandomLoop
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Realize
import Mathlib.GroupTheory.Perm.Option

/-!
# Fisher–Yates Uniform Matching-Scheme Sampler over a Bitstream on the Word RAM

Intermediate Word-RAM realization building block toward `#5349` ([LiLiangYuZhou2024], Section 5.2,
`arXiv:2310.20536v1`, PDF pp. 27–28 / printed pp. 26–27). Over `Bitstream` (`readBitsAtGenProg`,
`writeBitsAtGenProg`), this module compiles an inside-out Fisher–Yates sampler (`sampleSchemeLoop`)
drawing `U'` independent uniform permutations on `Fin (U' + n')` into a bitstream in
`O(U' * (U' + n'))` operations and `U' * (U' + n')` `rand` calls, certified as a parameter-free
(`¬ReadsWidth`) randomized Word-RAM program via `RealizesRand .exact`
(`realizesRand_sampleSchemeLoopGen`) targeting `DynamicMatching.schemePMF U' n'`
(`sampleScheme_law`, `sampleScheme_eq_schemePMF`).

The bitstream permutation slice predicate, `noncomputable` specification extractors, and inside-out
Fisher–Yates realization are original formalization infrastructure adapting the scheme-sampling
step of [LiLiangYuZhou2024, Section 5.2] to the Word RAM. `extractPerm` and `extractScheme` are
`noncomputable` pure specification extractors, not executable Word-RAM routines; lookup tables,
leaf minimaps, and outer dictionary layers remain for downstream steps toward `#5349`.

## Main definitions

* `IsPermSlice`, `extractPerm`, `extractScheme`: permutation slice predicate and pure
  `noncomputable` extractors targeting `DynamicMatching.Scheme`.
* `FySchemeEnv`, `encFySchemeEnv`, `sampleSchemeLoop`, `SampleSchemeLoopPre`: register environment,
  sampling loop, and safety domain.

## Main results

* `extractPerm_of_isPermSlice`, `extractPerm_congr`: specification and congruence for `extractPerm`.
* `sampleSchemeLoop_zero`, `sampleSchemeLoop_support`: zero-fuel equation and pathwise
  `DemonicValid`, return offset, frontier/well-formedness preservation, outside-block and
  disjoint-bit-interval framing, and `IsPermSlice` support.
* `realizesRand_sampleSchemeLoopGen`: parameter-free `RealizesRand .exact` certificate.
* `sampleScheme_law`, `sampleScheme_eq_schemePMF`: product-uniform law and `schemePMF` equality.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream Cslib.Probability

private def fyStepEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  (Equiv.prodCongr finSuccEquivLast (Equiv.inv _)).trans
    (Equiv.Perm.decomposeOption.symm.trans
      ((Equiv.permCongr finSuccEquivLast.symm).trans (Equiv.inv _)))

private theorem fyStepEquiv_apply {m : ℕ} (c : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (x : Fin (m + 1)) :
    fyStepEquiv m (c, σ) x =
      finSuccEquivLast.symm
        (σ.optionCongr (Equiv.swap none (finSuccEquivLast c) (finSuccEquivLast x))) := by
  have hopt (y : Option (Fin m)) : (Equiv.optionCongr σ⁻¹).symm y = Option.map σ y := by
    cases y <;> rfl
  simp [fyStepEquiv, Equiv.Perm.mul_def, Equiv.permCongr_def, hopt]

/-- Memory slice predicate: `m` consecutive `elemBits`-bit entries at `(base, bitOff)` store
`(σ k).val` for `k : Fin m`. -/
@[expose] def IsPermSlice (base bitOff elemBits w m : ℕ) (σ : Equiv.Perm (Fin m)) (mem : ℕ → ℕ) :
    Prop :=
  ∀ k : Fin m, readBitsAt base (bitOff + k.val * elemBits) elemBits w mem = (σ k).val

/-- Total `noncomputable` specification extractor recovering `σ` at `(base, bitOff)` whenever
`IsPermSlice` holds, and returning `1` otherwise. -/
noncomputable def extractPerm (base bitOff elemBits w m : ℕ) (mem : ℕ → ℕ) : Equiv.Perm (Fin m) :=
  open Classical in
  if h : ∃ σ : Equiv.Perm (Fin m), IsPermSlice base bitOff elemBits w m σ mem then
    Classical.choose h
  else 1

/-- If `mem` satisfies `IsPermSlice` for `σ`, then `extractPerm` recovers `σ`. -/
theorem extractPerm_of_isPermSlice {base bitOff elemBits w m : ℕ} {mem : ℕ → ℕ}
    {σ : Equiv.Perm (Fin m)} (hσ : IsPermSlice base bitOff elemBits w m σ mem) :
    extractPerm base bitOff elemBits w m mem = σ := by
  classical
  have hex : ∃ σ' : Equiv.Perm (Fin m), IsPermSlice base bitOff elemBits w m σ' mem := ⟨σ, hσ⟩
  unfold extractPerm
  rw [dite_eq_left hex]
  ext k
  exact (Classical.choose_spec hex k).symm.trans (hσ k)

/-- `extractPerm` depends only on the `m` `elemBits`-bit entries starting at `(base, bitOff)`. -/
theorem extractPerm_congr {base bitOff elemBits w m : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (heq : ∀ k : Fin m,
      readBitsAt base (bitOff + k.val * elemBits) elemBits w mem₁ =
        readBitsAt base (bitOff + k.val * elemBits) elemBits w mem₂) :
    extractPerm base bitOff elemBits w m mem₁ = extractPerm base bitOff elemBits w m mem₂ := by
  classical
  have his (σ : Equiv.Perm (Fin m)) :
      IsPermSlice base bitOff elemBits w m σ mem₁ ↔ IsPermSlice base bitOff elemBits w m σ mem₂ :=
    forall_congr' fun k => by rw [heq k]
  by_cases hex : ∃ σ, IsPermSlice base bitOff elemBits w m σ mem₁
  · obtain ⟨σ, hσ⟩ := hex
    rw [extractPerm_of_isPermSlice hσ, extractPerm_of_isPermSlice ((his σ).mp hσ)]
  · unfold extractPerm
    rw [dite_eq_right hex, dite_eq_right fun ⟨σ, hσ⟩ => hex ⟨σ, (his σ).mpr hσ⟩]

/-- Total `noncomputable` `DynamicMatching.Scheme U' n'` specification extractor from `U'`
consecutive permutations of length `U' + n'` starting at `(base, schemeBitOff)`. -/
@[expose] noncomputable def extractScheme (base schemeBitOff elemBits w U' n' : ℕ) (mem : ℕ → ℕ) :
    DynamicMatching.Scheme U' n' :=
  fun a : Fin U' =>
    extractPerm base (schemeBitOff + a.val * ((U' + n') * elemBits)) elemBits w (U' + n') mem

/-- Runtime environment for sampling `U'` independent permutations of length `permLen = U' + n'`
into a unified bitstream. -/
structure FySchemeEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Length `U' + n'` of each permutation. -/
  permLen : ℕ
  /-- Bit width per permutation entry (`0 < elemBits ≤ w`). -/
  elemBits : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FySchemeEnv`: word 0 = `w`, word 1 = `streamBase`,
word 2 = `permLen`, word 3 = `elemBits`. -/
word_enc_structure encFySchemeEnv : FySchemeEnv where
  w : wordWords, streamBase : wordWords, permLen : wordWords, elemBits : wordWords
instance : WordEncoding FySchemeEnv := ⟨4, encFySchemeEnv⟩

private def StreamDomain (w : ℕ) (senv : FySchemeEnv) (endBit : ℕ) (s : Memory.State) : Prop :=
  ∃ totalBits, senv.w = w ∧ 0 < senv.elemBits ∧ senv.elemBits ≤ w ∧
    endBit ≤ totalBits ∧ Fits w totalBits ∧ senv.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem StreamDomain.mono {w end₁ end₂ : ℕ} {senv : FySchemeEnv} {s s' : Memory.State}
    (h : StreamDomain w senv end₂ s) (hle : end₁ ≤ end₂) (hfr : s'.frontier = s.frontier) :
    StreamDomain w senv end₁ s' :=
  let ⟨tb, h1, h2, h3, h4, h5, h6⟩ := h
  ⟨tb, h1, h2, h3, hle.trans h4, h5, hfr.symm ▸ h6⟩

private def fySwapDetProg : ((FySchemeEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((senv, permBitOff), i), j) => do
    let offI ← pure (permBitOff + i * senv.elemBits)
    if j < i then
      let offJ ← pure (permBitOff + j * senv.elemBits)
      let oldVal ← readBitsAtGenProg ⟨senv.streamBase, offJ, senv.elemBits, senv.w⟩
      writeBitsAtGenProg (⟨senv.streamBase, offI, senv.elemBits, senv.w⟩, oldVal)
      writeBitsAtGenProg (⟨senv.streamBase, offJ, senv.elemBits, senv.w⟩, i)
      pure (i + 1)
    else
      writeBitsAtGenProg (⟨senv.streamBase, offI, senv.elemBits, senv.w⟩, i)
      pure (i + 1)

private theorem realizes_fySwapDet :
    Realizes .exact fySwapDetProg WordEncoding.encode WordEncoding.encode
      (fun w (((senv, permBitOff), i), j) s =>
        j ≤ i ∧ StreamDomain w senv (permBitOff + (i + 1) * senv.elemBits) s)
      (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals (
    rcases d with ⟨⟨⟨⟨w', streamBase, permLen, elemBits⟩, permBitOff⟩, i⟩, j⟩
    obtain ⟨hji, totalBits, hw_eq, heb, hebw, hbd, hfit_tb, hfr⟩ := h
    dsimp only at hw_eq heb hebw hbd hfr
    subst w'
    have hw : 0 < w := lt_of_lt_of_le heb hebw
    have hi1_lt : i + 1 < 2 ^ w :=
      ((Nat.le_mul_of_pos_right (i + 1) heb).trans (by omega)).trans_lt hfit_tb
    have hoffI_lt : permBitOff + i * elemBits < totalBits := by
      rw [Nat.succ_mul] at hbd
      omega
    have hj_eb : j * elemBits ≤ i * elemBits := Nat.mul_le_mul_right _ hji
    have hoffJ_lt : permBitOff + j * elemBits < totalBits := by omega
    dsimp only [BitAccessPre, Fits] at *)
  all_goals first
    | omega
    | exact ⟨totalBits, rfl, hw, hebw, hoffJ_lt, hfr⟩
    | exact ⟨totalBits, rfl, hw, hebw, hoffI_lt, hfr⟩
    | (rw [clientState_readBitsAtGenProg]
       exact ⟨totalBits, rfl, hw, hebw, hoffI_lt, hfr⟩)
    | (rw [clientState_readBitsAtGenProg, clientState_writeBitsAtGenProg]
       exact ⟨totalBits, rfl, hw, hebw, hoffJ_lt, hfr⟩)

private theorem memoryCost_fySwapDetProg_le (d : FySchemeEnv × ℕ) (i j : ℕ) (s : Memory.State) :
    memoryCost (fySwapDetProg ((d, i), j)) s ≤ 10 := by
  dsimp only [fySwapDetProg]
  split_ifs <;> simp [-bind_pure_comp, memoryCost_bind', memoryCost_pure,
    memoryCost_readBitsAtGenProg, memoryCost_writeBitsAtGenProg]

private def fySwapMem (senv : FySchemeEnv) (permBitOff i j w : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let offI := permBitOff + i * senv.elemBits
  if j < i then
    let offJ := permBitOff + j * senv.elemBits
    writeBitsAt senv.streamBase offJ senv.elemBits w
      (writeBitsAt senv.streamBase offI senv.elemBits w mem
        (readBitsAt senv.streamBase offJ senv.elemBits w mem)) i
  else writeBitsAt senv.streamBase offI senv.elemBits w mem i

private theorem fySwapDet_framedTriple {w totalBits permBitOff i : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (heb : 0 < senv.elemBits)
    (hebw : senv.elemBits ≤ w) (hbd : permBitOff + (i + 1) * senv.elemBits ≤ totalBits)
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : senv.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) (c : Fin (i + 1)) :
    Memory.FramedTriple w s₀ (fySwapDetProg (((senv, permBitOff), i), c.val)) 10
      (Set.Ico senv.streamBase (senv.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = i + 1 ∧ t = ⟨fySwapMem senv permBitOff i c.val w s₀.mem, s₀.frontier⟩ := by
  have hw : 0 < w := lt_of_lt_of_le heb hebw
  have hoffI_lt : permBitOff + i * senv.elemBits < totalBits := by
    rw [Nat.succ_mul] at hbd
    omega
  have hj_eb : c.val * senv.elemBits ≤ i * senv.elemBits :=
    Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp c.isLt)
  have hoffJ_lt : permBitOff + c.val * senv.elemBits < totalBits := by omega
  dsimp only [fySwapDetProg, fySwapMem]
  simp only [pure_bind]
  rw [hw_eq]
  set aI : BitAccess := ⟨senv.streamBase, permBitOff + i * senv.elemBits, senv.elemBits, w⟩
  by_cases hlt : c.val < i
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    set aJ : BitAccess := ⟨senv.streamBase, permBitOff + c.val * senv.elemBits, senv.elemBits, w⟩
    set oldVal := readBitsAt senv.streamBase aJ.bitPos senv.elemBits w s₀.mem
    have hr := readBitsAtGenProg_framedTriple (totalBits := totalBits) (a := aJ) (s := s₀)
      rfl hw hoffJ_lt hfr₀
    have hw1 := writeBitsAtGenProg_framedTriple (totalBits := totalBits) (a := aI) (val := oldVal)
      (s := s₀) rfl hebw hoffI_lt hwf₀ hfr₀
    set s₁ : Memory.State := ⟨writeBitsAt senv.streamBase aI.bitPos senv.elemBits w s₀.mem oldVal,
      s₀.frontier⟩
    have hw2 := writeBitsAtGenProg_framedTriple (totalBits := totalBits) (a := aJ) (val := i)
      (s := s₁) rfl hebw hoffJ_lt
      ⟨hwf₀.frontier_fits, writeBitsAt_lt_two_pow hebw hwf₀.mem_fits oldVal⟩ hfr₀
    rw [show (10 : ℕ) = 2 + (4 + (4 + 0)) from rfl]
    refine FramedTriple.bind_same (FramedTriple.mono
      (FramedTriple.frame_mono hr (Set.empty_subset _)) le_rfl fun _ _ ⟨hr₁, ht₁⟩ => ?_)
    subst hr₁ ht₁
    refine FramedTriple.bind_same (FramedTriple.mono hw1 le_rfl fun _ _ ht₂ => ?_)
    subst ht₂
    exact FramedTriple.bind_same (FramedTriple.mono hw2 le_rfl fun _ _ ht₃ =>
      ht₃ ▸ FramedTriple.pure ⟨rfl, rfl⟩)
  · rw [ite_eq_right hlt, ite_eq_right hlt]
    have hw1 := writeBitsAtGenProg_framedTriple (totalBits := totalBits) (a := aI) (val := i)
      (s := s₀) rfl hebw hoffI_lt hwf₀ hfr₀
    exact FramedTriple.mono (FramedTriple.bind_same (c₂ := 0) (FramedTriple.mono hw1 le_rfl
      fun _ _ ht₁ => ht₁ ▸ FramedTriple.pure ⟨rfl, rfl⟩)) (by omega) fun _ _ h => h

private theorem fySwapMem_isPermSlice {w permBitOff i : ℕ} {senv : FySchemeEnv} {mem : ℕ → ℕ}
    {σ : Equiv.Perm (Fin i)} (hw : 0 < w) (hi_pow : i + 1 ≤ 2 ^ senv.elemBits)
    (hslice : IsPermSlice senv.streamBase permBitOff senv.elemBits w i σ mem) (c : Fin (i + 1)) :
    IsPermSlice senv.streamBase permBitOff senv.elemBits w (i + 1) (fyStepEquiv i (c, σ))
      (fySwapMem senv permBitOff i c.val w mem) := by
  intro k
  dsimp only [fySwapMem]
  have hi_lt : i < 2 ^ senv.elemBits := Nat.lt_of_succ_le hi_pow
  have hdisj {a b : ℕ} (hab : a ≠ b) :
      permBitOff + a * senv.elemBits + senv.elemBits ≤ permBitOff + b * senv.elemBits ∨
      permBitOff + b * senv.elemBits + senv.elemBits ≤ permBitOff + a * senv.elemBits := by
    rcases lt_or_gt_of_ne hab with h1 | h2
    · left
      have := Nat.mul_le_mul_right senv.elemBits h1
      rw [Nat.succ_mul] at this
      omega
    · right
      have := Nat.mul_le_mul_right senv.elemBits h2
      rw [Nat.succ_mul] at this
      omega
  cases c using Fin.lastCases with
  | last =>
    rw [Fin.val_last, ite_eq_right (lt_irrefl i)]
    cases k using Fin.lastCases with
    | last =>
      rw [fyStepEquiv_apply]
      simp [readBitsAt_writeBitsAt_self _ _ _ _ _ hi_lt]
    | cast k =>
      rw [fyStepEquiv_apply, Fin.val_castSucc,
        readBitsAt_writeBitsAt_of_disjoint hw (hdisj (Nat.ne_of_gt k.isLt))]
      simpa using hslice k
  | cast j =>
    rw [Fin.val_castSucc, ite_eq_left j.isLt, hslice j]
    cases k using Fin.lastCases with
    | last =>
      rw [fyStepEquiv_apply, Fin.val_last,
        readBitsAt_writeBitsAt_of_disjoint hw (hdisj (Nat.ne_of_lt j.isLt)),
        readBitsAt_writeBitsAt_self _ _ _ _ _ ((σ j).isLt.trans hi_lt)]
      simp
    | cast k =>
      rw [fyStepEquiv_apply, Fin.val_castSucc]
      by_cases hkj : k = j
      · subst hkj
        rw [readBitsAt_writeBitsAt_self _ _ _ _ _ hi_lt]
        simp
      · rw [readBitsAt_writeBitsAt_of_disjoint hw (hdisj (Fin.val_ne_of_ne (Ne.symm hkj))),
          readBitsAt_writeBitsAt_of_disjoint hw (hdisj (Nat.ne_of_gt k.isLt)), hslice k]
        simp [Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none k)
          ((Option.some_injective _).ne hkj)]

private theorem fySwapMem_disjoint {w permBitOff i : ℕ} {senv : FySchemeEnv} {mem : ℕ → ℕ}
    (hw : 0 < w) (c : Fin (i + 1)) {pos k : ℕ}
    (hpos : pos + k ≤ permBitOff ∨ permBitOff + (i + 1) * senv.elemBits ≤ pos) :
    readBitsAt senv.streamBase pos k w (fySwapMem senv permBitOff i c.val w mem) =
      readBitsAt senv.streamBase pos k w mem := by
  have hci : c.val ≤ i := Nat.lt_succ_iff.mp c.isLt
  have hdisj {idx : ℕ} (hidx : idx ≤ i) :
      permBitOff + idx * senv.elemBits + senv.elemBits ≤ pos ∨
      pos + k ≤ permBitOff + idx * senv.elemBits :=
    hpos.elim (fun h => .inr (by omega)) fun h => .inl (by
      have := Nat.mul_le_mul_right senv.elemBits (Nat.add_le_add_right hidx 1)
      rw [Nat.succ_mul] at this
      omega)
  dsimp only [fySwapMem]
  split_ifs
  · rw [readBitsAt_writeBitsAt_of_disjoint hw (hdisj hci),
      readBitsAt_writeBitsAt_of_disjoint hw (hdisj le_rfl)]
  · exact readBitsAt_writeBitsAt_of_disjoint hw (hdisj le_rfl) _ _

private theorem fySwapMem_wf_and_frame {w totalBits permBitOff i : ℕ} {senv : FySchemeEnv}
    {mem : ℕ → ℕ} (heb : 0 < senv.elemBits) (hebw : senv.elemBits ≤ w)
    (hbd : permBitOff + (i + 1) * senv.elemBits ≤ totalBits)
    (hmem : ∀ a, mem a < 2 ^ w) (c : Fin (i + 1)) :
    (∀ a, fySwapMem senv permBitOff i c.val w mem a < 2 ^ w) ∧
    (∀ a, ¬(senv.streamBase ≤ a ∧ a < senv.streamBase + packedWords totalBits 1 w) →
      fySwapMem senv permBitOff i c.val w mem a = mem a) := by
  have hw : 0 < w := lt_of_lt_of_le heb hebw
  have hci : c.val ≤ i := Nat.lt_succ_iff.mp c.isLt
  have hoffI_lt : permBitOff + i * senv.elemBits < totalBits := by
    rw [Nat.succ_mul] at hbd
    omega
  have hoffJ_lt : permBitOff + c.val * senv.elemBits < totalBits := by
    have := Nat.mul_le_mul_right senv.elemBits hci
    omega
  dsimp only [fySwapMem]
  split_ifs
  · exact ⟨fun a => writeBitsAt_lt_two_pow hebw (writeBitsAt_lt_two_pow hebw hmem _) _ a,
      fun a ha => by
        rw [writeBitsAt_outside hw hoffJ_lt _ _ ha, writeBitsAt_outside hw hoffI_lt _ _ ha]⟩
  · exact ⟨fun a => writeBitsAt_lt_two_pow hebw hmem _ a,
      fun a ha => writeBitsAt_outside hw hoffI_lt _ _ ha⟩

private def fyStepGenProg : (FySchemeEnv × ℕ) × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (d, i) =>
    (Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin i)) >>= fun j =>
      OracleComp.liftRight (fySwapDetProg ((d, i), j))

private theorem realizesRand_fyStepGen :
    RealizesRand .exact fyStepGenProg WordEncoding.encode WordEncoding.encode
      (fun w ((senv, permBitOff), i) s =>
        StreamDomain w senv (permBitOff + (i + 1) * senv.elemBits) s)
      (fun _ _ => 12) (fun _ _ => 1) := by
  have hcoin : RealizesRand .exact
      (fun x : (FySchemeEnv × ℕ) × ℕ => Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin x.2))
      (WordEncoding.encode (α := (FySchemeEnv × ℕ) × ℕ)) WordEncoding.encode
      (fun _ _ _ => True) (fun _ _ => 1) (fun _ _ => 1) :=
    (RealizesRand.coin (WordEncoding.encode (α := (FySchemeEnv × ℕ) × ℕ)) ⟨5, by decide⟩).congr
      fun ⟨d, i⟩ => congrArg (fun n => Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin n))
        (appendWords_natAdd (WordEncoding.encode (α := FySchemeEnv × ℕ)) wordWords (d, i) 0)
  have hseq := (RealizesRand.bind hcoin realizes_fySwapDet.toRand (fun _ _ => 10)
    (fun _ _ => 0)).congr (p' := fyStepGenProg) fun ⟨_, _⟩ => rfl
  refine hseq.consequence fun w ⟨⟨senv, permBitOff⟩, i⟩ s _ _ hdom =>
    ⟨⟨trivial, fun j s' hsup => ?_⟩, le_rfl, by omega⟩
  rw [RandomizedSpec.run_map, RandomizedSpec.withCoins_run_sample, ProbComp.eval_unifFin,
    PMF.map_comp] at hsup
  obtain ⟨c, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hsup
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  refine ⟨⟨Nat.lt_succ_iff.mp c.isLt, hdom⟩, ?_, le_rfl⟩
  have := memoryCost_fySwapDetProg_le (senv, permBitOff) i c.val s
  omega

private theorem fyStep_run_eq {w permBitOff i : ℕ} {senv : FySchemeEnv} {s₀ : Memory.State}
    (hw_eq : senv.w = w) :
    ((Memory.spec w).toRandomized.withCoins.run (fyStepGenProg ((senv, permBitOff), i)) s₀) =
      (PMF.uniformOfFintype (Fin (i + 1))).map fun c : Fin (i + 1) =>
        (i + 1, (⟨fySwapMem senv permBitOff i c.val w s₀.mem, s₀.frontier⟩ : Memory.State)) := by
  dsimp only [fyStepGenProg]
  rw [RandomizedSpec.run_bind, RandomizedSpec.run_map, RandomizedSpec.withCoins_run_sample,
    ProbComp.eval_unifFin, PMF.map_comp, PMF.bind_map]
  change _ = (PMF.uniformOfFintype (Fin (i + 1))).bind (PMF.pure ∘ _)
  congr 1
  funext c
  dsimp only [Function.comp_apply]
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized]
  unfold Cslib.DataStructure.eval
  rw [clientResult_width, clientState_width]
  dsimp only [fySwapDetProg, fySwapMem]
  rw [hw_eq]
  split_ifs
  · simp only [pure_bind, client_simps, clientResult_readBitsAtGenProg]
    rw [clientState_readBitsAtGenProg, clientState_writeBitsAtGenProg,
      clientState_writeBitsAtGenProg]
  · simp only [pure_bind, client_simps]
    rw [clientState_writeBitsAtGenProg]

private theorem fyStep_demonicValid {w totalBits permBitOff i : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (heb : 0 < senv.elemBits)
    (hebw : senv.elemBits ≤ w) (hbd : permBitOff + (i + 1) * senv.elemBits ≤ totalBits)
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : senv.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (fyStepGenProg ((senv, permBitOff), i)) := by
  dsimp only [fyStepGenProg]
  rw [← bind_pure_comp, bind_assoc]
  refine (Memory.spec w).toRandomized.demonicValid_sample_bind fun c => ?_
  simp only [pure_bind]
  rw [RandomizedSpec.demonicValid_liftRight_iff,
    StateTransitionSpec.toRandomized_demonicValid_iff,
    (Memory.spec w).demonicValid_iff_validHistory_runClient]
  exact (framedTriple_iff.mp (fySwapDet_framedTriple hw_eq heb hebw hbd hwf₀ hfr₀ c)).1

private def samplePermLoop (d : FySchemeEnv × ℕ) : ℕ → ℕ → ProbOracleComp Memory.Op.Result ℕ
  | 0, curIdx => pure curIdx
  | n + 1, curIdx => fyStepGenProg (d, curIdx) >>= samplePermLoop d n

private theorem samplePermLoop_succ_right (d : FySchemeEnv × ℕ) :
    ∀ (m a : ℕ), samplePermLoop d (m + 1) a =
      samplePermLoop d m a >>= fun b => fyStepGenProg (d, b)
  | 0, _ => by simp [samplePermLoop]
  | m + 1, a => by
    dsimp only [samplePermLoop]
    rw [bind_assoc]
    congr 1
    funext b
    exact samplePermLoop_succ_right d m b

private theorem samplePermLoop_support_pure {w permBitOff fuel idx₀ : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (hw : 0 < w) :
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (samplePermLoop (senv, permBitOff) fuel idx₀) s₀).support →
      b = fuel + idx₀ ∧ s'.frontier = s₀.frontier ∧
      (∀ pos k, (pos + k ≤ permBitOff ∨ permBitOff + (fuel + idx₀) * senv.elemBits ≤ pos) →
        readBitsAt senv.streamBase pos k w s'.mem =
          readBitsAt senv.streamBase pos k w s₀.mem) ∧
      (∀ σ, fuel + idx₀ ≤ 2 ^ senv.elemBits →
        IsPermSlice senv.streamBase permBitOff senv.elemBits w idx₀ σ s₀.mem →
        IsPermSlice senv.streamBase permBitOff senv.elemBits w (fuel + idx₀)
          (extractPerm senv.streamBase permBitOff senv.elemBits w (fuel + idx₀) s'.mem)
          s'.mem) := by
  induction fuel generalizing idx₀ s₀ with
  | zero =>
    intro b s' hsup
    dsimp only [samplePermLoop] at hsup
    rw [RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsup
    refine ⟨by omega, rfl, fun _ _ _ => rfl, ?_⟩
    rw [Nat.zero_add]
    intro σ _ hσ
    rw [extractPerm_of_isPermSlice hσ]
    exact hσ
  | succ m ih =>
    intro b s' hsup
    dsimp only [samplePermLoop] at hsup
    rw [RandomizedSpec.run_bind, fyStep_run_eq hw_eq, PMF.mem_support_bind_iff] at hsup
    obtain ⟨⟨b₁, s₁⟩, hs₁, hs₂⟩ := hsup
    rw [PMF.mem_support_map_iff] at hs₁
    obtain ⟨c, _, heq⟩ := hs₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hb_eq, hfr_eq, hbits₂, hsl₂⟩ := ih b s' hs₂
    refine ⟨by omega, hfr_eq, fun pos k hpos => ?_, ?_⟩
    · rw [Nat.succ_add] at hpos
      rw [hbits₂ pos k hpos]
      refine fySwapMem_disjoint hw c (hpos.imp id fun hge => ?_)
      rw [Nat.succ_eq_add_one] at hge
      have := Nat.mul_le_mul_right senv.elemBits (show idx₀ + 1 ≤ m + idx₀ + 1 by omega)
      omega
    · rw [Nat.succ_add]
      exact fun σ hpow hσ => hsl₂ (fyStepEquiv idx₀ (c, σ)) hpow
        (fySwapMem_isPermSlice hw (by omega) hσ c)

private theorem samplePermLoop_valid_frame {w totalBits permBitOff fuel idx₀ : ℕ}
    {senv : FySchemeEnv} {s₀ : Memory.State} (hw_eq : senv.w = w) (heb : 0 < senv.elemBits)
    (hebw : senv.elemBits ≤ w) (hwf₀ : Memory.WellFormed w s₀)
    (hbd : permBitOff + (fuel + idx₀) * senv.elemBits ≤ totalBits)
    (hfr₀ : senv.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (samplePermLoop (senv, permBitOff) fuel idx₀) ∧
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (samplePermLoop (senv, permBitOff) fuel idx₀) s₀).support →
      Memory.WellFormed w s' ∧
      ∀ a, ¬(senv.streamBase ≤ a ∧ a < senv.streamBase + packedWords totalBits 1 w) →
        s'.mem a = s₀.mem a := by
  induction fuel generalizing idx₀ s₀ with
  | zero =>
    refine ⟨StateTransitionSpec.DemonicValid.pure _ _, fun b s' hsup => ?_⟩
    dsimp only [samplePermLoop] at hsup
    rw [RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsup
    exact ⟨hwf₀, fun _ _ => rfl⟩
  | succ m ih =>
    have hbd1 : permBitOff + (idx₀ + 1) * senv.elemBits ≤ totalBits := by
      have := Nat.mul_le_mul_right senv.elemBits (show idx₀ + 1 ≤ m + 1 + idx₀ by omega)
      omega
    have hdv1 := fyStep_demonicValid hw_eq heb hebw hbd1 hwf₀ hfr₀
    have hsup1 {b₁ s₁} (hs : (b₁, s₁) ∈ ((Memory.spec w).toRandomized.withCoins.run
        (fyStepGenProg ((senv, permBitOff), idx₀)) s₀).support) :
        ∃ c : Fin (idx₀ + 1), b₁ = idx₀ + 1 ∧
          s₁ = ⟨fySwapMem senv permBitOff idx₀ c.val w s₀.mem, s₀.frontier⟩ ∧
          Memory.WellFormed w s₁ := by
      rw [fyStep_run_eq hw_eq, PMF.mem_support_map_iff] at hs
      obtain ⟨c, _, heq⟩ := hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨c, rfl, rfl, hwf₀.frontier_fits,
        (fySwapMem_wf_and_frame heb hebw hbd1 hwf₀.mem_fits c).1⟩
    have hbd_next : permBitOff + (m + (idx₀ + 1)) * senv.elemBits ≤ totalBits := by
      rw [Nat.succ_add] at hbd
      exact hbd
    refine ⟨StateTransitionSpec.DemonicValid.bind hdv1 fun _ _ _ hrun₁ => ?_, fun b s' hsup => ?_⟩
    · obtain ⟨_, rfl, rfl, hwf₁⟩ :=
        hsup1 ((Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁)
      exact (ih hwf₁ hbd_next hfr₀).1
    · dsimp only [samplePermLoop] at hsup
      rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hsup
      obtain ⟨⟨b₁, s₁⟩, hs₁, hs₂⟩ := hsup
      obtain ⟨c, rfl, rfl, hwf₁⟩ := hsup1 hs₁
      obtain ⟨_, hout₁⟩ := fySwapMem_wf_and_frame heb hebw hbd1 hwf₀.mem_fits c
      obtain ⟨hwf', hout₂⟩ := (ih hwf₁ hbd_next hfr₀).2 b s' hs₂
      exact ⟨hwf', fun a ha => (hout₂ a ha).trans (hout₁ a ha)⟩

private theorem realizesRand_samplePermLoop :
    RealizesRand .exact (fun ((d, idx₀), fuel) => samplePermLoop d fuel idx₀)
      WordEncoding.encode WordEncoding.encode
      (fun w (((senv, permBitOff), idx₀), fuel) s =>
        StreamDomain w senv (permBitOff + (idx₀ + fuel) * senv.elemBits) s)
      (fun ((_, _), fuel) _ => fuel * 13) (fun ((_, _), fuel) _ => fuel) := by
  have hloop := RealizesRand.iterate
    (WordEncoding.encode (α := FySchemeEnv × ℕ)) (WordEncoding.encode (α := ℕ))
    (loop := samplePermLoop) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => 12) (fun _ _ => 1) realizesRand_fyStepGen
  refine hloop.consequence fun w ⟨⟨⟨senv, permBitOff⟩, idx₀⟩, fuel⟩ s₀ _ _ hdom =>
    ⟨fun j hj b s' hsup => ?_, le_rfl, by simp⟩
  have ⟨_, hw_eq, heb, hebw, _, _, _⟩ := hdom
  obtain ⟨hb_eq, hfr_eq, _, _⟩ :=
    samplePermLoop_support_pure hw_eq (lt_of_lt_of_le heb hebw) b s' hsup
  refine ⟨StreamDomain.mono hdom ?_ hfr_eq, le_rfl, le_rfl⟩
  have := Nat.mul_le_mul_right senv.elemBits (show b + 1 ≤ idx₀ + fuel by omega)
  omega

private theorem samplePerm_law {w permBitOff m : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (hw : 0 < w)
    (hpow : m ≤ 2 ^ senv.elemBits) :
    (((Memory.spec w).toRandomized.withCoins.run (samplePermLoop (senv, permBitOff) m 0) s₀).map
      fun (_, s') => extractPerm senv.streamBase permBitOff senv.elemBits w m s'.mem) =
      PMF.uniformOfFintype (Equiv.Perm (Fin m)) := by
  induction m with
  | zero =>
    ext σ
    dsimp only [samplePermLoop]
    rw [RandomizedSpec.run_pure, PMF.pure_map, PMF.pure_apply, PMF.uniformOfFintype_apply,
      ite_eq_left (Subsingleton.elim _ _), Fintype.card_unique, Nat.cast_one, inv_one]
  | succ m ih =>
    rw [samplePermLoop_succ_right, RandomizedSpec.run_bind, PMF.map_bind]
    set μ_m := (Memory.spec w).toRandomized.withCoins.run (samplePermLoop (senv, permBitOff) m 0) s₀
    calc _ = (μ_m.map fun (_, s') =>
              extractPerm senv.streamBase permBitOff senv.elemBits w m s'.mem).bind fun σ =>
            (PMF.uniformOfFintype (Fin (m + 1))).map fun c => fyStepEquiv m (c, σ) := by
          rw [PMF.bind_map]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨b_mid, s_mid⟩ hs1 => ?_
          obtain ⟨rfl, _, _, hsl_m⟩ := samplePermLoop_support_pure hw_eq hw b_mid s_mid hs1
          dsimp only [Function.comp_def]
          rw [fyStep_run_eq hw_eq, PMF.map_comp]
          congr 1
          funext c
          dsimp only [Function.comp_apply]
          exact extractPerm_of_isPermSlice
            (fySwapMem_isPermSlice hw hpow (hsl_m 1 (by omega) fun k => Fin.elim0 k) c)
      _ = _ := by
          rw [ih (by omega), PMF.uniformOfFintype_bind_map]
          exact PMF.uniformOfFintype_map_equiv
            ((Equiv.prodComm (Equiv.Perm (Fin m)) (Fin (m + 1))).trans (fyStepEquiv m))

private def sampleSchemeStepGenProg : FySchemeEnv × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (senv, curOff) =>
    samplePermLoop (senv, curOff) senv.permLen 0 >>= fun _ =>
      pure (curOff + senv.permLen * senv.elemBits)

private theorem realizesRand_sampleSchemeStepGen :
    RealizesRand .exact sampleSchemeStepGenProg WordEncoding.encode WordEncoding.encode
      (fun w (senv, curOff) s => StreamDomain w senv (curOff + senv.permLen * senv.elemBits) s)
      (fun (senv, _) _ => senv.permLen * 13 + 3) (fun (senv, _) _ => senv.permLen) := by
  have h0 : Realizes .exact (fun _ : FySchemeEnv × ℕ => (pure 0 : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by realize
  have h1 : Realizes .exact (fun x : (FySchemeEnv × ℕ) × ℕ => (pure x.1.1.permLen : Memory.Prog ℕ))
      WordEncoding.encode WordEncoding.encode (fun _ _ _ => True) (fun _ _ => 0) := by realize
  have hadv : Realizes .exact (fun x : (FySchemeEnv × ℕ) × ℕ =>
        (pure (x.1.2 + x.1.1.permLen * x.1.1.elemBits) : Memory.Prog ℕ)) WordEncoding.encode
      WordEncoding.encode (fun w ((senv, curOff), _) _ =>
        Fits w (curOff + senv.permLen * senv.elemBits)) (fun _ _ => 0) := by
    realize
    exact h
  have h12 := RealizesRand.bind h1.toRand realizesRand_samplePermLoop
    (fun (d, _) _ => d.1.permLen * 13) (fun (d, _) _ => d.1.permLen)
  have h012 := (RealizesRand.bind h0.toRand h12
    (fun d _ => d.1.permLen * 13 + 1) (fun d _ => d.1.permLen)).congr
    (p' := fun d : FySchemeEnv × ℕ => samplePermLoop d d.1.permLen 0) fun _ => by
      simp only [OracleComp.liftRight_pure, pure_bind]
  have hfull := (RealizesRand.bind h012 hadv.toRand (fun _ _ => 0) (fun _ _ => 0)).congr
    (p' := sampleSchemeStepGenProg) fun ⟨_, _⟩ => by
      simp only [sampleSchemeStepGenProg, OracleComp.liftRight_pure]
  refine hfull.consequence fun w ⟨senv, curOff⟩ s _ _ hdom => ?_
  have ⟨totalBits, _, _, _, hbd, hfit_tb, _⟩ := hdom
  refine ⟨⟨⟨trivial, fun idx₀ s₁ hs₁ => ?_⟩,
    fun _ _ _ => ⟨hbd.trans_lt hfit_tb, by simp only [memoryCost_pure, add_zero, le_rfl], le_rfl⟩⟩,
    by
      simp only [memoryCost_pure, zero_add]
      omega,
    by simp⟩
  rw [OracleComp.liftRight_pure, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hs₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₁
  refine ⟨⟨trivial, fun len s₂ hs₂ => ?_⟩,
    by simp only [memoryCost_pure, zero_add, le_rfl], by simp⟩
  rw [OracleComp.liftRight_pure, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hs₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs₂
  refine ⟨StreamDomain.mono hdom ?_ rfl, le_rfl, le_rfl⟩
  dsimp only
  rw [zero_add]

private theorem sampleSchemeStep_run_eq {w off₀ : ℕ} {senv : FySchemeEnv} {s₀ : Memory.State} :
    (Memory.spec w).toRandomized.withCoins.run (sampleSchemeStepGenProg (senv, off₀)) s₀ =
      ((Memory.spec w).toRandomized.withCoins.run
        (samplePermLoop (senv, off₀) senv.permLen 0) s₀).map
        fun (_, s₁) => (off₀ + senv.permLen * senv.elemBits, s₁) := by
  dsimp only [sampleSchemeStepGenProg]
  rw [RandomizedSpec.run_bind]
  rfl

private theorem step_bounds {off₀ m L totalBits : ℕ} (hbd : off₀ + (m + 1) * L ≤ totalBits) :
    off₀ + L ≤ totalBits ∧ (off₀ + L) + m * L ≤ totalBits := by
  rw [Nat.add_mul, one_mul] at hbd
  omega

/-- Runtime-bounded outer loop sampling `fuel` independent permutations starting at `curOff`. -/
def sampleSchemeLoop (senv : FySchemeEnv) : ℕ → ℕ → ProbOracleComp Memory.Op.Result ℕ
  | 0, curOff => pure curOff
  | n + 1, curOff => sampleSchemeStepGenProg (senv, curOff) >>= sampleSchemeLoop senv n

/-- Sampling `0` permutations via `sampleSchemeLoop` returns `curOff` without modifying memory. -/
@[simp] theorem sampleSchemeLoop_zero (senv : FySchemeEnv) (curOff : ℕ) :
    sampleSchemeLoop senv 0 curOff = pure curOff := by
  unfold sampleSchemeLoop
  rfl

/-- Visible safety domain for `sampleSchemeLoop`. -/
@[expose] def SampleSchemeLoopPre (w : ℕ) : (FySchemeEnv × ℕ) × ℕ → Memory.State → Prop
  | ((senv, off₀), fuel), s =>
    ∃ totalBits, senv.w = w ∧ 0 < senv.elemBits ∧ senv.elemBits ≤ w ∧
      off₀ + fuel * (senv.permLen * senv.elemBits) ≤ totalBits ∧ Fits w totalBits ∧
      senv.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem sampleSchemeLoop_disjoint {w fuel off₀ : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (hw : 0 < w) :
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleSchemeLoop senv fuel off₀) s₀).support →
      ∀ pos k, (pos + k ≤ off₀ ∨ off₀ + fuel * (senv.permLen * senv.elemBits) ≤ pos) →
        readBitsAt senv.streamBase pos k w s'.mem =
          readBitsAt senv.streamBase pos k w s₀.mem := by
  induction fuel generalizing off₀ s₀ with
  | zero =>
    intro b s' hsup
    rw [sampleSchemeLoop_zero, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsup
    exact fun _ _ _ => rfl
  | succ m ih =>
    intro b s' hsup pos k hpos
    set L := senv.permLen * senv.elemBits
    dsimp only [sampleSchemeLoop] at hsup
    rw [RandomizedSpec.run_bind, sampleSchemeStep_run_eq, PMF.mem_support_bind_iff] at hsup
    obtain ⟨⟨b₁, s_mid⟩, hs₁, hs₂⟩ := hsup
    obtain ⟨⟨endIdx, s₁⟩, hsp, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hs₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hbits₁ := (samplePermLoop_support_pure (idx₀ := 0) hw_eq hw endIdx s₁ hsp).2.2.1
    have hpos1 : pos + k ≤ off₀ ∨ off₀ + L ≤ pos :=
      hpos.imp id (by
        rw [Nat.add_mul, one_mul]
        omega)
    have hpos2 : pos + k ≤ off₀ + L ∨ (off₀ + L) + m * L ≤ pos :=
      hpos.imp (by omega) (by
        rw [Nat.add_mul, one_mul]
        omega)
    exact (ih b s' hs₂ pos k hpos2).trans (hbits₁ pos k (by simpa only [Nat.add_zero] using hpos1))

/-- Pathwise `DemonicValid`, return offset, frame preservation, and `IsPermSlice` support
invariant for `sampleSchemeLoop`. -/
theorem sampleSchemeLoop_support {w totalBits fuel off₀ : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (heb : 0 < senv.elemBits)
    (hebw : senv.elemBits ≤ w) (hwf₀ : Memory.WellFormed w s₀)
    (hbd : off₀ + fuel * (senv.permLen * senv.elemBits) ≤ totalBits)
    (hfr₀ : senv.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (sampleSchemeLoop senv fuel off₀) ∧
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleSchemeLoop senv fuel off₀) s₀).support →
      b = off₀ + fuel * (senv.permLen * senv.elemBits) ∧
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ a, ¬(senv.streamBase ≤ a ∧ a < senv.streamBase + packedWords totalBits 1 w) →
        s'.mem a = s₀.mem a) ∧
      (∀ pos k, (pos + k ≤ off₀ ∨ off₀ + fuel * (senv.permLen * senv.elemBits) ≤ pos) →
        readBitsAt senv.streamBase pos k w s'.mem =
          readBitsAt senv.streamBase pos k w s₀.mem) ∧
      (senv.permLen ≤ 2 ^ senv.elemBits →
        ∀ idx : Fin fuel,
          IsPermSlice senv.streamBase (off₀ + idx.val * (senv.permLen * senv.elemBits))
            senv.elemBits w senv.permLen
            (extractPerm senv.streamBase (off₀ + idx.val * (senv.permLen * senv.elemBits))
              senv.elemBits w senv.permLen s'.mem) s'.mem) := by
  have hw : 0 < w := lt_of_lt_of_le heb hebw
  induction fuel generalizing off₀ s₀ with
  | zero =>
    refine ⟨StateTransitionSpec.DemonicValid.pure _ _, fun b s' hsup => ?_⟩
    rw [sampleSchemeLoop_zero, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsup
    exact ⟨by simp, rfl, hwf₀, fun _ _ => rfl, fun _ _ _ => rfl, fun _ idx => Fin.elim0 idx⟩
  | succ m ih =>
    set L := senv.permLen * senv.elemBits
    obtain ⟨hbd1, hbd_rest⟩ := step_bounds hbd
    obtain ⟨hdv_p, hvf_p⟩ := samplePermLoop_valid_frame (idx₀ := 0) hw_eq heb hebw hwf₀ hbd1 hfr₀
    have hdv_step : (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
        (sampleSchemeStepGenProg (senv, off₀)) :=
      StateTransitionSpec.DemonicValid.bind hdv_p fun _ _ _ _ =>
        StateTransitionSpec.DemonicValid.pure _ _
    refine ⟨StateTransitionSpec.DemonicValid.bind hdv_step fun _ _ _ hrun₁ => ?_,
      fun b s' hsup => ?_⟩
    · have hs₁ := (Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁
      rw [sampleSchemeStep_run_eq, PMF.mem_support_map_iff] at hs₁
      obtain ⟨⟨endIdx, s₁⟩, hsp, heq⟩ := hs₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hfr₁ := (samplePermLoop_support_pure (idx₀ := 0) hw_eq hw endIdx s₁ hsp).2.1
      have hwf₁ := (hvf_p endIdx s₁ hsp).1
      exact (ih hwf₁ hbd_rest (hfr₁.symm ▸ hfr₀)).1
    · have hdisj := sampleSchemeLoop_disjoint hw_eq hw b s' hsup
      dsimp only [sampleSchemeLoop] at hsup
      rw [RandomizedSpec.run_bind, sampleSchemeStep_run_eq, PMF.mem_support_bind_iff] at hsup
      obtain ⟨⟨b₁, s_mid⟩, hs₁, hs₂⟩ := hsup
      obtain ⟨⟨endIdx, s₁⟩, hsp, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hs₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨_, hfr₁, _, hsl₁⟩ := samplePermLoop_support_pure (idx₀ := 0) hw_eq hw endIdx s₁ hsp
      obtain ⟨hwf₁, hout₁⟩ := hvf_p endIdx s₁ hsp
      obtain ⟨hb_eq, hfr_eq, hwf', hout₂, hbits₂, hsl_rest⟩ :=
        (ih hwf₁ hbd_rest (hfr₁.symm ▸ hfr₀)).2 b s' hs₂
      refine ⟨by
          rw [Nat.add_mul, one_mul]
          omega,
        hfr_eq.trans hfr₁, hwf', fun a ha => (hout₂ a ha).trans (hout₁ a ha), hdisj,
        fun hpow idx => ?_⟩
      cases idx using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, zero_mul, add_zero]
        have hslice_eq (k : Fin senv.permLen) :
            readBitsAt senv.streamBase (off₀ + k.val * senv.elemBits) senv.elemBits w s'.mem =
              readBitsAt senv.streamBase (off₀ + k.val * senv.elemBits) senv.elemBits w s₁.mem :=
          hbits₂ _ _ (Or.inl <| by
            have hk := Nat.mul_le_mul_right senv.elemBits k.isLt
            rw [Nat.succ_mul] at hk
            omega)
        rw [extractPerm_congr hslice_eq]
        exact fun k => (hslice_eq k).trans (hsl₁ 1 hpow (fun j => Fin.elim0 j) k)
      | succ j =>
        simpa only [Fin.val_succ, show off₀ + (j.val + 1) * L = (off₀ + L) + j.val * L by
          rw [Nat.add_mul, one_mul]
          omega] using hsl_rest hpow j

/-- Uniform parameter-free `RealizesRand .exact` certificate for `sampleSchemeLoop`. -/
theorem realizesRand_sampleSchemeLoopGen :
    RealizesRand .exact (fun ((senv, off₀), fuel) => sampleSchemeLoop senv fuel off₀)
      WordEncoding.encode WordEncoding.encode
      SampleSchemeLoopPre
      (fun ((senv, _), fuel) _ => fuel * (senv.permLen * 13 + 4))
      (fun ((senv, _), fuel) _ => fuel * senv.permLen) := by
  have hloop := RealizesRand.iterate
    (WordEncoding.encode (α := FySchemeEnv)) (WordEncoding.encode (α := ℕ))
    (loop := sampleSchemeLoop) (fun _ _ => sampleSchemeLoop_zero _ _) (fun _ _ _ => rfl)
    (fun ((senv, _), _) _ => senv.permLen * 13 + 3) (fun ((senv, _), _) _ => senv.permLen)
    realizesRand_sampleSchemeStepGen
  refine hloop.consequence fun w ⟨⟨senv, off₀⟩, fuel⟩ s₀ _ hwf₀ hdom =>
    ⟨fun j hj b s' hsup => ?_, le_rfl, le_rfl⟩
  obtain ⟨totalBits, hw_eq, heb, hebw, hbd, hfit_tb, hfr⟩ := hdom
  have hbd_j : off₀ + j * (senv.permLen * senv.elemBits) ≤ totalBits := by
    have := Nat.mul_le_mul_right (senv.permLen * senv.elemBits) hj.le
    omega
  obtain ⟨hb_eq, hfr_eq, _, _, _, _⟩ :=
    (sampleSchemeLoop_support hw_eq heb hebw hwf₀ hbd_j hfr).2 b s' hsup
  have hbd_j1 : b + senv.permLen * senv.elemBits ≤ totalBits := by
    have := Nat.mul_le_mul_right (senv.permLen * senv.elemBits) hj
    rw [Nat.succ_mul] at this
    omega
  exact ⟨⟨totalBits, hw_eq, heb, hebw, hbd_j1, hfit_tb, hfr_eq.symm ▸ hfr⟩, le_rfl, le_rfl⟩

/-- Sampling `U'` permutations of length `senv.permLen` via `sampleSchemeLoop` induces the exact
product-uniform law `PMF.uniformOfFintype (Fin U' → Equiv.Perm (Fin senv.permLen))`. -/
theorem sampleScheme_law {w U' off₀ : ℕ} {senv : FySchemeEnv} {s₀ : Memory.State}
    (hw_eq : senv.w = w) (hw : 0 < w) (hpow : senv.permLen ≤ 2 ^ senv.elemBits) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleSchemeLoop senv U' off₀) s₀).map
      fun (_, s') => fun a : Fin U' =>
        extractPerm senv.streamBase (off₀ + a.val * (senv.permLen * senv.elemBits))
          senv.elemBits w senv.permLen s'.mem) =
      PMF.uniformOfFintype (Fin U' → Equiv.Perm (Fin senv.permLen)) := by
  induction U' generalizing off₀ s₀ with
  | zero =>
    ext f
    rw [sampleSchemeLoop_zero, RandomizedSpec.run_pure, PMF.pure_map, PMF.pure_apply,
      PMF.uniformOfFintype_apply, ite_eq_left (Subsingleton.elim _ _), Fintype.card_unique,
      Nat.cast_one, inv_one]
  | succ m ih =>
    set L := senv.permLen * senv.elemBits
    let ex (o : ℕ) (mem : ℕ → ℕ) := extractPerm senv.streamBase o senv.elemBits w senv.permLen mem
    set μ_p := (Memory.spec w).toRandomized.withCoins.run
      (samplePermLoop (senv, off₀) senv.permLen 0) s₀
    dsimp only [sampleSchemeLoop]
    rw [RandomizedSpec.run_bind, sampleSchemeStep_run_eq, PMF.map_bind, PMF.bind_map]
    calc _ = (μ_p.map fun (_, s₁) => ex off₀ s₁.mem).bind fun hd =>
            (PMF.uniformOfFintype (Fin m → Equiv.Perm (Fin senv.permLen))).map (Fin.cons hd) := by
          rw [PMF.bind_map]
          refine PMF.bind_congr_on_support _ _ _ fun ⟨endIdx, s₁⟩ _ => ?_
          dsimp only [Function.comp_def]
          rw [← ih, PMF.map_comp]
          refine PMF.map_congr_on_support _ _ _ fun ⟨b', s'⟩ hs2 => ?_
          have hbits₂ := sampleSchemeLoop_disjoint hw_eq hw b' s' hs2
          funext a
          cases a using Fin.cases with
          | zero =>
            simpa only [Function.comp_apply, Fin.cons_zero, Fin.val_zero, zero_mul, add_zero] using
              extractPerm_congr fun k => hbits₂ _ _ (Or.inl <| by
                have hk := Nat.mul_le_mul_right senv.elemBits k.isLt
                rw [Nat.succ_mul] at hk
                omega)
          | succ j =>
            simp only [Function.comp_apply, Fin.cons_succ, Fin.val_succ]
            exact congrArg (ex · s'.mem) (by
              rw [Nat.add_mul, one_mul]
              omega)
      _ = _ := by
          rw [samplePerm_law hw_eq hw hpow, PMF.uniformOfFintype_bind_map]
          exact PMF.uniformOfFintype_map_equiv
            (Fin.consEquiv fun _ : Fin (m + 1) => Equiv.Perm (Fin senv.permLen))

/-- Exact `DynamicMatching.schemePMF U' n'` uniformity when `senv.permLen = U' + n'`. -/
theorem sampleScheme_eq_schemePMF {w U' n' off₀ : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (hw : 0 < w)
    (hplen : senv.permLen = U' + n') (hpow : U' + n' ≤ 2 ^ senv.elemBits) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleSchemeLoop senv U' off₀) s₀).map
      fun (_, s') => extractScheme senv.streamBase off₀ senv.elemBits w U' n' s'.mem) =
      DynamicMatching.schemePMF U' n' := by
  rcases senv with ⟨w', sb, pl, eb⟩
  dsimp only at hplen hw_eq ⊢
  subst hplen
  rw [DynamicMatching.schemePMF_eq_uniformOfFintype]
  exact sampleScheme_law hw_eq hw hpow

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler

end
