/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete and Native Word-RAM Tests for `BitstreamSample`

Tests the universal bit-level bitstream view (`readBitsAt_eq_packLimbs_one`, `finFunctionFinEquiv`,
`extractBits`, `finFunctionFinEquiv_extractBits`, `packLimbs_extractBits_eq`,
`appendEquiv_symm_extractBits`, `readBitsAt_congr`, `extractBits_congr_mem`,
`extractBits_writeBitsAt_of_disjoint`) and the uniform bitstream sampler (`sampleBitsLoopGenProg`,
`sampleBitsLoop_zero`, `sampleBitsLoop_support`, `sampleBitsLoop_law`,
`realizesRand_sampleBitsLoopGen`) toward `#5349` ([LiLiangYuZhou2024], Sections 5.1, 5.4, and 5.5)
via plain `public import`:

* cross-word bit-level packing, splitting, and disjoint-write framing at `w = 16` using nonzero
  `base = 1` and nonzero word offset `29 / 16 = 1`, checking independent concrete memory words
  (`52173`, `21850`) and multi-limb value (`699094`) alongside `clientState_readBitsAtGenProg`;
* zero-bit (`B = 0`) boundary and cross-word `B = 5` (`[30, 35)` at `base = 1`, straddling words
  `2` and `3`) product-uniformity (`PMF.uniformOfFintype (Fin 5 → Fin 2)` and `Fin (2 ^ 5)`) with
  both before-base (`mem 0 = 555`) and after-block (`mem 6 = 777`) word preservation;
* shared-code native `RealizesRand .exact` (`¬ReadsWidth`) execution via `ExecRandLaw` across both
  `B = 0` and cross-word `B = 5` at nonzero `base = 1` and nonzero word offset `30 / 16 = 1`,
  certifying pathwise return-register, frontier, outside-word, and adjacent-bit invariants
  alongside exact native bit-vector uniformity and non-degeneracy (`y ≠ x`).
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantBitstreamSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.Probability

private def mkTestData {r k : ℕ} (frontier : Fin r) (fVal : ℕ) (vals : Fin k → ℕ)
    (mem : ℕ → ℕ) : Data r where
  regs reg := if h : reg.val < k then vals ⟨reg.val, h⟩ else if reg = frontier then fVal else 0
  mem := mem

private theorem runNativeRandShared {δ α : Type} [WordEncoding δ] [WordEncoding α]
    {prog : δ → Cslib.ProbOracleComp Memory.Op.Result α}
    {safe : ℕ → δ → Memory.State → Prop} {time rands : δ → Memory.State → ℕ}
    (hreal : RealizesRand .exact prog WordEncoding.encode WordEncoding.encode safe time rands) :
    ∃ (r C : ℕ) (f : Fin r) (src : Fin (WordEncoding.width δ) → Fin r)
      (res : Fin (WordEncoding.width α) → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (s₀ : Memory.State),
        (∀ i, Fits w (WordEncoding.encode d i)) → Memory.WellFormed w s₀ → safe w d s₀ →
        (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀ (prog d) →
        ∃ x : Data r,
          x.Bounded w ∧ x.regs ∘ src = WordEncoding.encode d ∧
          (∀ i, x.regs (res i) = 0) ∧ memoryState f x = s₀ ∧
          ExecRandLaw w c x (fun _ => True) (C * (time d s₀ + 1)) (rands d s₀)
            (fun y => (fun i => y.regs (res i), memoryState f y))
            (((Memory.spec w).toRandomized.withCoins.run (prog d) (memoryState f x)).map
              fun (a, s) => (WordEncoding.encode a, s)) := by
  obtain ⟨n, C, emit, hspec⟩ := hreal
  let k := WordEncoding.width δ
  let l := WordEncoding.width α
  let r := k + (l + n + 1) + 1
  let f : Fin r := ⟨k + (l + n + 1), by omega⟩
  let src : Fin k → Fin r := fun i => ⟨i.val, by omega⟩
  let tmp : Fin (l + n + 1) → Fin r := fun j => ⟨k + j.val, by omega⟩
  let res : Fin l → Fin r := fun i => tmp (Fin.castAdd (n + 1) i)
  have htmp_inj : Function.Injective tmp := by
    intro a b h
    have hval := congrArg Fin.val h
    dsimp only [tmp] at hval
    exact Fin.ext (by omega)
  have hdisj_st : ∀ i j, src i ≠ tmp j := by
    intro i j h
    have hval := congrArg Fin.val h
    dsimp only [src, tmp] at hval
    omega
  have hdisj_tf : ∀ j, tmp j ≠ f := by
    intro j h
    have hval := congrArg Fin.val h
    dsimp only [tmp, f] at hval
    omega
  have hdisj_sf : ∀ i, src i ≠ f := by
    intro i h
    have hval := congrArg Fin.val h
    dsimp only [src, f] at hval
    omega
  obtain ⟨hnw, hrun⟩ := hspec f src tmp htmp_inj hdisj_st hdisj_tf hdisj_sf
  refine ⟨r, C, f, src, res, emit f src tmp, hnw, fun w d s₀ hfit hwf hpre hdv => ?_⟩
  let x := mkTestData f s₀.frontier (WordEncoding.encode d) s₀.mem
  have hms : memoryState f x = s₀ := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData, f]
    rw [dite_eq_right (by omega), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = WordEncoding.encode d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData, src]
    rw [dite_eq_left i.isLt]
  have hres0 : ∀ i : Fin l, x.regs (res i) = 0 := fun i => by
    dsimp only [x, mkTestData, res]
    have hge : ¬ (tmp (Fin.castAdd (n + 1) i)).val < k := by
      dsimp only [tmp]
      omega
    rw [dite_eq_right hge, ite_eq_right (hdisj_tf (Fin.castAdd (n + 1) i))]
  have hxb : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with h1 h2
    · exact hfit ⟨reg.val, h1⟩
    · exact hwf.frontier_fits
    · exact Nat.two_pow_pos w, hwf.mem_fits⟩
  exact ⟨x, hxb, hsrc, hres0, hms,
    (hrun w d x hxb hsrc (hms ▸ hpre) (hms ▸ hdv)).mono (fun _ _ => trivial)
      (le_of_eq (by rw [hms])) (le_of_eq (by rw [hms]))⟩

/-- Concrete cross-word (`w = 16`) bit-level decomposition at nonzero `base = 1` and nonzero word
offset `29 / 16 = 1`, checking independent expected words (`52173`, `21850`), multi-limb value
`699094` across words `2..4`, split equivalence, word-range congruence, disjoint-write framing,
and `clientState_readBitsAtGenProg`. -/
theorem test_readBitsAt_packLimbs_and_extractBits_cross_word :
    let m₀ : ℕ → ℕ := fun a =>
      if a = 0 then 555 else if a = 1 then 4660 else if a = 2 then 43981
      else if a = 3 then 21845 else 777
    let m₁ := writeBitsAt 1 29 7 16 m₀ 86
    let m₂ : ℕ → ℕ := fun a => if 1 ≤ a ∧ a < 7 then m₁ a else 9999
    m₁ 0 = 555 ∧ m₁ 2 = 52173 ∧ m₁ 3 = 21850 ∧
    readBitsAt 1 29 7 16 m₁ = packLimbs 1 7 (fun r => readBitsAt 1 (29 + r) 1 16 m₁) ∧
    (finFunctionFinEquiv (extractBits 1 29 7 16 m₁)).val = 86 ∧
    packLimbs 5 4 (fun j => readBitsAt 1 (29 + j * 5) 5 16 m₁) =
      (finFunctionFinEquiv (extractBits 1 29 20 16 m₁)).val ∧
    packLimbs 5 4 (fun j => readBitsAt 1 (29 + j * 5) 5 16 m₁) = 699094 ∧
    (Fin.appendEquiv 7 13).symm (extractBits 1 29 20 16 m₁) =
      (extractBits 1 29 7 16 m₁, extractBits 1 36 13 16 m₁) ∧
    readBitsAt 1 29 7 16 m₂ = 86 ∧
    extractBits 1 29 20 16 m₂ = extractBits 1 29 20 16 m₁ ∧
    extractBits 1 0 29 16 m₁ = extractBits 1 0 29 16 m₀ ∧
    extractBits 1 36 12 16 m₁ = extractBits 1 36 12 16 m₀ ∧
    (Memory.spec 0).clientState ⟨m₁, 7⟩ (readBitsAtGenProg ⟨1, 29, 7, 16⟩) = ⟨m₁, 7⟩ := by
  intro m₀ m₁ m₂
  have hself : readBitsAt 1 29 7 16 m₁ = 86 :=
    readBitsAt_writeBitsAt_self 1 29 7 16 m₀ (by decide)
  have hagree : ∀ a, 1 ≤ a → a < 1 + packedWords 64 1 16 → m₂ a = m₁ a := by
    intro a h1 ha
    have hp : packedWords 64 1 16 = 6 := by decide
    dsimp only [m₂]
    exact ite_eq_left ⟨h1, by omega⟩
  refine ⟨by decide, by decide, by decide,
    readBitsAt_eq_packLimbs_one (by decide) m₁,
    (finFunctionFinEquiv_extractBits (by decide) m₁).trans hself,
    packLimbs_extractBits_eq (by decide) m₁,
    by decide,
    appendEquiv_symm_extractBits 1 29 7 13 16 m₁,
    (readBitsAt_congr (totalBits := 64) (by decide) (by decide) hagree).trans hself,
    extractBits_congr_mem (totalBits := 64) (by decide) (by decide) hagree,
    extractBits_writeBitsAt_of_disjoint (by decide) (Or.inr (by decide)) m₀ 86,
    extractBits_writeBitsAt_of_disjoint (by decide) (Or.inl (by decide)) m₀ 86,
    clientState_readBitsAtGenProg ⟨1, 29, 7, 16⟩ ⟨m₁, 7⟩⟩

/-- Concrete `sampleBitsLoop` checks at `w = 16` with nonzero `base = 1` and nonzero word offset
`30 / 16 = 1` across `B = 0` and cross-word `B = 5` (`[30, 35)` spanning words `2` and `3`),
verifying `DemonicValid`, exact uniformity on `Fin 5 → Fin 2` and `Fin (2 ^ 5)`, outside-word
(`mem 0 = 555`, `mem 6 = 777`) and adjacent-bit framing, and exact `1 / 32` mass on distinct
outputs. -/
theorem test_sampleBitsLoop_zero_and_cross_word_law_and_frame :
    let env : SampleBitEnv := ⟨1, 16, 1⟩
    let m₀ : ℕ → ℕ := fun a =>
      if a = 0 then 555 else if a = 2 then 1365 else if a = 3 then 43690 else 777
    let s₀ : Memory.State := ⟨m₀, 6⟩
    let μ₀ := (Memory.spec 16).toRandomized.withCoins.run (sampleBitsLoop env 0 30) s₀
    let μ₅ := (Memory.spec 16).toRandomized.withCoins.run (sampleBitsLoop env 5 30) s₀
    (Memory.spec 16).toRandomized.withCoins.toSpec.DemonicValid s₀ (sampleBitsLoop env 0 30) ∧
    (μ₀.map fun (_, s') => extractBits 1 30 0 16 s'.mem) =
      PMF.uniformOfFintype (Fin 0 → Fin 2) ∧
    (∀ b s', (b, s') ∈ μ₀.support → b = 30 ∧ s' = s₀) ∧
    (Memory.spec 16).toRandomized.withCoins.toSpec.DemonicValid s₀ (sampleBitsLoop env 5 30) ∧
    (μ₅.map fun (_, s') => extractBits 1 30 5 16 s'.mem) =
      PMF.uniformOfFintype (Fin 5 → Fin 2) ∧
    (μ₅.map fun (_, s') => finFunctionFinEquiv (extractBits 1 30 5 16 s'.mem)) =
      PMF.uniformOfFintype (Fin (2 ^ 5)) ∧
    (∀ b s', (b, s') ∈ μ₅.support →
      b = 35 ∧ s'.frontier = 6 ∧ s'.mem 0 = 555 ∧ s'.mem 6 = 777 ∧
      extractBits 1 0 30 16 s'.mem = extractBits 1 0 30 16 m₀ ∧
      extractBits 1 35 13 16 s'.mem = extractBits 1 35 13 16 m₀) ∧
    (μ₅.map fun (_, s') => extractBits 1 30 5 16 s'.mem) (fun _ : Fin 5 => (0 : Fin 2)) =
      (32 : ENNReal)⁻¹ ∧
    (μ₅.map fun (_, s') => extractBits 1 30 5 16 s'.mem) (fun _ : Fin 5 => (1 : Fin 2)) =
      (32 : ENNReal)⁻¹ := by
  intro env m₀ s₀ μ₀ μ₅
  have hwf₀ : Memory.WellFormed 16 s₀ := ⟨by decide, fun a => by
    dsimp only [Fits, s₀, m₀]
    split_ifs <;> decide⟩
  have hfr₀ : env.streamBase + packedWords 48 1 16 ≤ s₀.frontier := by
    change 1 + packedWords 48 1 16 ≤ 6
    decide
  have hsup₀ := sampleBitsLoop_support (w := 16) (totalBits := 48) (env := env) rfl 0 30 s₀
    hwf₀ (by decide) hfr₀
  have hsup₅ := sampleBitsLoop_support (w := 16) (totalBits := 48) (env := env) rfl 5 30 s₀
    hwf₀ (by decide) hfr₀
  have hlaw₅ : (μ₅.map fun (_, s') => extractBits 1 30 5 16 s'.mem) =
      PMF.uniformOfFintype (Fin 5 → Fin 2) :=
    sampleBitsLoop_law (w := 16) (env := env) (by decide) rfl 5 30 s₀
  have hcard : (Fintype.card (Fin 5 → Fin 2) : ENNReal) = 32 := by
    have hc : Fintype.card (Fin 5 → Fin 2) = 32 := by decide
    exact_mod_cast hc
  refine ⟨hsup₀.1, sampleBitsLoop_law (w := 16) (env := env) (by decide) rfl 0 30 s₀,
    fun b s' h => by
      dsimp only [μ₀] at h
      rw [sampleBitsLoop_zero, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at h
      exact Prod.mk.inj h,
    hsup₅.1, hlaw₅, ?_, fun b s' h => ?_, ?_, ?_⟩
  · change (μ₅.map (finFunctionFinEquiv ∘ fun (_, s') => extractBits 1 30 5 16 s'.mem)) = _
    rw [← PMF.map_comp, hlaw₅, PMF.uniformOfFintype_map_equiv]
  · obtain ⟨hb, hfr, _, hout, _⟩ := hsup₅.2 b s' h
    have hout0 : ¬(env.streamBase ≤ 0 ∧ 0 < env.streamBase + packedWords 48 1 16) := by
      dsimp only [env]
      decide
    have hout6 : ¬(env.streamBase ≤ 6 ∧ 6 < env.streamBase + packedWords 48 1 16) := by
      dsimp only [env]
      decide
    exact ⟨hb, hfr, hout 0 hout0, hout 6 hout6,
      sampleBitsLoop_extractBits_of_disjoint (w := 16) (env := env) (by decide)
        (Or.inr (by decide)) s₀ h,
      sampleBitsLoop_extractBits_of_disjoint (w := 16) (env := env) (by decide)
        (Or.inl (by decide)) s₀ h⟩
  · rw [hlaw₅, PMF.uniformOfFintype_apply, hcard]
  · rw [hlaw₅, PMF.uniformOfFintype_apply, hcard]

/-- Shared-code native `RealizesRand .exact` (`¬ReadsWidth`) witness for `sampleBitsLoopGenProg`:
ONE compiled native `Code .exact r` runs at `w = 16` with nonzero `base = 1` and nonzero word
offset `30 / 16 = 1` on BOTH `B = 0` and cross-word `B = 5` (`[30, 35)` straddling words `2` and
`3`), certifying exact `ExecRandLaw`, pathwise frame/return invariants (`mem 0 = 555`,
`mem 6 = 777`, return `35`), exact native product-uniformity on `extractBits`, and
non-degeneracy (`y ≠ x`). -/
theorem test_native_sampleBitsLoop_execRandLaw_shared_code :
    let env : SampleBitEnv := ⟨1, 16, 1⟩
    let m₀ : ℕ → ℕ := fun a =>
      if a = 0 then 555 else if a = 2 then 1365 else if a = 3 then 43690 else 777
    let s₀ : Memory.State := ⟨m₀, 6⟩
    ∃ (r T₀ T₅ : ℕ) (f : Fin r) (src : Fin 5 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x₀ x₅ : Data r),
      ¬c.ReadsWidth ∧
      x₀.Bounded 16 ∧ x₀.regs ∘ src = WordEncoding.encode ((env, 30), 0) ∧
      x₀.regs (res 0) = 0 ∧ memoryState f x₀ = s₀ ∧
      ExecRandLaw 16 c x₀ (fun y => y.regs (res 0) = 30 ∧ memoryState f y = s₀) T₀ 0
        (fun y => (fun i => y.regs (res i), memoryState f y))
        (((Memory.spec 16).toRandomized.withCoins.run
          (sampleBitsLoopGenProg ((env, 30), 0)) (memoryState f x₀)).map
          fun (a, s) => (WordEncoding.encode a, s)) ∧
      x₅.Bounded 16 ∧ x₅.regs ∘ src = WordEncoding.encode ((env, 30), 5) ∧
      x₅.regs (res 0) = 0 ∧ memoryState f x₅ = s₀ ∧
      ExecRandLaw 16 c x₅
        (fun y =>
          y.regs (res 0) = 35 ∧ y.regs f = 6 ∧ y.mem 0 = 555 ∧ y.mem 6 = 777 ∧
          extractBits 1 0 30 16 y.mem = extractBits 1 0 30 16 m₀ ∧
          extractBits 1 35 13 16 y.mem = extractBits 1 35 13 16 m₀ ∧ y ≠ x₅)
        T₅ 5 (fun y => extractBits 1 30 5 16 y.mem)
        (PMF.uniformOfFintype (Fin 5 → Fin 2)) ∧
      ExecRandLaw 16 c x₅ (fun _ => True) T₅ 5
        (fun y => (fun i => y.regs (res i), memoryState f y))
        (((Memory.spec 16).toRandomized.withCoins.run
          (sampleBitsLoopGenProg ((env, 30), 5)) (memoryState f x₅)).map
          fun (a, s) => (WordEncoding.encode a, s)) := by
  intro env m₀ s₀
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ := runNativeRandShared realizesRand_sampleBitsLoopGen
  have hwf₀ : Memory.WellFormed 16 s₀ := ⟨by decide, fun a => by
    dsimp only [Fits, s₀, m₀]
    split_ifs <;> decide⟩
  have hfr₀ : env.streamBase + packedWords 48 1 16 ≤ s₀.frontier := by
    change 1 + packedWords 48 1 16 ≤ 6
    decide
  have hsup₀ := sampleBitsLoop_support (w := 16) (totalBits := 48) (env := env) rfl 0 30 s₀
    hwf₀ (by decide) hfr₀
  have hsup₅ := sampleBitsLoop_support (w := 16) (totalBits := 48) (env := env) rfl 5 30 s₀
    hwf₀ (by decide) hfr₀
  obtain ⟨x₀, hbd₀, hsrc₀, hres₀, hms₀, hlaw₀_raw⟩ := hrun 16 ((env, 30), 0) s₀
    (fun i => by fin_cases i <;> decide) hwf₀ ⟨48, rfl, by decide, by decide, hfr₀⟩
    ((sampleBitsLoopGenProg_apply env 30 0).symm ▸ hsup₀.1)
  obtain ⟨x₅, hbd₅, hsrc₅, hres₅, hms₅, hlaw₅_raw⟩ := hrun 16 ((env, 30), 5) s₀
    (fun i => by fin_cases i <;> decide) hwf₀ ⟨48, rfl, by decide, by decide, hfr₀⟩
    ((sampleBitsLoopGenProg_apply env 30 5).symm ▸ hsup₅.1)
  refine ⟨r, C * (0 * 7 + 1), C * (5 * 7 + 1), f, src, res, c, x₀, x₅, hnw,
    hbd₀, hsrc₀, hres₀ 0, hms₀, ?_, hbd₅, hsrc₅, hres₅ 0, hms₅, ?_, hlaw₅_raw⟩
  · refine hlaw₀_raw.withSupport.mono (fun y hy => ?_) le_rfl le_rfl
    obtain ⟨⟨b, s'⟩, hmem, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hy.2
    rw [hms₀, sampleBitsLoopGenProg_apply, sampleBitsLoop_zero,
      RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hmem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmem
    obtain ⟨hr, hs⟩ := Prod.mk.inj hpair
    exact ⟨(congrFun hr 0).symm, hs.symm⟩
  · refine ((hlaw₅_raw.withSupport.mono (fun y hy => ?_) le_rfl le_rfl).map
      (fun p => extractBits 1 30 5 16 p.2.mem)).congr_law ?_
    · obtain ⟨⟨b, s'⟩, hmem, hpair⟩ := (PMF.mem_support_map_iff _ _ _).mp hy.2
      rw [hms₅, sampleBitsLoopGenProg_apply] at hmem
      obtain ⟨rfl, hfr, _, hout, _⟩ := hsup₅.2 b s' hmem
      obtain ⟨hr, hs⟩ := Prod.mk.inj hpair
      have hr0 : y.regs (res 0) = 35 := (congrFun hr 0).symm
      have hym : y.mem = s'.mem := congrArg Memory.State.mem hs.symm
      have hyf : y.regs f = 6 := (congrArg Memory.State.frontier hs.symm).trans hfr
      have hout0 : ¬(env.streamBase ≤ 0 ∧ 0 < env.streamBase + packedWords 48 1 16) := by
        dsimp only [env]
        decide
      have hout6 : ¬(env.streamBase ≤ 6 ∧ 6 < env.streamBase + packedWords 48 1 16) := by
        dsimp only [env]
        decide
      refine ⟨hr0, hyf, hym ▸ hout 0 hout0, hym ▸ hout 6 hout6,
        hym ▸ sampleBitsLoop_extractBits_of_disjoint (w := 16) (env := env) (by decide)
          (Or.inr (by decide)) s₀ hmem,
        hym ▸ sampleBitsLoop_extractBits_of_disjoint (w := 16) (env := env) (by decide)
          (Or.inl (by decide)) s₀ hmem,
        fun heq => by
          have h0 := hres₅ 0
          rw [← heq, hr0] at h0
          omega⟩
    · rw [PMF.map_comp, hms₅, sampleBitsLoopGenProg_apply]
      exact sampleBitsLoop_law (w := 16) (env := env) (by decide) rfl 5 30 s₀

end CslibFrontierTests.DataStructure.WordRAM.SubconstantBitstreamSample

end
