/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.DualLPN
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.List.Dot
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete finite-control security, reductions, and attacks for regular dual LPN

Equips regular-noise dual LPN (`CslibFrontier.Crypto.Computational.DualLPN`,
[BoyleCouteauGilboaIshaiKohlScholl2019], §3.3, Definition 7 & Remarks 8–9) with:

1. **PPT syndrome sampling (`isPPTOn_syndromeSample`)**: uniform strict-PPT sampling for efficient
   `RegularCode`s, feeding into `WithinDistinguisherControl` and
   `indistinguishable_of_controlWithin` (`CslibFrontier.Crypto.Computational.Control`).
2. **Code-transformation and multi-sample reductions (`truncate`, `appendBlocks`,
   `MultiDualLPN`)**: exact advantage relations, adversary-independent `ControlProfile` lifts via
   `prepareControlProfile` and `samplePrepareControlProfile`, `Game.IndistinguishableWithin`
   transfers, and asymptotic `DualLPN` / `MultiDualLPN` closure.
3. **Linear parity-check attacks (`parityCheckDistinguisher`)**: exact advantage `1 / 2` and
   concrete finite-control and asymptotic `¬ DualLPN` refutations for rank-deficient codes
   (Remark 8).
4. **Compression / brute-force enumerator attacks (`syndromeImageFinset`,
   `bruteForceDistinguisher`)**: `2 ^ (t * d)` support-cardinality upper bound, quantitative
   advantage lower bound `1 - 2 ^ (t * d) / 2 ^ m`, and finite-control and asymptotic
   refutations whenever `t * d + 1 ≤ m`.

## Main definitions

* `Cslib.Crypto.RegularCode.truncate`, `Cslib.Crypto.RegularCode.truncateDistinguisher`:
  syndrome coordinate truncation and its deterministic reduction distinguisher.
* `Cslib.Crypto.RegularCode.appendBlocks`, `Cslib.Crypto.RegularCode.appendBlocksDistinguisher`:
  block-additive code extension and its XOR-rerandomization reduction distinguisher.
* `Cslib.Crypto.RegularCode.multiSyndromeSample`, `Cslib.Crypto.RegularCode.multiUniformSample`,
  `Cslib.Crypto.RegularCode.MultiDualLPN`, `Cslib.Crypto.RegularCode.multiHybridDistinguisher`:
  `k`-sample regular dual LPN and its direct-sum hybrid distinguisher.
* `Cslib.Crypto.RegularCode.parityCheckDistinguisher`: linear parity-check distinguisher via
  `Cslib.BitString.listDot`.
* `Cslib.Crypto.RegularCode.syndromeImageFinset`,
  `Cslib.Crypto.RegularCode.bruteForceDistinguisher`:
  enumerated syndrome-image support set and brute-force membership distinguisher.

## Main results

* `Cslib.Crypto.RegularCode.isPPTOn_syndromeSample`: uniform strict-PPT sampling for efficient
  `RegularCode`s.
* `Cslib.Crypto.RegularCode.isPPT_truncateDistinguisher`,
  `Cslib.Crypto.RegularCode.advantage_truncateDistinguisher_eq`,
  `Cslib.Crypto.RegularCode.exists_withinDistinguisherControl_truncate`,
  `Cslib.Crypto.RegularCode.exists_indistinguishableWithin_truncate`,
  `Cslib.Crypto.RegularCode.DualLPN.truncate`: polynomial-time efficiency witness, exact
  advantage identity, finite-control lift, concrete security transfer, and asymptotic `DualLPN`
  closure under truncation.
* `Cslib.Crypto.RegularCode.isPPT_appendBlocksDistinguisher`,
  `Cslib.Crypto.RegularCode.advantage_appendBlocksDistinguisher_eq`,
  `Cslib.Crypto.RegularCode.exists_withinDistinguisherControl_appendBlocks`,
  `Cslib.Crypto.RegularCode.exists_indistinguishableWithin_appendBlocks`,
  `Cslib.Crypto.RegularCode.DualLPN.appendBlocks`: polynomial-time efficiency witness, exact
  advantage identity, finite-control lift, concrete security transfer, and asymptotic `DualLPN`
  closure under appending efficient blocks.
* `Cslib.Crypto.RegularCode.isPPT_multiHybridDistinguisher`,
  `Cslib.Crypto.RegularCode.advantage_multiHybridDistinguisher_eq`,
  `Cslib.Crypto.RegularCode.exists_withinDistinguisherControl_multiHybrid`,
  `Cslib.Crypto.RegularCode.exists_indistinguishableWithin_multiDualLPN`,
  `Cslib.Crypto.RegularCode.DualLPN.multiDualLPN`: polynomial-time efficiency witness, hybrid
  advantage identity, finite-control lift, concrete `dyadicSize (k n)` transfer, and asymptotic
  `MultiDualLPN` closure.
* `Cslib.Crypto.RegularCode.listDot_listXor_eq_false`,
  `Cslib.Crypto.RegularCode.map_listDot_uniformList`,
  `Cslib.Crypto.RegularCode.isPPT_parityCheckDistinguisher`,
  `Cslib.Crypto.RegularCode.exists_withinDistinguisherControl_parityCheck`,
  `Cslib.Crypto.RegularCode.advantage_parityCheckDistinguisher_eq_half`,
  `Cslib.Crypto.RegularCode.not_indistinguishableWithin_dualLPN_of_parityCheck`,
  `Cslib.Crypto.RegularCode.not_dualLPN_of_parityCheck`: linear parity-check bias, exact `1 / 2`
  advantage, and finite-control and asymptotic refutations.
* `Cslib.Crypto.RegularCode.mem_support_syndromeSample_iff`,
  `Cslib.Crypto.RegularCode.card_syndromeImageFinset_le`,
  `Cslib.Crypto.RegularCode.isPPT_bruteForceDistinguisher`,
  `Cslib.Crypto.RegularCode.exists_withinDistinguisherControl_bruteForce`,
  `Cslib.Crypto.RegularCode.le_advantage_bruteForceDistinguisher`,
  `Cslib.Crypto.RegularCode.half_le_advantage_bruteForceDistinguisher`,
  `Cslib.Crypto.RegularCode.not_indistinguishableWithin_dualLPN_of_compression`,
  `Cslib.Crypto.RegularCode.not_dualLPN_of_compression`: syndrome-image compression bound and
  finite-control and asymptotic refutations.

## References

* [E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*][BoyleCouteauGilboaIshaiKohlScholl2019],
  CRYPTO 2019, §3.3 (Definition 7, Remarks 8 and 9, p. 16 of the full version).
-/

public section

namespace Cslib.Crypto.RegularCode

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open Cslib.ProbComp
open scoped NNReal

/-! ### PPT syndrome sampling -/

/-- For an efficient `RegularCode`, sampling a uniform regular syndrome is uniform strict PPT. -/
theorem isPPTOn_syndromeSample {C : RegularCode} (hC : C.IsEfficient) :
    IsPPTOn encUnary encBits C.syndromeSample := by
  have _ := hC.blocks
  have _ := hC.blockDepth
  have _ := hC.syndrome
  realize_ppt [RegularCode.syndromeSample]

/-! ### Syndrome truncation reduction -/

/-- Truncate each column of `C` to the first `m' n` syndrome bits. -/
@[expose] def truncate (C : RegularCode) (m' : ℕ → ℕ) : RegularCode where
  blocks := C.blocks
  blockDepth := C.blockDepth
  length := m'
  column n j x := (C.column n j x).take (m' n)

/-- Truncating to a polynomial-time length schedule preserves `RegularCode.IsEfficient`. -/
theorem IsEfficient.truncate {C : RegularCode} (hC : C.IsEfficient) {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary) :
    (C.truncate m').IsEfficient where
  blocks := hC.blocks
  blockDepth := hC.blockDepth
  length := hm'
  column := by
    have _ := hC.column
    realize_ppt [RegularCode.truncate]

private theorem take_listXor {m m' : ℕ} (hle : m' ≤ m) (words : List (List Bool)) :
    BitString.listXor m' (words.map (List.take m')) = (BitString.listXor m words).take m' := by
  apply List.ext_getElem
  · simp [BitString.length_listXor, hle]
  intro i hi₁ hi₂
  simp only [BitString.length_listXor] at hi₁
  have hbit : ∀ word : List Bool, (word.take m')[i]? = word[i]? := fun word =>
    List.getElem?_take_of_lt hi₁
  simp only [BitString.listXor, List.getElem_take, List.getElem_map, List.getElem_range,
    List.map_map, Function.comp_def, hbit]

/-- Truncating `C` to `m' ≤ C.length n` truncates every syndrome word. -/
theorem syndrome_truncate (C : RegularCode) (m' : ℕ → ℕ) {n : ℕ} (hle : m' n ≤ C.length n)
    (offsets : List (List Bool)) :
    (C.truncate m').syndrome n offsets = (C.syndrome n offsets).take (m' n) := by
  rw [RegularCode.syndrome, RegularCode.syndrome, RegularCode.truncate, ← take_listXor hle,
    List.map_map]
  rfl

/-- Truncating `C` to `m' ≤ C.length n` pushes forward `syndromeSample` by `List.take (m' n)`. -/
theorem eval_syndromeSample_truncate (C : RegularCode) (m' : ℕ → ℕ) {n : ℕ}
    (hle : m' n ≤ C.length n) :
    ProbComp.eval ((C.truncate m').syndromeSample n) =
      (ProbComp.eval (C.syndromeSample n)).map (List.take (m' n)) := by
  simp only [RegularCode.syndromeSample, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind]
  refine congrArg _ (funext fun offsets => ?_)
  rw [PMF.map, PMF.pure_bind, syndrome_truncate C m' hle offsets]
  rfl

/-- Reduction distinguisher against `C` from a distinguisher against `C.truncate m'`. -/
@[expose] noncomputable def truncateDistinguisher (m' : ℕ → ℕ)
    (adversary : Distinguisher) : Distinguisher :=
  fun n word => adversary n (word.take (m' n))

/-- `truncateDistinguisher m' adversary` is uniform strict PPT whenever `m'` and `adversary` are.
-/
theorem isPPT_truncateDistinguisher {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (truncateDistinguisher m' adversary) := by
  have _ := hadversary.on
  realize_ppt [truncateDistinguisher]

/-- Exact `1:1` advantage identity between `C.truncate m'` and `C` via `truncateDistinguisher`
whenever `m' n ≤ C.length n`. -/
theorem advantage_truncateDistinguisher_eq (C : RegularCode) (m' : ℕ → ℕ)
    (adversary : Distinguisher) {n : ℕ} (hle : m' n ≤ C.length n) :
    Game.advantage
        (distinguishingGame (ProbComp.eval ((C.truncate m').syndromeSample n)) (adversary n))
        (distinguishingGame (BitString.uniformList ((C.truncate m').length n)) (adversary n)) =
      Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n))
          (truncateDistinguisher m' adversary n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (truncateDistinguisher m' adversary n)) := by
  have hL :
      distinguishingGame (ProbComp.eval ((C.truncate m').syndromeSample n)) (adversary n) =
        distinguishingGame (ProbComp.eval (C.syndromeSample n))
          (truncateDistinguisher m' adversary n) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind,
      eval_syndromeSample_truncate C m' hle]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
    rfl
  have hR :
      distinguishingGame (BitString.uniformList ((C.truncate m').length n)) (adversary n) =
        distinguishingGame (BitString.uniformList (C.length n))
          (truncateDistinguisher m' adversary n) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    change (BitString.uniformList (m' n)).bind (fun w => ProbComp.eval (adversary n w)) = _
    rw [← BitString.uniformList_take hle, PMF.bind_map]
    rfl
  rw [hL, hR]

/-- Adversary-independent finite-control lift for `truncateDistinguisher`. -/
theorem exists_withinDistinguisherControl_truncate {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B)
          (truncateDistinguisher m' adversary) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, p.2.take (m' p.1)))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_prepare hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB =>
    hwrap n B (fun p => adversary p.1 p.2) hB⟩

/-- Concrete finite-control `DualLPN` transfer under syndrome truncation. -/
theorem exists_indistinguishableWithin_truncate {C : RegularCode} {m' : ℕ → ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (C.length n)) (adversary n))
      WithinDistinguisherControl ε)
    (hm' : ComputableInPolyTime m' encUnary encUnary)
    (hle : ∀ n, m' n ≤ C.length n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n =>
          distinguishingGame (ProbComp.eval ((C.truncate m').syndromeSample n)) (adversary n))
        (fun adversary n =>
          distinguishingGame (BitString.uniformList ((C.truncate m').length n)) (adversary n))
        WithinDistinguisherControl (fun n B => ε n (prepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := exists_withinDistinguisherControl_truncate hm'
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => ?_⟩
  rw [advantage_truncateDistinguisher_eq C m' adversary (hle n)]
  exact hconc n (prepareControlProfile kGlue sGlue c d B) (truncateDistinguisher m' adversary)
    (hctrl n B adversary hB)

/-- Truncating syndromes to a polynomial-time prefix `m' n ≤ C.length n` preserves `DualLPN`. -/
theorem DualLPN.truncate {C : RegularCode} (hLPN : C.DualLPN) {m' : ℕ → ℕ}
    (hm' : ComputableInPolyTime m' encUnary encUnary) (hle : ∀ n, m' n ≤ C.length n) :
    (C.truncate m').DualLPN := by
  intro adversary hadversary
  have hadv := hLPN (truncateDistinguisher m' adversary)
    (isPPT_truncateDistinguisher hm' hadversary)
  negligible using fun n => (advantage_truncateDistinguisher_eq C m' adversary (hle n)).le

/-! ### Block-additive extension reduction -/

/-- Concatenate the blocks of `C₁` and `C₂` into a regular code of weight
`C₁.blocks n + C₂.blocks n` and block depth `C₁.blockDepth` and length `C₁.length`. -/
@[expose] def appendBlocks (C₁ C₂ : RegularCode) : RegularCode where
  blocks n := C₁.blocks n + C₂.blocks n
  blockDepth := C₁.blockDepth
  length := C₁.length
  column n j x :=
    if j < C₁.blocks n then C₁.column n j x else C₂.column n (j - C₁.blocks n) x

/-- Extending an efficient code by another efficient code preserves `RegularCode.IsEfficient`. -/
theorem IsEfficient.appendBlocks {C₁ C₂ : RegularCode} (hC₁ : C₁.IsEfficient)
    (hC₂ : C₂.IsEfficient) :
    (C₁.appendBlocks C₂).IsEfficient where
  blocks := hC₁.blocks.unary_add' hC₂.blocks
  blockDepth := hC₁.blockDepth
  length := hC₁.length
  column := by
    have _ := hC₁.blocks
    have _ := hC₁.column
    have _ := hC₂.column
    realize_ppt [RegularCode.appendBlocks]

private theorem foldl_xor_eq (b : Bool) (bs : List Bool) :
    bs.foldl Bool.xor b = (b ^^ bs.foldl Bool.xor false) := by
  induction bs generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (b ^^ x), ih x, Bool.xor_assoc]

private theorem listXor_append (m : ℕ) (xs ys : List (List Bool)) :
    BitString.listXor m (xs ++ ys) =
      BitString.listXor m [BitString.listXor m xs, BitString.listXor m ys] := by
  apply List.ext_getElem
  · simp [BitString.length_listXor]
  intro i hi _
  simp only [BitString.length_listXor] at hi
  have hbit (zs : List (List Bool)) :
      (BitString.listXor m zs)[i]'(by simp [BitString.length_listXor, hi]) =
        (zs.map fun word => word[i]?.getD false).foldl Bool.xor false := by
    simp [BitString.listXor]
  have hgetD (zs : List (List Bool)) :
      (BitString.listXor m zs).getD i false =
        (zs.map fun word => word[i]?.getD false).foldl Bool.xor false := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp [BitString.length_listXor, hi]), Option.getD_some, hbit]
  rw [hbit (xs ++ ys), List.map_append, List.foldl_append, foldl_xor_eq,
    ← hgetD xs, ← hgetD ys, hbit [BitString.listXor m xs, BitString.listXor m ys]]
  simp

/-- When `C₂` matches `C₁` in block depth and syndrome length at `n`, `(C₁.appendBlocks C₂)`
samples the XOR of independent `C₁` and `C₂` regular syndromes. -/
theorem eval_syndromeSample_appendBlocks (C₁ C₂ : RegularCode) {n : ℕ}
    (hdepth : C₂.blockDepth n = C₁.blockDepth n) (hlen : C₂.length n = C₁.length n) :
    ProbComp.eval ((C₁.appendBlocks C₂).syndromeSample n) =
      ProbComp.eval (do
        let y₁ ← C₁.syndromeSample n
        let y₂ ← C₂.syndromeSample n
        return BitString.listXor (C₁.length n) [y₁, y₂]) := by
  simp only [RegularCode.syndromeSample, appendBlocks, OracleComp.replicate_add,
    ProbComp.eval_bind, ProbComp.eval_pure, bind_assoc, pure_bind, hdepth]
  refine PMF.bind_congr_on_support _ _ _ fun o₁ ho₁ => ?_
  have ho₁len : o₁.length = C₁.blocks n := ((ProbComp.mem_support_replicate_iff _ _ _).mp ho₁).1
  refine congrArg (ProbComp.eval (OracleComp.replicate (C₂.blocks n)
    (BitString.sampleList (C₁.blockDepth n)))).bind (funext fun o₂ => ?_)
  congr 1
  simp only [RegularCode.syndrome]
  have hzip : ((o₁ ++ o₂).zipIdx.map fun p =>
      if p.2 < C₁.blocks n then C₁.column n p.2 p.1 else C₂.column n (p.2 - C₁.blocks n) p.1) =
      (o₁.zipIdx.map fun p => C₁.column n p.2 p.1) ++
      (o₂.zipIdx.map fun p => C₂.column n p.2 p.1) := by
    rw [List.zipIdx_append, List.map_append]
    congr 1
    · refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.length_map, List.length_zipIdx] at hj
      have hlt : j < C₁.blocks n := by omega
      simp [List.getElem_map, List.getElem_zipIdx, hlt]
    · refine List.ext_getElem (by simp) fun j hj _ => ?_
      simp only [List.length_map, List.length_zipIdx] at hj
      simp [List.getElem_map, List.getElem_zipIdx, ho₁len]
  rw [hzip, listXor_append, hlen]

/-- Reduction distinguisher against `C₁` from a distinguisher against `C₁.appendBlocks C₂`:
samples an independent `C₂` regular syndrome `y₂` and XORs it with the challenge. -/
@[expose] noncomputable def appendBlocksDistinguisher (C₁ C₂ : RegularCode)
    (adversary : Distinguisher) : Distinguisher :=
  fun n word => do
    let y₂ ← C₂.syndromeSample n
    adversary n (BitString.listXor (C₁.length n) [word, y₂])

/-- `appendBlocksDistinguisher C₁ C₂ adversary` is uniform strict PPT whenever `C₁.length` is
polynomial-time computable, `C₂` is efficient, and `adversary` is uniform strict PPT. -/
theorem isPPT_appendBlocksDistinguisher {C₁ C₂ : RegularCode}
    (hlen₁ : ComputableInPolyTime C₁.length encUnary encUnary) (hC₂ : C₂.IsEfficient)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (appendBlocksDistinguisher C₁ C₂ adversary) := by
  have _ := isPPTOn_syndromeSample hC₂
  have _ := hadversary.on
  realize_ppt [appendBlocksDistinguisher]

/-- Exact `1:1` advantage identity between `C₁.appendBlocks C₂` and `C₁` via
`appendBlocksDistinguisher` whenever `C₂` matches `C₁` in block depth and syndrome length. -/
theorem advantage_appendBlocksDistinguisher_eq (C₁ C₂ : RegularCode)
    (adversary : Distinguisher) {n : ℕ}
    (hdepth : C₂.blockDepth n = C₁.blockDepth n) (hlen : C₂.length n = C₁.length n) :
    Game.advantage
        (distinguishingGame (ProbComp.eval ((C₁.appendBlocks C₂).syndromeSample n))
          (adversary n))
        (distinguishingGame (BitString.uniformList ((C₁.appendBlocks C₂).length n))
          (adversary n)) =
      Game.advantage
        (distinguishingGame (ProbComp.eval (C₁.syndromeSample n))
          (appendBlocksDistinguisher C₁ C₂ adversary n))
        (distinguishingGame (BitString.uniformList (C₁.length n))
          (appendBlocksDistinguisher C₁ C₂ adversary n)) := by
  have hL :
      distinguishingGame (ProbComp.eval ((C₁.appendBlocks C₂).syndromeSample n)) (adversary n) =
        distinguishingGame (ProbComp.eval (C₁.syndromeSample n))
          (appendBlocksDistinguisher C₁ C₂ adversary n) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind,
      eval_syndromeSample_appendBlocks C₁ C₂ hdepth hlen]
    simp only [appendBlocksDistinguisher, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
  have hR :
      distinguishingGame (BitString.uniformList ((C₁.appendBlocks C₂).length n)) (adversary n) =
        distinguishingGame (BitString.uniformList (C₁.length n))
          (appendBlocksDistinguisher C₁ C₂ adversary n) := by
    rw [distinguishingGame_eq_bind, distinguishingGame_eq_bind]
    change (BitString.uniformList (C₁.length n)).bind (fun w => ProbComp.eval (adversary n w)) =
      (BitString.uniformList (C₁.length n)).bind fun w =>
        ProbComp.eval (appendBlocksDistinguisher C₁ C₂ adversary n w)
    calc
      (BitString.uniformList (C₁.length n)).bind (fun w => ProbComp.eval (adversary n w)) =
          (ProbComp.eval (C₂.syndromeSample n)).bind fun _ =>
            (BitString.uniformList (C₁.length n)).bind
              (fun w => ProbComp.eval (adversary n w)) :=
          (PMF.bind_const _ _).symm
      _ = (ProbComp.eval (C₂.syndromeSample n)).bind fun y₂ =>
            ((BitString.uniformList (C₁.length n)).map
              (fun w => BitString.listXor (C₁.length n) [w, y₂])).bind
                (fun w => ProbComp.eval (adversary n w)) := by
          refine congrArg (ProbComp.eval (C₂.syndromeSample n)).bind (funext fun y₂ => ?_)
          rw [BitString.uniformList_map_listXor]
      _ = (BitString.uniformList (C₁.length n)).bind fun w =>
            ProbComp.eval (appendBlocksDistinguisher C₁ C₂ adversary n w) := by
          simp only [appendBlocksDistinguisher, ProbComp.eval_bind, PMF.bind_map,
            Function.comp_def]
          exact PMF.bind_comm _ _ _
  rw [hL, hR]

/-- Adversary-independent finite-control lift for `appendBlocksDistinguisher`. -/
theorem exists_withinDistinguisherControl_appendBlocks {C₁ C₂ : RegularCode}
    (hlen₁ : ComputableInPolyTime C₁.length encUnary encUnary) (hC₂ : C₂.IsEfficient) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (appendBlocksDistinguisher C₁ C₂ adversary) := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => C₂.syndromeSample p.1) :=
    (isPPTOn_syndromeSample hC₂).preprocess (ComputableInPolyTime.fst _ _)
  have hprep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        (q.1.1, BitString.listXor (C₁.length q.1.1) [q.1.2, q.2]))
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    realize_ppt
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB =>
    hwrap n B (fun p => adversary p.1 p.2) hB⟩

/-- Concrete finite-control `DualLPN` transfer under appending efficient noise blocks `C₂`. -/
theorem exists_indistinguishableWithin_appendBlocks {C₁ C₂ : RegularCode}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (ProbComp.eval (C₁.syndromeSample n)) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (C₁.length n)) (adversary n))
      WithinDistinguisherControl ε)
    (hlen₁ : ComputableInPolyTime C₁.length encUnary encUnary) (hC₂ : C₂.IsEfficient)
    (hdepth : ∀ n, C₂.blockDepth n = C₁.blockDepth n) (hlen : ∀ n, C₂.length n = C₁.length n) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n =>
          distinguishingGame (ProbComp.eval ((C₁.appendBlocks C₂).syndromeSample n))
            (adversary n))
        (fun adversary n =>
          distinguishingGame (BitString.uniformList ((C₁.appendBlocks C₂).length n))
            (adversary n))
        WithinDistinguisherControl
      (fun n B => ε n (samplePrepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ :=
    exists_withinDistinguisherControl_appendBlocks hlen₁ hC₂
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => ?_⟩
  rw [advantage_appendBlocksDistinguisher_eq C₁ C₂ adversary (hdepth n) (hlen n)]
  exact hconc n (samplePrepareControlProfile kGlue sGlue c d B)
    (appendBlocksDistinguisher C₁ C₂ adversary) (hctrl n B adversary hB)

/-- Appending independent efficient blocks of the same block depth and length preserves
`DualLPN`. -/
theorem DualLPN.appendBlocks {C₁ C₂ : RegularCode} (hLPN : C₁.DualLPN)
    (hlen₁ : ComputableInPolyTime C₁.length encUnary encUnary) (hC₂ : C₂.IsEfficient)
    (hdepth : ∀ n, C₂.blockDepth n = C₁.blockDepth n) (hlen : ∀ n, C₂.length n = C₁.length n) :
    (C₁.appendBlocks C₂).DualLPN := by
  intro adversary hadversary
  have hadv := hLPN (appendBlocksDistinguisher C₁ C₂ adversary)
    (isPPT_appendBlocksDistinguisher hlen₁ hC₂ hadversary)
  negligible using fun n =>
    (advantage_appendBlocksDistinguisher_eq C₁ C₂ adversary (hdepth n) (hlen n)).le

/-! ### Multi-sample direct-sum hybrid reduction -/

/-- `k n` independent regular syndromes encoded as a bit-string list. -/
@[expose] noncomputable def multiSyndromeSample (C : RegularCode) (k : ℕ → ℕ)
    (n : ℕ) : ProbComp (List Bool) :=
  encList encBits <$> OracleComp.replicate (k n) (C.syndromeSample n)

/-- `k n` independent uniform words of length `m n`, encoded as a bit-string list. -/
@[expose] noncomputable def multiUniformSample (m k : ℕ → ℕ) (n : ℕ) :
    ProbComp (List Bool) :=
  encList encBits <$> OracleComp.replicate (k n) (BitString.sampleList (m n))

/-- Multi-sample regular dual LPN across `k n` independent syndrome samples. -/
@[expose] def MultiDualLPN (C : RegularCode) (k : ℕ → ℕ) : Prop :=
  ComputationallyIndistinguishable
    (fun n => ProbComp.eval (C.multiSyndromeSample k n))
    (fun n => ProbComp.eval (multiUniformSample C.length k n))

private noncomputable def multiHybridSample (C : RegularCode) (k : ℕ → ℕ)
    (p : ℕ × List Bool) : ProbComp (ℕ × List (List Bool) × List (List Bool)) := do
  let split ← sampleDyadicIndex (k p.1)
  let front ← OracleComp.replicate (if split < k p.1 then split else 0)
    (BitString.sampleList (C.length p.1))
  let back ← OracleComp.replicate (if split < k p.1 then k p.1 - split - 1 else 0)
    (C.syndromeSample p.1)
  return (split, front, back)

private def multiHybridPrep (k : ℕ → ℕ)
    (q : (ℕ × List Bool) × (ℕ × List (List Bool) × List (List Bool))) : ℕ × List Bool :=
  (q.1.1, if q.2.1 < k q.1.1 then encList encBits (q.2.2.1 ++ q.1.2 :: q.2.2.2) else [])

/-- Single-sample hybrid distinguisher for the `k n`-sample direct-sum reduction. When the dyadic
slot index `split` falls outside `[0, k n)`, it evaluates `adversary` on the fixed fallback `[]`,
cancelling any challenge dependence on padding indices while preserving `samplePrepare` sequential
structure. -/
@[expose] noncomputable def multiHybridDistinguisher (C : RegularCode) (k : ℕ → ℕ)
    (adversary : Distinguisher) : Distinguisher :=
  fun n challenge => do
    let split ← sampleDyadicIndex (k n)
    let front ← OracleComp.replicate (if split < k n then split else 0)
      (BitString.sampleList (C.length n))
    let back ← OracleComp.replicate (if split < k n then k n - split - 1 else 0)
      (C.syndromeSample n)
    adversary n (if split < k n then encList encBits (front ++ challenge :: back) else [])

/-- `multiHybridDistinguisher C k adversary` is uniform strict PPT whenever `C` is efficient and
`k` and `adversary` are polynomial-time / uniform strict PPT. -/
theorem isPPT_multiHybridDistinguisher {C : RegularCode} {k : ℕ → ℕ}
    (hC : C.IsEfficient) (hk : ComputableInPolyTime k encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    IsPPT encBool (multiHybridDistinguisher C k adversary) := by
  have _ := hC.length
  have _ := isPPTOn_syndromeSample hC
  have _ := hadversary.on
  realize_ppt [multiHybridDistinguisher]

private theorem succProbability_hybrid_average_fallback (games : ℕ → Game) (fallback : Game)
    (hops capacity : ℕ) [NeZero capacity] (hle : hops ≤ capacity) :
    (Game.succProbability (games 0) : ℝ) - Game.succProbability (games hops) =
      (capacity : ℝ) *
        (Game.succProbability
            ((PMF.uniformOfFintype (Fin capacity)).bind
              fun i => if i.val < hops then games i.val else fallback) -
          Game.succProbability
            ((PMF.uniformOfFintype (Fin capacity)).bind
              fun i => if i.val < hops then games (i.val + 1) else fallback)) := by
  rw [Game.succProbability_hybrid_average games hops capacity hle, Game.succProbability_uniform,
    Game.succProbability_uniform, Game.succProbability_uniform, Game.succProbability_uniform]
  congr 1
  simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, Fintype.card_fin, ← sub_div,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem eval_bind_multiHybridDistinguisher (C : RegularCode) (k : ℕ → ℕ)
    (adversary : Distinguisher) (n : ℕ) (src : ProbComp (List Bool)) :
    ProbComp.eval (src >>= multiHybridDistinguisher C k adversary n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun i =>
        if i.val < k n then
          ProbComp.eval (src >>= spliceTest (BitString.sampleList (C.length n))
            (C.syndromeSample n) i.val (k n - i.val - 1)
            (fun xs => adversary n (encList encBits xs)))
        else ProbComp.eval (adversary n []) := by
  simp only [multiHybridDistinguisher, ProbComp.eval_bind]
  rw [PMF.bind_comm]
  simp only [eval_sampleDyadicIndex, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun i => ?_)
  by_cases hi : i.val < k n
  · simp only [hi, ↓reduceIte, spliceTest, ProbComp.eval_bind]
  · simp only [hi, ↓reduceIte, PMF.bind_const]

/-- Exact `dyadicSize (k n)` advantage equation for the `k n`-sample direct-sum hybrid
reduction `multiHybridDistinguisher`, holding uniformly for all `k n` (including `k n = 0`). -/
theorem advantage_multiHybridDistinguisher_eq (C : RegularCode) (k : ℕ → ℕ)
    (adversary : Distinguisher) (n : ℕ) :
    Game.advantage
        (distinguishingGame (ProbComp.eval (C.multiSyndromeSample k n)) (adversary n))
        (distinguishingGame (ProbComp.eval (multiUniformSample C.length k n)) (adversary n)) =
      (dyadicSize (k n) : ℝ≥0) *
        Game.advantage
          (distinguishingGame (ProbComp.eval (C.syndromeSample n))
            (multiHybridDistinguisher C k adversary n))
          (distinguishingGame (BitString.uniformList (C.length n))
            (multiHybridDistinguisher C k adversary n)) := by
  let test : List (List Bool) → ProbComp Bool := fun xs => adversary n (encList encBits xs)
  let games : ℕ → Game := fun i =>
    ProbComp.eval (sequenceHybrid (BitString.sampleList (C.length n)) (C.syndromeSample n)
      (k n) i >>= test)
  have hreal :
      distinguishingGame (ProbComp.eval (C.multiSyndromeSample k n)) (adversary n) = games 0 := by
    simp only [games, multiSyndromeSample, distinguishingGame_eq_bind, sequenceHybrid_zero,
      ProbComp.eval_map, ProbComp.eval_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def, test]
  have hideal :
      distinguishingGame (ProbComp.eval (multiUniformSample C.length k n)) (adversary n) =
        games (k n) := by
    simp only [games, multiUniformSample, distinguishingGame_eq_bind, sequenceHybrid_self,
      ProbComp.eval_map, ProbComp.eval_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
      Function.comp_def, test]
  have hL :
      distinguishingGame (ProbComp.eval (C.syndromeSample n))
          (multiHybridDistinguisher C k adversary n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun i =>
          if i.val < k n then games i.val else ProbComp.eval (adversary n []) := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ← ProbComp.eval_bind,
      eval_bind_multiHybridDistinguisher]
    refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun i => ?_)
    split_ifs with hi
    · exact eval_spliceTest_step_original (BitString.sampleList (C.length n))
        (C.syndromeSample n) (k n) i.val hi test
    · rfl
  have hR :
      distinguishingGame (BitString.uniformList (C.length n))
          (multiHybridDistinguisher C k adversary n) =
        (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind fun i =>
          if i.val < k n then games (i.val + 1) else ProbComp.eval (adversary n []) := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ← BitString.eval_sampleList,
      ← ProbComp.eval_bind, eval_bind_multiHybridDistinguisher]
    refine congrArg (PMF.uniformOfFintype (Fin (dyadicSize (k n)))).bind (funext fun i => ?_)
    split_ifs with hi
    · exact eval_spliceTest_step_replacement (BitString.sampleList (C.length n))
        (C.syndromeSample n) (k n) i.val test
    · rfl
  have hgap := succProbability_hybrid_average_fallback games (ProbComp.eval (adversary n []))
    (k n) (dyadicSize (k n)) (lt_dyadicSize (k n)).le
  apply NNReal.eq
  rw [NNReal.coe_mul, NNReal.coe_natCast, Game.coe_advantage, Game.coe_advantage,
    hreal, hideal, hL, hR]
  simp only [Game.coe_succProbability] at hgap ⊢
  rw [hgap, abs_mul, Nat.abs_cast]

/-- Adversary-independent finite-control lift for `multiHybridDistinguisher`. -/
theorem exists_withinDistinguisherControl_multiHybrid {C : RegularCode} {k : ℕ → ℕ}
    (hC : C.IsEfficient) (hk : ComputableInPolyTime k encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (samplePrepareControlProfile kGlue sGlue c d B)
          (multiHybridDistinguisher C k adversary) := by
  have hsamp : IsPPTOn (encProd encUnary encBits)
      (encProd encUnary (encProd (encList encBits) (encList encBits)))
      (multiHybridSample C k) := by
    have _ := hC.length
    have _ := isPPTOn_syndromeSample hC
    realize_ppt [multiHybridSample]
  have hprep : ComputableInPolyTime (multiHybridPrep k)
      (encProd (encProd encUnary encBits)
        (encProd encUnary (encProd (encList encBits) (encList encBits))))
      (encProd encUnary encBits) := by
    realize_ppt [multiHybridPrep]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_samplePrepare hsamp hprep
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => ?_⟩
  have hcongr : ∀ a : ℕ × List Bool,
      ProbComp.eval (multiHybridSample C k a >>= fun b =>
        adversary (multiHybridPrep k (a, b)).1 (multiHybridPrep k (a, b)).2) =
        ProbComp.eval (multiHybridDistinguisher C k adversary a.1 a.2) := by
    intro ⟨m, w⟩
    simp [multiHybridDistinguisher, multiHybridSample, multiHybridPrep, bind_assoc]
  exact (hwrap n B (fun p => adversary p.1 p.2) hB).congr hcongr

/-- Concrete finite-control multi-sample `DualLPN` bound from single-sample
`WithinDistinguisherControl` security. -/
theorem exists_indistinguishableWithin_multiDualLPN {C : RegularCode} {k : ℕ → ℕ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (C.length n)) (adversary n))
      WithinDistinguisherControl ε)
    (hC : C.IsEfficient) (hk : ComputableInPolyTime k encUnary encUnary) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.IndistinguishableWithin
        (fun adversary n => distinguishingGame (ProbComp.eval (C.multiSyndromeSample k n))
          (adversary n))
        (fun adversary n => distinguishingGame (ProbComp.eval (multiUniformSample C.length k n))
          (adversary n))
        WithinDistinguisherControl
        (fun n B => (dyadicSize (k n) : ℝ≥0) *
          ε n (samplePrepareControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hctrl⟩ := exists_withinDistinguisherControl_multiHybrid hC hk
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hB => ?_⟩
  rw [advantage_multiHybridDistinguisher_eq C k adversary n]
  exact mul_le_mul_of_nonneg_left
    (hconc n (samplePrepareControlProfile kGlue sGlue c d B)
      (multiHybridDistinguisher C k adversary) (hctrl n B adversary hB)) zero_le

/-- Asymptotic `k n`-sample `MultiDualLPN` security for any efficient `DualLPN` code and
polynomial-time sample count `k`. -/
theorem DualLPN.multiDualLPN {C : RegularCode} (hLPN : C.DualLPN) (hC : C.IsEfficient)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime k encUnary encUnary) :
    C.MultiDualLPN k := by
  have _ := hC.length
  have h1 := isPPTOn_syndromeSample hC
  have h2 : IsPPTOn encUnary encBits (fun n => BitString.sampleList (C.length n)) := by
    realize_ppt
  have hp : IsPPTOn (encProd encUnary (encList encBits)) encBits
      (fun p : ℕ × List (List Bool) => pure (encList encBits p.2)) := by
    realize_ppt
  have hLPN' : ComputationallyIndistinguishable (fun n => ProbComp.eval (C.syndromeSample n))
      (fun n => ProbComp.eval (BitString.sampleList (C.length n))) := by
    simpa only [RegularCode.DualLPN, BitString.eval_sampleList] using hLPN
  simpa only [MultiDualLPN, multiSyndromeSample, multiUniformSample, map_eq_bind_pure_comp] using
    ComputationallyIndistinguishable.replicate_bind h1 h2 hLPN' hk hp

/-! ### Support characterization and parity-check (deficient-rank) attacks -/

/-- Exact support characterization of `C.syndromeSample n`. -/
theorem mem_support_syndromeSample_iff (C : RegularCode) (n : ℕ) (word : List Bool) :
    word ∈ (ProbComp.eval (C.syndromeSample n)).support ↔
      ∃ offsets : List (List Bool),
        offsets.length = C.blocks n ∧ (∀ x ∈ offsets, x.length = C.blockDepth n) ∧
          C.syndrome n offsets = word := by
  simp only [RegularCode.syndromeSample, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨offsets, ho, rfl⟩
    obtain ⟨hlen, hwords⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp ho
    exact ⟨offsets, hlen, fun x hx =>
      BitString.length_of_mem_support_uniformList (by
        simpa only [BitString.eval_sampleList] using hwords x hx), rfl⟩
  · rintro ⟨offsets, hlen, hwords, rfl⟩
    refine ⟨offsets, (ProbComp.mem_support_replicate_iff _ _ _).mpr ⟨hlen, fun x hx => ?_⟩, rfl⟩
    simpa only [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] using hwords x hx

/-- When `v.length ≤ m` and `v` is orthogonal to every word in `cols`, `BitString.listDot v`
vanishes on `BitString.listXor m cols`. -/
theorem listDot_listXor_eq_false {m : ℕ} {v : List Bool} {cols : List (List Bool)}
    (hv_len : v.length ≤ m) (hcols : ∀ c ∈ cols, BitString.listDot v c = false) :
    BitString.listDot v (BitString.listXor m cols) = false := by
  have hfn : List.ofFn (fun k : Fin cols.length => cols[k.val]) = cols := by
    apply List.ext_getElem <;> simp
  have hxor : BitString.listXor m cols =
      List.ofFn (∑ k : Fin cols.length, BitString.ofList m cols[k.val]) := by
    conv_lhs => rw [← hfn]
    exact BitString.listXor_eq_ofFn_sum m (fun k : Fin cols.length => cols[k.val])
  rw [hxor, BitString.listDot_eq_sum_getD]
  have hterm (i : Fin v.length) :
      v.getD i.val false *
        (List.ofFn (∑ k : Fin cols.length, BitString.ofList m cols[k.val])).getD i.val false =
      ∑ k : Fin cols.length, v.getD i.val false * cols[k.val].getD i.val false := by
    have him : i.val < m := lt_of_lt_of_le i.isLt hv_len
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, him, ↓reduceDIte, Option.getD_some,
      Finset.sum_apply, BitString.ofList, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← BitString.listDot_eq_sum_getD v cols[k.val], hcols _ (List.getElem_mem k.isLt)]
  rfl

/-- Taking the Boolean inner product of a uniform `m`-bit word against any nonzero vector
`v` of length `≤ m` yields a uniform bit. -/
theorem map_listDot_uniformList {m : ℕ} {v : List Bool}
    (hv_len : v.length ≤ m) (hv_ne : true ∈ v) :
    (BitString.uniformList m).map (BitString.listDot v) = PMF.uniformOfFintype Bool := by
  obtain ⟨i₀, hi₀_lt, hi₀⟩ := List.mem_iff_getElem.mp hv_ne
  let f : BitString m →+ Bool :=
    { toFun := fun u => BitString.listDot v (List.ofFn u)
      map_zero' := by
        rw [BitString.listDot_eq_sum_getD]
        refine Finset.sum_eq_zero fun i _ => ?_
        have him : i.val < m := lt_of_lt_of_le i.isLt hv_len
        simp [List.getD_eq_getElem?_getD, him, Bool.mul_eq_and, Bool.zero_eq_false]
      map_add' := fun u₁ u₂ => by
        simp only [BitString.listDot_eq_sum_getD, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have him : i.val < m := lt_of_lt_of_le i.isLt hv_len
        simp [List.getD_eq_getElem?_getD, him, mul_add] }
  have hsurj : Function.Surjective f := fun b => by
    refine ⟨fun j => if j.val = i₀ then b else false, ?_⟩
    dsimp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [BitString.listDot_eq_sum_getD, Finset.sum_eq_single ⟨i₀, hi₀_lt⟩]
    · have him : i₀ < m := lt_of_lt_of_le hi₀_lt hv_len
      simp [List.getD_eq_getElem?_getD, hi₀_lt, him, hi₀, Bool.mul_eq_and]
    · intro i _ hne
      have hne' : i.val ≠ i₀ := fun h => hne (Fin.ext h)
      have him : i.val < m := lt_of_lt_of_le i.isLt hv_len
      simp [List.getD_eq_getElem?_getD, him, hne', Bool.mul_eq_and, Bool.zero_eq_false]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hhom : ⇑f = fun u => BitString.listDot v (List.ofFn u) := rfl
  simpa only [BitString.uniformList, PMF.map_comp, Function.comp_def, hhom] using
    PMF.uniformOfFintype_map_addHom f hsurj

/-- Linear parity-check distinguisher testing whether `⟨v n, word⟩ ≡ 0 (mod 2)`
(`[BoyleCouteauGilboaIshaiKohlScholl2019]`, Remark 8). -/
@[expose] def parityCheckDistinguisher (v : ℕ → List Bool) : Distinguisher :=
  fun n word => pure !(BitString.listDot (v n) word)

/-- `parityCheckDistinguisher v` is uniform strict PPT whenever `v` is computable in polynomial
time. -/
theorem isPPT_parityCheckDistinguisher {v : ℕ → List Bool}
    (hv : ComputableInPolyTime v encUnary encBits) :
    IsPPT encBool (parityCheckDistinguisher v) := by
  have hzip : ComputableInPolyTime (fun p : ℕ × List Bool => (v p.1).zipWith Bool.and p.2)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsZipWithInput Bool.and (by fun_prop) (by fun_prop)
  have hdot : ComputableInPolyTime (fun p : ℕ × List Bool => BitString.listDot (v p.1) p.2)
      (encProd encUnary encBits) encBool := by
    simpa [BitString.listDot] using
      ComputableInPolyTime.bitsFoldlWithInput Bool.xor hzip (by fun_prop)
  realize_ppt [parityCheckDistinguisher]

/-- Every polynomial-time parity-check distinguisher runs within a polynomially bounded
`ControlProfile` under `WithinDistinguisherControl`. -/
theorem exists_withinDistinguisherControl_parityCheck {v : ℕ → List Bool}
    (hv : ComputableInPolyTime v encUnary encBits) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B (parityCheckDistinguisher v) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_parityCheckDistinguisher hv).on

/-- At any security parameter `n` where `v n` has length `≤ C.length n`, contains `true`, and is
orthogonal to every valid column of `C`, `parityCheckDistinguisher v` achieves exact advantage
`1 / 2`. -/
theorem advantage_parityCheckDistinguisher_eq_half (C : RegularCode) (v : ℕ → List Bool) (n : ℕ)
    (hv_len : (v n).length ≤ C.length n) (hv_ne : true ∈ v n)
    (hv_orth : ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
      BitString.listDot (v n) (C.column n j x) = false) :
    Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n)) (parityCheckDistinguisher v n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (parityCheckDistinguisher v n)) = 1 / 2 := by
  have hreal :
      distinguishingGame (ProbComp.eval (C.syndromeSample n))
          (parityCheckDistinguisher v n) = PMF.pure true := by
    rw [distinguishingGame_eq_bind]
    have hconst : ∀ w ∈ (ProbComp.eval (C.syndromeSample n)).support,
        ProbComp.eval (parityCheckDistinguisher v n w) = PMF.pure true := by
      intro w hw
      obtain ⟨offsets, hlen, hwords, rfl⟩ := (mem_support_syndromeSample_iff C n w).mp hw
      have hcols : ∀ c ∈ offsets.zipIdx.map (fun p => C.column n p.2 p.1),
          BitString.listDot (v n) c = false := by
        intro c hc
        rw [List.mem_map] at hc
        rcases hc with ⟨⟨x, j⟩, hmem, rfl⟩
        obtain ⟨idx, hidx, hpair⟩ := List.mem_iff_getElem.mp hmem
        simp only [List.length_zipIdx] at hidx
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        exact hv_orth idx (hlen ▸ hidx) offsets[idx] (hwords _ (List.getElem_mem hidx))
      simp [parityCheckDistinguisher, RegularCode.syndrome,
        listDot_listXor_eq_false hv_len hcols]
    calc
      (ProbComp.eval (C.syndromeSample n)).bind
          (fun w => ProbComp.eval (parityCheckDistinguisher v n w)) =
          (ProbComp.eval (C.syndromeSample n)).bind (fun _ => PMF.pure true) :=
          PMF.bind_congr_on_support _ _ _ hconst
      _ = PMF.pure true := PMF.bind_const _ _
  have hunif :
      distinguishingGame (BitString.uniformList (C.length n))
          (parityCheckDistinguisher v n) = PMF.uniformOfFintype Bool := by
    rw [distinguishingGame_eq_bind]
    have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
      ext b
      cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    calc
      (BitString.uniformList (C.length n)).bind
          (fun w => ProbComp.eval (parityCheckDistinguisher v n w)) =
          ((BitString.uniformList (C.length n)).map (BitString.listDot (v n))).map Bool.not := by
          simp [parityCheckDistinguisher, PMF.map, Function.comp_def]
      _ = PMF.uniformOfFintype Bool := by
          rw [map_listDot_uniformList hv_len hv_ne, hnot]
  rw [hreal, hunif]
  have hreal_succ : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hunif_succ : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    apply NNReal.coe_injective
    simp [Game.succProbability, PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 := by norm_num
  have hdiff : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub hhalf]
    norm_num
  rw [Game.advantage, NNReal.nnDist_eq, hreal_succ, hunif_succ, hdiff, tsub_eq_zero_of_le hhalf]
  simp

/-- Single-parameter finite-control refutation from any parity-check witness orthogonal to all
columns of `C` at `n`: no `Game.IndistinguishableWithin` error `< 1 / 2` can hold under any
`ControlProfile` admitting the parity-check distinguisher. -/
theorem not_indistinguishableWithin_dualLPN_of_parityCheck {C : RegularCode}
    {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ} {B : ControlProfile} {v : ℕ → List Bool}
    (hv_len : (v n).length ≤ C.length n) (hv_ne : true ∈ v n)
    (hv_orth : ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
      BitString.listDot (v n) (C.column n j x) = false)
    (hB : WithinDistinguisherControl n B (parityCheckDistinguisher v))
    (hε : ε n B < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (C.length n)) (adversary n))
      WithinDistinguisherControl ε := by
  intro hconc
  have hle := hconc n B (parityCheckDistinguisher v) hB
  rw [advantage_parityCheckDistinguisher_eq_half C v n hv_len hv_ne hv_orth] at hle
  exact not_le_of_gt hε hle

/-- Asymptotic `¬ C.DualLPN` refutation (`[BoyleCouteauGilboaIshaiKohlScholl2019]`, Remark 8)
whenever a polynomial-time parity-check vector `v` has length `≤ C.length n`, contains `true`, and
is orthogonal to every valid column of `C` at all security parameters. -/
theorem not_dualLPN_of_parityCheck {C : RegularCode} {v : ℕ → List Bool}
    (hv : ComputableInPolyTime v encUnary encBits)
    (hv_len : ∀ n, (v n).length ≤ C.length n) (hv_ne : ∀ n, true ∈ v n)
    (hv_orth : ∀ n, ∀ j < C.blocks n, ∀ x : List Bool, x.length = C.blockDepth n →
      BitString.listDot (v n) (C.column n j x) = false) :
    ¬ C.DualLPN := by
  intro hLPN
  have hadv := hLPN (parityCheckDistinguisher v) (isPPT_parityCheckDistinguisher hv)
  refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
  have hconst : (fun _ : ℕ => (1 / 2 : ℝ≥0)) = fun n =>
      Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n)) (parityCheckDistinguisher v n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (parityCheckDistinguisher v n)) :=
    funext fun n =>
      (advantage_parityCheckDistinguisher_eq_half C v n (hv_len n) (hv_ne n) (hv_orth n)).symm
  rw [hconst]
  exact hadv

/-! ### Syndrome-image cardinality bound and brute-force enumerator -/

/-- Finite set of all syndromes of `C` at security parameter `n`, enumerated from flat `(t * d)`-bit
offset words. -/
@[expose] def syndromeImageFinset (C : RegularCode) (n : ℕ) : Finset (List Bool) :=
  ((BitString.enumList (C.blocks n * C.blockDepth n)).map fun flat =>
    C.syndrome n (BitString.listRows (C.blocks n) (C.blockDepth n) flat)).toFinset

/-- Every syndrome in the support of `C.syndromeSample n` belongs to `syndromeImageFinset C n`. -/
theorem mem_syndromeImageFinset_of_mem_support {C : RegularCode} {n : ℕ} {word : List Bool}
    (hw : word ∈ (ProbComp.eval (C.syndromeSample n)).support) :
    word ∈ syndromeImageFinset C n := by
  obtain ⟨offsets, hlen, hwords, rfl⟩ := (mem_support_syndromeSample_iff C n word).mp hw
  rw [syndromeImageFinset, List.mem_toFinset, List.mem_map]
  refine ⟨offsets.flatten, BitString.mem_enumList.mpr ?_, ?_⟩
  · rw [List.length_flatten, List.map_congr_left (fun x hx => hwords x hx),
      List.map_const', List.sum_replicate, smul_eq_mul, hlen]
  · rw [← hlen, BitString.listRows_flatten offsets hwords]

/-- **Syndrome-image cardinality bound**: at most `2 ^ (C.blocks n * C.blockDepth n)` syndromes can
be produced by `C.syndromeSample n`. -/
theorem card_syndromeImageFinset_le (C : RegularCode) (n : ℕ) :
    (syndromeImageFinset C n).card ≤ 2 ^ (C.blocks n * C.blockDepth n) := by
  rw [syndromeImageFinset]
  exact (List.toFinset_card_le _).trans (by simp [BitString.length_enumList])

/-- Brute-force enumerator distinguisher testing whether `word` lies in the `2 ^ (t * d)`-entry
syndrome image of `C` at security parameter `n`. -/
@[expose] def bruteForceDistinguisher (C : RegularCode) : Distinguisher :=
  fun n word =>
    pure ((BitString.enumList (C.blocks n * C.blockDepth n)).any fun flat =>
      C.syndrome n (BitString.listRows (C.blocks n) (C.blockDepth n) flat) == word)

private theorem bruteForceDistinguisher_eq_decide (C : RegularCode) (n : ℕ) (word : List Bool) :
    bruteForceDistinguisher C n word = pure (decide (word ∈ syndromeImageFinset C n)) := by
  dsimp only [bruteForceDistinguisher]
  apply congrArg (pure : Bool → ProbComp Bool)
  apply Bool.eq_iff_iff.mpr
  simp only [syndromeImageFinset, List.mem_toFinset, List.mem_map, List.any_eq_true, beq_iff_eq,
    decide_eq_true_eq]

/-- `bruteForceDistinguisher C` is uniform strict PPT whenever `C.IsEfficient` holds and
`2 ^ (C.blocks n * C.blockDepth n)` is polynomially bounded in `n`. -/
theorem isPPT_bruteForceDistinguisher {C : RegularCode} (hC : C.IsEfficient)
    (hpoly : PolynomiallyBounded fun n => 2 ^ (C.blocks n * C.blockDepth n)) :
    IsPPT encBool (bruteForceDistinguisher C) := by
  have _ := hC.blocks
  have _ := hC.blockDepth
  have _ := hC.syndrome
  have hcount : ComputableInPolyTime (fun p : ℕ × List Bool => C.blocks p.1 * C.blockDepth p.1)
      (encProd encUnary encBits) encUnary := by
    fun_prop
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hpoly
  have hbudget : PolyBounded (fun p : ℕ × List Bool => (encProd encUnary encBits p).length)
      (fun p : ℕ × List Bool => 2 ^ (C.blocks p.1 * C.blockDepth p.1)) := by
    refine PolyBounded.of_forall_le c d fun p => (hcd p.1).trans ?_
    have hlen_le : p.1 ≤ (encProd encUnary encBits p).length := by
      have : (encUnary p.1).length ≤ (encProd encUnary encBits p).length := by
        enc_len
      simpa using this
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hlen_le) d)
  have henum : ComputableInPolyTime
      (fun p : ℕ × List Bool => BitString.enumList (C.blocks p.1 * C.blockDepth p.1))
      (encProd encUnary encBits) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hcount hbudget
  have hrows : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool =>
        BitString.listRows (C.blocks q.1.1) (C.blockDepth q.1.1) q.2)
      (encProd (encProd encUnary encBits) encBits) (encList encBits) := by
    fun_prop
  have hany : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (BitString.enumList (C.blocks p.1 * C.blockDepth p.1)).any fun flat =>
          C.syndrome p.1 (BitString.listRows (C.blocks p.1) (C.blockDepth p.1) flat) == p.2)
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.anyWithInput henum (by realize_ppt)
  realize_ppt [bruteForceDistinguisher]

/-- Every polynomial-time brute-force enumerator runs within a polynomially bounded
`ControlProfile` under `WithinDistinguisherControl`. -/
theorem exists_withinDistinguisherControl_bruteForce {C : RegularCode} (hC : C.IsEfficient)
    (hpoly : PolynomiallyBounded fun n => 2 ^ (C.blocks n * C.blockDepth n)) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B (bruteForceDistinguisher C) :=
  exists_withinControlProfile_of_isPPTOn (isPPT_bruteForceDistinguisher hC hpoly).on

/-- **Quantitative compression / low-entropy lower bound**: at every security parameter `n`,
`bruteForceDistinguisher C` distinguishes `C.syndromeSample n` from uniform `C.length n`-bit
words with advantage at least `1 - 2 ^ (C.blocks n * C.blockDepth n) / 2 ^ (C.length n)`. -/
theorem le_advantage_bruteForceDistinguisher (C : RegularCode) (n : ℕ) :
    (1 : ℝ≥0) - ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) ≤
      Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n)) (bruteForceDistinguisher C n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (bruteForceDistinguisher C n)) := by
  have hreal :
      distinguishingGame (ProbComp.eval (C.syndromeSample n)) (bruteForceDistinguisher C n) =
        PMF.pure true := by
    rw [distinguishingGame_eq_bind]
    calc
      (ProbComp.eval (C.syndromeSample n)).bind
          (fun w => ProbComp.eval (bruteForceDistinguisher C n w)) =
          (ProbComp.eval (C.syndromeSample n)).bind (fun _ => PMF.pure true) := by
          refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
          simp [bruteForceDistinguisher_eq_decide, mem_syndromeImageFinset_of_mem_support hw]
      _ = PMF.pure true := PMF.bind_const _ _
  have hunif :
      (distinguishingGame (BitString.uniformList (C.length n))
          (bruteForceDistinguisher C n) true) ≤
        ((2 : ENNReal) ^ (C.blocks n * C.blockDepth n)) / ((2 : ENNReal) ^ (C.length n)) := by
    rw [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
    have hbind :
        ((BitString.uniformList (C.length n)).bind
            (fun w => ProbComp.eval (bruteForceDistinguisher C n w))) true =
          (BitString.uniformList (C.length n)).toOuterMeasure (syndromeImageFinset C n) := by
      rw [PMF.toOuterMeasure_apply_finset]
      simp only [bruteForceDistinguisher_eq_decide, ProbComp.eval_pure, PMF.bind_apply,
        PMF.pure_apply]
      rw [tsum_eq_sum (s := syndromeImageFinset C n)]
      · refine Finset.sum_congr rfl fun w hw => by simp [hw]
      · intro w hw
        simp [hw]
    rw [hbind]
    calc
      (BitString.uniformList (C.length n)).toOuterMeasure (syndromeImageFinset C n) ≤
          ((syndromeImageFinset C n).card : ENNReal) * ((1 : ENNReal) / 2 ^ (C.length n)) :=
          BitString.toOuterMeasure_uniformList_finset_le _ _
      _ ≤ ((2 : ENNReal) ^ (C.blocks n * C.blockDepth n)) * ((1 : ENNReal) / 2 ^ (C.length n)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_syndromeImageFinset_le C n) (by simp)
      _ = ((2 : ENNReal) ^ (C.blocks n * C.blockDepth n)) / ((2 : ENNReal) ^ (C.length n)) := by
          rw [mul_one_div]
  have hreal_succ :
      Game.succProbability
        (distinguishingGame (ProbComp.eval (C.syndromeSample n))
          (bruteForceDistinguisher C n)) = 1 := by
    simp [hreal, Game.succProbability]
  have hunif_succ :
      Game.succProbability
          (distinguishingGame (BitString.uniformList (C.length n))
            (bruteForceDistinguisher C n)) ≤
        ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    simpa [ENNReal.coe_div] using hunif
  have hdiff :
      (1 : ℝ≥0) - ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) ≤
      Game.succProbability
          (distinguishingGame (ProbComp.eval (C.syndromeSample n))
            (bruteForceDistinguisher C n)) -
        Game.succProbability
          (distinguishingGame (BitString.uniformList (C.length n))
            (bruteForceDistinguisher C n)) := by
    rw [hreal_succ]
    exact tsub_le_tsub_left hunif_succ 1
  rw [Game.advantage, NNReal.nnDist_eq]
  exact hdiff.trans (le_max_left _ _)

/-- Whenever `C.blocks n * C.blockDepth n + 1 ≤ C.length n`, `bruteForceDistinguisher C` achieves
advantage at least `1 / 2` against `C`. -/
theorem half_le_advantage_bruteForceDistinguisher (C : RegularCode) {n : ℕ}
    (hgap : C.blocks n * C.blockDepth n + 1 ≤ C.length n) :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage
        (distinguishingGame (ProbComp.eval (C.syndromeSample n)) (bruteForceDistinguisher C n))
        (distinguishingGame (BitString.uniformList (C.length n))
          (bruteForceDistinguisher C n)) := by
  have hratio : ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) ≤
      1 / 2 := by
    have hpow : (2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n) * 2 ≤ (2 : ℝ≥0) ^ (C.length n) := by
      have hnat : 2 ^ (C.blocks n * C.blockDepth n) * 2 ≤ 2 ^ (C.length n) := by
        simpa [pow_succ] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hgap
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [one_mul] using hpow
  have hsub : (1 / 2 : ℝ≥0) ≤
      1 - ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n)) := by
    have : (1 / 2 : ℝ≥0) = 1 - (1 / 2 : ℝ≥0) := by
      apply NNReal.coe_injective
      norm_num
    rw [this]
    exact tsub_le_tsub_left hratio 1
  exact hsub.trans (le_advantage_bruteForceDistinguisher C n)

/-- Single-parameter finite-control compression refutation: no `Game.IndistinguishableWithin`
bound `< 1 - 2 ^ (t * d) / 2 ^ m` can hold under any `ControlProfile` admitting
`bruteForceDistinguisher C` at `n`. -/
theorem not_indistinguishableWithin_dualLPN_of_compression {C : RegularCode}
    {ε : ℕ → ControlProfile → ℝ≥0} {n : ℕ} {B : ControlProfile}
    (hB : WithinDistinguisherControl n B (bruteForceDistinguisher C))
    (hε : ε n B <
      1 - ((2 : ℝ≥0) ^ (C.blocks n * C.blockDepth n)) / ((2 : ℝ≥0) ^ (C.length n))) :
    ¬ Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (adversary n))
      (fun adversary n => distinguishingGame (BitString.uniformList (C.length n)) (adversary n))
      WithinDistinguisherControl ε := by
  intro hconc
  exact not_le_of_gt hε
    ((le_advantage_bruteForceDistinguisher C n).trans
      (hconc n B (bruteForceDistinguisher C) hB))

/-- Asymptotic `¬ C.DualLPN` refutation when `C` is efficient, `2 ^ (C.blocks n * C.blockDepth n)`
is polynomially bounded in `n`, and the code compresses below syndrome length (`t * d + 1 ≤ m`). -/
theorem not_dualLPN_of_compression {C : RegularCode} (hC : C.IsEfficient)
    (hpoly : PolynomiallyBounded fun n => 2 ^ (C.blocks n * C.blockDepth n))
    (hgap : ∀ n, C.blocks n * C.blockDepth n + 1 ≤ C.length n) :
    ¬ C.DualLPN := by
  intro hLPN
  have hadv := hLPN (bruteForceDistinguisher C) (isPPT_bruteForceDistinguisher hC hpoly)
  refine not_negligible_const (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
  exact negligible_of_le hadv (fun n => half_le_advantage_bruteForceDistinguisher C (hgap n))

end Cslib.Crypto.RegularCode
