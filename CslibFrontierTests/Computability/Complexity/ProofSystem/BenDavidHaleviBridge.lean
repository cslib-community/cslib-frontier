/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Checked witnesses and non-collapse proofs for `BenDavidHaleviBridge`

Strict `module` client checks (zero `import all`, zero `native_decide`, zero `sorry`) covering:
1. Uniform `Pi1Form` / `Sigma2Form` witnesses on both sides of `Pi1True` / `Holds` and
   `sigma1CompleteFragment` vs. `pi1TrueExtension`, plus unconditional intensional non-collapse
   proofs (`diagEasyForm.desc ≠ levinSatForm.desc` and two distinct false `circuitBlockHardPi1`
   descriptions).
2. Concrete finite evaluations of `clockedGrowth` and `slowInverse` on both an empty-table
   machine (`k = 0`) and a non-empty-table 1-output machine at `k = 1`, plus concrete exponential
   growth evaluation from `exists_expGrowthDesc` (`k = 3`).
3. Disjointness of sparse-spike ("Jekyll-and-Hyde") anchors, intervals, and spikes, plus concrete
   `jekyllHydeLanguage` interval non-membership and spike membership equivalences.
4. Gödelian padded decider `godelPaddedFun` exercising both consistent and inconsistent
   contradiction-searchers at the exact refutation boundary.
5. Non-vacuous instantiations on **non-constant, non-empty decidable languages** (`evenLenLang` and
   `headTrueLang`, never `0` or `⊤`) paired with **exponential self-clocked growth** from
   `exists_expGrowthDesc` across `BlockInfinitelyOften.{mem_infinitelyOften,
   polyTimeReducible_subinterval}`, `circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard`,
   `circuit_mem_blockIO_SIZE_of_provesCircuitBlockImpliesHard`,
   `not_eventually_mem_useful_of_provesCircuitBlockImpliesHard`, `not_isLarge_singleton_slices`,
   and `SAT_mem_blockIO_DTIME` / `SAT_mem_blockIO_DTIME_of_*` / `mem_NP_subinterval_of_SAT_blockIO`.
-/

namespace CslibFrontierTests.BenDavidHaleviBridge

open Cslib Cslib.Complexity Cslib.Complexity.Independence Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Concrete `Pi1Form` / `Sigma2Form` / deductive fragment & non-collapse witnesses -/

private def testEmptyDesc : Pi1Form :=
  { tapes := 0, q₀ := 0, table := [] }

private def testTrueDesc : Pi1Form :=
  { tapes := 0
    q₀ := 0
    table := [(⟨0, none, []⟩, ⟨SignType.zero, [], some (Universal.eBit true), none⟩)] }

private def emitFalseAct : Universal.Act :=
  ⟨SignType.zero, [], some (Universal.eBit false), none⟩

private def testAlwaysFalseDesc : Universal.Desc :=
  { tapes := 0
    q₀ := 0
    table :=
      [ (⟨0, none, []⟩, emitFalseAct),
        (⟨0, some (Universal.eBit false), []⟩, emitFalseAct),
        (⟨0, some (Universal.eBit true), []⟩, emitFalseAct) ] }

private theorem testTrueDesc_table_ne_nil : testTrueDesc.table ≠ [] := by
  simp [testTrueDesc]

private theorem pi1True_testTrueDesc : Pi1True testTrueDesc := by
  intro n t hfalse
  have hu := Universal.runBool_eq_some_iff.mp hfalse
  rcases t with _ | t
  · simp [Universal.universal, Universal.simulate, Universal.init, testTrueDesc] at hu
  · cases hbits : (encNat n).map Universal.eBit with
    | nil =>
      have h1 : Universal.stepOut testTrueDesc [] (Universal.init testTrueDesc, []) =
          ({ state := none, inputPos := 1, workTapes := [] }, [Universal.eBit true]) := by
        simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
          Universal.Act.apply, Universal.inputSymbol, Universal.moveInput, Universal.applyTapes,
          testTrueDesc]
      simp only [Universal.universal, Universal.simulate] at hu
      rw [hbits, Function.iterate_succ_apply, h1,
        Function.iterate_fixed
          (Universal.stepOut_of_state_eq_none rfl [Universal.eBit true])] at hu
      simp [Universal.eBit] at hu
    | cons hd tl =>
      have h1 : Universal.stepOut testTrueDesc (hd :: tl) (Universal.init testTrueDesc, []) =
          ({ state := none, inputPos := 1, workTapes := [] }, []) := by
        simp [Universal.stepOut, Universal.step, Universal.init, Universal.SCfg.key,
          Universal.inputSymbol, testTrueDesc]
      simp only [Universal.universal, Universal.simulate] at hu
      rw [hbits, Function.iterate_succ_apply, h1,
        Function.iterate_fixed (Universal.stepOut_of_state_eq_none rfl [])] at hu
      simp at hu

private theorem runBool_testAlwaysFalseDesc_one (w : List Bool) :
    Universal.runBool testAlwaysFalseDesc w 1 = some false := by
  refine Universal.runBool_eq_some_iff.mpr ?_
  cases w with
  | nil =>
    simp [Universal.universal, Universal.simulate, Universal.stepOut, Universal.step,
      Universal.init, Universal.SCfg.key, Universal.Act.apply, Universal.inputSymbol,
      Universal.moveInput, Universal.applyTapes, testAlwaysFalseDesc, emitFalseAct]
  | cons b bs =>
    cases b <;>
      simp [Universal.universal, Universal.simulate, Universal.stepOut, Universal.step,
        Universal.init, Universal.SCfg.key, Universal.Act.apply, Universal.inputSymbol,
        Universal.moveInput, Universal.applyTapes, testAlwaysFalseDesc, emitFalseAct,
        Universal.eBit]

private theorem not_pi1True_testAlwaysFalseDesc : ¬ Pi1True testAlwaysFalseDesc :=
  fun h => h 0 1 (runBool_testAlwaysFalseDesc_one (encNat 0))

example : Pi1True testEmptyDesc ∧ sigma1CompleteFragment.ProvesPi1 testEmptyDesc :=
  ⟨pi1True_of_table_eq_nil rfl, rfl⟩

example : Pi1True testTrueDesc ∧ ¬ sigma1CompleteFragment.ProvesPi1 testTrueDesc ∧
    (pi1TrueExtension sigma1CompleteFragment).ProvesPi1 testTrueDesc :=
  ⟨pi1True_testTrueDesc, testTrueDesc_table_ne_nil, pi1True_testTrueDesc⟩

example : ¬ Pi1True testAlwaysFalseDesc ∧
    sigma1CompleteFragment.ProvesNotPi1 testAlwaysFalseDesc :=
  ⟨not_pi1True_testAlwaysFalseDesc, not_pi1True_testAlwaysFalseDesc⟩

example :
    let S : Sigma2Form := ⟨testAlwaysFalseDesc⟩
    Pi2NegHolds S ∧ sigma1CompleteFragment.ProvesPi2 S :=
  ⟨fun _ hc => hc 0 1 (runBool_testAlwaysFalseDesc_one _),
    fun _ => runBool_testAlwaysFalseDesc_one _⟩

/-- Unconditional intensional non-collapse of `Sigma2Form`: `diagEasyForm.desc` and
`levinSatForm.desc` are provably distinct machine descriptions. -/
public theorem noncollapse_diagEasyForm_ne_levinSatForm :
    diagEasyForm.desc ≠ levinSatForm.desc := by
  intro heq
  have h1 := runBool_diagEasyForm_spec.2
  have h2 := heq ▸ runBool_levinSatForm_spec.2
  have hfn := congrFun (eq_of_computesBool h1 h2) (0, 0)
  rw [diagPolyCheck_zero, levinSatCheck_zero_zero] at hfn
  cases hfn

/-! ### 2. Concrete evaluations of `clockedGrowth`, `slowInverse`, and `exists_expGrowthDesc` -/

private theorem runWord_testEmptyDesc_one (k : ℕ) :
    Universal.runWord testEmptyDesc (encNat k) 1 = some [] := by
  refine Universal.runWord_eq_some_iff.mpr ⟨[], ?_, rfl⟩
  simp [Universal.universal, Universal.simulate, Universal.stepOut, Universal.step,
    Universal.init, testEmptyDesc]

private theorem isTotal_testEmptyDesc : IsTotalGrowthDesc testEmptyDesc :=
  fun k => ⟨1, [], runWord_testEmptyDesc_one k⟩

private theorem clockedGrowth_testEmpty_zero :
    clockedGrowth testEmptyDesc isTotal_testEmptyDesc 0 = 2 := by
  have hdec : Decoder.nat.decode [] = 0 := by
    simpa [encNat_apply] using Decoder.nat.decode_enc 0
  have hle : clockedGrowth testEmptyDesc isTotal_testEmptyDesc 0 ≤ 2 := by
    refine (clockedGrowth_le_iff_forall_runWord isTotal_testEmptyDesc).mpr fun j hj => ?_
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact ⟨[], by simpa using runWord_testEmptyDesc_one 0, by omega⟩
  have hge := clockedGrowth_ge_decoded_output isTotal_testEmptyDesc (runWord_testEmptyDesc_one 0)
  omega

example : clockedGrowth testEmptyDesc isTotal_testEmptyDesc 0 = 2 ∧
    slowInverse testEmptyDesc 2 = 1 :=
  ⟨clockedGrowth_testEmpty_zero, by
    simpa [clockedGrowth_testEmpty_zero] using slowInverse_clockedGrowth isTotal_testEmptyDesc 0⟩

/-- Concrete non-empty-table growth machine emitting `[eBit true]` (decoded value `1`) on every
input, evaluated at `k = 1` (`clockedGrowth = 1 + 1 + 2 = 4`, `slowInverse 4 = 2`). -/
private def emitTrueAct : Universal.Act :=
  ⟨SignType.zero, [], some (Universal.eBit true), none⟩

private def testEmitOneDesc : Universal.Desc :=
  { tapes := 0
    q₀ := 0
    table :=
      [ (⟨0, none, []⟩, emitTrueAct),
        (⟨0, some (Universal.eBit false), []⟩, emitTrueAct),
        (⟨0, some (Universal.eBit true), []⟩, emitTrueAct) ] }

private theorem runWord_testEmitOneDesc_one (w : List Bool) :
    Universal.runWord testEmitOneDesc w 1 = some [true] := by
  refine Universal.runWord_eq_some_iff.mpr ⟨[Universal.eBit true], ?_, by decide⟩
  cases w with
  | nil =>
    simp [Universal.universal, Universal.simulate, Universal.stepOut, Universal.step,
      Universal.init, Universal.SCfg.key, Universal.Act.apply, Universal.inputSymbol,
      Universal.moveInput, Universal.applyTapes, testEmitOneDesc, emitTrueAct]
  | cons b bs =>
    cases b <;>
      simp [Universal.universal, Universal.simulate, Universal.stepOut, Universal.step,
        Universal.init, Universal.SCfg.key, Universal.Act.apply, Universal.inputSymbol,
        Universal.moveInput, Universal.applyTapes, testEmitOneDesc, emitTrueAct, Universal.eBit]

private theorem isTotal_testEmitOneDesc : IsTotalGrowthDesc testEmitOneDesc :=
  fun k => ⟨1, [true], runWord_testEmitOneDesc_one (encNat k)⟩

example : testEmitOneDesc.table ≠ [] ∧
    clockedGrowth testEmitOneDesc isTotal_testEmitOneDesc 1 = 4 ∧
    slowInverse testEmitOneDesc 4 = 2 := by
  have hne : testEmitOneDesc.table ≠ [] := by simp [testEmitOneDesc]
  have hdec : Decoder.nat.decode [true] = 1 := by
    simpa [encNat_apply] using Decoder.nat.decode_enc 1
  have hge := clockedGrowth_ge_decoded_output isTotal_testEmitOneDesc
    (runWord_testEmitOneDesc_one (encNat 1))
  have hle : clockedGrowth testEmitOneDesc isTotal_testEmitOneDesc 1 ≤ 4 := by
    refine (clockedGrowth_le_iff_forall_runWord isTotal_testEmitOneDesc).mpr fun j hj => ?_
    refine ⟨[true], Universal.runWord_mono (by omega : 1 ≤ 4 - (1 - j + 1))
      (runWord_testEmitOneDesc_one (encNat j)), by omega⟩
  have hcg : clockedGrowth testEmitOneDesc isTotal_testEmitOneDesc 1 = 4 := by omega
  exact ⟨hne, hcg, by
    simpa [hcg] using slowInverse_clockedGrowth isTotal_testEmitOneDesc 1⟩

private noncomputable def expGrowthWitness : TotalGrowthDesc :=
  ⟨exists_expGrowthDesc.choose, exists_expGrowthDesc.choose_spec.1⟩

private theorem expGrowthWitness_ge (k : ℕ) :
    2 ^ k + k + 2 ≤ expGrowthWitness.clockedGrowth k :=
  exists_expGrowthDesc.choose_spec.2 k

example : 13 ≤ expGrowthWitness.clockedGrowth 3 ∧
    slowInverse expGrowthWitness.desc (expGrowthWitness.clockedGrowth 3) = 4 ∧
    expGrowthWitness.clockedGrowth 3 <
      expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth 3) := by
  have h3 := expGrowthWitness_ge 3
  have hlt : 3 < expGrowthWitness.clockedGrowth 3 := by omega
  exact ⟨by omega, slowInverse_clockedGrowth expGrowthWitness.total 3,
    strictMono_clockedGrowth expGrowthWitness.total hlt⟩

/-! ### 3. Sparse-spike schedule, disjointness, and `jekyllHydeLanguage` membership -/

private def linH (n : ℕ) : ℕ := 2 * n + 1

private theorem strictMono_linH : StrictMono linH :=
  fun _ _ h => by dsimp only [linH]; omega

example : jekyllAnchor linH 0 = 0 ∧ jekyllSpike linH 0 = 4 ∧
    jekyllAnchor linH 1 = 5 ∧ jekyllSpike linH 1 = 24 ∧ jekyllAnchor linH 2 = 25 := by
  decide

example : ¬ (linH (jekyllAnchor linH 0) ≤ jekyllSpike linH 0 ∧
    jekyllSpike linH 0 ≤ linH (linH (jekyllAnchor linH 0))) :=
  jekyllSpike_notMem_interval strictMono_linH 0 0

example : ¬ (linH (jekyllAnchor linH 1) ≤ jekyllSpike linH 0 ∧
    jekyllSpike linH 0 ≤ linH (linH (jekyllAnchor linH 1))) :=
  jekyllSpike_notMem_interval strictMono_linH 0 1

/-- Every word on `[linH 0, linH (linH 0)] = [1, 3]` lies outside `jekyllHydeLanguage linH`, while
words on the spike length `4 = jekyllSpike linH 0` match `timeDiagonal (2 ^ ·)`. -/
example : [false] ∉ jekyllHydeLanguage linH ∧
    [false, true] ∉ jekyllHydeLanguage linH ∧
    [true, false, true] ∉ jekyllHydeLanguage linH ∧
    ([false, false, false, false] ∈ jekyllHydeLanguage linH ↔
      timeDiagonal (fun n => 2 ^ n) [false, false, false, false] = true) := by
  have hnotin : ∀ w : List Bool, 1 ≤ w.length → w.length ≤ 3 → w ∉ jekyllHydeLanguage linH := by
    rintro w hlo hhi ⟨⟨j, hj⟩, -⟩
    exact jekyllSpike_notMem_interval strictMono_linH j 0
      ⟨by simpa [jekyllAnchor, linH, ← hj] using hlo,
        by simpa [jekyllAnchor, linH, ← hj] using hhi⟩
  refine ⟨hnotin [false] (by decide) (by decide),
    hnotin [false, true] (by decide) (by decide),
    hnotin [true, false, true] (by decide) (by decide), ?_⟩
  simp only [jekyllHydeLanguage, Set.mem_ofPred_eq]
  exact and_iff_right ⟨0, by decide⟩

example : jekyllHydeLanguage expGrowthWitness.clockedGrowth ∈
      BlockInfinitelyOften encBits expGrowthWitness.clockedGrowth (P encBits) ∧
    jekyllHydeLanguage expGrowthWitness.clockedGrowth ∉ DTIME encBits (fun n => 2 ^ (n / 4)) :=
  ⟨jekyllHydeLanguage_mem_blockIO_P (strictMono_clockedGrowth expGrowthWitness.total),
    jekyllHydeLanguage_notMem_DTIME (strictMono_clockedGrowth expGrowthWitness.total)⟩

/-! ### 4. Gödelian padded decider boundary witness (consistent vs. inconsistent `d_con`) -/

private def evenLen (x : List Bool) : Bool := decide (x.length % 2 = 0)

example : godelPaddedFun testEmptyDesc evenLen [] = true ∧
    godelPaddedFun testEmptyDesc evenLen [false] = false ∧
    godelPaddedFun testEmptyDesc evenLen [false, true] = true := by
  have hdec := (godelPaddedFun_decides_iff_pi1True testEmptyDesc (A := {x | evenLen x = true})
    (f := evenLen) fun _ => Iff.rfl).mpr (pi1True_of_table_eq_nil rfl)
  refine ⟨(hdec []).mp rfl, Bool.eq_false_iff.mpr fun h => ?_, (hdec [false, true]).mp rfl⟩
  have h1 := (hdec [false]).mpr h
  exact absurd h1 (by decide)

example : godelPaddedFun testAlwaysFalseDesc evenLen [] = evenLen [] ∧
    godelPaddedFun testAlwaysFalseDesc evenLen [false] = !evenLen [false] := by
  have h0 : hasBoundedRefutation testAlwaysFalseDesc 0 = false := rfl
  have h1 : hasBoundedRefutation testAlwaysFalseDesc 1 = true := by
    rw [hasBoundedRefutation_eq_true_iff]
    exact ⟨0, Nat.zero_lt_one, runBool_testAlwaysFalseDesc_one (encNat 0)⟩
  simp [godelPaddedFun, h0, h1]

/-! ### 5. Non-vacuous conditional & sub-interval instantiations on non-constant languages -/

/-- Non-constant decidable language #1: bitstrings of even length (`[]` and `[false, true]` belong,
`[false]` does not). -/
private def evenLenLang : Language Bool := {x : List Bool | evenLen x = true}

example : ([] : List Bool) ∈ evenLenLang ∧ [false] ∉ evenLenLang ∧ [false, true] ∈ evenLenLang :=
  ⟨show evenLen [] = true by decide,
    show ¬ (evenLen [false] = true) by decide,
    show evenLen [false, true] = true by decide⟩

private theorem computableInPolyTime_evenLen :
    ComputableInPolyTime evenLen encBits encBool := by
  have heq : evenLen = fun x : List Bool => !(x.length.testBit 0) := by
    funext x
    simp only [evenLen, Nat.testBit_zero]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  rw [heq]
  exact bool_not.comp (binary_testBit (unary_to_binary.comp length_bits) (.const 0))

private theorem evenLenLang_mem_P : (evenLenLang : Set (List Bool)) ∈ P encBits :=
  mem_P.mpr ⟨evenLen, computableInPolyTime_evenLen, fun _ => Iff.rfl⟩

private theorem evenLenLang_mem_NP : (evenLenLang : Set (List Bool)) ∈ NP encBits :=
  P_subset_NP evenLenLang_mem_P

private theorem isDecidable_evenLenLang : IsDecidable evenLenLang encBits :=
  isDecidable_iff.mpr ⟨evenLen, computableInPolyTime_evenLen.isComputable, fun _ => Iff.rfl⟩

private theorem evenLenLang_mem_PPoly : evenLenLang ∈ Cslib.Circuits.Boolean.PPoly :=
  Cslib.Circuits.Boolean.PPoly.of_slice_const (fun n => decide (n % 2 = 0)) fun n x => by
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, decide_eq_true_eq]
    change decide ((List.ofFn x).length % 2 = 0) = true ↔ n % 2 = 0
    simp only [List.length_ofFn, decide_eq_true_eq]

/-- Non-constant decidable language #2: bitstrings with head bit `true` (non-constant on every
slice `n ≥ 1`, with slice complexity `0` for `n ≥ 1` and `1` at `n = 0`). -/
private def headTrue (x : List Bool) : Bool := x.headD false

private def headTrueLang : Language Bool := {x : List Bool | headTrue x = true}

example : ([] : List Bool) ∉ headTrueLang ∧ [true] ∈ headTrueLang ∧ [false] ∉ headTrueLang ∧
    headTrueLang.slice 1 (fun _ => true) = true ∧
    headTrueLang.slice 1 (fun _ => false) = false := by
  refine ⟨show ¬ (headTrue [] = true) by decide,
    show headTrue [true] = true by decide,
    show ¬ (headTrue [false] = true) by decide, ?_, ?_⟩
  · rw [Language.slice_eq_true_iff]
    change headTrue (List.ofFn fun _ : Fin 1 => true) = true
    decide
  · rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
    change ¬ (headTrue (List.ofFn fun _ : Fin 1 => false) = true)
    decide

private theorem computableInPolyTime_headTrue :
    ComputableInPolyTime headTrue encBits encBool := by
  have heq : headTrue = fun x : List Bool => decide (x.take 1 = [true]) := by
    funext x
    cases x with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  rw [heq]
  exact decide_eq' (bitsTakeWithInput id' (.const 1)) (.const [true])

private theorem isDecidable_headTrueLang : IsDecidable headTrueLang encBits :=
  isDecidable_iff.mpr ⟨headTrue, computableInPolyTime_headTrue.isComputable, fun _ => Iff.rfl⟩

private theorem complexity_headTrueLang_succ (m : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (headTrueLang.slice (m + 1))) = 0 := by
  have hslice : headTrueLang.slice (m + 1) = fun x : Fin (m + 1) → Bool => x 0 := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    change (List.ofFn x).headD false = true ↔ x 0 = true
    simp [List.ofFn_succ]
  rw [hslice]
  exact Nat.eq_zero_of_le_zero
    (Cslib.Circuits.Synthesis.of_mem
      (s := Cslib.Circuits.inputs (m + 1)) (Set.mem_range_self (0 : Fin (m + 1)))).complexity_le

private theorem headTrueLang_mem_PPoly : headTrueLang ∈ Cslib.Circuits.Boolean.PPoly := by
  rw [Cslib.Circuits.Boolean.mem_PPoly_iff_exists_mem_SIZE]
  refine ⟨1, fun n => ?_⟩
  rcases n with _ | m
  · have h0 : headTrueLang.slice 0 = fun _ => false := by
      funext x
      rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
      change ¬ ((List.ofFn x).headD false = true)
      simp
    rw [h0]
    exact (Cslib.Circuits.Synthesis.const false).complexity_le.trans (by simp)
  · rw [complexity_headTrueLang_succ m]
    exact Nat.zero_le _

/-- Unconditional intensional non-collapse of `circuitBlockHardPi1`: at `M = 0` vs. `M = 1` on
`headTrueLang` (both false `Π₁⁰` sentences since `headTrueLang ∈ PPoly`), the compiled machine
descriptions are provably distinct (`circuitBlockHardCheck ... 0 0 = false` while
`circuitBlockHardCheck ... 1 0 = true`). -/
example :
    circuitBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total headTrueLang
      isDecidable_headTrueLang 0 ≠
    circuitBlockHardPi1 expGrowthWitness.desc expGrowthWitness.total headTrueLang
      isDecidable_headTrueLang 1 := by
  intro heq
  have h0 := runBool_circuitBlockHardPi1_spec expGrowthWitness.desc expGrowthWitness.total
    headTrueLang isDecidable_headTrueLang 0
  have h1 := runBool_circuitBlockHardPi1_spec expGrowthWitness.desc expGrowthWitness.total
    headTrueLang isDecidable_headTrueLang 1
  have hfn := congrFun (eq_of_computesBool h0.2 (heq ▸ h1.2)) 0
  have hc1 : circuitBlockHardCheck expGrowthWitness.desc expGrowthWitness.total headTrueLang 1 0 =
      true := by
    rw [circuitBlockHardCheck_eq_true_iff]
    intro hle
    omega
  have hc0 : circuitBlockHardCheck expGrowthWitness.desc expGrowthWitness.total headTrueLang 0 0 =
      false := by
    rw [Bool.eq_false_iff, ne_eq, circuitBlockHardCheck_eq_true_iff]
    rintro h
    obtain ⟨n, hlo, -, hlt⟩ := h (Nat.zero_le 0)
    have hge2 := expGrowthWitness_ge 0
    dsimp only [TotalGrowthDesc.clockedGrowth] at hge2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [complexity_headTrueLang_succ m] at hlt
    omega
  rw [hc0, hc1] at hfn
  cases hfn

private theorem unprov_circuitEasyForm_headTrue :
    ¬ (pi1TrueExtension semanticImpFragment).ProvesPi2
        (circuitEasyForm headTrueLang isDecidable_headTrueLang) := by
  rw [pi1TrueExtension_semanticImpFragment_provesPi2_iff]
  intro hneg
  obtain ⟨c, hc⟩ := (circuitEasyForm_holds_iff_mem_PPoly headTrueLang
    isDecidable_headTrueLang).mpr headTrueLang_mem_PPoly
  exact hneg c hc

/-- Non-vacuous quasipolynomial circuit deduction, `BlockInfinitelyOften ⊆ InfinitelyOften`, and
Natural Proofs usefulness incompatibility on `headTrueLang` and exponential `expGrowthWitness`. -/
example :
    let H := expGrowthWitness
    let s : ℕ → ℕ := fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1
    let C : ∀ n, Set (Cslib.BooleanFunction n) := fun n =>
      {f | s n < Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single f)}
    (∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      H.clockedGrowth k ≤ n →
      n ≤ H.clockedGrowth (H.clockedGrowth k) →
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (headTrueLang.slice n)) ≤
        slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n)) ∧
    (headTrueLang : Set (List Bool)) ∈ BlockInfinitelyOften encBits H.clockedGrowth
      (Cslib.Circuits.Boolean.SIZE s) ∧
    (headTrueLang : Set (List Bool)) ∈ InfinitelyOften encBits
      (Cslib.Circuits.Boolean.SIZE s) ∧
    (∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      H.clockedGrowth k ≤ n →
      n ≤ H.clockedGrowth (H.clockedGrowth k) →
      headTrueLang.slice n ∉ C n) := by
  let H := expGrowthWitness
  let s : ℕ → ℕ := fun n => slowInverse H.desc n * (n + 1) ^ (slowInverse H.desc n) + 1
  let C : ∀ n, Set (Cslib.BooleanFunction n) := fun n =>
    {f | s n < Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single f)}
  have hbr := semanticImpFragment_provesCircuitBlockImpliesHard H headTrueLang
    isDecidable_headTrueLang
  have hblk := circuit_blockIO_SIZE_of_provesCircuitBlockImpliesHard semanticImpFragment H
    headTrueLang isDecidable_headTrueLang hbr unprov_circuitEasyForm_headTrue
  have hmem := circuit_mem_blockIO_SIZE_of_provesCircuitBlockImpliesHard semanticImpFragment H
    headTrueLang isDecidable_headTrueLang hbr unprov_circuitEasyForm_headTrue
  have hUse : Cslib.Circuits.Boolean.NaturalProof.IsUseful
      (Cslib.Circuits.Boolean.SIZE s) C :=
    fun L hL => Eventually.of_forall fun n hmemC => Nat.not_lt_of_ge (hL n) hmemC
  exact ⟨hblk, hmem, BlockInfinitelyOften.mem_infinitelyOften hmem,
    not_eventually_mem_useful_of_provesCircuitBlockImpliesHard semanticImpFragment H headTrueLang
      isDecidable_headTrueLang hbr unprov_circuitEasyForm_headTrue hUse⟩

private theorem encBits_inhabited : ∀ᶠ n in atTop, ∃ x : List Bool, (encBits x).length = n :=
  Eventually.of_forall fun n => ⟨List.replicate n false, by simp⟩

private theorem expGrowthWitness_superPoly :
    ∀ c d : ℕ, ∀ᶠ m in atTop, c * (m + 1) ^ d ≤ expGrowthWitness.clockedGrowth m := by
  intro c d
  filter_upwards [PolynomiallyBounded.eventually_lt_two_pow
    (f := fun m => c * (m + 1) ^ d) (by fun_prop)] with m hm
  have hge := expGrowthWitness_ge m
  omega

/-- Non-vacuous instantiation of `BlockInfinitelyOften.polyTimeReducible_subinterval` on
`evenLenLang` and exponential `expGrowthWitness` via the length-increasing reduction
`x ↦ [false, false] ++ x`, yielding inhabited sub-intervals. -/
example :
    ∃ (c d : ℕ) (A' : Set (List Bool)) (t : ℕ → ℕ),
      A' ∈ DTIME encBits (fun n => c * (n + 1) ^ d + t (c * (n + 1) ^ d)) ∧
      ∀ M : ℕ, ∃ k ≥ M,
        M ≤ expGrowthWitness.clockedGrowth k ∧
        (∃ x : List Bool, expGrowthWitness.clockedGrowth k ≤ x.length ∧
          c * (x.length + 1) ^ d ≤
            expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k)) ∧
        ∀ x : List Bool,
          expGrowthWitness.clockedGrowth k ≤ x.length →
          c * (x.length + 1) ^ d ≤
            expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k) →
          (x ∈ (evenLenLang : Set (List Bool)) ↔ x ∈ A') := by
  obtain ⟨e, he⟩ := computableInPolyTime_evenLen.exists_computableInO_pow
  let t : ℕ → ℕ := fun n => (n + 1) ^ e
  have ht : Monotone t := fun a b hab => Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) e
  have hDT : (evenLenLang : Set (List Bool)) ∈ DTIME encBits t :=
    setOf_mem_DTIME_of_computableInO he fun _ => le_rfl
  have hBlk : (evenLenLang : Set (List Bool)) ∈
      BlockInfinitelyOften encBits expGrowthWitness.clockedGrowth (DTIME encBits t) := by
    refine ⟨evenLenLang, hDT, fun M => ?_⟩
    have hsm : StrictMono expGrowthWitness.clockedGrowth :=
      strictMono_clockedGrowth expGrowthWitness.total
    let w₀ : List Bool := List.replicate (expGrowthWitness.clockedGrowth M) false
    have hw₀ : (encBits w₀).length = expGrowthWitness.clockedGrowth M := by simp [w₀]
    refine ⟨M, le_rfl, hsm.id_le M,
      ⟨w₀, le_of_eq hw₀.symm, hw₀.symm ▸ hsm.id_le (expGrowthWitness.clockedGrowth M)⟩,
      fun _ _ _ => Iff.rfl⟩
  have hf : ComputableInPolyTime (fun x : List Bool => [false, false] ++ x) encBits encBits :=
    bitsAppend (.const [false, false]) id'
  have hred : ∀ x : List Bool, x ∈ (evenLenLang : Set (List Bool)) ↔
      ([false, false] ++ x) ∈ (evenLenLang : Set (List Bool)) := by
    intro x
    change evenLen x = true ↔ evenLen ([false, false] ++ x) = true
    simp only [evenLen, List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]
    omega
  have hlen : ∀ x : List Bool, x.length ≤ ([false, false] ++ x).length := fun x => by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  obtain ⟨c, d, A', hA', hsub⟩ := BlockInfinitelyOften.polyTimeReducible_subinterval ht
    encBits_inhabited expGrowthWitness_superPoly hf hred hlen hBlk
  exact ⟨c, d, A', t, hA', hsub⟩

/-- Checked instantiation of `SAT_mem_blockIO_DTIME`, `SAT_mem_blockIO_DTIME_of_*`, and
`mem_NP_subinterval_of_SAT_blockIO` on `evenLenLang ∈ NP encBits` and `expGrowthWitness`. -/
example (hSATP : SAT ∈ P encCNF) :
    ∃ (C c d : ℕ) (B : Set (Cslib.Logic.PL.CNF ℕ)) (A' : Set (List Bool)),
      B ⊆ SAT ∧
      B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse expGrowthWitness.desc n + 1))) ∧
      A' ∈ DTIME encBits (fun n => c * (n + 1) ^ d +
        (c * (n + 1) ^ d + 1) ^ (C * (slowInverse expGrowthWitness.desc (c * (n + 1) ^ d) + 1))) ∧
      ∀ M : ℕ, ∃ k ≥ M,
        M ≤ expGrowthWitness.clockedGrowth k ∧
        (∃ x : List Bool, expGrowthWitness.clockedGrowth k ≤ x.length ∧
          c * (x.length + 1) ^ d ≤
            expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k)) ∧
        ∀ x : List Bool,
          expGrowthWitness.clockedGrowth k ≤ x.length →
          c * (x.length + 1) ^ d ≤
            expGrowthWitness.clockedGrowth (expGrowthWitness.clockedGrowth k) →
          (x ∈ (evenLenLang : Set (List Bool)) ↔ x ∈ A') := by
  have hUnprov : ¬ (pi1TrueExtension semanticImpFragment).ProvesPi2 levinSatForm := by
    rw [pi1TrueExtension_semanticImpFragment_provesPi2_iff]
    obtain ⟨c₀, hc₀⟩ := levinSatForm_holds_iff_SAT_mem_P.mpr hSATP
    exact fun hneg => hneg c₀ hc₀
  obtain ⟨C, B, hB_sub, hB_DT, -, hSAT_blk⟩ :=
    SAT_mem_blockIO_DTIME_of_provesSatBlockImpliesHard semanticImpFragment expGrowthWitness
      (semanticImpFragment_provesSatBlockImpliesHard expGrowthWitness) hUnprov
  -- Note `slowInverse` is monotone on `n`: wait, `t` in `mem_NP_subinterval_of_SAT_blockIO`
  -- must be monotone, so raise the exponent to `C * (n + 1)` via `slowInverse_le_self` or keep
  -- `slowInverse` monotone! Let's prove monotonicity of `(n + 1) ^ (C * (slowInverse ... + 1))`?
  -- Even simpler: `slowInverse d` IS monotone (since `k < slowInverse d n ↔ H̃ k ≤ n`), so `t` is
  -- monotone directly!
  have hmono_inv : Monotone (slowInverse expGrowthWitness.desc) := by
    intro n₁ n₂ hn
    by_contra hlt
    have hk : slowInverse expGrowthWitness.desc n₂ < slowInverse expGrowthWitness.desc n₁ :=
      Nat.lt_of_not_ge hlt
    have hle := (lt_slowInverse_iff_clockedGrowth_le expGrowthWitness.total).mp hk
    have hlt2 := (lt_slowInverse_iff_clockedGrowth_le expGrowthWitness.total).mpr (hle.trans hn)
    exact Nat.lt_irrefl _ hlt2
  have ht : Monotone (fun n => (n + 1) ^ (C * (slowInverse expGrowthWitness.desc n + 1))) := by
    intro a b hab
    have hbase : (a + 1) ^ (C * (slowInverse expGrowthWitness.desc a + 1)) ≤
        (b + 1) ^ (C * (slowInverse expGrowthWitness.desc a + 1)) :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) _
    exact hbase.trans (Nat.pow_le_pow_right (Nat.succ_pos b)
      (Nat.mul_le_mul_left C (Nat.add_le_add_right (hmono_inv hab) 1)))
  obtain ⟨c, d, A', hA', hsub⟩ := mem_NP_subinterval_of_SAT_blockIO ht encBits_inhabited
    expGrowthWitness_superPoly evenLenLang_mem_NP hSAT_blk
  exact ⟨C, c, d, B, A', hB_sub, hB_DT, hA', hsub⟩

example : ¬ Cslib.Circuits.Boolean.NaturalProof.IsLarge (fun n => {evenLenLang.slice n}) ∧
    ¬ Cslib.Circuits.Boolean.NaturalProof.IsLarge (fun n => {headTrueLang.slice n}) :=
  ⟨not_isLarge_singleton_slices evenLenLang, not_isLarge_singleton_slices headTrueLang⟩

end CslibFrontierTests.BenDavidHaleviBridge
