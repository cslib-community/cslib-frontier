/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Trace

/-!
# Recursive Hopcroft–Paul–Valiant Word-RAM evaluator: soundness, completeness, and space budget

Constructive recursive `HPV-RAM` simulation on canonical `Cslib.WordRAM.Program B r` executions and
`Cslib.WordRAM.RAMTIME B encBits t` for any basis `B : Cslib.WordRAM.Basis`. Lowering `evalHPV` to
`Turing.MultiTapeTM` is a separate follow-up.

## Main definitions

* `Cslib.WordRAM.HPV.EvalRet`, `Cslib.WordRAM.HPV.OracleLayer`, `Cslib.WordRAM.HPV.ancFree`:
  return record, ancestor oracle stack, and committed stack budget.
* `Cslib.WordRAM.HPV.evalBase`, `Cslib.WordRAM.HPV.evalHPV`, `Cslib.WordRAM.HPV.oracleHPV`,
  `Cslib.WordRAM.HPV.OracleExact`: Base Mode, recursive evaluator, ancestor oracle, and exactness.

## Main results

* `Cslib.WordRAM.HPV.evalHPV_eq`, `Cslib.WordRAM.HPV.evalHPV_sound`,
  `Cslib.WordRAM.HPV.evalHPV_complete`: unfolding, soundness/target-independence, and completeness.
* `Cslib.WordRAM.HPV.RAMTIME_exists_hpv_evaluator`: unconditional linear bit-space evaluator for
  every `A ∈ RAMTIME B encBits t` with `∀ n, n ≤ t n`.
-/

@[expose] public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM

/-! ### Return record, oracle stack, and bounded search -/

/-- Return record of an interval evaluation `(ok, wroteTarget, valTarget, endCPU)`. -/
structure EvalRet (r : ℕ) where
  /-- Whether the interval evaluation succeeded. -/ ok : Bool
  /-- Whether `targetA` was written during the interval. -/ wrote : Bool
  /-- Last value written to `targetA` if `wrote = true`. -/ val : ℕ
  /-- CPU state at the end of the interval. -/ endCPU : CPUState r
  deriving Inhabited

/-- Canonical failing return value. -/
def EvalRet.fail {r : ℕ} : EvalRet r := ⟨false, false, 0, .faulted⟩
/-- An ancestor oracle layer stored on the call stack (`C1` table or `C2` split). -/
inductive OracleLayer (r : ℕ) where
  | c1 (hi V M code : ℕ) (midWrite : WriteInfo)
  | c2 (L tMid B1 : ℕ) (σL : CPUState r) (midWrite : WriteInfo)
/-- Total reserved `B₁` budget across all ancestor `C2` layers in `env`. -/
def ancFree {r : ℕ} : List (OracleLayer r) → ℕ
  | [] => 0 | .c1 _ _ _ _ _ :: rest => ancFree rest | .c2 _ _ B1 _ _ :: rest => B1 + ancFree rest
/-- Signature of a recursive interval sub-evaluator over `r` registers. -/
abbrev EvalFn (r : ℕ) := List (OracleLayer r) → ℕ → ℕ → ℕ → ℕ → CPUState r → EvalRet r
/-- Bounded search returning the first `i < n` with `(f i).ok = true`, else `EvalRet.fail`. -/
def firstOk {r : ℕ} : ℕ → (ℕ → EvalRet r) → EvalRet r
  | 0, _ => EvalRet.fail | n + 1, f => let res := firstOk n f; if res.ok then res else f n
private theorem firstOk_congr {r n : ℕ} {f g : ℕ → EvalRet r} (h : ∀ i < n, f i = g i) :
    firstOk n f = firstOk n g := by
  induction n with | zero => rfl | succ n ih =>
    simp only [firstOk, ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]
/-- If `firstOk n f` succeeds, it returns `f i` for some `i < n` with `(f i).ok = true`. -/
theorem firstOk_spec {r n : ℕ} {f : ℕ → EvalRet r} (h : (firstOk n f).ok = true) :
    ∃ i < n, firstOk n f = f i ∧ (f i).ok = true := by
  induction n with
  | zero => simp [firstOk, EvalRet.fail] at h
  | succ n ih =>
    simp only [firstOk] at h ⊢
    by_cases hr : (firstOk n f).ok = true
    · obtain ⟨i, hi, e, o⟩ := ih hr
      exact ⟨i, by omega, by rw [ite_eq_left hr, e], o⟩
    · rw [ite_eq_right hr] at h ⊢
      exact ⟨n, Nat.lt_succ_self n, rfl, h⟩
/-- If `(f i).ok = true` for some `i < n`, then `(firstOk n f).ok = true`. -/
theorem firstOk_ok_of_mem {r n i : ℕ} {f : ℕ → EvalRet r} (hi : i < n) (h : (f i).ok = true) :
    (firstOk n f).ok = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [firstOk]
    by_cases hr : (firstOk n f).ok = true
    · rw [ite_eq_left hr]
      exact hr
    · rw [ite_eq_right hr]
      exact (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim (· ▸ h) (fun l => absurd (ih l) hr)
/-- Bounded universal Boolean check over `i < n`. -/
def allOk : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true | n + 1, f => allOk n f && f n
private theorem allOk_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) :
    allOk n f = allOk n g := by
  induction n with | zero => rfl | succ n ih =>
    simp only [allOk, ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]
/-- `allOk n f = true` iff `f i = true` for every `i < n`. -/
theorem allOk_eq_true_iff {n : ℕ} {f : ℕ → Bool} : allOk n f = true ↔ ∀ i < n, f i = true := by
  induction n with | zero => simp [allOk] | succ n ih =>
    simp only [allOk, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ i hi => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim (· ▸ h2) (h1 i),
      fun h => ⟨fun i hi => h i (by omega), h n (Nat.lt_succ_self n)⟩⟩

/-! ### Interval write summary and Base Mode -/

section Base
variable {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)

/-- Exact write summary `(wrote, lastVal)` to address `a` over `steps` steps from `(σ₀, mem₀)`. -/
def intervalWrite (σ₀ : CPUState r) (mem₀ : ℕ → ℕ) (a : ℕ) : ℕ → Bool × ℕ
  | 0 => (false, 0)
  | n + 1 =>
    let wr := stepWriteAt p w (execTrace p w σ₀ mem₀) n
    if wr.hasWrite && decide (wr.addr = a) then (true, wr.val) else intervalWrite σ₀ mem₀ a n
/-- `intervalWrite` tracks whether address `a` was written in the first `n` steps and agrees with
the resulting memory value `(execTrace p w σ₀ mem₀ n).2 a`. -/
theorem intervalWrite_spec (σ₀ : CPUState r) (mem₀ : ℕ → ℕ) (a n : ℕ) :
    let iw := intervalWrite p w σ₀ mem₀ a n
    (iw.1 = true ↔ ∃ j < n, writesTo p w (execTrace p w σ₀ mem₀) j a) ∧
    (execTrace p w σ₀ mem₀ n).2 a = if iw.1 then iw.2 else mem₀ a := by
  induction n with
  | zero => simp [intervalWrite, execTrace]
  | succ n ih =>
    obtain ⟨ih_iff, ih_mem⟩ := ih
    dsimp only [intervalWrite]
    set wr := stepWriteAt p w (execTrace p w σ₀ mem₀) n
    have hms := execTrace_mem_succ p w σ₀ mem₀ n a
    by_cases hw : wr.hasWrite = true ∧ wr.addr = a
    · rw [ite_eq_left (by simp [hw.1, hw.2])]
      exact ⟨⟨fun _ => ⟨n, Nat.lt_succ_self n, hw⟩, fun _ => rfl⟩,
        by rw [hms, ite_eq_left hw.1, hw.2, Function.update_self]; rfl⟩
    rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hw)]
    refine ⟨⟨fun h => let ⟨j, hj, hjw⟩ := ih_iff.mp h; ⟨j, by omega, hjw⟩, fun ⟨j, hj, hjw⟩ => by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · exact absurd hjw hw
      exact ih_iff.mpr ⟨j, hlt, hjw⟩⟩, ?_⟩
    rw [hms]
    by_cases h1 : wr.hasWrite = true
    · rw [ite_eq_left h1, Function.update_of_ne (fun heq => hw ⟨h1, heq.symm⟩)]
      exact ih_mem
    rw [ite_eq_right h1]
    exact ih_mem
/-- Concatenation law for `intervalWrite` over `n₁ + n₂` steps. -/
theorem intervalWrite_add (σ₀ : CPUState r) (mem₀ : ℕ → ℕ) (a n₁ n₂ : ℕ) :
    let mid := execTrace p w σ₀ mem₀ n₁
    let iw1 := intervalWrite p w σ₀ mem₀ a n₁; let iw2 := intervalWrite p w mid.1 mid.2 a n₂
    intervalWrite p w σ₀ mem₀ a (n₁ + n₂) = if iw2.1 then iw2 else iw1 := by
  induction n₂ with
  | zero => simp [intervalWrite]
  | succ n₂ ih =>
    rw [← Nat.add_assoc]
    dsimp only [intervalWrite] at ih ⊢
    have hwr : stepWriteAt p w (execTrace p w σ₀ mem₀) (n₁ + n₂) =
        stepWriteAt p w (execTrace p w (execTrace p w σ₀ mem₀ n₁).1
          (execTrace p w σ₀ mem₀ n₁).2) n₂ := by simp only [stepWriteAt, execTrace_add]
    rw [hwr]
    split_ifs <;> simp_all
private lemma wrote_iff_of_intervalWrite {σ₀ : CPUState r} {mem₀ : ℕ → ℕ} {a n : ℕ}
    {res : EvalRet r} (h : (res.wrote, res.val) = intervalWrite p w σ₀ mem₀ a n) :
    res.wrote = true ↔ ∃ j < n, writesTo p w (execTrace p w σ₀ mem₀) j a := by
  rw [show res.wrote = (intervalWrite p w σ₀ mem₀ a n).1 from congrArg Prod.fst h]
  exact (intervalWrite_spec p w σ₀ mem₀ a n).1
private lemma not_writesTo_of_wrote_false {σ₀ : CPUState r} {mem₀ : ℕ → ℕ} {a n : ℕ}
    {res : EvalRet r} (h : (res.wrote, res.val) = intervalWrite p w σ₀ mem₀ a n)
    (hw : res.wrote = false) :
    ∀ j < n, ¬ writesTo p w (execTrace p w σ₀ mem₀) j a := fun j hj hwj =>
  Bool.false_ne_true (hw.symm.trans ((wrote_iff_of_intervalWrite p w h).mpr ⟨j, hj, hwj⟩))

/-- Direct `n`-step simulation starting at timestamp `L` using external oracle `ora`. -/
def runWithOracle (ora : ℕ → ℕ → ℕ) (L targetA : ℕ) (σL : CPUState r) : ℕ → EvalRet r
  | 0 => if σL.isFaulted then EvalRet.fail else ⟨true, false, 0, σL⟩
  | n + 1 =>
    let prev := runWithOracle ora L targetA σL n
    if !prev.ok then EvalRet.fail
    else
      let lv := match stepQuery p prev.endCPU with | some a => ora (L + n) a | none => 0
      let (σ', wr) := stepAdvance p w prev.endCPU lv
      if σ'.isFaulted then EvalRet.fail
      else if wr.hasWrite && decide (wr.addr = targetA) then ⟨true, true, wr.val, σ'⟩
      else ⟨true, prev.wrote, prev.val, σ'⟩

/-- Single-step no-internal-RAW check at offset `d` in Base Mode. -/
def baseStepOk (ora : ℕ → ℕ → ℕ) (L : ℕ) (σL : CPUState r) (d : ℕ) : Bool :=
  let rcur := runWithOracle p w ora L 0 σL d
  rcur.ok && match stepQuery p rcur.endCPU with
    | some a => let rchk := runWithOracle p w ora L a σL d; rchk.ok && !rchk.wrote
    | none => true

/-- Base Mode on `[L, R)`: verifies zero internal RAW loads via `runWithOracle` re-scans. -/
def evalBase (ora : ℕ → ℕ → ℕ) (L R targetA : ℕ) (σL : CPUState r) : EvalRet r :=
  if allOk (R - L) (baseStepOk p w ora L σL) then runWithOracle p w ora L targetA σL (R - L)
  else EvalRet.fail
private lemma runWithOracle_spec (ora : ℕ → ℕ → ℕ) (L targetA : ℕ) (σL : CPUState r)
    (memL : ℕ → ℕ) :
    ∀ n, (∀ j < n, ¬ hasInternalRaw p w (execTrace p w σL memL) 0 j) →
      (∀ j < n, ∀ a, stepQuery p (execTrace p w σL memL j).1 = some a →
        (∀ j' < j, ¬ writesTo p w (execTrace p w σL memL) j' a) → ora (L + j) a = memL a) →
      let tr := execTrace p w σL memL; let res := runWithOracle p w ora L targetA σL n
      (res.ok = true ↔ ∀ j ≤ n, (tr j).1.isFaulted = false) ∧
      (res.ok = true →
        res.endCPU = (tr n).1 ∧ (res.wrote, res.val) = intervalWrite p w σL memL targetA n) := by
  set tr := execTrace p w σL memL
  intro n
  induction n with
  | zero =>
    intro _ _
    cases h : σL.isFaulted
    · simp only [runWithOracle, h, Bool.false_eq_true, ↓reduceIte, true_iff, intervalWrite,
        forall_const]
      exact ⟨fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ h, rfl, trivial⟩
    · simp only [runWithOracle, h, ↓reduceIte, EvalRet.fail, Bool.false_eq_true, false_iff,
        false_implies, and_true]
      exact fun hnf => Bool.false_ne_true.symm (h ▸ hnf 0 le_rfl)
  | succ n ih =>
    intro hraw hora
    obtain ⟨ih_ok, ih_eq⟩ := ih (fun j hj => hraw j (by omega)) (fun j hj => hora j (by omega))
    dsimp only [runWithOracle]
    cases hpok : (runWithOracle p w ora L targetA σL n).ok
    · simp only [Bool.not_false, ↓reduceIte, EvalRet.fail, Bool.false_eq_true, false_iff,
        false_implies, and_true]
      exact fun hnf => Bool.false_ne_true (hpok ▸ ih_ok.mpr fun j hj => hnf j (by omega))
    obtain ⟨hend, hiw⟩ := ih_eq hpok
    have hnf_n := ih_ok.mp hpok
    have hlv : (match stepQuery p (runWithOracle p w ora L targetA σL n).endCPU with
        | some a => ora (L + n) a | none => 0) =
        (match stepQuery p (tr n).1 with | some a => (tr n).2 a | none => 0) := by
      rw [hend]
      cases hq : stepQuery p (tr n).1 with
      | none => rfl
      | some a =>
        have hnw : ∀ j' < n, ¬ writesTo p w tr j' a := fun j' hj' hw' =>
          hraw n (Nat.lt_succ_self n) (by
            unfold hasInternalRaw
            rw [hq]
            exact ⟨j', Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj'⟩, hw'⟩)
        have ⟨hiff, hmem⟩ := intervalWrite_spec p w σL memL a n
        have hf : (intervalWrite p w σL memL a n).1 = false :=
          Bool.eq_false_iff.mpr fun h => (hiff.mp h).elim fun j' ⟨hj', hw'⟩ => hnw j' hj' hw'
        exact (hora n (Nat.lt_succ_self n) a hq hnw).trans (by simp [tr, hmem, hf])
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hlv, hend]
    cases hres : stepAdvance p w (tr n).1
        (match stepQuery p (tr n).1 with | some a => (tr n).2 a | none => 0) with | mk σ' wr =>
    have hcpu : σ' = (tr (n + 1)).1 := (congrArg Prod.fst hres).symm
    have hwr : wr = stepWriteAt p w tr n := (congrArg Prod.snd hres).symm
    dsimp only
    cases hst : σ'.isFaulted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnf1 : ∀ j ≤ n + 1, (tr j).1.isFaulted = false := fun j hj =>
        (eq_or_lt_of_le hj).elim (fun h => h ▸ hcpu ▸ hst) (fun hlt => hnf_n j (by omega))
      by_cases hhit : (wr.hasWrite && decide (wr.addr = targetA)) = true
      · rw [ite_eq_left hhit]
        exact ⟨⟨fun _ => hnf1, fun _ => rfl⟩,
          fun _ => ⟨hcpu, by rw [intervalWrite, ← hwr, ite_eq_left hhit]⟩⟩
      · rw [ite_eq_right hhit]
        exact ⟨⟨fun _ => hnf1, fun _ => rfl⟩,
          fun _ => ⟨hcpu, by rw [intervalWrite, ← hwr, ite_eq_right hhit, hiw]⟩⟩
    · simp only [↓reduceIte, EvalRet.fail, Bool.false_eq_true, false_iff, false_implies, and_true]
      exact fun hnf => Bool.false_ne_true.symm (hst ▸ hcpu ▸ hnf (n + 1) le_rfl)

/-- Exact characterization of `evalBase` requiring oracle exactness only on external loads. -/
theorem evalBase_spec (ora : ℕ → ℕ → ℕ) (L R targetA : ℕ) (σL : CPUState r) (memL : ℕ → ℕ)
    (hora : ∀ d < R - L, ∀ a, stepQuery p (execTrace p w σL memL d).1 = some a →
      (∀ j < d, ¬ writesTo p w (execTrace p w σL memL) j a) → ora (L + d) a = memL a) :
    let tr := execTrace p w σL memL; let res := evalBase p w ora L R targetA σL
    (res.ok = true ↔
      (∀ j ≤ R - L, (tr j).1.isFaulted = false) ∧ ∀ j < R - L, ¬ hasInternalRaw p w tr 0 j) ∧
    (res.ok = true →
      res.endCPU = (tr (R - L)).1 ∧
      (res.wrote, res.val) = intervalWrite p w σL memL targetA (R - L)) := by
  set tr := execTrace p w σL memL
  have hstep : ∀ D ≤ R - L, allOk D (baseStepOk p w ora L σL) = true ↔
      ∀ d < D, (tr d).1.isFaulted = false ∧ ¬ hasInternalRaw p w tr 0 d := by
    intro D
    induction D with
    | zero => intro _; simp [allOk]
    | succ D ih =>
      intro hD
      simp only [allOk, Bool.and_eq_true, ih (by omega), baseStepOk]
      constructor
      · rintro ⟨hprev, hok0, hload⟩
        have hrun := fun a => runWithOracle_spec p w ora L a σL memL D
          (fun j hj => (hprev j hj).2) (fun j hj => hora j (by omega))
        have hrawD : ¬ hasInternalRaw p w tr 0 D := by
          unfold hasInternalRaw
          rw [((hrun 0).2 hok0).1] at hload
          cases hq : stepQuery p (tr D).1 with
          | none => exact id
          | some a =>
            rw [hq] at hload
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hload
            rintro ⟨j', hj', hw'⟩
            exact not_writesTo_of_wrote_false p w ((hrun a).2 hload.1).2 hload.2 j'
              (Finset.mem_Ico.mp hj').2 hw'
        exact fun d hd => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hd)).elim
          (fun h => h ▸ ⟨(hrun 0).1.mp hok0 D le_rfl, hrawD⟩) (hprev d)
      · intro hall
        have hnfD : ∀ j ≤ D, (tr j).1.isFaulted = false := fun j hj => (hall j (by omega)).1
        have hrun := fun a => runWithOracle_spec p w ora L a σL memL D
          (fun j hj => (hall j (by omega)).2) (fun j hj => hora j (by omega))
        have hok0 := (hrun 0).1.mpr hnfD
        refine ⟨fun d hd => hall d (by omega), hok0, ?_⟩
        rw [((hrun 0).2 hok0).1]
        cases hq : stepQuery p (tr D).1 with
        | none => rfl
        | some a =>
          have hoka := (hrun a).1.mpr hnfD
          have hwf : (runWithOracle p w ora L a σL D).wrote = false :=
            Bool.eq_false_iff.mpr fun hw =>
              let ⟨j', hj', hw'⟩ := (wrote_iff_of_intervalWrite p w ((hrun a).2 hoka).2).mp hw
              (hall D (Nat.lt_succ_self D)).2 (by
                unfold hasInternalRaw
                rw [hq]
                exact ⟨j', Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj'⟩, hw'⟩)
          simp [hoka, hwf]
  unfold evalBase
  by_cases hnr : allOk (R - L) (baseStepOk p w ora L σL) = true
  · rw [ite_eq_left hnr]
    have hall := (hstep (R - L) le_rfl).mp hnr
    have hrun := runWithOracle_spec p w ora L targetA σL memL (R - L)
      (fun j hj => (hall j hj).2) hora
    exact ⟨⟨fun h => ⟨hrun.1.mp h, fun j hj => (hall j hj).2⟩, fun ⟨hnf, _⟩ => hrun.1.mpr hnf⟩,
      hrun.2⟩
  rw [ite_eq_right hnr]
  simp only [EvalRet.fail, Bool.false_eq_true, false_iff, false_implies, and_true, not_and]
  exact fun hnf hraw => hnr ((hstep (R - L) le_rfl).mpr fun d hd => ⟨hnf d hd.le, hraw d hd⟩)

end Base

/-! ### Recursive `HPV-RAM` evaluator (`oracleCore`, `tryC2`, `tryC1`, `evalCore`, `evalHPV`) -/

/-- Combine `S₂`'s result `r2` with `midWrite` and `S₁`'s result for `targetA`. -/
def combineSplit {r : ℕ} (evalSub : EvalFn r) (env : List (OracleLayer r))
    (L tMid targetA Bleft : ℕ) (σL : CPUState r) (midWrite : WriteInfo) (r2 : EvalRet r) :
    EvalRet r :=
  if !r2.ok then EvalRet.fail else if r2.wrote then r2
  else if midWrite.hasWrite && decide (targetA = midWrite.addr) then
    ⟨true, true, midWrite.val, r2.endCPU⟩
  else let rt := evalSub env L tMid targetA Bleft σL; ⟨true, rt.wrote, rt.val, r2.endCPU⟩
private lemma combineSplit_ok_iff {r : ℕ} {evalSub : EvalFn r} {env : List (OracleLayer r)}
    {L tMid targetA Bleft : ℕ} {σL : CPUState r} {midWrite : WriteInfo} {r2 : EvalRet r} :
    (combineSplit evalSub env L tMid targetA Bleft σL midWrite r2).ok = true ↔ r2.ok = true := by
  unfold combineSplit
  cases hr : r2.ok
  · simp [EvalRet.fail]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp [hr]

/-- Resolve `(tau, addr)` through ancestor layers `env` using sub-evaluator `evalFn`. -/
def oracleCore {r : ℕ} (x : List Bool) (evalFn : EvalFn r) : List (OracleLayer r) → ℕ → ℕ → ℕ
  | [], _, addr => initMem x addr
  | .c1 hi V M code midWrite :: rest, tau, addr =>
    match codeLookup hi V M code tau with
    | some v => v
    | none => if midWrite.hasWrite && decide (addr = midWrite.addr) then midWrite.val
      else oracleCore x evalFn rest tau addr
  | .c2 L tMid B1 σL midWrite :: rest, tau, addr =>
    if midWrite.hasWrite && decide (addr = midWrite.addr) then midWrite.val
    else let r1 := evalFn rest L tMid addr B1 σL
      if r1.wrote then r1.val else oracleCore x evalFn rest tau addr

section EvaluatorDefs
variable {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)

/-- Evaluate `S₁` and single midpoint step `tMid`, returning `(ok, σMid1, midWrite)`. -/
def stepMidSplit (evalSub : EvalFn r) (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L tMid Bleft : ℕ) (σL : CPUState r) : Bool × CPUState r × WriteInfo :=
  let r1 := evalSub env L tMid 0 Bleft σL
  if !r1.ok || r1.endCPU.isFaulted then (false, .faulted, WriteInfo.none) else
    let lv := match stepQuery p r1.endCPU with
      | some aM =>
        let rm := evalSub env L tMid aM Bleft σL; if rm.wrote then rm.val else ora tMid aM
      | none => 0
    let (σMid1, midWrite) := stepAdvance p w r1.endCPU lv
    if σMid1.isFaulted then (false, .faulted, WriteInfo.none) else (true, σMid1, midWrite)

/-- Verify candidate `code` of `M` entries matches all cross-loads over `τ₂ = tMid + 1..R - 1`. -/
def verifyCrossCode (evalSub : EvalFn r) (env : List (OracleLayer r)) (L tMid R Bchild M code : ℕ)
    (σL σMid1 : CPUState r) (midWrite : WriteInfo) : Bool :=
  let V := 2 ^ w; let env1 := .c1 R V M code midWrite :: env
  codeStrictInc R V M code (tMid + 1) && allOk (R - (tMid + 1)) fun j =>
    let τ₂ := tMid + 1 + j; let rs := evalSub env1 (tMid + 1) τ₂ 0 Bchild σMid1
    if !rs.ok || rs.endCPU.isFaulted then false else match stepQuery p rs.endCPU with
      | none => (codeLookup R V M code τ₂).isNone
      | some a₂ =>
        let rl := evalSub env1 (tMid + 1) τ₂ a₂ Bchild σMid1
        if !rl.ok then false
        else if rl.wrote || (midWrite.hasWrite && decide (a₂ = midWrite.addr)) then
          (codeLookup R V M code τ₂).isNone
        else let r1a := evalSub env L tMid a₂ Bchild σL
          if !r1a.ok then false
          else decide (codeLookup R V M code τ₂ = if r1a.wrote then some r1a.val else none)

/-- Case 2 search over `(B₁, tMid)` with `budget = 2 + B₁ + B₂`. -/
def tryC2 (evalSub : EvalFn r) (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r) : EvalRet r :=
  firstOk (budget - 3) fun i =>
    let B1 := i + 2; let B2 := budget - 2 - B1
    if B2 < 2 then EvalRet.fail else firstOk (R - L) fun j =>
      let tMid := L + j
      let (okM, σMid1, midWrite) := stepMidSplit p w evalSub ora env L tMid B1 σL
      if !okM then EvalRet.fail else combineSplit evalSub env L tMid targetA B1 σL midWrite
        (evalSub (.c2 L tMid B1 σL midWrite :: env) (tMid + 1) R targetA B2 σMid1)

/-- Case 1 search over `(M, tMid, code)` with `budget = 2 + M + Bchild`. -/
def tryC1 (evalSub : EvalFn r) (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r) : EvalRet r :=
  firstOk (budget - 3) fun M =>
    let Bchild := budget - 2 - M
    if Bchild < 2 then EvalRet.fail else firstOk (R - L) fun j =>
      let tMid := L + j
      let (okM, σMid1, midWrite) := stepMidSplit p w evalSub ora env L tMid Bchild σL
      if !okM then EvalRet.fail else firstOk ((R * 2 ^ w) ^ M) fun code =>
        if !verifyCrossCode p w evalSub env L tMid R Bchild M code σL σMid1 midWrite then
          EvalRet.fail
        else combineSplit evalSub env L tMid targetA Bchild σL midWrite
          (evalSub (.c1 R (2 ^ w) M code midWrite :: env) (tMid + 1) R targetA Bchild σMid1)

/-- Fuel-indexed recursive `HPV-RAM` evaluator (`cBase = 2, c0 = 1, c1 = 2`). -/
def evalCore (x : List Bool) : ℕ → List (OracleLayer r) → ℕ → ℕ → ℕ → ℕ → CPUState r → EvalRet r
  | 0, _, _, _, _, _, _ => EvalRet.fail
  | k + 1, env, L, R, targetA, budget, σL =>
    if R ≤ L then if σL.isFaulted then EvalRet.fail else ⟨true, false, 0, σL⟩
    else if budget < 2 then EvalRet.fail else
      let ev := evalCore x k; let ora := oracleCore x ev env
      let rB := evalBase p w ora L R targetA σL
      if rB.ok then rB else if L + 2 ≤ R then
        let r2 := tryC2 p w ev ora env L R targetA budget σL
        if r2.ok then r2 else tryC1 p w ev ora env L R targetA budget σL
      else EvalRet.fail
private lemma stepMidSplit_congr {e₁ e₂ : EvalFn r} (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L tMid Bleft : ℕ) (σL : CPUState r)
    (he : ∀ tA', e₁ env L tMid tA' Bleft σL = e₂ env L tMid tA' Bleft σL) :
    stepMidSplit p w e₁ ora env L tMid Bleft σL = stepMidSplit p w e₂ ora env L tMid Bleft σL := by
  simp only [stepMidSplit, he 0]
  by_cases hb : (!(e₂ env L tMid 0 Bleft σL).ok || (e₂ env L tMid 0 Bleft σL).endCPU.isFaulted) =
      true
  · simp [hb]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    cases stepQuery p (e₂ env L tMid 0 Bleft σL).endCPU <;> simp only [he]
private lemma tryC2_congr {e₁ e₂ : EvalFn r} (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r)
    (he : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
      e₁ env' L' R' tA' B' σ' = e₂ env' L' R' tA' B' σ') :
    tryC2 p w e₁ ora env L R targetA budget σL = tryC2 p w e₂ ora env L R targetA budget σL := by
  refine firstOk_congr fun i hi => ?_
  dsimp only
  split_ifs with hB2
  · rfl
  refine firstOk_congr fun j _ => ?_
  have hsm := stepMidSplit_congr p w ora env L (L + j) (i + 2) σL
    (fun tA' => he env L (L + j) tA' (i + 2) σL (by omega))
  cases hsm₂ : stepMidSplit p w e₂ ora env L (L + j) (i + 2) σL with
  | mk okM rest =>
    rcases rest with ⟨σM1, mw⟩
    dsimp only
    rw [hsm, hsm₂]
    cases okM
    · rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, combineSplit,
      he (.c2 L (L + j) (i + 2) σL mw :: env) (L + j + 1) R targetA (budget - 2 - (i + 2)) σM1
        (by simp only [ancFree]; omega), he env L (L + j) targetA (i + 2) σL (by omega)]
private lemma tryC1_congr {e₁ e₂ : EvalFn r} (ora : ℕ → ℕ → ℕ) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r)
    (he : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
      e₁ env' L' R' tA' B' σ' = e₂ env' L' R' tA' B' σ') :
    tryC1 p w e₁ ora env L R targetA budget σL = tryC1 p w e₂ ora env L R targetA budget σL := by
  refine firstOk_congr fun M hM => ?_
  dsimp only
  split_ifs with hBc
  · rfl
  refine firstOk_congr fun j _ => ?_
  have hsm := stepMidSplit_congr p w ora env L (L + j) (budget - 2 - M) σL
    (fun tA' => he env L (L + j) tA' (budget - 2 - M) σL (by omega))
  cases hsm₂ : stepMidSplit p w e₂ ora env L (L + j) (budget - 2 - M) σL with | mk okM rest =>
  rcases rest with ⟨σM1, mw⟩
  dsimp only
  rw [hsm, hsm₂]
  cases okM
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine firstOk_congr fun code _ => ?_
  have hvc : verifyCrossCode p w e₁ env L (L + j) R (budget - 2 - M) M code σL σM1 mw =
      verifyCrossCode p w e₂ env L (L + j) R (budget - 2 - M) M code σL σM1 mw := by
    simp only [verifyCrossCode]
    congr 1
    refine allOk_congr fun t _ => ?_
    rw [he (.c1 R (2 ^ w) M code mw :: env) (L + j + 1) (L + j + 1 + t) 0 (budget - 2 - M)
      σM1 (by simp only [ancFree]; omega)]
    split_ifs
    · rfl
    cases stepQuery p _ with
    | none => rfl
    | some a₂ =>
      dsimp only
      rw [he (.c1 R (2 ^ w) M code mw :: env) (L + j + 1) (L + j + 1 + t) a₂ (budget - 2 - M) σM1
        (by simp only [ancFree]; omega), he env L (L + j) a₂ (budget - 2 - M) σL (by omega)]
  rw [hvc]
  cases verifyCrossCode p w e₂ env L (L + j) R (budget - 2 - M) M code σL σM1 mw
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, combineSplit,
    he (.c1 R (2 ^ w) M code mw :: env) (L + j + 1) R targetA (budget - 2 - M) σM1
      (by simp only [ancFree]; omega), he env L (L + j) targetA (budget - 2 - M) σL (by omega)]

/-- Fuel-independence of `evalCore` and `oracleCore` whenever `budget + ancFree env < k`. -/
theorem evalCore_fuel_indep (x : List Bool) :
    ∀ k₁ k₂,
      (∀ env tau addr, ancFree env < k₁ → ancFree env < k₂ →
        oracleCore x (evalCore p w x k₁) env tau addr =
          oracleCore x (evalCore p w x k₂) env tau addr) ∧
      (∀ env L R targetA budget σL, budget + ancFree env < k₁ → budget + ancFree env < k₂ →
        evalCore p w x k₁ env L R targetA budget σL =
          evalCore p w x k₂ env L R targetA budget σL) := by
  suffices h : ∀ m k₁ k₂,
      (∀ env L R targetA budget σL, budget + ancFree env < m → m ≤ k₁ → m ≤ k₂ →
        evalCore p w x k₁ env L R targetA budget σL =
          evalCore p w x k₂ env L R targetA budget σL) ∧
      (∀ env tau addr, ancFree env < m → m ≤ k₁ → m ≤ k₂ →
        oracleCore x (evalCore p w x k₁) env tau addr =
          oracleCore x (evalCore p w x k₂) env tau addr) from
    fun k₁ k₂ => ⟨fun env tau addr h1 h2 =>
        (h (min k₁ k₂) k₁ k₂).2 env tau addr (lt_min h1 h2) (min_le_left _ _) (min_le_right _ _),
      fun env L R targetA budget σL h1 h2 => (h (min k₁ k₂) k₁ k₂).1 env L R targetA budget σL
        (lt_min h1 h2) (min_le_left _ _) (min_le_right _ _)⟩
  intro m
  induction m with
  | zero => intro _ _; exact ⟨fun _ _ _ _ _ _ h => by omega, fun _ _ _ h => by omega⟩
  | succ m ih =>
    intro k₁ k₂
    have hev_step : ∀ env L R targetA budget σL, budget + ancFree env < m + 1 → m + 1 ≤ k₁ →
        m + 1 ≤ k₂ → evalCore p w x k₁ env L R targetA budget σL =
          evalCore p w x k₂ env L R targetA budget σL := fun env L R tA budget σL hlt hk1 hk2 => by
      rcases k₁ with _ | k₁
      · omega
      rcases k₂ with _ | k₂
      · omega
      simp only [evalCore]
      by_cases hRL : R ≤ L
      · simp [hRL]
      by_cases hB2 : budget < 2
      · simp [hRL, hB2]
      simp only [hRL, hB2, ↓reduceIte]
      have hora_eq : oracleCore x (evalCore p w x k₁) env = oracleCore x (evalCore p w x k₂) env :=
        funext fun _ => funext fun _ => (ih k₁ k₂).2 env _ _ (by omega) (by omega) (by omega)
      have hev_sub : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
          evalCore p w x k₁ env' L' R' tA' B' σ' = evalCore p w x k₂ env' L' R' tA' B' σ' :=
        fun env' L' R' tA' B' σ' h' =>
          (ih k₁ k₂).1 env' L' R' tA' B' σ' (by omega) (by omega) (by omega)
      rw [hora_eq, tryC2_congr p w _ env L R tA budget σL hev_sub,
        tryC1_congr p w _ env L R tA budget σL hev_sub]
    refine ⟨hev_step, fun env tau addr hlt hk1 hk2 => ?_⟩
    induction env with
    | nil => rfl
    | cons lay rest ihr =>
      cases lay with
      | c1 hi V M code midWrite =>
        simp only [oracleCore]
        cases codeLookup hi V M code tau with
        | some _ => rfl
        | none =>
          dsimp only
          split_ifs
          · rfl
          · exact ihr hlt
      | c2 L tMid B1 σL midWrite =>
        simp only [ancFree] at hlt
        simp only [oracleCore, hev_step rest L tMid addr B1 σL (by omega) hk1 hk2]
        split_ifs <;> first | rfl | exact ihr (by omega)

/-- Canonical fuel-free `HPV-RAM` evaluator. -/
def evalHPV (x : List Bool) (env : List (OracleLayer r)) (L R targetA budget : ℕ)
    (σL : CPUState r) : EvalRet r :=
  evalCore p w x (budget + ancFree env + 1) env L R targetA budget σL

/-- Canonical fuel-free `HPV-RAM` ancestor oracle. -/
def oracleHPV (x : List Bool) (env : List (OracleLayer r)) (tau addr : ℕ) : ℕ :=
  oracleCore x (evalCore p w x (ancFree env + 1)) env tau addr

/-- Exactness condition for ancestor oracle `env` on `[L, R)`: agrees with `memL` on every
external load (not written earlier inside `[L, R)`). -/
def OracleExact (x : List Bool) (env : List (OracleLayer r)) (L R : ℕ) (σL : CPUState r)
    (memL : ℕ → ℕ) : Prop :=
  ∀ d < R - L, ∀ a, stepQuery p (execTrace p w σL memL d).1 = some a →
    (∀ j < d, ¬ writesTo p w (execTrace p w σL memL) j a) → oracleHPV p w x env (L + d) a = memL a

end EvaluatorDefs

section MainProofs
variable {B : Basis} {r : ℕ} {p : Program B r} {w : ℕ} {x : List Bool}
private def RetMatches (p : Program B r) (w : ℕ) (L R targetA : ℕ) (σL : CPUState r)
    (memL : ℕ → ℕ) (res : EvalRet r) : Prop :=
  let tr := execTrace p w σL memL
  (∀ j ≤ R - L, (tr j).1.isFaulted = false) ∧ res.endCPU = (tr (R - L)).1 ∧
  (res.wrote, res.val) = intervalWrite p w σL memL targetA (R - L)
private lemma evalCore_eq_evalHPV {k : ℕ} {env : List (OracleLayer r)} {L R targetA budget : ℕ}
    {σL : CPUState r} (hk : budget + ancFree env < k) :
    evalCore p w x k env L R targetA budget σL = evalHPV p w x env L R targetA budget σL :=
  (evalCore_fuel_indep p w x k (budget + ancFree env + 1)).2 env L R targetA budget σL hk (by omega)
private lemma oracleCore_eq_oracleHPV {k : ℕ} {env : List (OracleLayer r)} {tau addr : ℕ}
    (hk : ancFree env < k) :
    oracleCore x (evalCore p w x k) env tau addr = oracleHPV p w x env tau addr :=
  (evalCore_fuel_indep p w x k (ancFree env + 1)).1 env tau addr hk (by omega)

/-- Fuel-free unfolding equation for `evalHPV`. -/
theorem evalHPV_eq (p : Program B r) (w : ℕ) (x : List Bool) (env : List (OracleLayer r))
    (L R targetA budget : ℕ) (σL : CPUState r) :
    evalHPV p w x env L R targetA budget σL =
      if R ≤ L then if σL.isFaulted then EvalRet.fail else ⟨true, false, 0, σL⟩
      else if budget < 2 then EvalRet.fail
      else
        let ev := evalHPV p w x; let ora := oracleHPV p w x env
        let rB := evalBase p w ora L R targetA σL
        if rB.ok then rB
        else if L + 2 ≤ R then
          let r2 := tryC2 p w ev ora env L R targetA budget σL
          if r2.ok then r2 else tryC1 p w ev ora env L R targetA budget σL
        else EvalRet.fail := by
  unfold evalHPV
  simp only [evalCore]
  by_cases hRL : R ≤ L
  · simp [hRL]
  by_cases hB2 : budget < 2
  · simp [hRL, hB2]
  simp only [hRL, hB2, ↓reduceIte]
  have hora_eq : oracleCore x (evalCore p w x (budget + ancFree env)) env = oracleHPV p w x env :=
    funext fun _ => funext fun _ => oracleCore_eq_oracleHPV (by omega)
  have hev : ∀ env' L' R' tA' B' σ', B' + ancFree env' < budget + ancFree env →
      evalCore p w x (budget + ancFree env) env' L' R' tA' B' σ' =
        evalHPV p w x env' L' R' tA' B' σ' := fun _ _ _ _ _ _ h => evalCore_eq_evalHPV h
  rw [hora_eq, tryC2_congr p w _ env L R targetA budget σL hev,
    tryC1_congr p w _ env L R targetA budget σL hev]
  rfl
private lemma oracleHPV_c1 (hi V M code : ℕ) (mw : WriteInfo) (env : List (OracleLayer r))
    (tau addr : ℕ) :
    oracleHPV p w x (.c1 hi V M code mw :: env) tau addr =
      match codeLookup hi V M code tau with
      | some v => v
      | none => if mw.hasWrite && decide (addr = mw.addr) then mw.val
        else oracleHPV p w x env tau addr := by
  unfold oracleHPV
  simp only [oracleCore, ancFree]
private lemma oracleHPV_c2 (L tMid B1 : ℕ) (σL : CPUState r) (mw : WriteInfo)
    (env : List (OracleLayer r)) (tau addr : ℕ) :
    oracleHPV p w x (.c2 L tMid B1 σL mw :: env) tau addr =
      if mw.hasWrite && decide (addr = mw.addr) then mw.val
      else let r1 := evalHPV p w x env L tMid addr B1 σL
        if r1.wrote then r1.val else oracleHPV p w x env tau addr := by
  unfold oracleHPV
  simp only [oracleCore, ancFree]
  by_cases hm : (mw.hasWrite && decide (addr = mw.addr)) = true
  · rw [ite_eq_left hm, ite_eq_left hm]
  rw [ite_eq_right hm, ite_eq_right hm]
  set k := B1 + ancFree env + 1
  have h1 := evalCore_eq_evalHPV (p := p) (w := w) (x := x) (k := k)
    (env := env) (L := L) (R := tMid) (targetA := addr) (budget := B1) (σL := σL) (by omega)
  have h2 := oracleCore_eq_oracleHPV (p := p) (w := w) (x := x) (k := k)
    (env := env) (tau := tau) (addr := addr) (by omega)
  change (if (evalCore p w x k env L tMid addr B1 σL).wrote = true then
      (evalCore p w x k env L tMid addr B1 σL).val
      else oracleCore x (evalCore p w x k) env tau addr) =
    if (evalHPV p w x env L tMid addr B1 σL).wrote = true then
      (evalHPV p w x env L tMid addr B1 σL).val else oracleHPV p w x env tau addr
  rw [h1, h2]
private lemma oracleExact_prefix {env : List (OracleLayer r)} {L R R' : ℕ} {σL : CPUState r}
    {memL : ℕ → ℕ} (h : OracleExact p w x env L R σL memL) (hR' : R' ≤ R) :
    OracleExact p w x env L R' σL memL := fun d hd => h d (by omega)
private lemma oracleExact_suffix_lift {env : List (OracleLayer r)} {L tMid R d a : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hora : OracleExact p w x env L R σL memL) (hLt : L ≤ tMid)
    (htR : tMid < R) (hd : d < R - (tMid + 1))
    (hq : stepQuery p (execTrace p w (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2 d).1 = some a)
    (hnw2 : ∀ j < d, ¬ writesTo p w (execTrace p w (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2) j a)
    (hnwM : ¬ writesTo p w (execTrace p w σL memL) (tMid - L) a)
    (hnw1 : ∀ j < tMid - L, ¬ writesTo p w (execTrace p w σL memL) j a) :
    oracleHPV p w x env (tMid + 1 + d) a = memL a := by
  rw [show tMid + 1 + d = L + ((tMid + 1 - L) + d) by omega]
  refine hora ((tMid + 1 - L) + d) (by omega) a (by rw [execTrace_add]; exact hq) fun j hj => ?_
  rcases lt_or_ge j (tMid - L) with h1 | h1
  · exact hnw1 j h1
  rcases eq_or_lt_of_le h1 with rfl | h2
  · exact hnwM
  rw [show j = (tMid + 1 - L) + (j - (tMid + 1 - L)) by omega]
  exact fun hwr => hnw2 (j - (tMid + 1 - L)) (by omega)
    (by simpa only [writesTo, stepWriteAt, execTrace_add] using hwr)

/-! ### Shared split helpers -/

private lemma stepMidSplit_spec {env : List (OracleLayer r)} {L tMid R Bleft : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid) (htR : tMid < R)
    (hora : OracleExact p w x env L R σL memL)
    (hS1 : ∀ a', (evalHPV p w x env L tMid a' Bleft σL).ok = true ∧
      RetMatches p w L tMid a' σL memL (evalHPV p w x env L tMid a' Bleft σL)) :
    let tr := execTrace p w σL memL
    let sm := stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL
    (sm.1 = true ↔ (tr (tMid + 1 - L)).1.isFaulted = false) ∧
    (sm.1 = true →
      (∀ j ≤ tMid + 1 - L, (tr j).1.isFaulted = false) ∧
      sm.2.1 = (tr (tMid + 1 - L)).1 ∧ sm.2.2 = stepWriteAt p w tr (tMid - L) ∧
      ∀ a', (tr (tMid + 1 - L)).2 a' =
        if sm.2.2.hasWrite && decide (a' = sm.2.2.addr) then sm.2.2.val
        else if (evalHPV p w x env L tMid a' Bleft σL).wrote then
          (evalHPV p w x env L tMid a' Bleft σL).val else memL a') := by
  set tr := execTrace p w σL memL
  have hstep_eq : tMid + 1 - L = (tMid - L) + 1 := by omega
  obtain ⟨h0ok, hnf1, hend0, _⟩ := hS1 0
  have h0st : (evalHPV p w x env L tMid 0 Bleft σL).endCPU.isFaulted = false :=
    hend0 ▸ hnf1 (tMid - L) le_rfl
  have hlv_eq : (match stepQuery p (tr (tMid - L)).1 with
      | some aM =>
        let rm := evalHPV p w x env L tMid aM Bleft σL
        if rm.wrote then rm.val else oracleHPV p w x env tMid aM
      | none => 0) =
      (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0) := by
    cases hq : stepQuery p (tr (tMid - L)).1 with
    | none => rfl
    | some aM =>
      dsimp only
      have ⟨hiff, hmem⟩ := intervalWrite_spec p w σL memL aM (tMid - L)
      rw [← (hS1 aM).2.2.2] at hiff hmem
      rw [hmem]
      cases hw : (evalHPV p w x env L tMid aM Bleft σL).wrote
      swap
      · rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnw := not_writesTo_of_wrote_false p w (hS1 aM).2.2.2 hw
      simpa only [Nat.add_sub_cancel' hLt] using hora (tMid - L) (by omega) aM hq hnw
  have hsm_unfold : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL =
      let res := stepAdvance p w (tr (tMid - L)).1
        (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0)
      if res.1.isFaulted then (false, .faulted, WriteInfo.none) else (true, res.1, res.2) := by
    unfold stepMidSplit
    rw [ite_eq_right (by simp [h0ok, h0st]), hend0, hlv_eq]
  have hcpu_eq : (stepAdvance p w (tr (tMid - L)).1
      (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0)).1 =
      (tr (tMid + 1 - L)).1 := by
    rw [hstep_eq]
    rfl
  have hwr_eq : (stepAdvance p w (tr (tMid - L)).1
      (match stepQuery p (tr (tMid - L)).1 with | some aM => (tr (tMid - L)).2 aM | none => 0)).2 =
      stepWriteAt p w tr (tMid - L) := rfl
  dsimp only
  rw [hsm_unfold]
  simp only [hcpu_eq, hwr_eq]
  cases hst2 : (tr (tMid + 1 - L)).1.isFaulted
  swap
  · simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨by simp, fun _ => ⟨fun j hj => (eq_or_lt_of_le hj).elim (· ▸ hst2)
    (fun hlt => hnf1 j (by omega)), trivial, trivial, fun a' => ?_⟩⟩
  have hmem := (intervalWrite_spec p w σL memL a' (tMid - L)).2
  rw [← (hS1 a').2.2.2] at hmem
  rw [hstep_eq, execTrace_mem_succ]
  set mw0 := stepWriteAt p w tr (tMid - L)
  by_cases h1 : mw0.hasWrite = true
  · by_cases h2 : a' = mw0.addr <;> simp [h1, h2, hmem]
  simp [h1, hmem]
private lemma oracleExact_c2_layer {env : List (OracleLayer r)} {L tMid R B1 : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid) (htR : tMid < R)
    (hora : OracleExact p w x env L R σL memL)
    (hS1 : ∀ a', ((evalHPV p w x env L tMid a' B1 σL).wrote,
      (evalHPV p w x env L tMid a' B1 σL).val) = intervalWrite p w σL memL a' (tMid - L))
    (hmemM : ∀ a', (execTrace p w σL memL (tMid + 1 - L)).2 a' =
      let mw := stepWriteAt p w (execTrace p w σL memL) (tMid - L)
      if mw.hasWrite && decide (a' = mw.addr) then mw.val
      else if (evalHPV p w x env L tMid a' B1 σL).wrote then
        (evalHPV p w x env L tMid a' B1 σL).val else memL a') :
    OracleExact p w x (.c2 L tMid B1 σL (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env)
      (tMid + 1) R (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2 := fun d hd a hq hnw2 => by
  rw [hmemM a, oracleHPV_c2]
  dsimp only
  by_cases hmw1 : ((stepWriteAt p w (execTrace p w σL memL) (tMid - L)).hasWrite &&
      decide (a = (stepWriteAt p w (execTrace p w σL memL) (tMid - L)).addr)) = true
  · rw [ite_eq_left hmw1, ite_eq_left hmw1]
  rw [ite_eq_right hmw1, ite_eq_right hmw1]
  by_cases hw1 : (evalHPV p w x env L tMid a B1 σL).wrote = true
  · rw [ite_eq_left hw1, ite_eq_left hw1]
  rw [ite_eq_right hw1, ite_eq_right hw1]
  have hiff1 := wrote_iff_of_intervalWrite p w (hS1 a)
  exact oracleExact_suffix_lift hora hLt htR hd hq hnw2
    (fun ⟨h1, h2⟩ => hmw1 (by simp [h1, h2])) (fun j' hj' hw' => hw1 (hiff1.mpr ⟨j', hj', hw'⟩))
private lemma combineSplit_spec {env env2 : List (OracleLayer r)} {L tMid R targetA Bleft B2 : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid) (htR : tMid < R)
    (hnfM : ∀ j ≤ tMid + 1 - L, (execTrace p w σL memL j).1.isFaulted = false)
    (h1t : ((evalHPV p w x env L tMid targetA Bleft σL).wrote,
      (evalHPV p w x env L tMid targetA Bleft σL).val) =
      intervalWrite p w σL memL targetA (tMid - L))
    (h2 : ∀ tA',
      (evalHPV p w x env2 (tMid + 1) R tA' B2 (execTrace p w σL memL (tMid + 1 - L)).1).ok = true)
    (h2s : RetMatches p w (tMid + 1) R targetA (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2
      (evalHPV p w x env2 (tMid + 1) R targetA B2 (execTrace p w σL memL (tMid + 1 - L)).1)) :
    let mw := stepWriteAt p w (execTrace p w σL memL) (tMid - L)
    RetMatches p w L R targetA σL memL (combineSplit (evalHPV p w x) env L tMid targetA Bleft σL mw
      (evalHPV p w x env2 (tMid + 1) R targetA B2 (execTrace p w σL memL (tMid + 1 - L)).1)) ∧
    ∀ tA', (combineSplit (evalHPV p w x) env L tMid tA' Bleft σL mw
      (evalHPV p w x env2 (tMid + 1) R tA' B2 (execTrace p w σL memL (tMid + 1 - L)).1)).ok =
        true := by
  set tr := execTrace p w σL memL
  set mw := stepWriteAt p w tr (tMid - L)
  set r2 := evalHPV p w x env2 (tMid + 1) R targetA B2 (tr (tMid + 1 - L)).1
  have hsplit : R - L = (tMid + 1 - L) + (R - (tMid + 1)) := by omega
  have hstep : tMid + 1 - L = (tMid - L) + 1 := by omega
  obtain ⟨hnf2, hend2, hiw2⟩ := h2s
  have hr2_ok : r2.ok = true := h2 targetA
  have hiw_all : intervalWrite p w σL memL targetA (R - L) =
      if r2.wrote then (r2.wrote, r2.val)
      else if mw.hasWrite && decide (targetA = mw.addr) then (true, mw.val)
      else ((evalHPV p w x env L tMid targetA Bleft σL).wrote,
        (evalHPV p w x env L tMid targetA Bleft σL).val) := by
    rw [hsplit, intervalWrite_add, ← hiw2]
    dsimp only
    cases hw2 : r2.wrote
    · simp only [Bool.false_eq_true, ↓reduceIte, hstep, intervalWrite, ← h1t]
      by_cases h1 : mw.hasWrite = true <;> by_cases h2 : targetA = mw.addr <;>
        simp [mw, tr, h1, h2, eq_comm]
    · simp
  refine ⟨⟨fun j hj => (le_or_gt j (tMid + 1 - L)).elim (hnfM j) fun hgt => by
      rw [show j = (tMid + 1 - L) + (j - (tMid + 1 - L)) by omega, execTrace_add]
      exact hnf2 (j - (tMid + 1 - L)) (by omega),
    by simp only [combineSplit, hr2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
       rw [hsplit, execTrace_add]
       split_ifs <;> exact hend2,
    by simp only [combineSplit, hr2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hiw_all]
       split_ifs <;> rfl⟩, fun tA' => combineSplit_ok_iff.mpr (h2 tA')⟩
private lemma verifyCrossCode_oracleExact {env : List (OracleLayer r)} {L tMid R Bchild M code : ℕ}
    {σL : CPUState r} {memL : ℕ → ℕ} (hLt : L ≤ tMid) (htR : tMid < R)
    (hora : OracleExact p w x env L R σL memL)
    (hS1 : ∀ a', ((evalHPV p w x env L tMid a' Bchild σL).wrote,
      (evalHPV p w x env L tMid a' Bchild σL).val) = intervalWrite p w σL memL a' (tMid - L))
    (hmemM : ∀ a', (execTrace p w σL memL (tMid + 1 - L)).2 a' =
      let mw := stepWriteAt p w (execTrace p w σL memL) (tMid - L)
      if mw.hasWrite && decide (a' = mw.addr) then mw.val
      else if (evalHPV p w x env L tMid a' Bchild σL).wrote then
        (evalHPV p w x env L tMid a' Bchild σL).val else memL a')
    (hvc : verifyCrossCode p w (evalHPV p w x) env L tMid R Bchild M code σL
      (execTrace p w σL memL (tMid + 1 - L)).1
      (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) = true)
    (hsub : let σM := (execTrace p w σL memL (tMid + 1 - L)).1
      let mM := (execTrace p w σL memL (tMid + 1 - L)).2
      let env1 := OracleLayer.c1 R (2 ^ w) M code
        (stepWriteAt p w (execTrace p w σL memL) (tMid - L)) :: env
      ∀ {L' R' tA' : ℕ}, OracleExact p w x env1 L' R' σM mM →
        (evalHPV p w x env1 L' R' tA' Bchild σM).ok = true →
        RetMatches p w L' R' tA' σM mM (evalHPV p w x env1 L' R' tA' Bchild σM)) :
    OracleExact p w x (.c1 R (2 ^ w) M code (stepWriteAt p w (execTrace p w σL memL) (tMid - L))
      :: env) (tMid + 1) R (execTrace p w σL memL (tMid + 1 - L)).1
      (execTrace p w σL memL (tMid + 1 - L)).2 := by
  set tr := execTrace p w σL memL
  set mw := stepWriteAt p w tr (tMid - L)
  set σM := (tr (tMid + 1 - L)).1
  set mM := (tr (tMid + 1 - L)).2
  set env1 := OracleLayer.c1 R (2 ^ w) M code mw :: env
  simp only [verifyCrossCode, Bool.and_eq_true, allOk_eq_true_iff] at hvc
  have hguard : ∀ {c t : Bool}, (if c then false else t) = true → c = false ∧ t = true :=
    fun {c} h => by cases c <;> simp_all
  have hind : ∀ D ≤ R - (tMid + 1), OracleExact p w x env1 (tMid + 1) (tMid + 1 + D) σM mM := by
    intro D
    induction D with
    | zero => intro _ d hd; omega
    | succ D ihD =>
      intro hD d hd a hq hnw2
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (show d < D + 1 by omega)) with hlt | rfl
      · exact ihD (by omega) d (by omega) a hq hnw2
      have hprev := ihD (by omega)
      obtain ⟨hbad, hdt⟩ := hguard (hvc.2 d (by omega))
      have hs := hsub hprev (by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hbad
        exact hbad.1)
      dsimp only [RetMatches] at hs
      rw [Nat.add_sub_cancel_left] at hs
      rw [hs.2.1, hq] at hdt
      dsimp only at hdt
      obtain ⟨hrlf, hdt⟩ := hguard hdt
      have hrl := hsub hprev (by simpa only [Bool.not_eq_false'] using hrlf)
      dsimp only [RetMatches] at hrl
      rw [Nat.add_sub_cancel_left] at hrl
      have hrl_w : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) a Bchild σM).wrote = false :=
        Bool.eq_false_iff.mpr fun h =>
          let ⟨j', hj', hw'⟩ := (wrote_iff_of_intervalWrite p w hrl.2.2).mp h; hnw2 j' hj' hw'
      rw [hmemM a, oracleHPV_c1]
      by_cases hmw_a : (mw.hasWrite && decide (a = mw.addr)) = true
      · rw [ite_eq_left (by simp [hmw_a])] at hdt
        simp [Option.isNone_iff_eq_none.mp hdt, hmw_a]
      rw [ite_eq_right (by
        rw [hrl_w]
        simp [hmw_a])] at hdt
      obtain ⟨_, hdt⟩ := hguard hdt
      rw [of_decide_eq_true hdt]
      cases hw1 : (evalHPV p w x env L tMid a Bchild σL).wrote
      · simp only [Bool.false_eq_true, ↓reduceIte, hmw_a]
        exact oracleExact_suffix_lift hora hLt htR (by omega) hq hnw2
          (fun ⟨h1, h2⟩ => hmw_a (by simp [mw, tr, h1, h2]))
          (not_writesTo_of_wrote_false p w (hS1 a) hw1)
      · simp [hmw_a]
  simpa only [show tMid + 1 + (R - (tMid + 1)) = R by omega] using hind (R - (tMid + 1)) le_rfl

/-! ### Unconditional Soundness, Target-Independence, and Completeness -/

/-- **Unconditional soundness & `targetA`-independence of `evalHPV`.** -/
theorem evalHPV_sound (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r) (memL : ℕ → ℕ)
    (hora : OracleExact p w x env L R σL memL)
    (hok : (evalHPV p w x env L R targetA budget σL).ok = true) :
    let tr := execTrace p w σL memL
    let res := evalHPV p w x env L R targetA budget σL
    (∀ j ≤ R - L, (tr j).1.isFaulted = false) ∧ res.endCPU = (tr (R - L)).1 ∧
    (res.wrote, res.val) = intervalWrite p w σL memL targetA (R - L) ∧
    ∀ targetA', (evalHPV p w x env L R targetA' budget σL).ok = true := by
  suffices ∀ K env L R targetA budget σL (memL : ℕ → ℕ),
      budget + ancFree env ≤ K → OracleExact p w x env L R σL memL →
      (evalHPV p w x env L R targetA budget σL).ok = true →
      let tr := execTrace p w σL memL
      let res := evalHPV p w x env L R targetA budget σL
      (∀ j ≤ R - L, (tr j).1.isFaulted = false) ∧ res.endCPU = (tr (R - L)).1 ∧
      (res.wrote, res.val) = intervalWrite p w σL memL targetA (R - L) ∧
      ∀ targetA', (evalHPV p w x env L R targetA' budget σL).ok = true from
    this (budget + ancFree env) env L R targetA budget σL memL le_rfl hora hok
  intro K
  induction K using Nat.strong_induction_on with | ind K ih =>
  intro env L R targetA budget σL memL hBK hora hok
  set tr := execTrace p w σL memL
  have hsub : ∀ {env' L' R' tA' B' σL'} {memL' : ℕ → ℕ},
      B' + ancFree env' < budget + ancFree env → OracleExact p w x env' L' R' σL' memL' →
      (evalHPV p w x env' L' R' tA' B' σL').ok = true →
      RetMatches p w L' R' tA' σL' memL' (evalHPV p w x env' L' R' tA' B' σL') ∧
      ∀ tA'', (evalHPV p w x env' L' R' tA'' B' σL').ok = true := fun hlt hora' hok' =>
    let hs := ih _ (by omega) _ _ _ _ _ _ _ le_rfl hora' hok'
    ⟨⟨hs.1, hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩
  rw [evalHPV_eq] at hok ⊢
  by_cases hRL : R ≤ L
  · have hsub0 : R - L = 0 := Nat.sub_eq_zero_of_le hRL
    simp only [hRL, ↓reduceIte, hsub0, intervalWrite] at hok ⊢
    cases hst2 : σL.isFaulted
    · exact ⟨fun j hj => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact hst2,
        rfl, rfl, fun tA' => by
          rw [evalHPV_eq]
          simp [hRL, hst2]⟩
    · simp [hst2, EvalRet.fail] at hok
  by_cases hB2 : budget < 2
  · simp [hRL, hB2, EvalRet.fail] at hok
  simp only [hRL, hB2, ↓reduceIte] at hok ⊢
  have hbs := fun tA' => evalBase_spec p w (oracleHPV p w x env) L R tA' σL memL hora
  by_cases hbase : (evalBase p w (oracleHPV p w x env) L R targetA σL).ok = true
  · simp only [hbase, ↓reduceIte]
    have ⟨hnf, hraw⟩ := (hbs targetA).1.mp hbase
    have ⟨hend, hiw⟩ := (hbs targetA).2 hbase
    exact ⟨hnf, hend, hiw, fun tA' => by
      rw [evalHPV_eq]
      simp [hRL, hB2, (hbs tA').1.mpr ⟨hnf, hraw⟩]⟩
  simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases hL2 : L + 2 ≤ R
  swap
  · simp [hL2, EvalRet.fail] at hok
  simp only [hL2, ↓reduceIte] at hok ⊢
  have hmid := fun {tMid Bleft} {σM1 : CPUState r} {mw : WriteInfo}
      (hLt : L ≤ tMid) (htR : tMid < R) (hBl : Bleft < budget)
      (hsm_def : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL =
        (true, σM1, mw)) => by
    have hsm1 : (stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL).1 =
        true := by rw [hsm_def]
    have hr1 : (evalHPV p w x env L tMid 0 Bleft σL).ok = true := by
      unfold stepMidSplit at hsm1
      cases h : (evalHPV p w x env L tMid 0 Bleft σL).ok <;> simp_all
    have hS1 : ∀ a', (evalHPV p w x env L tMid a' Bleft σL).ok = true ∧
        RetMatches p w L tMid a' σL memL (evalHPV p w x env L tMid a' Bleft σL) := fun a' =>
      let hta := (hsub (by omega) (oracleExact_prefix hora htR.le) hr1).2 a'
      ⟨hta, (hsub (by omega) (oracleExact_prefix hora htR.le) hta).1⟩
    obtain ⟨hnfM, hσM, hmw, hmemM⟩ := (stepMidSplit_spec hLt htR hora hS1).2 hsm1
    rw [hsm_def] at hσM hmw hmemM
    exact And.intro (fun a' => (hS1 a').2.2.2)
      (And.intro hnfM (And.intro hσM (And.intro hmw hmemM)))
  have hta_split : ∀ {tA'},
      ((tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R tA' budget σL).ok = true ∨
       (tryC1 p w (evalHPV p w x) (oracleHPV p w x env) env L R tA' budget σL).ok = true) →
      (evalHPV p w x env L R tA' budget σL).ok = true := fun {tA'} hor => by
    rw [evalHPV_eq]
    simp only [hRL, hB2, hL2, ↓reduceIte]
    split_ifs <;> simp_all
  by_cases hC2 : (tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL).ok =
      true
  · rw [ite_eq_left hC2]
    obtain ⟨i, hi, hfo1, hok1⟩ := firstOk_spec hC2
    unfold tryC2
    rw [hfo1]
    dsimp only at hok1 ⊢
    by_cases hB2' : budget - 2 - (i + 2) < 2
    · simp [hB2', EvalRet.fail] at hok1
    rw [ite_eq_right hB2'] at hok1 ⊢
    obtain ⟨j, hj, hfo2, hok2⟩ := firstOk_spec hok1
    rw [hfo2]
    rcases hsm_def : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) (i + 2) σL
      with ⟨okM, σM1, mw⟩
    simp only [hsm_def] at hok2 ⊢
    cases okM
    · simp [EvalRet.fail] at hok2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok2 ⊢
    obtain ⟨hS1, hnfM, rfl, rfl, hmemM⟩ := hmid (by omega) (by omega) (by omega) hsm_def
    have h2s := hsub (by simp only [ancFree]; omega)
      (oracleExact_c2_layer (by omega) (by omega) hora hS1 hmemM) (combineSplit_ok_iff.mp hok2)
    obtain ⟨⟨hnf, hend, hiw⟩, hta'⟩ :=
      combineSplit_spec (by omega) (by omega) hnfM (hS1 targetA) h2s.2 h2s.1
    refine ⟨hnf, hend, hiw, fun tA' => hta_split (Or.inl (firstOk_ok_of_mem hi ?_))⟩
    dsimp only
    rw [ite_eq_right hB2']
    exact firstOk_ok_of_mem hj (by rw [hsm_def]; exact hta' tA')
  · rw [ite_eq_right hC2] at hok ⊢
    obtain ⟨M, hM, hfoM, hokM⟩ := firstOk_spec hok
    unfold tryC1
    rw [hfoM]
    dsimp only at hokM ⊢
    by_cases hBc : budget - 2 - M < 2
    · simp [hBc, EvalRet.fail] at hokM
    rw [ite_eq_right hBc] at hokM ⊢
    obtain ⟨j, hj, hfoj, hokj⟩ := firstOk_spec hokM
    rw [hfoj]
    rcases hsm_def : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j)
        (budget - 2 - M) σL with ⟨okM, σM1, mw⟩
    simp only [hsm_def] at hokj ⊢
    cases okM
    · simp [EvalRet.fail] at hokj
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hokj ⊢
    obtain ⟨code, hcode, hfoc, hokc⟩ := firstOk_spec hokj
    rw [hfoc]
    cases hvc : verifyCrossCode p w (evalHPV p w x) env L (L + j) R (budget - 2 - M) M code σL σM1
        mw
    · simp [hvc, EvalRet.fail] at hokc
    · simp only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hokc ⊢
      obtain ⟨hS1, hnfM, rfl, rfl, hmemM⟩ := hmid (by omega) (by omega) (by omega) hsm_def
      have hora1 := verifyCrossCode_oracleExact (by omega) (by omega) hora hS1 hmemM hvc
        (fun ho' hk' => (hsub (by simp only [ancFree]; omega) ho' hk').1)
      have h2s := hsub (by simp only [ancFree]; omega) hora1 (combineSplit_ok_iff.mp hokc)
      obtain ⟨⟨hnf, hend, hiw⟩, hta'⟩ :=
        combineSplit_spec (by omega) (by omega) hnfM (hS1 targetA) h2s.2 h2s.1
      refine ⟨hnf, hend, hiw, fun tA' => hta_split (Or.inr (firstOk_ok_of_mem hM ?_))⟩
      dsimp only
      rw [ite_eq_right hBc]
      exact firstOk_ok_of_mem hj (by
        rw [hsm_def]
        exact firstOk_ok_of_mem hcode (by
          dsimp only
          rw [hvc]
          exact hta' tA'))
private lemma mem_crossLoads_iff_of_query {σL : CPUState r} {memL : ℕ → ℕ} {kMid n d a : ℕ}
    (hd : kMid + 1 + d < n)
    (hq : stepQuery p (execTrace p w (execTrace p w σL memL (kMid + 1)).1
      (execTrace p w σL memL (kMid + 1)).2 d).1 = some a) :
    let tr := execTrace p w σL memL
    kMid + 1 + d ∈ crossLoads p w tr 0 kMid n ↔
      (∃ τ' < kMid, writesTo p w tr τ' a) ∧ ¬ writesTo p w tr kMid a ∧
      ∀ j < d, ¬ writesTo p w (execTrace p w (tr (kMid + 1)).1 (tr (kMid + 1)).2) j a := by
  set tr := execTrace p w σL memL
  have htr_d : tr (kMid + 1 + d) = execTrace p w (tr (kMid + 1)).1 (tr (kMid + 1)).2 d :=
    execTrace_add p w σL memL (kMid + 1) d
  have hwr : ∀ j, stepWriteAt p w tr (kMid + 1 + j) =
      stepWriteAt p w (execTrace p w (tr (kMid + 1)).1 (tr (kMid + 1)).2) j := fun j => by
    simp only [stepWriteAt, tr, execTrace_add]
  simp only [crossLoads, Finset.mem_filter, Finset.mem_Ico, htr_d, hq, Nat.le_add_right, hd,
    true_and, Nat.zero_le]
  refine ⟨fun ⟨⟨τ', hτ', hw'⟩, hnwM, hnw2⟩ => ⟨⟨τ', hτ', hw'⟩, hnwM, fun j hj hwj =>
      hnw2 ⟨kMid + 1 + j, ⟨by omega, by omega⟩, by simpa only [writesTo, hwr] using hwj⟩⟩,
    fun ⟨⟨τ', hτ', hw'⟩, hnwM, hnw2⟩ => ⟨⟨τ', hτ', hw'⟩, hnwM, fun ⟨τ'', hτ'', hw''⟩ =>
      hnw2 (τ'' - (kMid + 1)) (by omega) (by
        rw [show τ'' = (kMid + 1) + (τ'' - (kMid + 1)) by omega] at hw''
        simpa only [writesTo, hwr] using hw'')⟩⟩
private lemma internalLoads_execTrace_add_card_le (σL : CPUState r) (memL : ℕ → ℕ)
    {k D R : ℕ} (hD : k + D ≤ R) :
    (internalLoads p w (execTrace p w (execTrace p w σL memL k).1
      (execTrace p w σL memL k).2) 0 D).card ≤
      (internalLoads p w (execTrace p w σL memL) k R).card := by
  set tr := execTrace p w σL memL
  refine Finset.card_le_card_of_injOn (fun j => k + j) (fun j hj => ?_)
    (fun _ _ _ _ hab => Nat.add_left_cancel hab)
  simp only [Finset.mem_coe, internalLoads, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  refine ⟨⟨Nat.le_add_right _ _, by omega⟩, ?_⟩
  unfold hasInternalRaw at hj ⊢
  rw [show tr (k + j) = execTrace p w (tr k).1 (tr k).2 j from execTrace_add p w σL memL k j]
  cases hq : stepQuery p (execTrace p w (tr k).1 (tr k).2 j).1 with
  | none => simp [hq] at hj
  | some a =>
    simp only [hq] at hj
    obtain ⟨j', hj', hw'⟩ := hj.2
    have := Finset.mem_Ico.mp hj'
    refine ⟨k + j', Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [writesTo, stepWriteAt, tr, execTrace_add] using hw'

/-- **Unconditional completeness of `evalHPV`.** Holds whenever `budget` is at least `hpvPhi` of
the internal-load count on `[L, R)`. -/
theorem evalHPV_complete (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r) (memL : ℕ → ℕ)
    (hora : OracleExact p w x env L R σL memL)
    (hnf : ∀ j ≤ R - L, (execTrace p w σL memL j).1.isFaulted = false)
    (hmemB : ∀ j ≤ R - L, ∀ a, (execTrace p w σL memL j).2 a < 2 ^ w)
    (hB : hpvPhi (internalLoads p w (execTrace p w σL memL) 0 (R - L)).card ≤ budget) :
    (evalHPV p w x env L R targetA budget σL).ok = true := by
  generalize hE : (internalLoads p w (execTrace p w σL memL) 0 (R - L)).card = E at hB
  induction E using Nat.strong_induction_on generalizing env L R targetA budget σL memL with
  | ind E ih =>
  have hB2 : 2 ≤ budget := (hpvPhi_mono (Nat.zero_le E)).trans hB
  rw [evalHPV_eq]
  by_cases hRL : R ≤ L
  · have h0 : σL.isFaulted = false := hnf 0 (Nat.zero_le _)
    simp [hRL, h0]
  simp only [hRL, show ¬ budget < 2 by omega, ↓reduceIte]
  by_cases hbase : (evalBase p w (oracleHPV p w x env) L R targetA σL).ok = true
  · simp [hbase]
  simp only [hbase, Bool.false_eq_true, ↓reduceIte]
  set tr := execTrace p w σL memL
  have hE_pos : 1 ≤ E := by
    by_contra h0
    have hempty : internalLoads p w tr 0 (R - L) = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hbase ((evalBase_spec p w _ L R targetA σL memL hora).1.mpr ⟨hnf, fun j hj hr =>
      Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj⟩, hr⟩)⟩)
  have hL2 : L + 2 ≤ R := by
    have := length_ge_two_of_internalLoads_pos p w tr (hE.symm ▸ hE_pos)
    omega
  simp only [hL2, ↓reduceIte]
  obtain ⟨kMid, _, hkMidR, hE1, hE2, hEsum⟩ :=
    exists_balanced_three_way_split p w tr (hE.symm ▸ hE_pos)
  rw [hE] at hE1 hE2 hEsum
  set tMid := L + kMid
  set E1 := (internalLoads p w tr 0 kMid).card
  set E2 := (internalLoads p w tr (kMid + 1) (R - L)).card
  set M := (crossLoads p w tr 0 kMid (R - L)).card
  set σM := (tr (kMid + 1)).1
  set mM := (tr (kMid + 1)).2
  set mw := stepWriteAt p w tr kMid
  have hkMid_eq : tMid - L = kMid := by omega
  have hkMid1_eq : tMid + 1 - L = kMid + 1 := by omega
  have htr_d : ∀ d, tr (kMid + 1 + d) = execTrace p w σM mM d :=
    fun d => execTrace_add p w σL memL (kMid + 1) d
  have hmid_eval := fun Bleft (hB1 : hpvPhi E1 ≤ Bleft) => by
    have hS1 : ∀ a', (evalHPV p w x env L tMid a' Bleft σL).ok = true ∧
        RetMatches p w L tMid a' σL memL (evalHPV p w x env L tMid a' Bleft σL) := fun a' => by
      have hok1 := ih E1 (by omega) env L tMid a' Bleft σL memL (oracleExact_prefix hora (by omega))
        (fun j hj => hnf j (by omega)) (fun j hj => hmemB j (by omega)) (by rw [hkMid_eq]) hB1
      have hs1 := evalHPV_sound p w x env L tMid a' Bleft σL memL
        (oracleExact_prefix hora (by omega)) hok1
      exact ⟨hok1, hs1.1, hs1.2.1, hs1.2.2.1⟩
    have hsp := stepMidSplit_spec (by omega : L ≤ tMid) (by omega : tMid < R) hora hS1
    have hok := hsp.1.mpr (hnf (tMid + 1 - L) (by omega))
    obtain ⟨_, hcpu, hwr, hmem⟩ := hsp.2 hok
    have hsm : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + kMid) Bleft σL =
        (true, σM, mw) :=
      Prod.ext hok (Prod.ext (hcpu.trans (by rw [hkMid1_eq])) (hwr.trans (by rw [hkMid_eq])))
    have hm : ∀ a', mM a' = if mw.hasWrite && decide (a' = mw.addr) then mw.val
        else if (evalHPV p w x env L tMid a' Bleft σL).wrote then
          (evalHPV p w x env L tMid a' Bleft σL).val else memL a' :=
      fun a' => by simpa only [mM, mw, hkMid1_eq, hkMid_eq, hwr] using hmem a'
    exact And.intro hS1 (And.intro hsm hm)
  by_cases hC2_ok : (tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL).ok =
      true
  · simp [hC2_ok]
  rw [ite_eq_right hC2_ok]
  rcases hpvPhi_split hE_pos hEsum with hphi1 | hphi2
  · set Bchild := budget - 2 - M
    have hhalf_le : hpvPhi (E / 2) ≤ Bchild := by omega
    have hBc2 : 2 ≤ Bchild := (hpvPhi_mono (Nat.zero_le _)).trans hhalf_le
    obtain ⟨hS1, hsm_eq, hmemM'⟩ := hmid_eval Bchild ((hpvPhi_mono hE1).trans hhalf_le)
    set crImg := (crossLoads p w tr 0 kMid (R - L)).image (L + ·)
    have hcrCard : crImg.card = M :=
      Finset.card_image_of_injective _ fun _ _ => Nat.add_left_cancel
    obtain ⟨code, hcode_lt, hstrict, hlook_raw⟩ := exists_finset_code (lo := tMid + 1) (hi := R)
      crImg (fun τ => mM ((stepQuery p (tr (τ - L)).1).getD 0)) (fun τ hτ => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hτ
        simp only [crossLoads, Finset.mem_filter, Finset.mem_Ico] at hj
        exact ⟨by omega, by omega, hmemB (kMid + 1) (by omega) _⟩)
    rw [hcrCard] at hcode_lt hstrict hlook_raw
    have hlookup : ∀ d < R - (tMid + 1), codeLookup R (2 ^ w) M code (tMid + 1 + d) =
        if kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L) then
          some (mM ((stepQuery p (tr (kMid + 1 + d)).1).getD 0)) else none := fun d _ => by
      rw [hlook_raw (tMid + 1 + d)]
      have hmi : tMid + 1 + d ∈ crImg ↔ kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L) :=
        ⟨fun h => let ⟨j, hj, e⟩ := Finset.mem_image.mp h; show kMid + 1 + d = j by omega ▸ hj,
         fun h => Finset.mem_image.mpr ⟨kMid + 1 + d, h, by omega⟩⟩
      by_cases h : kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L)
      · simp [h, hmi.mpr h, show tMid + 1 + d - L = kMid + 1 + d by omega]
      simp [h, mt hmi.mp h]
    set env1 := OracleLayer.c1 R (2 ^ w) M code mw :: env
    have hmw_iff : ∀ a', (mw.hasWrite && decide (a' = mw.addr)) = true ↔ writesTo p w tr kMid a' :=
      fun a' => by simp only [Bool.and_eq_true, decide_eq_true_eq, writesTo, mw, eq_comm (a := a')]
    have hcr_iff : ∀ d < R - (tMid + 1), ∀ a,
        stepQuery p (execTrace p w σM mM d).1 = some a →
        (kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L) ↔
          (evalHPV p w x env L tMid a Bchild σL).wrote = true ∧
          (mw.hasWrite && decide (a = mw.addr)) = false ∧
          ∀ j < d, ¬ writesTo p w (execTrace p w σM mM) j a) := fun d hd a hq => by
      have hq' := mem_crossLoads_iff_of_query (by omega : kMid + 1 + d < R - L) hq
      dsimp only at hq'
      rw [hq', ← wrote_iff_of_intervalWrite p w (hkMid_eq ▸ (hS1 a).2.2.2), ← hmw_iff a,
        Bool.eq_false_iff]
    have hora1 : OracleExact p w x env1 (tMid + 1) R σM mM := fun d hd a hq hnw2 => by
      have hcr := hcr_iff d hd a hq
      rw [hmemM' a, oracleHPV_c1, hlookup d hd]
      by_cases hmw_a : (mw.hasWrite && decide (a = mw.addr)) = true
      · simp [hmw_a, show kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) by simp [hcr, hmw_a]]
      cases hw1 : (evalHPV p w x env L tMid a Bchild σL).wrote
      · simp only [show kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) by simp [hcr, hw1],
          ↓reduceIte, hmw_a, Bool.false_eq_true]
        exact oracleExact_suffix_lift hora (by omega) (by omega) hd (hkMid1_eq.symm ▸ hq)
          (hkMid1_eq.symm ▸ hnw2) (hkMid_eq.symm ▸ fun h => hmw_a ((hmw_iff a).mpr h))
          (hkMid_eq.symm ▸ not_writesTo_of_wrote_false p w (hkMid_eq ▸ (hS1 a).2.2.2) hw1)
      · have hic : kMid + 1 + d ∈ crossLoads p w tr 0 kMid (R - L) :=
          hcr.mpr ⟨hw1, Bool.eq_false_iff.mpr hmw_a, hnw2⟩
        simp [hic, htr_d d, hq, hmemM' a, hmw_a, hw1]
    have hS2_ok : ∀ D ≤ R - (tMid + 1), ∀ tA',
        (evalHPV p w x env1 (tMid + 1) (tMid + 1 + D) tA' Bchild σM).ok = true := fun D hD tA' => by
      have hle : (internalLoads p w (execTrace p w σM mM) 0 ((tMid + 1 + D) - (tMid + 1))).card ≤
          E2 := by
        simpa only [Nat.add_sub_cancel_left] using
          internalLoads_execTrace_add_card_le σL memL (by omega : kMid + 1 + D ≤ R - L)
      exact ih _ (by omega) env1 (tMid + 1) (tMid + 1 + D) tA' Bchild σM mM
        (oracleExact_prefix hora1 (by omega))
        (fun j hj => htr_d j ▸ hnf (kMid + 1 + j) (by omega))
        (fun j hj => htr_d j ▸ hmemB (kMid + 1 + j) (by omega))
        rfl ((hpvPhi_mono (hle.trans hE2)).trans hhalf_le)
    have hS2_s := fun d (hd : d < R - (tMid + 1)) tA' =>
      evalHPV_sound p w x env1 (tMid + 1) (tMid + 1 + d) tA' Bchild σM mM
        (oracleExact_prefix hora1 (by omega)) (hS2_ok d (by omega) tA')
    have hvc_true : verifyCrossCode p w (evalHPV p w x) env L tMid R Bchild M code σL σM mw =
        true := by
      simp only [verifyCrossCode, hstrict, Bool.true_and, allOk_eq_true_iff]
      intro d hd
      have hrs_end : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) 0 Bchild σM).endCPU =
          (execTrace p w σM mM d).1 := by
        simpa only [Nat.add_sub_cancel_left] using (hS2_s d hd 0).2.1
      have hrs_st : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) 0 Bchild σM).endCPU.isFaulted =
          false := hrs_end ▸ htr_d d ▸ hnf (kMid + 1 + d) (by omega)
      rw [ite_eq_right (by
        rw [hS2_ok d (by omega) 0, hrs_st]
        decide), hrs_end]
      cases hq : stepQuery p (execTrace p w σM mM d).1 with
      | none =>
        rw [hlookup d hd]
        simp [show kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) by
          simp [crossLoads, htr_d d, hq]]
      | some a₂ =>
        have hrl_iw := Nat.add_sub_cancel_left (tMid + 1) d ▸ (hS2_s d hd a₂).2.2.1
        have hcr := hcr_iff d hd a₂ hq
        dsimp only
        rw [ite_eq_right (by
          rw [hS2_ok d (by omega) a₂]
          decide), hlookup d hd]
        cases hmw_a : (mw.hasWrite && decide (a₂ = mw.addr))
        · cases hrlw : (evalHPV p w x env1 (tMid + 1) (tMid + 1 + d) a₂ Bchild σM).wrote
          · rw [ite_eq_right (by simp), ite_eq_right (by simp [(hS1 a₂).1])]
            have hnw2 := not_writesTo_of_wrote_false p w hrl_iw hrlw
            cases hw1 : (evalHPV p w x env L tMid a₂ Bchild σL).wrote
            · simp [show kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) by simp [hcr, hw1]]
            · simp [hcr.mpr ⟨hw1, hmw_a, hnw2⟩, htr_d d, hq, hmemM' a₂, hmw_a, hw1]
          · obtain ⟨j', hj', hw'⟩ := (wrote_iff_of_intervalWrite p w hrl_iw).mp hrlw
            simp [show kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) from
              fun hc => (hcr.mp hc).2.2 j' hj' hw']
        · simp [show kMid + 1 + d ∉ crossLoads p w tr 0 kMid (R - L) by simp [hcr, hmw_a]]
    refine firstOk_ok_of_mem (i := M) (by omega) ?_
    dsimp only
    rw [ite_eq_right (by omega : ¬ Bchild < 2)]
    refine firstOk_ok_of_mem (i := kMid) hkMidR ?_
    rw [hsm_eq]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine firstOk_ok_of_mem (i := code) hcode_lt ?_
    rw [hvc_true]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact combineSplit_ok_iff.mpr (by
      simpa only [show tMid + 1 + (R - (tMid + 1)) = R by omega] using
        hS2_ok (R - (tMid + 1)) le_rfl targetA)
  · refine absurd ?_ hC2_ok
    set B1 := hpvPhi E1
    set B2 := budget - 2 - B1
    have hB1_ge2 : 2 ≤ B1 := hpvPhi_mono (Nat.zero_le E1)
    have hB2_ge : hpvPhi E2 ≤ B2 := by omega
    have hB2_ge2 : 2 ≤ B2 := (hpvPhi_mono (Nat.zero_le E2)).trans hB2_ge
    obtain ⟨hS1, hsm_eq, hmemM'⟩ := hmid_eval B1 le_rfl
    have hora2 := oracleExact_c2_layer (by omega : L ≤ tMid) (by omega : tMid < R) hora
      (fun a' => (hS1 a').2.2.2) (fun a' => by simpa only [hkMid1_eq, hkMid_eq] using hmemM' a')
    have hE2_le : (internalLoads p w (execTrace p w σM mM) 0 (R - (tMid + 1))).card ≤ E2 :=
      internalLoads_execTrace_add_card_le (p := p) (w := w) σL memL (by omega)
    refine firstOk_ok_of_mem (i := B1 - 2) (by omega) ?_
    change (if budget - 2 - (B1 - 2 + 2) < 2 then EvalRet.fail else _).ok = true
    rw [show B1 - 2 + 2 = B1 by omega, ite_eq_right (by omega : ¬ B2 < 2)]
    refine firstOk_ok_of_mem (i := kMid) hkMidR ?_
    dsimp only
    rw [hsm_eq]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact combineSplit_ok_iff.mpr (ih _ (by omega) (.c2 L tMid B1 σL mw :: env) (tMid + 1) R
      targetA B2 σM mM (by simpa only [hkMid1_eq, hkMid_eq] using hora2)
      (fun j hj => htr_d j ▸ hnf (kMid + 1 + j) (by omega))
      (fun j hj => htr_d j ▸ hmemB (kMid + 1 + j) (by omega))
      rfl ((hpvPhi_mono hE2_le).trans hB2_ge))

end MainProofs

/-! ### Top-level unconditional linear bit-space `HPV-RAM` evaluator for `RAMTIME` -/

/-- **Unconditional linear bit-space `HPV-RAM` evaluator on canonical `RAMTIME B`.**
For any basis `B : Cslib.WordRAM.Basis`, any `t : ℕ → ℕ` with `∀ n, n ≤ t n` (requiring neither
`TimeConstructible t` nor `PolynomiallyBounded t`), and any `A ∈ RAMTIME B encBits t`, there exist
a fixed program `p`, width constant `k ≥ 1`, time constant `c`, and linear space constant `K` such
that on every input `x : List Bool` of length `n`, at width `w = logWidth k n`, there is a step
budget `T ≤ 2 * (c * t n + c) + 2` where `evalHPV` at root budget `B₀ = hpvBudgetMax T`:
1. accepts (`ok = true`), halts with `.halted v` where `v ≤ 1` and `v = 1 ↔ x ∈ A`;
2. obeys the linear bit-space envelope `B₀ * (w + Nat.log2 (T + 2) + C) ≤ K * t n + K` bits. -/
theorem RAMTIME_exists_hpv_evaluator {B : Basis} {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n)
    {A : Set (List Bool)} (hA : A ∈ RAMTIME B encBits t) (C : ℕ) :
    ∃ (k c r K : ℕ) (p : Program B r), 0 < k ∧
      ∀ x : List Bool, ∃ T v : ℕ, T ≤ 2 * (c * t x.length + c) + 2 ∧
        let w := logWidth k x.length
        let B₀ := hpvBudgetMax T
        let res := evalHPV p w x [] 0 T 0 B₀ (initCPU r)
        res.ok = true ∧ res.endCPU = .halted v ∧ v ≤ 1 ∧ (v = 1 ↔ x ∈ A) ∧
        B₀ * (w + Nat.log2 (T + 2) + C) ≤ K * t x.length + K := by
  obtain ⟨c, k, hk, r, p, hp, _⟩ := hA
  obtain ⟨K, hK⟩ := hpvBudgetMax_mul_unit_le k c C
  refine ⟨k, c, r, K, p, hk, fun x => ?_⟩
  set w := logWidth k x.length
  have hw_pos : 0 < w := Nat.mul_pos hk (Nat.succ_pos _)
  have hfit : InputFits w (x.map Bool.toNat) :=
    ⟨by rw [List.length_map]
        exact (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hk)),
     fun v hv => let ⟨b, _, hb⟩ := List.mem_map.mp hv
        hb ▸ (Bool.toNat_le b).trans_lt (Nat.one_lt_two_pow_iff.mpr hw_pos.ne')⟩
  obtain ⟨v, m, hex, hm, hv1, hiff⟩ := hp x w le_rfl hfit
  have hT_le : m ≤ 2 * (c * t x.length + c) + 2 := by simp only [encBits_apply] at hm; omega
  obtain ⟨hnf, hmemB, hhalt, _⟩ := execTrace_of_executes hex hfit
  have hora : OracleExact p w x [] 0 m (initCPU r) (initMem x) := fun _ _ _ _ _ => rfl
  have hE_le : (internalLoads p w (execTrace p w (initCPU r) (initMem x)) 0 m).card ≤ m :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  set B₀ := hpvBudgetMax m
  have hok : (evalHPV p w x [] 0 m 0 B₀ (initCPU r)).ok = true :=
    evalHPV_complete p w x [] 0 m 0 B₀ (initCPU r) (initMem x) hora
      (fun j _ => hnf j) (fun j _ a => hmemB j a)
      (hpvPhi_le_hpvBudgetMax (by simpa only [Nat.sub_zero] using hE_le))
  have hs := evalHPV_sound p w x [] 0 m 0 B₀ (initCPU r) (initMem x) hora hok
  exact ⟨m, v, hT_le, hok, by simpa only [Nat.sub_zero] using hs.2.1.trans (hhalt m le_rfl),
    hv1, hiff, hK t x.length m (ht x.length) hT_le⟩

end Cslib.WordRAM.HPV
