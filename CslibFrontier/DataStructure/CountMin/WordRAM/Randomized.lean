/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Structured
public import CslibFrontier.DataStructure.CountMin.Probability
public import CslibFrontier.DataStructure.CountMin.WordRAM.Spec
import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith

/-!
# Randomized Word-RAM Count-Min sketch and end-to-end accuracy guarantee

This module implements randomized initialization for the Word-RAM Count-Min sketch over arbitrary
(possibly dirty) initial memory, lifts it to `Cslib.WordRAM.Basis.standard`, and combines it with
the deterministic `O(d)`-per-operation `implStandard` implementation to prove the end-to-end
Count-Min accuracy theorem ([CormodeMuthukrishnan2005], Section 4.1, Theorem 1) directly on the
standard Word-RAM machine model with Dietzfelbinger multiply-shift hashing
([DietzfelbingerHagerupKatajainenPenttonen1997], Lemma 2.4).

## Architecture

* `initRandCode` (`4 * (d * 2 ^ M) + 6 * d + 28` instructions, `d` `rand` calls):
  1. `allocSpanCode` (`8` instructions): reserves `[base, base + sketchSpace d M)`.
  2. `initSetupCode` (`6` instructions): stores the 3-word header `[d, w₀, M]` at `base + 0..2`.
  3. `sampleSeedsCode` (`6 * d + 10` instructions, `d` `rand` calls): draws `d` independent
     uniform multiply-shift seeds in `Fin (2 ^ (w₀ - 1))` into `base + 3 .. base + 2 + d`.
  4. `zeroCountersCode` (`4 * (d * 2 ^ M) + 4` instructions): zeroes all `d * 2 ^ M` counters
     regardless of prior memory contents.
* Lifting to `Basis.standard` via `Code.mapSimulates .exactStandard` (`initRandCodeStandard`) and
  compiling with `Code.program rBase` gives flat `runRand` halting in
  `4 * (d * 2 ^ M) + 6 * d + 29` instructions with at most `d` `rand` calls, leaving memory outside
  `[base, base + sketchSpace d M)` untouched, establishing `Rep` on every supported halted state,
  and inducing the exact uniform seed distribution
  `PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))`.
* For any fixed insertion stream `s` (with `Fits w (CountMin.mass s)`) and fixed queried key `q`,
  running `streamQueryClient s q` on the standard-basis `DynamicProgram` executes from every
  supported halted state in at most `s.length * (17 * d + 21) + (20 * d + 21)` instructions,
  never underestimates `CountMin.frequency s q`, and under `0 < ε` and `4 ≤ (2 ^ M : ℝ) * ε`
  exceeds `frequency s q + ε * mass s` with probability at most `2⁻ᵈ`.

## Main definitions

* `Cslib.DataStructure.CountMin.WordRAM.sampleSeedsLoopCode`,
  `Cslib.DataStructure.CountMin.WordRAM.sampleSeedsCode`,
  `Cslib.DataStructure.CountMin.WordRAM.zeroCountersLoopCode`,
  `Cslib.DataStructure.CountMin.WordRAM.zeroCountersCode`,
  `Cslib.DataStructure.CountMin.WordRAM.initRandCode`,
  `Cslib.DataStructure.CountMin.WordRAM.initRandCodeStandard`,
  `Cslib.DataStructure.CountMin.WordRAM.initRandSteps`: fixed runtime-parameterized randomized
  initialization code over `Basis.exact` / `Basis.standard` and its exact `O(d * 2 ^ M)`
  instruction count.
* `Cslib.DataStructure.CountMin.WordRAM.extractSeed`,
  `Cslib.DataStructure.CountMin.WordRAM.extractSeeds`,
  `Cslib.DataStructure.CountMin.WordRAM.cfgSeeds`: decode row seeds from Word-RAM memory and
  halted configurations.
* `Cslib.DataStructure.CountMin.WordRAM.streamQueryClient`,
  `Cslib.DataStructure.CountMin.WordRAM.sketchAnswer`: fixed stream-and-query client and its
  halted-state answer map.

## Main results

* `Cslib.DataStructure.CountMin.WordRAM.initRandCode_standard_spec`: flat standard-basis
  Word-RAM `runRand` specification for `initRandCodeStandard.program rBase` (halting time,
  `rand` call count, untouched external memory, `Rep`, and exact uniform seed law).
* `Cslib.DataStructure.CountMin.WordRAM.initRand_wordRAM_accuracy`: end-to-end randomized
  standard-basis Word-RAM Count-Min theorem combining `O(d * 2 ^ M)` initialization,
  `O(d)`-per-operation stream updates and query, zero underestimation, and `≤ 2⁻ᵈ` additive-error
  failure probability under `4 ≤ (2 ^ M : ℝ) * ε`.

## References

* [G. Cormode, S. Muthukrishnan, *An Improved Data Stream Summary: The Count-Min Sketch and its
  Applications*, Sections 3 and 4.1 (Theorem 1)][CormodeMuthukrishnan2005]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen, M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
-/

@[expose] public section

namespace Cslib.DataStructure.CountMin.WordRAM

open Cslib.WordRAM Cslib.Probability
open scoped ENNReal

/-! ## Randomized initialization code over `Basis.exact` and `Basis.standard` -/

/-- Loop sampling `d` independent uniform seeds in `[0, 2 ^ (w₀ - 1) - 1]` into consecutive memory
words starting at `rRowPtr` (`6 * d + 2` instructions, `d` `rand` calls). -/
def sampleSeedsLoopCode : Code .exact rCM := ram_exact[
  while rCur < rD do [
    rTmp1 ← rand rMask;
    *rRowPtr ← rTmp1;
    rRowPtr ← rRowPtr + rOne;
    rCur ← rCur + rOne ] ]

/-- Prepare the seed-sampling loop bounds from `(rBase, rKey = d, rVal = w₀)` and draw all `d`
row seeds (`6 * d + 10` instructions, `d` `rand` calls). -/
def sampleSeedsCode : Code .exact rCM :=
  .seq (ram_exact[
    rD ← rKey;
    rOne ← #1;
    rTmp2 ← rVal - rOne;
    rMask ← rOne <<< rTmp2;
    rMask ← rMask - rOne;
    rTmp1 ← #3;
    rRowPtr ← rBase + rTmp1;
    rCur ← #0 ])
    sampleSeedsLoopCode

/-- Loop zeroing the counter range `[rRowPtr, rFrontier)` (`4 * (d * 2 ^ M) + 2` instructions). -/
def zeroCountersLoopCode : Code .exact rCM := ram_exact[
  while rRowPtr < rFrontier do [
    *rRowPtr ← rZero;
    rRowPtr ← rRowPtr + rOne ] ]

/-- Zero all `d * 2 ^ M` counters starting at `rRowPtr = counterBase base d`
(`4 * (d * 2 ^ M) + 4` deterministic instructions). -/
def zeroCountersCode : Code .exact rCM :=
  .seq (ram_exact[
    rZero ← #0;
    rOne ← #1 ])
    zeroCountersLoopCode

/-- Full randomized Word-RAM Count-Min initialization program over `Basis.exact`: reserves
`[base, base + sketchSpace d M)`, writes the 3-word header `[d, w₀, M]`, samples `d` independent
uniform multiply-shift seeds, and zeroes all `d * 2 ^ M` counters on arbitrary dirty memory. -/
def initRandCode : Code .exact rCM :=
  .seq (.seq (.seq allocSpanCode initSetupCode) sampleSeedsCode) zeroCountersCode

/-- Standard-basis lift of `initRandCode` via `Basis.Simulates.exactStandard`. -/
abbrev initRandCodeStandard : Code .standard rCM :=
  initRandCode.mapSimulates .exactStandard

/-- Exact instruction count of `initRandCode` (excluding the final `halt` of `Code.program`):
`4 * (d * 2 ^ M) + 6 * d + 28`. -/
def initRandSteps (d M : ℕ) : ℕ := 4 * (d * 2 ^ M) + 6 * d + 28

/-! ## Extracting row seeds from Word-RAM memory -/

/-- Extract the multiply-shift seed stored at `seedAddr base r` as an element of
`Fin (2 ^ (w₀ - 1))`, defaulting to `0` if out of range. -/
def extractSeed (base w₀ : ℕ) (mem : ℕ → ℕ) (r : ℕ) : Fin (2 ^ (w₀ - 1)) :=
  if h : mem (seedAddr base r) < 2 ^ (w₀ - 1) then ⟨mem (seedAddr base r), h⟩
  else ⟨0, by positivity⟩

/-- Extract all `d` multiply-shift row seeds stored at `base + 3 .. base + 2 + d`. -/
def extractSeeds (base d w₀ : ℕ) (mem : ℕ → ℕ) : Fin d → Fin (2 ^ (w₀ - 1)) :=
  fun r => extractSeed base w₀ mem r.val

/-! ## Seed-sampling execution and exact uniform distribution -/

private def seedBodyData (base k : ℕ) (x : Data rCM) (v : ℕ) : Data rCM :=
  ((((x.set rTmp1 v).write (seedAddr base k) v).set rRowPtr (seedAddr base (k + 1))).set
    rCur (k + 1))

private theorem fits_seed_bound {w₀ w : ℕ} (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) :
    Fits w (2 ^ (w₀ - 1) - 1) := by
  change 2 ^ (w₀ - 1) - 1 < 2 ^ w
  exact (Nat.sub_lt (by positivity) (by omega)).trans
    (Nat.pow_lt_pow_right (by omega) (by omega))

private theorem sampleSeedsBody_execRand {w base d w₀ M k : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    (hk : k < d) {x : Data rCM}
    (hMask : x.regs rMask = 2 ^ (w₀ - 1) - 1)
    (hOne : x.regs rOne = 1) (hPtr : x.regs rRowPtr = seedAddr base k) (hCur : x.regs rCur = k) :
    ExecRand w (ram_exact[
      rTmp1 ← rand rMask;
      *rRowPtr ← rTmp1;
      rRowPtr ← rRowPtr + rOne;
      rCur ← rCur + rOne ]) x
      (do
        let v ← ProbComp.unifFin (2 ^ (w₀ - 1) - 1)
        pure (seedBodyData base k x v.val, 4)) := by
  have hmask_fit : Fits w (2 ^ (w₀ - 1) - 1) := fits_seed_bound hw₀ hw
  have hmul : d * (1 + 2 ^ M) = d + d * 2 ^ M := by rw [Nat.mul_add, Nat.mul_one]
  have hptr_fit : Fits w (seedAddr base k + 1) := hfit.of_le (by unfold seedAddr sketchSpace; omega)
  have hcur_fit : Fits w (k + 1) := hfit.of_le (by unfold sketchSpace; omega)
  let mRand : ProbComp (Data rCM × ℕ) := do
    let v ← ProbComp.unifFin (2 ^ (w₀ - 1) - 1)
    pure (x.set rTmp1 v.val, 1)
  have hrand : ExecRand (B := .exact) w (.rand rTmp1 rMask) x mRand := by
    have h := ExecRand.rand (B := .exact) (w := w) (dst := rTmp1) (src := rMask) (x := x)
      (by rwa [hMask])
    rwa [hMask] at h
  have htail (z : Data rCM × ℕ) (hz : z ∈ mRand.support) :
      ExecRand w (ram_exact[ *rRowPtr ← rTmp1; rRowPtr ← rRowPtr + rOne; rCur ← rCur + rOne ])
        z.1 (pure (seedBodyData base k x (z.1.regs rTmp1), 3)) := by
    dsimp only [mRand] at hz
    supp_cases hz with ⟨v, rfl⟩
    have hv_fit : Fits w v.val := hmask_fit.of_le (Nat.le_of_lt_succ v.isLt)
    have hdet : Exec w
        (ram_exact[ *rRowPtr ← rTmp1; rRowPtr ← rRowPtr + rOne; rCur ← rCur + rOne ])
        (x.set rTmp1 v.val) (seedBodyData base k x v.val) 3 := by
      have h1 : (x.set rTmp1 v.val).regs rRowPtr = seedAddr base k := by simp +decide [hPtr]
      have h2 : (x.set rTmp1 v.val).regs rOne = 1 := by simp +decide [hOne]
      have h3 : (x.set rTmp1 v.val).regs rCur = k := by simp +decide [hCur]
      have h4 : (x.set rTmp1 v.val).regs rTmp1 = v.val := by simp
      wram_exec [hPtr, hOne, hCur]
      ext i : 2
      · fin_cases i <;> simp +decide [seedBodyData, Data.write, seedAddr, Nat.add_assoc]
      · simp +decide [seedBodyData, Data.write]
    simpa only [Data.set_regs_self] using hdet.execRand
  simpa only [mRand, bind_assoc, pure_bind, Data.set_regs_self] using
    ExecRand.seq (m₂ := fun y => pure (seedBodyData base k x (y.regs rTmp1), 3)) hrand htail

private theorem sampleSeedsLoop_step_dist {w₀ n base k : ℕ}
    {ml : Fin (2 ^ (w₀ - 1) - 1 + 1) → ProbComp (Data rCM × ℕ)}
    (hhead : ∀ v z₂, z₂ ∈ (ml v).support → z₂.1.mem (seedAddr base k) = v.val)
    (htail : ∀ v,
      ((ml v).eval).map (fun z (r : Fin n) => extractSeed base w₀ z.1.mem (k + 1 + r.val)) =
        PMF.uniformOfFintype (Fin n → Fin (2 ^ (w₀ - 1)))) :
    (((do
        let v ← ProbComp.unifFin (2 ^ (w₀ - 1) - 1)
        let z₂ ← ml v
        pure (z₂.1, 4 + z₂.2 + 2)).eval).map
      (fun (z : Data rCM × ℕ) (r : Fin (n + 1)) => extractSeed base w₀ z.1.mem (k + r.val))) =
      PMF.uniformOfFintype (Fin (n + 1) → Fin (2 ^ (w₀ - 1))) := by
  have hpow : 2 ^ (w₀ - 1) - 1 + 1 = 2 ^ (w₀ - 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  let eFin : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) := finCongr hpow
  simp only [ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  have hbind : (fun v : Fin (2 ^ (w₀ - 1) - 1 + 1) =>
      (ml v).eval.bind fun z₂ => PMF.pure (fun r : Fin (n + 1) =>
        extractSeed base w₀ z₂.1.mem (k + r.val))) =
      fun v => (PMF.uniformOfFintype (Fin n → Fin (2 ^ (w₀ - 1)))).map
        (fun tail => Fin.cons (eFin v) tail) := by
    funext v
    rw [← htail v, PMF.map_comp, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support (ml v).eval _ _ fun z₂ hz₂ => ?_
    have hz₂' : z₂ ∈ (ml v).support := (ProbComp.support_eval _).symm ▸ hz₂
    congr 1
    funext r
    dsimp only [Function.comp_def]
    refine Fin.cases ?_ (fun j => ?_) r
    · have hvlt : v.val < 2 ^ (w₀ - 1) := Nat.lt_of_lt_of_le v.isLt hpow.le
      ext
      simp only [Fin.val_zero, Nat.add_zero, Fin.cons_zero, eFin, finCongr_apply, Fin.val_cast,
        extractSeed, hhead v z₂ hz₂', hvlt, ↓reduceDIte]
    · simp only [Fin.val_succ, Fin.cons_succ]
      congr 1; omega
  rw [hbind]
  refine (PMF.uniformOfFintype_bind_bijective eFin.bijective
    (k := fun b => (PMF.uniformOfFintype (Fin n → Fin (2 ^ (w₀ - 1)))).map
      (fun tail => Fin.cons (α := fun _ : Fin (n + 1) => Fin (2 ^ (w₀ - 1))) b tail))
    (fun _ => rfl)).trans ?_
  rw [PMF.uniformOfFintype_bind_map,
    ← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (2 ^ (w₀ - 1))))]
  rfl

private theorem sampleSeedsLoop_support_step {base d w₀ M n k : ℕ} {x : Data rCM}
    (hkd : k + (n + 1) = d) {v : Fin (2 ^ (w₀ - 1) - 1 + 1)} {z₂ : Data rCM × ℕ}
    (ht : z₂.2 = 6 * n + 2)
    (hb : z₂.1.regs rBase = base) (hfr : z₂.1.regs rFrontier = base + sketchSpace d M)
    (hptr : z₂.1.regs rRowPtr = counterBase base d)
    (hlt : ∀ r < n, z₂.1.mem (seedAddr base (k + 1 + r)) < 2 ^ (w₀ - 1))
    (hout : ∀ a, (a < seedAddr base (k + 1) ∨ counterBase base d ≤ a) →
      z₂.1.mem a = (seedBodyData base k x v.val).mem a) :
    4 + z₂.2 + 2 = 6 * (n + 1) + 2 ∧
    z₂.1.regs rBase = base ∧ z₂.1.regs rFrontier = base + sketchSpace d M ∧
    z₂.1.regs rRowPtr = counterBase base d ∧
    (∀ r < n + 1, z₂.1.mem (seedAddr base (k + r)) < 2 ^ (w₀ - 1)) ∧
    (∀ a, (a < seedAddr base k ∨ counterBase base d ≤ a) → z₂.1.mem a = x.mem a) := by
  have hvlt : v.val < 2 ^ (w₀ - 1) :=
    Nat.lt_of_lt_of_le v.isLt (Nat.sub_add_cancel Nat.one_le_two_pow).le
  refine ⟨by omega, hb, hfr, hptr, fun r hr => ?_, fun a ha => ?_⟩
  · cases r with
    | zero =>
      have hmem := hout (seedAddr base k) (Or.inl (by unfold seedAddr; omega))
      simpa [seedBodyData, Data.write, hmem] using hvlt
    | succ r =>
      simpa only [show k + (r + 1) = k + 1 + r by omega] using hlt r (by omega)
  · have hmem := hout a (by
      rcases ha with ha | ha
      · exact Or.inl (by unfold seedAddr at ha ⊢; omega)
      · exact Or.inr ha)
    have hne : a ≠ seedAddr base k := by
      rcases ha with ha | ha
      · omega
      · have := seedAddr_lt_counterBase (base := base) (d := d) (r := k) (by omega); omega
    simpa [seedBodyData, Data.write, Function.update_of_ne hne] using hmem

private theorem sampleSeedsLoopCode_execRand {w base d w₀ M : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    ∀ (n k : ℕ) (x : Data rCM),
      k + n = d →
      x.regs rBase = base → x.regs rFrontier = base + sketchSpace d M →
      x.regs rD = d → x.regs rMask = 2 ^ (w₀ - 1) - 1 → x.regs rOne = 1 →
      x.regs rRowPtr = seedAddr base k → x.regs rCur = k →
      ∃ m, ExecRand w sampleSeedsLoopCode x m ∧ m.IsQueryBounded n ∧
        (∀ z ∈ m.support,
          z.2 = 6 * n + 2 ∧
          z.1.regs rBase = base ∧ z.1.regs rFrontier = base + sketchSpace d M ∧
          z.1.regs rRowPtr = counterBase base d ∧
          (∀ r < n, z.1.mem (seedAddr base (k + r)) < 2 ^ (w₀ - 1)) ∧
          (∀ a, (a < seedAddr base k ∨ counterBase base d ≤ a) → z.1.mem a = x.mem a)) ∧
        ((m.eval).map (fun z (r : Fin n) => extractSeed base w₀ z.1.mem (k + r.val)) =
          PMF.uniformOfFintype (Fin n → Fin (2 ^ (w₀ - 1)))) := by
  intro n
  induction n with
  | zero =>
    intro k x hkd hBase hFr hD _ _ hPtr hCur
    refine ⟨pure (x, 2), .loop_exit (by change ¬(x.regs rCur < x.regs rD); omega), .pure _ 0,
      fun z hz => ?_, ?_⟩
    · cases OracleComp.eq_of_mem_supportWith_pure hz
      exact ⟨rfl, hBase, hFr, by rw [hPtr]; unfold seedAddr counterBase; omega,
        fun _ hr => by omega, fun _ _ => rfl⟩
    · rw [ProbComp.eval_pure, PMF.pure_map]
      ext f
      rw [Subsingleton.elim f (fun r : Fin 0 => extractSeed base w₀ x.mem (k + r.val))]
      simp [PMF.uniformOfFintype_apply]
  | succ n ih =>
    intro k x hkd hBase hFr hD hMask hOne hPtr hCur
    have hbody := sampleSeedsBody_execRand hw₀ hw hfit (by omega) hMask hOne hPtr hCur
    have hstep (v : Fin (2 ^ (w₀ - 1) - 1 + 1)) :=
      ih (k + 1) (seedBodyData base k x v.val) (by omega)
        (by simp +decide [seedBodyData, Data.write, hBase])
        (by simp +decide [seedBodyData, Data.write, hFr])
        (by simp +decide [seedBodyData, Data.write, hD])
        (by simp +decide [seedBodyData, Data.write, hMask])
        (by simp +decide [seedBodyData, Data.write, hOne])
        (by simp +decide [seedBodyData, Data.write])
        (by simp +decide [seedBodyData, Data.write])
    have hcc (v : Fin (2 ^ (w₀ - 1) - 1 + 1)) :
        codeComp w sampleSeedsLoopCode (seedBodyData base k x v.val) = (hstep v).choose :=
      (hstep v).choose_spec.1.codeComp_eq
    have hloop : ExecRand w sampleSeedsLoopCode x (do
        let v ← ProbComp.unifFin (2 ^ (w₀ - 1) - 1)
        let z₂ ← (hstep v).choose
        pure (z₂.1, 4 + z₂.2 + 2)) := by
      have hl := ExecRand.loop_iter (c := .lt rCur rD) (ml := codeComp w sampleSeedsLoopCode)
        (by change x.regs rCur < x.regs rD; omega) hbody fun z hz => by
          supp_cases hz with ⟨v, rfl⟩
          rw [hcc v]
          exact (hstep v).choose_spec.1
      have heq : (do
          let z₁ ← (do let v ← ProbComp.unifFin (2 ^ (w₀ - 1) - 1)
                       pure (seedBodyData base k x v.val, 4))
          let z₂ ← codeComp w sampleSeedsLoopCode z₁.1
          pure (z₂.1, z₁.2 + z₂.2 + 2)) = (do
          let v ← ProbComp.unifFin (2 ^ (w₀ - 1) - 1)
          let z₂ ← (hstep v).choose
          pure (z₂.1, 4 + z₂.2 + 2)) := by
        simp only [bind_assoc, pure_bind]
        exact OracleComp.bind_congr_on_support fun v _ => by rw [hcc v]
      rwa [heq] at hl
    refine ⟨_, hloop, ?_, fun z hz => ?_, ?_⟩
    · refine (OracleComp.IsCostBounded.bind_on_support (n := 1) (m := n)
        (ProbComp.isQueryBounded_unifFin _) fun v _ => ?_).mono (by omega)
      simpa only [Nat.add_zero] using (hstep v).choose_spec.2.1.bind fun _ => .pure _ 0
    · supp_cases hz with ⟨v, z₂, hz₂, rfl⟩
      obtain ⟨ht, hb, hfr, hptr, hlt, hout⟩ := (hstep v).choose_spec.2.2.1 z₂ hz₂
      exact sampleSeedsLoop_support_step hkd ht hb hfr hptr hlt hout
    · refine sampleSeedsLoop_step_dist (ml := fun v => (hstep v).choose) (fun v z₂ hz₂ => ?_)
        (fun v => (hstep v).choose_spec.2.2.2)
      have hmem := ((hstep v).choose_spec.2.2.1 z₂ hz₂).2.2.2.2.2 (seedAddr base k)
        (Or.inl (by unfold seedAddr; omega))
      simpa [seedBodyData, Data.write] using hmem

private theorem sampleSeedsCode_execRand {w base d w₀ M : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {x : Data rCM} (hBase : x.regs rBase = base) (hFr : x.regs rFrontier = base + sketchSpace d M)
    (hD : x.regs rKey = d) (hW0 : x.regs rVal = w₀) :
    ∃ m, ExecRand w sampleSeedsCode x m ∧ m.IsQueryBounded d ∧
      (∀ z ∈ m.support,
        z.2 = 6 * d + 10 ∧
        z.1.regs rBase = base ∧ z.1.regs rFrontier = base + sketchSpace d M ∧
        z.1.regs rRowPtr = counterBase base d ∧
        (∀ r < d, z.1.mem (seedAddr base r) < 2 ^ (w₀ - 1)) ∧
        (∀ a, (a < seedAddr base 0 ∨ counterBase base d ≤ a) → z.1.mem a = x.mem a)) ∧
      ((m.eval).map (fun z => extractSeeds base d w₀ z.1.mem) =
        PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))) := by
  have hmul : d * (1 + 2 ^ M) = d + d * 2 ^ M := by rw [Nat.mul_add, Nat.mul_one]
  have h3 : Fits w 3 := hfit.of_le (by unfold sketchSpace; omega)
  have hd_fit : Fits w d := hfit.of_le (by unfold sketchSpace; omega)
  have hw0_fit : Fits w w₀ := by
    change w₀ < 2 ^ w
    exact Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  have h2pow_fit : Fits w (2 ^ (w₀ - 1)) := by
    change 2 ^ (w₀ - 1) < 2 ^ w
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hshift : 1 <<< (w₀ - 1) = 2 ^ (w₀ - 1) := by rw [Nat.shiftLeft_eq, one_mul]
  have h1_le_pow : 1 ≤ 2 ^ (w₀ - 1) := Nat.one_le_two_pow
  have hbase3_fit : Fits w (base + 3) := hfit.of_le (by unfold sketchSpace; omega)
  let x₁ : Data rCM :=
    (((((((x.set rD d).set rOne 1).set rTmp2 (w₀ - 1)).set rMask (2 ^ (w₀ - 1))).set
      rMask (2 ^ (w₀ - 1) - 1)).set rTmp1 3).set rRowPtr (seedAddr base 0)).set rCur 0
  have he₁ : Exec (B := .exact) w (ram_exact[
      rD ← rKey; rOne ← #1; rTmp2 ← rVal - rOne; rMask ← rOne <<< rTmp2;
      rMask ← rMask - rOne; rTmp1 ← #3; rRowPtr ← rBase + rTmp1; rCur ← #0 ]) x x₁ 8 := by
    wram_exec [hW0, hshift]
    ext i : 2
    · fin_cases i <;> simp +decide [x₁, seedAddr, hBase, hD]
    · rfl
  obtain ⟨m₀, hm₀, hq₀, hsup₀, hdist₀⟩ :=
    sampleSeedsLoopCode_execRand hw₀ hw hfit d 0 x₁ (Nat.zero_add d)
      (by simp +decide [x₁, hBase]) (by simp +decide [x₁, hFr]) (by simp +decide [x₁])
      (by simp +decide [x₁]) (by simp +decide [x₁]) (by simp +decide [x₁]) (by simp +decide [x₁])
  refine ⟨(fun z => (z.1, 8 + z.2)) <$> m₀, ?_,
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hq₀, fun z hz => ?_, ?_⟩
  · simpa only [sampleSeedsCode] using he₁.seqRand hm₀
  · supp_cases hz with ⟨z₀, hz₀, rfl⟩
    obtain ⟨ht, hb, hfr, hptr, hlt, hout⟩ := hsup₀ z₀ hz₀
    exact ⟨by omega, hb, hfr, hptr, fun r hr => by simpa using hlt r hr, fun a ha => hout a ha⟩
  · rw [ProbComp.eval_map, PMF.map_comp]
    change PMF.map (fun z (r : Fin d) => extractSeed base w₀ z.1.mem r.val) m₀.eval = _
    simpa only [Nat.zero_add] using hdist₀

/-! ## Deterministic counter-zeroing loop (`zeroCountersCode`) -/

private theorem zeroCountersLoopCode_exec {w base d M : ℕ}
    (hfit : Fits w (base + sketchSpace d M)) :
    ∀ (n p : ℕ) (x : Data rCM),
      p + n = base + sketchSpace d M →
      x.regs rBase = base → x.regs rFrontier = base + sketchSpace d M →
      x.regs rZero = 0 → x.regs rOne = 1 → x.regs rRowPtr = p →
      ∃ y, Exec w zeroCountersLoopCode x y (4 * n + 2) ∧
        y.regs rBase = base ∧ y.regs rFrontier = base + sketchSpace d M ∧
        (∀ a, p ≤ a → a < base + sketchSpace d M → y.mem a = 0) ∧
        (∀ a, (a < p ∨ base + sketchSpace d M ≤ a) → y.mem a = x.mem a) := by
  intro n
  induction n with
  | zero =>
    intro p x hpn hBase hFr _ _ hPtr
    refine ⟨x, .loop_exit (by change ¬(x.regs rRowPtr < x.regs rFrontier); omega),
      hBase, hFr, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro p x hpn hBase hFr hZero hOne hPtr
    have hstep_fit : Fits w (p + 1) := hfit.of_le (by omega)
    let x₁ : Data rCM := (x.write p 0).set rRowPtr (p + 1)
    have heb : Exec w (ram_exact[ *rRowPtr ← rZero; rRowPtr ← rRowPtr + rOne ]) x x₁ 2 := by
      wram_exec
      ext i : 2
      · fin_cases i <;> simp +decide [x₁, Data.write, hPtr, hOne]
      · simp +decide [x₁, Data.write, hPtr, hZero]
    obtain ⟨y, hel, hby, hfry, hzero_y, hout_y⟩ :=
      ih (p + 1) x₁ (by omega)
        (by simp +decide [x₁, Data.write, hBase]) (by simp +decide [x₁, Data.write, hFr])
        (by simp +decide [x₁, Data.write, hZero]) (by simp +decide [x₁, Data.write, hOne])
        (by simp +decide [x₁])
    have hl : Exec w zeroCountersLoopCode x y (4 * (n + 1) + 2) := by
      have h := Exec.loop_iter (by change x.regs rRowPtr < x.regs rFrontier; omega) heb hel
      simpa only [zeroCountersLoopCode, show 2 + (4 * n + 2) + 2 = 4 * (n + 1) + 2 by omega] using h
    refine ⟨y, hl, hby, hfry, fun a ha₁ ha₂ => ?_, fun a ha => ?_⟩
    · rcases eq_or_lt_of_le ha₁ with rfl | hlt
      · rw [hout_y p (Or.inl (by omega))]
        simp [x₁, Data.write]
      · exact hzero_y a hlt ha₂
    · have hne : a ≠ p := by omega
      have ha' : a < p + 1 ∨ base + sketchSpace d M ≤ a := by
        rcases ha with ha | ha
        · exact Or.inl (by omega)
        · exact Or.inr ha
      rw [hout_y a ha']
      simp [x₁, Data.write, Function.update_of_ne hne]

private theorem zeroCountersCode_exec {w base d M : ℕ}
    (hfit : Fits w (base + sketchSpace d M)) {x : Data rCM}
    (hBase : x.regs rBase = base) (hFr : x.regs rFrontier = base + sketchSpace d M)
    (hPtr : x.regs rRowPtr = counterBase base d) :
    ∃ y, Exec w zeroCountersCode x y (4 * (d * 2 ^ M) + 4) ∧
      y.regs rBase = base ∧ y.regs rFrontier = base + sketchSpace d M ∧
      (∀ a, counterBase base d ≤ a → a < base + sketchSpace d M → y.mem a = 0) ∧
      (∀ a, (a < counterBase base d ∨ base + sketchSpace d M ≤ a) → y.mem a = x.mem a) := by
  have h1 : Fits w 1 := hfit.of_le (by unfold sketchSpace; omega)
  let x₁ : Data rCM := (x.set rZero 0).set rOne 1
  have hep : Exec (B := .exact) w (ram_exact[ rZero ← #0; rOne ← #1 ]) x x₁ 2 := by
    wram_exec
  have hspan : counterBase base d + d * 2 ^ M = base + sketchSpace d M := by
    unfold counterBase sketchSpace
    have hmul : d * (1 + 2 ^ M) = d + d * 2 ^ M := by rw [Nat.mul_add, Nat.mul_one]
    omega
  obtain ⟨y, hel, hby, hfry, hzero, hout⟩ :=
    zeroCountersLoopCode_exec hfit (d * 2 ^ M) (counterBase base d) x₁ hspan
      (by simp +decide [x₁, hBase]) (by simp +decide [x₁, hFr])
      (by simp +decide [x₁]) (by simp +decide [x₁]) (by simp +decide [x₁, hPtr])
  refine ⟨y, ?_, hby, hfry, hzero, fun a ha => hout a ha⟩
  simpa only [zeroCountersCode, show 2 + (4 * (d * 2 ^ M) + 2) = 4 * (d * 2 ^ M) + 4 by omega] using
    hep.seq hel

/-! ## Full randomized initialization (`initRandCode`) and standard-basis lifting -/

private theorem initRand_rep_and_frame {w base d w₀ M : ℕ} {hM : M ≤ w₀}
    {x x₁ x₂ y₃ y : Data rCM}
    (hmem₁ : x₁.mem = x.mem)
    (hd_m : x₂.mem base = d) (hw0_m : x₂.mem (base + 1) = w₀) (hM_m : x₂.mem (base + 2) = M)
    (hrest₂ : ∀ a, base + 3 ≤ a → x₂.mem a = x₁.mem a)
    (hmod₂ : ∀ a, a < base → x₂.mem a = x₁.mem a)
    (hlt₃ : ∀ r < d, y₃.mem (seedAddr base r) < 2 ^ (w₀ - 1))
    (hout₃ : ∀ a, (a < seedAddr base 0 ∨ counterBase base d ≤ a) → y₃.mem a = x₂.mem a)
    (hbdd : y.Bounded w) (hb : y.regs rBase = base)
    (hzero : ∀ a, counterBase base d ≤ a → a < base + sketchSpace d M → y.mem a = 0)
    (hout : ∀ a, (a < counterBase base d ∨ base + sketchSpace d M ≤ a) → y.mem a = y₃.mem a) :
    Rep base d w₀ M w hM ⟨extractSeeds base d w₀ y.mem, []⟩ y ∧
      ∀ a ∉ (Block.mk base (sketchSpace d M)).footprint, y.mem a = x.mem a := by
  have hcb_lt (a : ℕ) (ha : a < counterBase base d) : y.mem a = y₃.mem a := hout a (Or.inl ha)
  have hsd_lt (a : ℕ) (ha : a < seedAddr base 0) : y₃.mem a = x₂.mem a := hout₃ a (Or.inl ha)
  refine ⟨⟨hbdd, hb, ?_, ?_, ?_, fun r => ?_, fun r j => ?_, by simp [CountMin.mass, fits_zero]⟩,
    fun a ha => ?_⟩
  · rw [hcb_lt base (by unfold counterBase; omega), hsd_lt base (by unfold seedAddr; omega), hd_m]
  · rw [hcb_lt (base + 1) (by unfold counterBase; omega),
      hsd_lt (base + 1) (by unfold seedAddr; omega), hw0_m]
  · rw [hcb_lt (base + 2) (by unfold counterBase; omega),
      hsd_lt (base + 2) (by unfold seedAddr; omega), hM_m]
  · have hse : y.mem (seedAddr base r.val) = y₃.mem (seedAddr base r.val) :=
      hcb_lt _ (seedAddr_lt_counterBase r.isLt)
    simp [extractSeeds, extractSeed, hse, hlt₃ r.val r.isLt]
  · rw [hzero _ (counterBase_le_counterAddr base d M r.val j.val)
      (counterAddr_lt_base_add_space r.isLt j.isLt)]
    simp [CountMin.run, CountMin.get_zero]
  · simp only [Block.mem_footprint, Block.Owns, not_and, not_lt] at ha
    by_cases hlt : a < base
    · rw [hout a (Or.inl (by unfold counterBase; omega)),
        hout₃ a (Or.inl (by unfold seedAddr; omega)), hmod₂ a hlt, congrFun hmem₁ a]
    · have hge : base + sketchSpace d M ≤ a := ha (Nat.le_of_not_lt hlt)
      have hmul : d * (1 + 2 ^ M) = d + d * 2 ^ M := by rw [Nat.mul_add, Nat.mul_one]
      have hcb_le : counterBase base d ≤ a := by
        unfold counterBase
        unfold sketchSpace at hge
        omega
      rw [hout a (Or.inr hge), hout₃ a (Or.inr hcb_le),
        hrest₂ a (by unfold sketchSpace at hge; omega), congrFun hmem₁ a]

private theorem initRandCode_execRand {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {x : Data rCM} (hbdd : x.Bounded w) (hFr : x.regs rFrontier = base)
    (hD : x.regs rKey = d) (hW0 : x.regs rVal = w₀) (hMreg : x.regs rAns = M) :
    ∃ m, ExecRand w initRandCode x m ∧ m.IsQueryBounded d ∧
      (∀ z ∈ m.support,
        z.2 = initRandSteps d M ∧
        Rep base d w₀ M w hM ⟨extractSeeds base d w₀ z.1.mem, []⟩ z.1 ∧
        (∀ a ∉ (Block.mk base (sketchSpace d M)).footprint, z.1.mem a = x.mem a)) ∧
      ((m.eval).map (fun z => extractSeeds base d w₀ z.1.mem) =
        PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))) := by
  obtain ⟨x₁, he₁, hmem₁, hb₁, hfr₁, hk₁, hv₁, ha₁⟩ :=
    allocSpanCode_exec (NeZero.pos d) hfit hFr hD hW0 hMreg
  obtain ⟨x₂, he₂, hb₂, hfr₂, hk₂, hv₂, _, hd_m, hw0_m, hM_m, hrest₂, hmod₂⟩ :=
    initSetupCode_exec hfit hb₁ hfr₁ hk₁ hv₁ ha₁
  obtain ⟨m₃, hm₃, hq₃, hsup₃, hdist₃⟩ :=
    sampleSeedsCode_execRand hw₀ hw hfit hb₂ hfr₂ hk₂ hv₂
  have hpre : ExecRand w (.seq (.seq allocSpanCode initSetupCode) sampleSeedsCode) x
      ((fun z => (z.1, 14 + z.2)) <$> m₃) :=
    (he₁.seq he₂).seqRand hm₃
  have hzero_step (z : Data rCM × ℕ) (hz : z ∈ ((fun z => (z.1, 14 + z.2)) <$> m₃).support) :
      ∃ y, Exec w zeroCountersCode z.1 y (4 * (d * 2 ^ M) + 4) ∧
        y.regs rBase = base ∧ y.regs rFrontier = base + sketchSpace d M ∧
        (∀ a, counterBase base d ≤ a → a < base + sketchSpace d M → y.mem a = 0) ∧
        (∀ a, (a < counterBase base d ∨ base + sketchSpace d M ≤ a) → y.mem a = z.1.mem a) := by
    supp_cases hz with ⟨z₃, hz₃, rfl⟩
    obtain ⟨_, hb₃, hfr₃, hptr₃, _, _⟩ := hsup₃ z₃ hz₃
    exact zeroCountersCode_exec hfit hb₃ hfr₃ hptr₃
  let zeroOut (y : Data rCM) : ProbComp (Data rCM × ℕ) := codeComp w zeroCountersCode y
  have hfull : ExecRand w initRandCode x (do
      let z₁ ← (fun z => (z.1, 14 + z.2)) <$> m₃
      let z₂ ← zeroOut z₁.1
      pure (z₂.1, z₁.2 + z₂.2)) :=
    ExecRand.seq hpre fun z hz => by
      have hz_ex := (hzero_step z hz).choose_spec.1.execRand
      simpa only [zeroOut, hz_ex.codeComp_eq] using hz_ex
  refine ⟨_, hfull, ?_, fun z hz => ?_, ?_⟩
  · refine (OracleComp.IsCostBounded.bind_on_support (n := d) (m := 0)
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr hq₃) fun z₁ hz₁ => ?_).mono (by omega)
    have hz_eq := (hzero_step z₁ hz₁).choose_spec.1.execRand.codeComp_eq
    rw [show zeroOut z₁.1 = _ from hz_eq]
    simpa only [pure_bind] using OracleComp.IsCostBounded.pure _ 0
  · have hbdd_z : z.1.Bounded w := hfull.bounded hbdd hz
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    have hz₁_supp : z₁ ∈ ((fun z => (z.1, 14 + z.2)) <$> m₃).support :=
      OracleComp.mem_supportWith_map_iff.mpr hz₁
    obtain ⟨hb_z, _, hzero_z, hout_z⟩ := (hzero_step z₁ hz₁_supp).choose_spec.2
    rw [show zeroOut z₁.1 = _ from
      (hzero_step z₁ hz₁_supp).choose_spec.1.execRand.codeComp_eq] at hz₂
    cases OracleComp.eq_of_mem_supportWith_pure hz₂
    rcases hz₁ with ⟨z₃, hz₃, rfl⟩
    obtain ⟨ht₃, _, _, _, hlt₃, hout₃⟩ := hsup₃ z₃ hz₃
    have hlt_base (a : ℕ) (ha : a < base) : x₂.mem a = x₁.mem a :=
      hmod₂ a (by simp [Block.mem_footprint, Block.Owns]; omega)
    obtain ⟨hrep, hframe⟩ := initRand_rep_and_frame (hM := hM) hmem₁ hd_m hw0_m hM_m hrest₂
      hlt_base hlt₃ hout₃ hbdd_z hb_z hzero_z hout_z
    exact ⟨by dsimp only [initRandSteps]; omega, hrep, hframe⟩
  · simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.bind_map]
    rw [← hdist₃, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support m₃.eval _ _ fun z₃ hz₃ => ?_
    have hz₃' : z₃ ∈ m₃.support := (ProbComp.support_eval _).symm ▸ hz₃
    have hz₁' : (z₃.1, 14 + z₃.2) ∈ ((fun z => (z.1, 14 + z.2)) <$> m₃).support :=
      OracleComp.mem_supportWith_map_iff.mpr ⟨z₃, hz₃', rfl⟩
    have hz_eq := (hzero_step (z₃.1, 14 + z₃.2) hz₁').choose_spec.1.execRand.codeComp_eq
    have hout_z := (hzero_step (z₃.1, 14 + z₃.2) hz₁').choose_spec.2.2.2.2
    dsimp only [Function.comp_def]
    rw [show zeroOut z₃.1 = _ from hz_eq]
    simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
    congr 1
    funext r
    simp only [extractSeeds, extractSeed, hout_z _ (Or.inl (seedAddr_lt_counterBase r.isLt))]

/-- Extract the row-seed bank from a halted randomized Word-RAM configuration (defaulting to the
all-zero seed bank on non-halted configurations). -/
def cfgSeeds (base d w₀ : ℕ) : RandCfg rCM → Fin d → Fin (2 ^ (w₀ - 1))
  | .halted _ y => extractSeeds base d w₀ y.mem
  | _ => fun _ => ⟨0, by positivity⟩

/-- **Standard-basis randomized initialization theorem**: compiling `initRandCodeStandard` with
`Code.program rBase` produces a flat standard Word-RAM program that, from arbitrary bounded dirty
memory carrying `(base, d, w₀, M)`:
1. halts within `initRandSteps d M + 1 = 4 * (d * 2 ^ M) + 6 * d + 29` instructions
   (`O(d * 2 ^ M)`),
2. makes at most `d` `rand` calls,
3. leaves every word outside `[base, base + sketchSpace d M)` untouched and establishes
   `Rep base d w₀ M w hM ⟨extractSeeds base d w₀ y₀.mem, []⟩ y₀` on every supported halted state
   `.halted base y₀`, and
4. induces the exact uniform distribution `PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))` on
   the stored multiply-shift row seeds. -/
theorem initRandCode_standard_spec {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {x : Data rCM} (hbdd : x.Bounded w) (hFr : x.regs rFrontier = base)
    (hD : x.regs rKey = d) (hW0 : x.regs rVal = w₀) (hMreg : x.regs rAns = M) :
    let prog := initRandCodeStandard.program rBase
    let T := initRandSteps d M + 1
    RandHaltsWithin w prog ⟨0, x⟩ T ∧
    RandCallsBounded w prog ⟨0, x⟩ T d ∧
    (∀ cfg ∈ (runRand w prog T (.running ⟨0, x⟩)).support,
      ∃ y₀, cfg = .halted base y₀ ∧
        Rep base d w₀ M w hM ⟨extractSeeds base d w₀ y₀.mem, []⟩ y₀ ∧
        ∀ a ∉ (Block.mk base (sketchSpace d M)).footprint, y₀.mem a = x.mem a) ∧
    (((runRand w prog T (.running ⟨0, x⟩)).eval).map (cfgSeeds base d w₀) =
      PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))) := by
  obtain ⟨m, hm, hq, hsup, hdist⟩ := initRandCode_execRand hw₀ hM hw hfit hbdd hFr hD hW0 hMreg
  have hm_std : ExecRand w initRandCodeStandard x m := hm.mapSimulates .exactStandard
  have hrun : runRand w (initRandCodeStandard.program rBase) (initRandSteps d M + 1)
      (.running ⟨0, x⟩) = (fun z => RandCfg.halted (z.1.regs rBase) z.1) <$> m :=
    hm_std.runRand_program rBase fun z hz => by rw [(hsup z hz).1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [RandHaltsWithin, hrun]
    intro cfg hcfg
    supp_cases hcfg with ⟨z, hz, rfl⟩
    exact ⟨z.1.regs rBase, z.1, rfl⟩
  · rw [RandCallsBounded, hrun]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hq
  · rw [hrun]
    intro cfg hcfg
    supp_cases hcfg with ⟨z, hz, rfl⟩
    obtain ⟨_, hrep, hout⟩ := hsup z hz
    exact ⟨z.1, by rw [hrep.base_eq], hrep, hout⟩
  · rw [hrun, ProbComp.eval_map, PMF.map_comp]
    simpa only [Function.comp_def, cfgSeeds] using hdist

/-! ## Fixed stream-and-query client and end-to-end Word-RAM accuracy theorem -/

/-- Client performing all weighted insertions in `s` followed by a single point query for `q`. -/
def streamQueryClient {w d w₀ M : ℕ} {hM : M ≤ w₀} [NeZero d] :
    List (Fin (2 ^ w₀) × ℕ) → Fin (2 ^ w₀) → (spec w d w₀ M hM).Client ℕ
  | [], q => (spec w d w₀ M hM).call (.query q.val)
  | (x, c) :: rest, q =>
    .liftBind (.update x.val c) fun _ => streamQueryClient rest q

private theorem streamQueryClient_run {w d w₀ M : ℕ} {hM : M ≤ w₀} [NeZero d]
    (s : List (Fin (2 ^ w₀) × ℕ)) (q : Fin (2 ^ w₀)) :
    ∀ (st : SketchState d w₀ M), Fits w (CountMin.mass (st.stream ++ s)) →
      (spec w d w₀ M hM).ValidHistory st
        ((spec w d w₀ M hM).clientHistory st (streamQueryClient s q)) ∧
      (spec w d w₀ M hM).clientResult st (streamQueryClient s q) =
        CountMin.estimate (rowHashBank hM st.seeds)
          (CountMin.run (rowHashBank hM st.seeds) (st.stream ++ s)) q ∧
      (spec w d w₀ M hM).clientState st (streamQueryClient s q) = ⟨st.seeds, st.stream ++ s⟩ ∧
      (spec w d w₀ M hM).totalCost (fun _ o => opCharge d o + 2) st
        ((spec w d w₀ M hM).clientHistory st (streamQueryClient s q)) =
        s.length * (17 * d + 21) + (20 * d + 21) := by
  induction s with
  | nil =>
    intro st _
    simp [streamQueryClient, StateTransitionSpec.call, StateTransitionSpec.clientHistory,
      StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.ValidHistory, StateTransitionSpec.totalCost, stepFn, opCharge, q.isLt]
  | cons e rest ih =>
    rcases e with ⟨x, c⟩
    intro st hmass
    have hmass_step : Fits w (CountMin.mass st.stream + c) := hmass.of_le (by
      simp [CountMin.mass_append, CountMin.mass_cons])
    have hmass_next : Fits w (CountMin.mass ((st.stream ++ [(x, c)]) ++ rest)) := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hmass
    obtain ⟨hv_r, hres_r, hst_r, hcost_r⟩ := ih ⟨st.seeds, st.stream ++ [(x, c)]⟩ hmass_next
    have hstep_eq : (spec w d w₀ M hM).stepFn st (.update x.val c) =
        (⟨st.seeds, st.stream ++ [(x, c)]⟩, PUnit.unit) := by
      simp [stepFn, x.isLt]
    simp only [streamQueryClient, StateTransitionSpec.clientHistory,
      StateTransitionSpec.clientResult, StateTransitionSpec.clientState,
      StateTransitionSpec.runClient_liftBind, hstep_eq, StateTransitionSpec.ValidHistory,
      StateTransitionSpec.totalCost, opCharge,
      List.length_cons, Nat.add_mul, Nat.one_mul] at hv_r hres_r hst_r hcost_r ⊢
    refine ⟨⟨⟨x.isLt, hmass_step⟩, hv_r⟩, ?_, ?_, by omega⟩
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hres_r
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst_r

/-- Exact query answer returned by the standard-basis Word-RAM sketch for fixed stream `s` and
query `q` starting from a halted initialization configuration. -/
def sketchAnswer (base d w₀ M : ℕ) (hM : M ≤ w₀) [NeZero d]
    (s : List (Fin (2 ^ w₀) × ℕ)) (q : Fin (2 ^ w₀)) (cfg : RandCfg rCM) : ℕ :=
  CountMin.estimate (rowHashBank hM (cfgSeeds base d w₀ cfg))
    (CountMin.run (rowHashBank hM (cfgSeeds base d w₀ cfg)) s) q

/-- **End-to-end Randomized Standard Word-RAM Count-Min Accuracy Theorem**
([CormodeMuthukrishnan2005], Section 4.1, Theorem 1;
[DietzfelbingerHagerupKatajainenPenttonen1997], Lemma 2.4):

From arbitrary bounded (possibly dirty) initial memory carrying `(base, d, w₀, M)`:
1. Flat standard-basis `runRand` on `initRandCodeStandard.program rBase` halts within
   `4 * (d * 2 ^ M) + 6 * d + 29` instructions (`O(d * 2 ^ M)`) using at most `d` `rand` calls.
2. On every supported halted configuration `cfg = .halted base y₀`, external memory outside
   `[base, base + sketchSpace d M)` is untouched, and executing `streamQueryClient s q` on the
   standalone standard-basis Word-RAM `DynamicProgram` from `y₀` returns
   `sketchAnswer base d w₀ M hM s q cfg`, reaches a valid final `Rep` state for stream `s`,
   never underestimates `CountMin.frequency s q`, and executes in at most
   `s.length * (17 * d + 21) + (20 * d + 21)` instructions (`O(d)` per operation).
3. For any fixed stream `s`, fixed query `q`, and `0 < ε` with `4 ≤ (2 ^ M : ℝ) * ε`, the induced
   Word-RAM answer distribution `μ` satisfies zero underestimation on its entire support and
   `Pr[answer > frequency s q + ε * mass s] ≤ 2⁻ᵈ`. -/
theorem initRand_wordRAM_accuracy {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {x : Data rCM} (hbdd : x.Bounded w) (hFr : x.regs rFrontier = base)
    (hD : x.regs rKey = d) (hW0 : x.regs rVal = w₀) (hMreg : x.regs rAns = M)
    (s : List (Fin (2 ^ w₀) × ℕ)) (hmass : Fits w (CountMin.mass s)) (q : Fin (2 ^ w₀))
    {ε : ℝ} (hε : 0 < ε) (hbucket : 4 ≤ (2 ^ M : ℝ) * ε) :
    let prog := initRandCodeStandard.program rBase
    let T := initRandSteps d M + 1
    let initRun := runRand w prog T (.running ⟨0, x⟩)
    let dynProg := (implStandard hw₀ hM hw hfit).toDynamicProgram (recoding hw₀ hM hw hfit)
    let answerDist : PMF ℕ := initRun.eval.map (sketchAnswer base d w₀ M hM s q)
    RandHaltsWithin w prog ⟨0, x⟩ T ∧
    RandCallsBounded w prog ⟨0, x⟩ T d ∧
    (∀ cfg ∈ initRun.support,
      ∃ y₀ y₁ traces,
        cfg = .halted base y₀ ∧
        (∀ a ∉ (Block.mk base (sketchSpace d M)).footprint, y₀.mem a = x.mem a) ∧
        DataStructure.Executes (dynProg.ExecOp w) (streamQueryClient s q) y₀
          (sketchAnswer base d w₀ M hM s q cfg) y₁ traces ∧
        Rep base d w₀ M w hM ⟨extractSeeds base d w₀ y₀.mem, s⟩ y₁ ∧
        DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
          s.length * (17 * d + 21) + (20 * d + 21) ∧
        CountMin.frequency s q ≤ sketchAnswer base d w₀ M hM s q cfg) ∧
    (∀ a ∈ answerDist.support, CountMin.frequency s q ≤ a) ∧
    (answerDist.toOuterMeasure
      {a : ℕ | (CountMin.frequency s q : ℝ) + ε * CountMin.mass s < (a : ℝ)}).toReal ≤
        (2 ^ d : ℝ)⁻¹ := by
  obtain ⟨hHalt, hCalls, hSupp, hDist⟩ :=
    initRandCode_standard_spec hw₀ hM hw hfit hbdd hFr hD hW0 hMreg
  refine ⟨hHalt, hCalls, ?_, ?_, ?_⟩
  · intro cfg hcfg
    obtain ⟨y₀, rfl, hrep₀, hout⟩ := hSupp cfg hcfg
    obtain ⟨hv, hres, hst, hcost⟩ :=
      streamQueryClient_run (w := w) (hM := hM) s q ⟨extractSeeds base d w₀ y₀.mem, []⟩ hmass
    obtain ⟨y₁, traces, hexec, hrep₁, htot⟩ :=
      (implStandard hw₀ hM hw hfit).run_client_bound (recoding hw₀ hM hw hfit)
        (fun _ _ _ _ => trivial) (fun _ => rfl) (streamQueryClient s q) hrep₀ hv
    rw [hres] at hexec
    rw [hst] at hrep₁
    refine ⟨y₀, y₁, traces, rfl, hout, hexec, hrep₁, by rw [← hcost]; exact htot,
      CountMin.frequency_le_estimate_run _ s q⟩
  · intro a ha
    rw [PMF.mem_support_map_iff] at ha
    rcases ha with ⟨cfg, _, rfl⟩
    exact CountMin.frequency_le_estimate_run _ s q
  · classical
    have hlaw : ((runRand w (initRandCodeStandard.program rBase) (initRandSteps d M + 1)
        (.running ⟨0, x⟩)).eval).map (sketchAnswer base d w₀ M hM s q) =
        (PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))).map (fun seeds =>
          CountMin.estimate (fun r => rowHash w₀ M hM (seeds r))
            (CountMin.run (fun r => rowHash w₀ M hM (seeds r)) s) q) := by
      rw [← hDist, PMF.map_comp]
      rfl
    rw [hlaw, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hne : (2 / (2 ^ M : ℝ≥0∞)) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by positivity)
    have hpos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
    have hμ_le : 2 * (2 / (2 ^ M : ℝ≥0∞)).toReal ≤ ε := by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        mul_div_assoc', div_le_iff₀ hpos]
      linarith
    have hbound := CountMin.dens_estimate_error_le_inv_two_pow_of_universal (d := d)
      (rowHash w₀ M hM) (isUniversalHash_rowHash hw₀ hM) hne s q hε hμ_le
    simpa only [Finset.nnratCast_dens, Set.mem_preimage, Set.mem_ofPred_eq] using hbound

end Cslib.DataStructure.CountMin.WordRAM
