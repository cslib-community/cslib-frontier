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
(possibly dirty) initial memory by composing `subroutineCode.initClear` with a randomized
multiply-shift seed sampler `sampleSeedsCode`, lifts it to `Cslib.WordRAM.Basis.standard`, and
combines it with the deterministic `O(d)`-per-operation `implStandard` implementation to prove the
end-to-end Count-Min accuracy theorem ([CormodeMuthukrishnan2005], Section 4.1, Theorem 1) directly
on the standard Word-RAM machine model with Dietzfelbinger multiply-shift hashing
([DietzfelbingerHagerupKatajainenPenttonen1997], Lemma 2.4).

## Architecture

* `initRandCode := .seq subroutineCode.initClear sampleSeedsCode`
  (`≤ initRandSteps d M = 4 * sketchSpace d M + 6 * d + 32 = 4 * (d * 2 ^ M) + 10 * d + 44`
  instructions, `d` `rand` calls):
  1. `subroutineCode.initClear` (`≤ 4 * sketchSpace d M + 20` instructions): allocates
     `[base, base + sketchSpace d M)`, zeroes the entire block via `SubroutineCode.zeroFillCode`
     regardless of prior dirty memory, and writes the 3-word header `[d, w₀, M]` at `base + 0..2`.
  2. `sampleSeedsCode` (`6 * d + 12` instructions, `d` `rand` calls): reads `(d, w₀)` from the
     header at `rBase` and draws `d` independent uniform multiply-shift seeds in
     `Fin (2 ^ (w₀ - 1))` into `base + 3 .. base + 2 + d`, leaving header, zeroed counters, and
     all memory outside `[base, base + sketchSpace d M)` untouched.
* Lifting to `Basis.standard` via `Code.mapSimulates .exactStandard` (`initRandCodeStandard`) and
  compiling with `Code.program rBase` gives flat `runRand` halting within
  `initRandSteps d M + 1 = 4 * sketchSpace d M + 6 * d + 33` instructions (`O(d * 2 ^ M)`) with at
  most `d` `rand` calls, establishing `Rep` on every supported halted state and inducing the exact
  uniform seed distribution `PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))`.
* For any fixed insertion stream `s` (with `Fits w (CountMin.mass s)`) and fixed queried key `q`,
  running `streamQueryClient s q` on the standard-basis `DynamicProgram` executes from every
  supported halted state in at most `s.length * (17 * d + 21) + (20 * d + 21)` instructions,
  never underestimates `CountMin.frequency s q`, and under `0 < ε` and `4 ≤ (2 ^ M : ℝ) * ε`
  exceeds `frequency s q + ε * mass s` with probability at most `2⁻ᵈ`.

## Deviations from [CormodeMuthukrishnan2005], Section 4.1, Theorem 1

Cormode–Muthukrishnan Section 4.1 Theorem 1 uses 2-universal hashing with width `⌈e / ε⌉`, depth
`⌈ln(1 / δ)⌉`, and failure bound `e⁻ᵈ ≤ δ` on unbounded integer counters. Here we use
Dietzfelbinger `(2 / 2 ^ M)`-universal multiply-shift hashing with base-2 Markov threshold `1 / 2`,
yielding width `2 ^ M ≥ 4 / ε` and failure bound `2⁻ᵈ` (same `O(1 / ε)` width, `O(log(1 / δ))`
depth, and `O(d)` operation time), together with explicit `w`-bit Word-RAM no-overflow conditions
`2 * w₀ ≤ w`, `Fits w (base + sketchSpace d M)`, and `Fits w (CountMin.mass s)`. This theorem is
not yet registered in `CslibFrontierResults/`.

## Main definitions

* `Cslib.DataStructure.CountMin.WordRAM.sampleSeedsLoopCode`,
  `Cslib.DataStructure.CountMin.WordRAM.sampleSeedsCode`,
  `Cslib.DataStructure.CountMin.WordRAM.initRandCode`,
  `Cslib.DataStructure.CountMin.WordRAM.initRandCodeStandard`,
  `Cslib.DataStructure.CountMin.WordRAM.initRandSteps`: fixed runtime-parameterized randomized
  initialization code over `Basis.exact` / `Basis.standard` and its `O(d * 2 ^ M)` instruction
  bound.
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

/-- Read `(d, w₀)` from the 3-word header at `rBase` and draw `d` independent uniform
multiply-shift row seeds into `base + 3 .. base + 2 + d` (`6 * d + 12` instructions, `d` `rand`
calls). -/
def sampleSeedsCode : Code .exact rCM :=
  .seq (ram_exact[
    rD ← *rBase;
    rOne ← #1;
    rTmp1 ← rBase + rOne;
    rTmp2 ← *rTmp1;
    rTmp2 ← rTmp2 - rOne;
    rMask ← rOne <<< rTmp2;
    rMask ← rMask - rOne;
    rTmp1 ← #3;
    rRowPtr ← rBase + rTmp1;
    rCur ← #0 ])
    sampleSeedsLoopCode

/-- Full randomized Word-RAM Count-Min initialization program over `Basis.exact`: runs
`subroutineCode.initClear` (allocating `[base, base + sketchSpace d M)`, zeroing all words on
arbitrary dirty memory, and storing the header `[d, w₀, M]`), then samples `d` independent uniform
multiply-shift seeds via `sampleSeedsCode`. -/
def initRandCode : Code .exact rCM :=
  .seq subroutineCode.initClear sampleSeedsCode

/-- Standard-basis lift of `initRandCode` via `Basis.Simulates.exactStandard`. -/
abbrev initRandCodeStandard : Code .standard rCM :=
  initRandCode.mapSimulates .exactStandard

/-- Worst-case instruction budget of `initRandCode` (excluding the final `halt` of `Code.program`):
`4 * sketchSpace d M + 6 * d + 32` (`= 4 * (d * 2 ^ M) + 10 * d + 44`). -/
def initRandSteps (d M : ℕ) : ℕ := 4 * sketchSpace d M + 6 * d + 32

/-! ## Extracting row seeds from Word-RAM memory -/

/-- Extract the multiply-shift seed stored at `seedAddr base r` as an element of
`Fin (2 ^ (w₀ - 1))`, defaulting to `0` if out of range. -/
def extractSeed (base w₀ : ℕ) (mem : ℕ → ℕ) (r : ℕ) : Fin (2 ^ (w₀ - 1)) :=
  if h : mem (seedAddr base r) < 2 ^ (w₀ - 1) then ⟨mem (seedAddr base r), h⟩
  else ⟨0, by positivity⟩

/-- Extract all `d` multiply-shift row seeds stored at `base + 3 .. base + 2 + d`. -/
def extractSeeds (base d w₀ : ℕ) (mem : ℕ → ℕ) : Fin d → Fin (2 ^ (w₀ - 1)) :=
  fun r => extractSeed base w₀ mem r.val

/-! ## Seed-sampling execution, support invariants, and exact uniform distribution -/

private def seedBodyData (base k : ℕ) (x : Data rCM) (v : ℕ) : Data rCM :=
  ((((x.set rTmp1 v).write (seedAddr base k) v).set rRowPtr (seedAddr base (k + 1))).set
    rCur (k + 1))

private def sampleSeedsLoopComp (base w₀ : ℕ) :
    ℕ → ℕ → Data rCM → ProbComp (Data rCM × ℕ)
  | 0, _, x => pure (x, 2)
  | n + 1, k, x => do
      let v ← ProbComp.unifFin (2 ^ (w₀ - 1) - 1)
      let z₂ ← sampleSeedsLoopComp base w₀ n (k + 1) (seedBodyData base k x v.val)
      pure (z₂.1, 4 + z₂.2 + 2)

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
  have hptr_fit : Fits w (seedAddr base k + 1) :=
    hfit.of_le (by rw [seedAddr, sketchSpace_eq]; omega)
  have hcur_fit : Fits w (k + 1) := hfit.of_le (by rw [sketchSpace_eq]; omega)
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

private theorem sampleSeedsLoopCode_execRand {w base d w₀ M : ℕ}
    (hw₀ : 0 < w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M)) :
    ∀ (n k : ℕ) (x : Data rCM),
      k + n = d → x.regs rD = d → x.regs rMask = 2 ^ (w₀ - 1) - 1 → x.regs rOne = 1 →
      x.regs rRowPtr = seedAddr base k → x.regs rCur = k →
      ExecRand w sampleSeedsLoopCode x (sampleSeedsLoopComp base w₀ n k x) := by
  intro n
  induction n with
  | zero =>
    intro k x hkd hD _ _ _ hCur
    exact .loop_exit (by change ¬(x.regs rCur < x.regs rD); omega)
  | succ n ih =>
    intro k x hkd hD hMask hOne hPtr hCur
    have hbody := sampleSeedsBody_execRand hw₀ hw hfit (by omega) hMask hOne hPtr hCur
    have hl := ExecRand.loop_iter (c := .lt rCur rD)
      (ml := sampleSeedsLoopComp base w₀ n (k + 1))
      (by change x.regs rCur < x.regs rD; omega) hbody fun z hz => by
        supp_cases hz with ⟨v, rfl⟩
        exact ih (k + 1) (seedBodyData base k x v.val) (by omega)
          (by simp +decide [seedBodyData, Data.write, hD])
          (by simp +decide [seedBodyData, Data.write, hMask])
          (by simp +decide [seedBodyData, Data.write, hOne])
          (by simp +decide [seedBodyData, Data.write])
          (by simp +decide [seedBodyData, Data.write])
    simpa only [sampleSeedsLoopCode, sampleSeedsLoopComp, bind_assoc, pure_bind] using hl

private theorem sampleSeedsLoopComp_queryBounded (base w₀ : ℕ) :
    ∀ (n k : ℕ) (x : Data rCM), (sampleSeedsLoopComp base w₀ n k x).IsQueryBounded n
  | 0, _, _ => .pure _ 0
  | n + 1, k, x =>
    (OracleComp.IsCostBounded.bind_on_support (n := 1) (m := n)
      (ProbComp.isQueryBounded_unifFin _) fun v _ => by
        simpa only [Nat.add_zero] using
          (sampleSeedsLoopComp_queryBounded base w₀ n (k + 1) (seedBodyData base k x v.val)).bind
            fun _ => .pure _ 0).mono (by omega)

private theorem sampleSeedsLoopComp_support (base w₀ : ℕ) :
    ∀ (n k : ℕ) (x : Data rCM) {z : Data rCM × ℕ},
      z ∈ (sampleSeedsLoopComp base w₀ n k x).support →
      z.2 = 6 * n + 2 ∧
      z.1.regs rBase = x.regs rBase ∧
      (∀ r < n, z.1.mem (seedAddr base (k + r)) < 2 ^ (w₀ - 1)) ∧
      (∀ a, (a < seedAddr base k ∨ seedAddr base (k + n) ≤ a) → z.1.mem a = x.mem a) := by
  intro n
  induction n with
  | zero =>
    intro k x z hz
    cases OracleComp.eq_of_mem_supportWith_pure hz
    exact ⟨rfl, rfl, fun _ hr => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro k x z hz
    dsimp only [sampleSeedsLoopComp] at hz
    supp_cases hz with ⟨v, z₂, hz₂, rfl⟩
    obtain ⟨ht, hb, hlt, hout⟩ := ih (k + 1) (seedBodyData base k x v.val) hz₂
    have hvlt : v.val < 2 ^ (w₀ - 1) :=
      Nat.lt_of_lt_of_le v.isLt (Nat.sub_add_cancel Nat.one_le_two_pow).le
    have hbase_step : (seedBodyData base k x v.val).regs rBase = x.regs rBase := by
      simp +decide [seedBodyData, Data.write]
    refine ⟨by omega, hb.trans hbase_step, fun r hr => ?_, fun a ha => ?_⟩
    · cases r with
      | zero =>
        have hmem := hout (seedAddr base k) (Or.inl (by unfold seedAddr; omega))
        simpa [seedBodyData, Data.write, hmem] using hvlt
      | succ r =>
        simpa only [show k + (r + 1) = k + 1 + r by omega] using hlt r (by omega)
    · have hmem := hout a (by
        rcases ha with ha | ha
        · exact Or.inl (by unfold seedAddr at ha ⊢; omega)
        · exact Or.inr (by unfold seedAddr at ha ⊢; omega))
      have hne : a ≠ seedAddr base k := by
        rcases ha with ha | ha <;> (unfold seedAddr at ha ⊢; omega)
      simpa [seedBodyData, Data.write, Function.update_of_ne hne] using hmem

private theorem sampleSeedsLoopComp_dist (base w₀ : ℕ) :
    ∀ (n k : ℕ) (x : Data rCM),
      ((sampleSeedsLoopComp base w₀ n k x).eval).map
        (fun z (r : Fin n) => extractSeed base w₀ z.1.mem (k + r.val)) =
        PMF.uniformOfFintype (Fin n → Fin (2 ^ (w₀ - 1))) := by
  intro n
  induction n with
  | zero =>
    intro k x
    rw [sampleSeedsLoopComp, ProbComp.eval_pure, PMF.pure_map]
    ext f
    rw [Subsingleton.elim f (fun r : Fin 0 => extractSeed base w₀ x.mem (k + r.val))]
    simp [PMF.uniformOfFintype_apply]
  | succ n ih =>
    intro k x
    have hpow : 2 ^ (w₀ - 1) - 1 + 1 = 2 ^ (w₀ - 1) := Nat.sub_add_cancel Nat.one_le_two_pow
    let eFin : Fin (2 ^ (w₀ - 1) - 1 + 1) ≃ Fin (2 ^ (w₀ - 1)) := finCongr hpow
    simp only [sampleSeedsLoopComp, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_map]
    have hbind : (fun v : Fin (2 ^ (w₀ - 1) - 1 + 1) =>
        (sampleSeedsLoopComp base w₀ n (k + 1) (seedBodyData base k x v.val)).eval.bind fun z₂ =>
          PMF.pure (fun r : Fin (n + 1) => extractSeed base w₀ z₂.1.mem (k + r.val))) =
        fun v => (PMF.uniformOfFintype (Fin n → Fin (2 ^ (w₀ - 1)))).map
          (fun tail =>
            Fin.cons (α := fun _ : Fin (n + 1) => Fin (2 ^ (w₀ - 1))) (eFin v) tail) := by
      funext v
      rw [← ih (k + 1) (seedBodyData base k x v.val), PMF.map_comp, ← PMF.bind_pure_comp]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z₂ hz₂ => ?_
      have hsup := sampleSeedsLoopComp_support base w₀ n (k + 1) (seedBodyData base k x v.val)
        ((ProbComp.support_eval _).symm ▸ hz₂)
      have hhead : z₂.1.mem (seedAddr base k) = v.val := by
        simpa [seedBodyData, Data.write] using hsup.2.2.2 (seedAddr base k)
          (Or.inl (by unfold seedAddr; omega))
      congr 1; funext r; dsimp only [Function.comp_def]
      refine Fin.cases ?_ (fun j => ?_) r
      · have hvlt : v.val < 2 ^ (w₀ - 1) := Nat.lt_of_lt_of_le v.isLt hpow.le
        ext
        simp only [Fin.val_zero, Nat.add_zero, Fin.cons_zero, eFin, finCongr_apply, Fin.val_cast,
          extractSeed, hhead, hvlt, ↓reduceDIte]
      · simp only [Fin.val_succ, Fin.cons_succ]; congr 1; omega
    rw [hbind]
    refine (PMF.uniformOfFintype_bind_bijective eFin.bijective
      (k := fun b => (PMF.uniformOfFintype (Fin n → Fin (2 ^ (w₀ - 1)))).map
        (fun tail => Fin.cons (α := fun _ : Fin (n + 1) => Fin (2 ^ (w₀ - 1))) b tail))
      (fun _ => rfl)).trans ?_
    rw [PMF.uniformOfFintype_bind_map,
      ← PMF.uniformOfFintype_map_equiv
        (Fin.consEquiv (fun _ : Fin (n + 1) => Fin (2 ^ (w₀ - 1))))]
    rfl

private theorem sampleSeedsCode_execRand {w base d w₀ M : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {s : SketchState d w₀ M} {x : Data rCM} (hrep : Rep base d w₀ M w hM s x) :
    ∃ m, ExecRand w sampleSeedsCode x m ∧ m.IsQueryBounded d ∧
      (∀ z ∈ m.support,
        z.2 = 6 * d + 12 ∧
        z.1.regs rBase = base ∧
        (∀ r < d, z.1.mem (seedAddr base r) < 2 ^ (w₀ - 1)) ∧
        (∀ a, (a < seedAddr base 0 ∨ counterBase base d ≤ a) → z.1.mem a = x.mem a)) ∧
      ((m.eval).map (fun z => extractSeeds base d w₀ z.1.mem) =
        PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))) := by
  have h3 : Fits w 3 := hfit.of_le (by rw [sketchSpace_eq]; omega)
  have hd_fit : Fits w d := hfit.of_le (by rw [sketchSpace_eq]; omega)
  have hbase1_fit : Fits w (base + 1) := hfit.of_le (by rw [sketchSpace_eq]; omega)
  have hbase3_fit : Fits w (base + 3) := hfit.of_le (by rw [sketchSpace_eq]; omega)
  have hw0_fit : Fits w w₀ := by
    change w₀ < 2 ^ w
    exact Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  have h2pow_fit : Fits w (2 ^ (w₀ - 1)) := by
    change 2 ^ (w₀ - 1) < 2 ^ w
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hshift : 1 <<< (w₀ - 1) = 2 ^ (w₀ - 1) := by rw [Nat.shiftLeft_eq, one_mul]
  have h1_le_pow : 1 ≤ 2 ^ (w₀ - 1) := Nat.one_le_two_pow
  let x₁ : Data rCM :=
    (((((((((x.set rD d).set rOne 1).set rTmp1 (base + 1)).set rTmp2 w₀).set rTmp2 (w₀ - 1)).set
      rMask (2 ^ (w₀ - 1))).set rMask (2 ^ (w₀ - 1) - 1)).set rTmp1 3).set
        rRowPtr (seedAddr base 0)).set rCur 0
  have he₁ : Exec (B := .exact) w (ram_exact[
      rD ← *rBase; rOne ← #1; rTmp1 ← rBase + rOne; rTmp2 ← *rTmp1; rTmp2 ← rTmp2 - rOne;
      rMask ← rOne <<< rTmp2; rMask ← rMask - rOne; rTmp1 ← #3;
      rRowPtr ← rBase + rTmp1; rCur ← #0 ]) x x₁ 10 := by
    wram_exec [hrep.base_eq, hrep.header_d, hrep.header_w0, hshift]
    ext i : 2
    · fin_cases i <;> simp +decide [x₁, seedAddr, hrep.base_eq]
    · rfl
  have hloop := sampleSeedsLoopCode_execRand hw₀ hw hfit d 0 x₁ (Nat.zero_add d)
    (by simp +decide [x₁]) (by simp +decide [x₁]) (by simp +decide [x₁])
    (by simp +decide [x₁]) (by simp +decide [x₁])
  refine ⟨(fun z => (z.1, 10 + z.2)) <$> sampleSeedsLoopComp base w₀ d 0 x₁,
    by simpa only [sampleSeedsCode] using he₁.seqRand hloop,
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (sampleSeedsLoopComp_queryBounded base w₀ d 0 x₁),
    fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨z₀, hz₀, rfl⟩
    obtain ⟨ht, hb, hlt, hout⟩ := sampleSeedsLoopComp_support base w₀ d 0 x₁ hz₀
    have hx₁_base : x₁.regs rBase = base := by simp +decide [x₁, hrep.base_eq]
    exact ⟨by omega, hb.trans hx₁_base, fun r hr => by simpa using hlt r hr,
      fun a ha => hout a (by simpa only [Nat.zero_add, seedAddr, counterBase] using ha)⟩
  · rw [ProbComp.eval_map, PMF.map_comp]
    change PMF.map (fun (z : Data rCM × ℕ) (r : Fin d) => extractSeed base w₀ z.1.mem r.val) _ = _
    simpa only [Nat.zero_add] using sampleSeedsLoopComp_dist base w₀ d 0 x₁

/-! ## Full randomized initialization (`initRandCode`) and standard-basis lifting -/

private theorem initRandCode_execRand {w base d w₀ M : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {x : Data rCM} (hbdd : x.Bounded w) (hFr : x.regs rFrontier = base)
    (hD : x.regs rKey = d) (hW0 : x.regs rVal = w₀) (hMreg : x.regs rAns = M) :
    ∃ m, ExecRand w initRandCode x m ∧ m.IsQueryBounded d ∧
      (∀ z ∈ m.support,
        z.2 ≤ initRandSteps d M ∧
        Rep base d w₀ M w hM ⟨extractSeeds base d w₀ z.1.mem, []⟩ z.1 ∧
        (∀ a ∉ (Block.mk base (sketchSpace d M)).footprint, z.1.mem a = x.mem a)) ∧
      ((m.eval).map (fun z => extractSeeds base d w₀ z.1.mem) =
        PMF.uniformOfFintype (Fin d → Fin (2 ^ (w₀ - 1)))) := by
  have hpar (j : Fin 3) : x.regs (subroutineCode.initParams j) = ![d, w₀, M] j := by
    fin_cases j <;> simpa [subroutineCode] using ‹_›
  obtain ⟨y₀, ⟨n₀, hn₀, he₀⟩, -, hrep₀, -, hmod₀⟩ :=
    (impl hw₀ hM hw hfit).initClear_exec hbdd hFr hpar
  obtain ⟨m_s, hm_s, hq_s, hsup_s, hdist_s⟩ := sampleSeedsCode_execRand hw₀ hM hw hfit hrep₀
  have hfull : ExecRand w initRandCode x ((fun z => (z.1, n₀ + z.2)) <$> m_s) :=
    he₀.seqRand hm_s
  refine ⟨_, hfull, (OracleComp.isCostBounded_map_iff _ _ _).mpr hq_s, fun z hz => ?_, ?_⟩
  · have hbdd_z : z.1.Bounded w := hfull.bounded hbdd hz
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    obtain ⟨ht_s, hb_s, hlt_s, hout_s⟩ := hsup_s z₀ hz₀
    have hrep : Rep base d w₀ M w hM ⟨extractSeeds base d w₀ z₀.1.mem, []⟩ z₀.1 := by
      refine ⟨hbdd_z, hb_s,
        (hout_s base (Or.inl (by unfold seedAddr; omega))).trans hrep₀.header_d,
        (hout_s (base + 1) (Or.inl (by unfold seedAddr; omega))).trans hrep₀.header_w0,
        (hout_s (base + 2) (Or.inl (by unfold seedAddr; omega))).trans hrep₀.header_M,
        fun r => by simp [extractSeeds, extractSeed, hlt_s r.val r.isLt],
        fun r j => (hout_s _ (Or.inr (counterBase_le_counterAddr base d M r.val j.val))).trans
          (hrep₀.counters_mem r j),
        by simp [CountMin.mass, fits_zero]⟩
    refine ⟨?_, hrep, fun a ha => ?_⟩
    · dsimp only [initRandSteps]
      change n₀ ≤ 8 + 6 + 4 * sketchSpace d M + 6 at hn₀
      omega
    · have hmod_a : y₀.mem a = x.mem a := hmod₀ a ha
      simp only [Block.mem_footprint, Block.Owns, not_and, not_lt] at ha
      have ha' : a < seedAddr base 0 ∨ counterBase base d ≤ a := by
        by_cases hlt : a < base
        · exact Or.inl (by unfold seedAddr; omega)
        · have hge := ha (Nat.le_of_not_lt hlt)
          rw [sketchSpace_eq] at hge
          exact Or.inr (by unfold counterBase; omega)
      exact (hout_s a ha').trans hmod_a
  · rw [ProbComp.eval_map, PMF.map_comp]
    exact hdist_s

/-- Extract the row-seed bank from a halted randomized Word-RAM configuration (defaulting to the
all-zero seed bank on non-halted configurations). -/
def cfgSeeds (base d w₀ : ℕ) : RandCfg rCM → Fin d → Fin (2 ^ (w₀ - 1))
  | .halted _ y => extractSeeds base d w₀ y.mem
  | _ => fun _ => ⟨0, by positivity⟩

/-- **Standard-basis randomized initialization theorem**: compiling `initRandCodeStandard` with
`Code.program rBase` produces a flat standard Word-RAM program that, from arbitrary bounded dirty
memory carrying `(base, d, w₀, M)`:
1. halts within `initRandSteps d M + 1 = 4 * sketchSpace d M + 6 * d + 33` instructions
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
    hm_std.runRand_program rBase fun z hz => Nat.add_le_add_right (hsup z hz).1 1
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
   `initRandSteps d M + 1 = 4 * sketchSpace d M + 6 * d + 33` instructions (`O(d * 2 ^ M)`) using
   at most `d` `rand` calls.
2. On every supported halted configuration `cfg = .halted base y₀`, external memory outside
   `[base, base + sketchSpace d M)` is untouched, and executing `streamQueryClient s q` on the
   standalone standard-basis Word-RAM `DynamicProgram` from `y₀` returns
   `sketchAnswer base d w₀ M hM s q cfg`, reaches a valid final `Rep` state for stream `s`,
   never underestimates `CountMin.frequency s q`, and executes in at most
   `s.length * (17 * d + 21) + (20 * d + 21)` instructions (`O(d)` per operation).
3. For any fixed stream `s`, fixed query `q`, and `0 < ε` with `4 ≤ (2 ^ M : ℝ) * ε`, the induced
   Word-RAM answer distribution `answerDist` satisfies zero underestimation on its entire support
   and `Pr[answer > frequency s q + ε * mass s] ≤ 2⁻ᵈ`.

**Deviations from [CormodeMuthukrishnan2005] §4.1 Theorem 1:** Uses `(2 / 2 ^ M)`-universal
multiply-shift hashing and base-2 Markov threshold `1 / 2` (`2 ^ M ≥ 4 / ε`, failure `≤ 2⁻ᵈ`) in
place of 2-universal hashing (`⌈e / ε⌉`, failure `≤ e⁻ᵈ`), and requires explicit `w`-bit Word-RAM
overflow bounds (`2 * w₀ ≤ w`, `Fits w (base + sketchSpace d M)`, `Fits w (CountMin.mass s)`).
Not yet registered in `CslibFrontierResults/`. -/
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
