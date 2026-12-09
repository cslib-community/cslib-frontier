/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsCore
public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFastOVBatch
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsFullRect
import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.ChanWilliamsPrimitives
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! # Fast batch `#OV` subroutine (`fastOVProg`) for [ChanWilliams2016]
Polynomial-method batch `#OV` engine combining AGHP setup, right-hand accumulation,
rectangular matrix multiplication (`fullRectProg`), and exact block-count recovery. -/
namespace Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
open Cslib.BitString Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.Algorithms.MatrixMultiplication.Schonhage Finset
public section
private structure FastSetupA where (s1 N m pow2m modPoly S_aghp k mod2k : ℕ)
private word_enc_structure encFastSetupA : FastSetupA where
  s1 : wordWords, N : wordWords, m : wordWords, pow2m : wordWords,
  modPoly : wordWords, S_aghp : wordWords, k : wordWords, mod2k : wordWords
private instance : WordEncoding FastSetupA := ⟨8, encFastSetupA⟩
private structure FastSetupB where (kBlk dThin k0 n0 pow2L pow7L pow10Prev : ℕ)
private word_enc_structure encFastSetupB : FastSetupB where
  kBlk : wordWords, dThin : wordWords, k0 : wordWords, n0 : wordWords,
  pow2L : wordWords, pow7L : wordWords, pow10Prev : wordWords
private instance : WordEncoding FastSetupB := ⟨7, encFastSetupB⟩
private def setupAGHPProg (q : ℕ × ℕ) : Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ)) := do
  let d := Prod.fst q
  let k1 := Prod.snd q
  let lgd ← natLog2Prog (d + 1)
  let tr ← findThreePowProg (k1 + lgd + 2)
  let p3 := Prod.snd tr
  let m := 2 * p3
  let pow2m ← powProg (2, m)
  let powHalf ← powProg (2, p3)
  let k := k1 + 2 * m + 1
  let mod2k ← powProg (2, k)
  pure ((m, pow2m), (pow2m + powHalf + 1, mod2k))
private def SetupAGHPSafe (w : ℕ) (q : ℕ × ℕ) (s : Memory.State) : Prop :=
  let d := (Prod.fst q)
  let k1 := (Prod.snd q)
  let tgt := (k1 + Nat.log 2 (d + 1) + 2)
  let tr := ((Memory.spec
  0).clientResult s (findThreePowProg tgt))
  let p3 := (Prod.snd tr)
  let m := (2 * p3)
  let k :=
  (k1 + 2 * m + 1); 2 * p3 ≤ 3 * tgt ∧ Fits w 2 ∧ Fits w (d + 1) ∧ Fits w tgt ∧ Fits w (2 ^ m + 2 ^
  p3 + 1) ∧ Fits w k ∧ FindThreePowSafe w tgt s ∧ PowProgSafe w (2, m) s ∧ PowProgSafe w (2, p3) s ∧
  PowProgSafe w (2, k) s ∧ (Memory.spec 0).clientState s (findThreePowProg tgt) = s ∧ (Memory.spec
  0).clientResult s (powProg (2, m)) = 2 ^ m ∧ (Memory.spec 0).clientState s (powProg (2, m)) = s ∧
  (Memory.spec 0).clientResult s (powProg (2, p3)) = 2 ^ p3 ∧ (Memory.spec 0).clientState s (powProg
  (2, p3)) = s ∧ (Memory.spec 0).clientState s (powProg (2, k)) = s
private theorem findThreePowProg_realizes_lin :
    Realizes .exact findThreePowProg WordEncoding.encode WordEncoding.encode
      FindThreePowSafe (fun tgt _ => 2 * tgt + 10) :=
  findThreePowProg_realizes.consequence_work (fun _ _ _ _ _ _ h => h) fun _ tgt _ _ _ _ _ => by
    have := Nat.log_le_self 2 tgt
    omega
private theorem computeK0Prog_realizes_lin :
    Realizes .exact computeK0Prog WordEncoding.encode WordEncoding.encode
      ComputeK0Safe (fun k _ => 21 * k + 8) :=
  computeK0Prog_realizes.consequence_work (fun _ _ _ _ _ _ h => h) fun _ k _ _ _ _ _ => by
    have h1 : Nat.log 2 ((10 * k).choose k) ≤ 10 * k := (calc
      _ ≤ Nat.log 2 (2 ^ (10 * k)) := Nat.log_mono_right (Nat.choose_le_two_pow _ _)
      _ = 10 * k := Nat.log_pow (by decide) _)
    omega
private def chooseBlockLevelWork (N : ℕ) (_ : Memory.State) : ℕ := (Nat.log 2 N + 2) * (35 *
  (Nat.log 2 N + 2) + 28) + Nat.log 2 N + 4
private theorem chooseBlockLevelProg_realizes_op :
    Realizes .exact chooseBlockLevelProg WordEncoding.encode WordEncoding.encode
      ChooseBlockLevelSafe chooseBlockLevelWork :=
  chooseBlockLevelProg_realizes.consequence_work
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ => le_rfl)
private def setupAGHPWork (q : ℕ × ℕ) (_ : Memory.State) : ℕ := 40 * (Prod.snd q + Nat.log 2
  (Prod.fst q + 1) + 12) ^ 2
private theorem setupAGHPProg_realizes : Realizes .exact setupAGHPProg WordEncoding.encode
  WordEncoding.encode SetupAGHPSafe setupAGHPWork := by
  unfold setupAGHPProg
  realize [realizes_natLog2Prog, findThreePowProg_realizes_lin,
   powProg_realizes]
  all_goals
    rcases d with ⟨d0, k1⟩
    rcases h with ⟨hp3_hi, h2, hd1, htgt, hpoly, hk, hftp, hp2, hp3, hp4, hst2, hr3, hst3, hr4,
     hst4, hst5⟩
    dsimp only at *
    first
    | assumption
    | omega
    | fits
    | (have hlg := natLog2Prog_spec 0 (d0 + 1) s
       obtain ⟨_, _, _, hst_lg, hres_lg⟩ := framedTriple_iff_realization.mp hlg
       (repeat' (first
         | rw [hst_lg] | rw [hres_lg] | rw [hst2]
         | rw [hr3] | rw [hst3] | rw [hr4] | rw [hst4]))
       first
       | assumption
       | omega
       | fits
       | (unfold setupAGHPWork; dsimp only; nlinarith only [hp3_hi]))
private def setupRect1Prog (kBlk : ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let dThin ← powProg (4, kBlk)
  let k0 ← computeK0Prog kBlk
  let n0 ← powProg (3, 9 * kBlk)
  pure (dThin, (k0, n0))
private def SetupRect1Safe (w : ℕ) (kBlk : ℕ) (s : Memory.State) : Prop := Fits w 9 ∧ Fits w (9 *
  kBlk) ∧ PowProgSafe w (4, kBlk) s ∧ ComputeK0Safe w kBlk s ∧ PowProgSafe w (3, 9 * kBlk) s ∧
  (Memory.spec 0).clientState s (powProg (4, kBlk)) = s ∧ (Memory.spec 0).clientState s
  (computeK0Prog kBlk) = s
private def setupRect1Work (kBlk : ℕ) (_ : Memory.State) : ℕ := 40 * kBlk + 24
private theorem setupRect1Prog_realizes : Realizes .exact setupRect1Prog WordEncoding.encode
  WordEncoding.encode SetupRect1Safe setupRect1Work := by
  unfold setupRect1Prog
  realize [powProg_realizes, computeK0Prog_realizes_lin]
  all_goals
    rcases h with ⟨h9, h9k, hp5, hck0, hp6, hst7, hst8⟩
    dsimp only at *
    first
    | assumption
    | fits
    | ((repeat' (first | rw [hst7] | rw [hst8]))
       first
       | assumption
       | (unfold setupRect1Work; omega))
private def setupRect2Prog (L : ℕ) : Memory.Prog ((ℕ × ℕ) × ℕ) := do
  let pow2L ← powProg (2, L)
  let pow7L ← powProg (7, L)
  let pow10Prev ← powProg (10, L - 1)
  pure ((pow2L, pow7L), pow10Prev)
private def SetupRect2Safe (w : ℕ) (L : ℕ) (s : Memory.State) : Prop := 1 ≤ L ∧ Fits w 10 ∧ Fits w L
  ∧ PowProgSafe w (2, L) s ∧ PowProgSafe w (7, L) s ∧ PowProgSafe w (10, L - 1) s ∧ (Memory.spec
  0).clientState s (powProg (2, L)) = s ∧ (Memory.spec 0).clientState s (powProg (7, L)) = s
private theorem setupRect2Prog_realizes : Realizes .exact setupRect2Prog WordEncoding.encode
  WordEncoding.encode SetupRect2Safe (fun L _ => 12 * L + 20) := by
  unfold setupRect2Prog; realize [powProg_realizes]; all_goals
    rcases h with ⟨hL1, h10, hL_fit, hp7, hp8, hp9, hst9, hst10⟩
    dsimp only at *
    first
    | assumption | fits | omega | (rw [hst9]; exact hp8) | (rw [hst9]; rw [hst10]; exact hp9)
/-- Arguments to `fastOVProg` for subquadratic batch `#OV` evaluation. -/
structure FastOVArgs where
  /-- Base address of `n × d` left binary vectors. -/
  leftBase : ℕ
  /-- Base address of `n × d` right binary vectors. -/
  rightBase : ℕ
  /-- Output header address receiving `n` followed by per-query counts. -/
  outHeader : ℕ
  /-- Number of vectors on each side. -/
  n : ℕ
  /-- Vector dimension. -/
  d : ℕ
  /-- Log block size `k1` (`s1 = 2 ^ k1`). -/
  k1 : ℕ
  /-- Scratch workspace base address. -/
  workBase : ℕ
/-- Word-level encoding of `FastOVArgs`. -/
word_enc_structure encFastOVArgs : FastOVArgs where
  leftBase : wordWords, rightBase : wordWords, outHeader : wordWords,
  n : wordWords, d : wordWords, k1 : wordWords, workBase : wordWords
instance : WordEncoding FastOVArgs := ⟨7, encFastOVArgs⟩
private def fastOVBodyProg (q : (FastOVArgs × FastSetupA) × FastSetupB) : Memory.Prog Unit := do
  let f := (Prod.fst (Prod.fst q))
  let a := (Prod.snd (Prod.fst q))
  let b := (Prod.snd q)
  let
    muBase := (f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1))
  let mvScratch :=
    (muBase + b.dThin)
  let matLBase := (mvScratch + b.dThin + b.dThin + (a.k + 1) + (a.k + 1))
  let
    matRBase := (matLBase + a.N * b.dThin)
  let rectScratch := (matRBase + b.dThin * a.N)
  let
    prodBase := (rectScratch + 5 * (10 * b.pow10Prev))
  let mMon ← (buildMuCoeffProg ⟨a.m, f.d, a.k,
    a.pow2m, a.modPoly, a.mod2k, b.dThin, f.workBase⟩)
  zeroFillProg (matRBase, b.dThin * a.N)
  let
    _ ← (iterate accumRightStep ⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon, b.dThin, muBase,
    mvScratch⟩ f.n 0)
  Memory.write f.outHeader f.n
  let _ ← (iterate batchStep (⟨f.leftBase,
    f.outHeader, f.n, f.d, a.k, a.s1, a.mod2k, a.S_aghp, mMon, mvScratch⟩, ⟨a.N, b.kBlk, b.dThin,
    b.k0, b.n0, b.pow2L, b.pow7L, b.pow10Prev, matLBase, matRBase, rectScratch, prodBase⟩) a.s1 0)
  pure ()
private def FastOVBodySafe (w : ℕ) (q : (FastOVArgs × FastSetupA) × FastSetupB) (s : Memory.State) :
  Prop := let f := (Prod.fst (Prod.fst q))
  let a := (Prod.snd (Prod.fst q))
  let b := (Prod.snd q)
  let muBase := (f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1))
  let mvScratch :=
  (muBase + b.dThin); let matLBase := (mvScratch + b.dThin + b.dThin + (a.k + 1) + (a.k + 1)); let
  matRBase := (matLBase + a.N * b.dThin)
  let rectScratch := (matRBase + b.dThin * a.N)
  let
  prodBase := (rectScratch + 5 * (10 * b.pow10Prev))
  let bmu : BuildMuArgs := (⟨a.m, f.d, a.k,
  a.pow2m, a.modPoly, a.mod2k, b.dThin, f.workBase⟩)
  let mMon := ((Memory.spec 0).clientResult s
  (buildMuCoeffProg bmu)); let s1 := ((Memory.spec 0).clientState s (buildMuCoeffProg bmu)); let s2
  := ((Memory.spec 0).clientState s1 (zeroFillProg (matRBase, b.dThin * a.N)))
  let ar :
  AccumRightArgs := (⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon, b.dThin, muBase, mvScratch⟩)
  let s3 := ((Memory.spec 0).clientState s2 (iterate accumRightStep ar f.n 0))
  let s4 :
  Memory.State := (⟨Function.update s3.mem f.outHeader f.n, s3.frontier⟩)
  let bm : BatchMeta :=
  (⟨f.leftBase, f.outHeader, f.n, f.d, a.k, a.s1, a.mod2k, a.S_aghp, mMon, mvScratch⟩); let fr :
  FullRectArgs := (⟨a.N, b.kBlk, b.dThin, b.k0, b.n0, b.pow2L, b.pow7L, b.pow10Prev, matLBase,
  matRBase, rectScratch, prodBase⟩)
  Fits w 10 ∧ Fits w prodBase ∧ Fits w mMon ∧ BuildMuSafe w bmu s
  ∧ ZeroFillSafe w (matRBase, b.dThin * a.N) s1 ∧ iterationSafe accumRightStep AccumRightStepSafe w
  ar f.n 0 s2 ∧ iterationSafe batchStep BatchStepSafe w (bm, fr) a.s1 0 s4
private def fastOVBodyWork (q : (FastOVArgs × FastSetupA) × FastSetupB) (s : Memory.State) : ℕ :=
  let f := (Prod.fst (Prod.fst q))
  let a := (Prod.snd (Prod.fst q))
  let b := (Prod.snd q)
  let bmu
  : BuildMuArgs := (⟨a.m, f.d, a.k, a.pow2m, a.modPoly, a.mod2k, b.dThin, f.workBase⟩)
  let mMon :=
  ((Memory.spec 0).clientResult s (buildMuCoeffProg bmu)); (a.pow2m * a.pow2m + 1) * (f.d * (2 * a.m
  + a.k + 8) + 6) + (a.k + 1) * (a.k + 10) + f.n * (f.d * (a.k + 2) + mMon + 5) + a.s1 * (a.N * (f.d
  * (a.k + 2) + 5) + (10 * b.kBlk + 2) * (b.pow2L + 2 * b.pow7L + 2 * 10 ^ (10 * b.kBlk) + a.N * a.N
  + 6) + a.N * (a.N + 3) + 8) + 64
private theorem fastOVBodyProg_realizes : Realizes .exact fastOVBodyProg WordEncoding.encode
  WordEncoding.encode FastOVBodySafe fastOVBodyWork := by
  unfold fastOVBodyProg
  realize [buildMuCoeffProg_realizes, zeroFillProg_realizes,
   accumRightStep_realizes, batchStep_realizes]
  all_goals
    rcases d with ⟨⟨f, a⟩, b⟩
    rcases h with ⟨h10, hprod, hmMon, hbmu, hzf, har, hbat⟩
    dsimp only
     at *
    first
    | assumption
    | fits
    | (unfold fastOVBodyWork fullRectWork
       rw [iterationWork_fst (f := fun x : AccumRightArgs => x.d * (x.k + 2) + x.M + 4),
         iterationWork_fst (f := fun x : BatchMeta × FullRectArgs =>
           x.2.N * (x.1.d * (x.1.k + 2) + 5) +
             (10 * x.2.k + 2) * (x.2.pow2L + 2 * x.2.pow7L + 2 * 10 ^ (10 * x.2.k) +
               x.2.N * x.2.N + 6) +
             x.2.N * (x.2.N + 3) + 6)]
       nlinarith only [Nat.zero_le a.s1, Nat.zero_le f.n])
    | exact iterationSafe_imp har (fun _ => rfl) (fun _ _ hs =>
        ⟨hprod.of_le (by omega), hprod.of_le (by omega), hs⟩)
    | exact iterationSafe_imp hbat (fun _ => rfl) (fun _ _ hs =>
        ⟨hprod.of_le (by omega), hprod.of_le (by omega), hprod.of_le (by omega),
          hprod.of_le (by omega), ⟨hprod.of_le (by omega), hprod.of_le (by omega)⟩, hs⟩)
private def fastOVProgImpl (f : FastOVArgs) : Memory.Prog Unit := do
  let s1 ← powProg (2, f.k1)
  let N := (f.n + s1 - 1) / s1
  let ag ← setupAGHPProg (f.d, f.k1)
  let agL := Prod.fst ag
  let agR := Prod.snd ag
  let m := Prod.fst agL
  let pow2m := Prod.snd agL
  let modPoly := Prod.fst agR
  let mod2k := Prod.snd agR
  let kBlk ← chooseBlockLevelProg N
  let r1 ← setupRect1Prog kBlk
  let r1R := Prod.snd r1
  let r2 ← setupRect2Prog (10 * kBlk)
  let r2L := Prod.fst r2
  fastOVBodyProg ((f, ⟨s1, N, m, pow2m, modPoly, pow2m * pow2m, f.k1 + 2 * m + 1, mod2k⟩),
    ⟨kBlk, Prod.fst r1, Prod.fst r1R, Prod.snd r1R, Prod.fst r2L, Prod.snd r2L, Prod.snd r2⟩)
/-- Fast polynomial-method `#OV` program via AGHP + Pascal monomials + `fullRectProg`. -/
def fastOVProg (f : FastOVArgs) : Memory.Prog Unit := fastOVProgImpl f
private def FastOVSafeImpl (w : ℕ) (f : FastOVArgs) (s : Memory.State) : Prop :=
  let s1 := 2 ^ f.k1
  let N := (f.n + s1 - 1) / s1
  let ag := (Memory.spec 0).clientResult s (setupAGHPProg (f.d, f.k1))
  let agL := Prod.fst ag
  let agR := Prod.snd ag
  let m := Prod.fst agL
  let pow2m := Prod.snd agL
  let kBlk := (Memory.spec 0).clientResult s (chooseBlockLevelProg N)
  let r1 := (Memory.spec 0).clientResult s (setupRect1Prog kBlk)
  let r1R := Prod.snd r1
  let r2 := (Memory.spec 0).clientResult s (setupRect2Prog (10 * kBlk))
  let r2L := Prod.fst r2
  let a : FastSetupA :=
    ⟨s1, N, m, pow2m, Prod.fst agR, pow2m * pow2m, f.k1 + 2 * m + 1, Prod.snd agR⟩
  let b : FastSetupB :=
    ⟨kBlk, Prod.fst r1, Prod.fst r1R, Prod.snd r1R, Prod.fst r2L, Prod.snd r2L, Prod.snd r2⟩
  1 ≤ f.n ∧ N ≤ 2 * f.n ∧ pow2m = 2 ^ m ∧ 10 * kBlk ≤ 10 + Nat.log 2 N ∧ Fits w 10 ∧
  Fits w (f.n + s1) ∧ Fits w (2 ^ m * 2 ^ m) ∧ Fits w (f.k1 + 2 * m + 1) ∧ Fits w (10 * kBlk) ∧
  PowProgSafe w (2, f.k1) s ∧ SetupAGHPSafe w (f.d, f.k1) s ∧ ChooseBlockLevelSafe w N s ∧
  SetupRect1Safe w kBlk s ∧ SetupRect2Safe w (10 * kBlk) s ∧
  (Memory.spec 0).clientResult s (powProg (2, f.k1)) = s1 ∧
  (Memory.spec 0).clientState s (powProg (2, f.k1)) = s ∧
  (Memory.spec 0).clientState s (setupAGHPProg (f.d, f.k1)) = s ∧
  (Memory.spec 0).clientState s (chooseBlockLevelProg N) = s ∧
  (Memory.spec 0).clientState s (setupRect1Prog kBlk) = s ∧
  (Memory.spec 0).clientState s (setupRect2Prog (10 * kBlk)) = s ∧
  FastOVBodySafe w ((f, a), b) s
/-- Realization safety predicate for `fastOVProg`. -/
def FastOVSafe (w : ℕ) (f : FastOVArgs) (s : Memory.State) : Prop := FastOVSafeImpl w f s
private def fastOVWorkImpl (f : FastOVArgs) (s : Memory.State) : ℕ :=
  let s1 := 2 ^ f.k1
  let N := (f.n + s1 - 1) / s1
  let ag := (Memory.spec 0).clientResult s (setupAGHPProg (f.d, f.k1))
  let agL := Prod.fst ag
  let agR := Prod.snd ag
  let m := Prod.fst agL
  let pow2m := Prod.snd agL
  let kBlk := (Memory.spec 0).clientResult s (chooseBlockLevelProg N)
  let r1 := (Memory.spec 0).clientResult s (setupRect1Prog kBlk)
  let r1R := Prod.snd r1
  let r2 := (Memory.spec 0).clientResult s (setupRect2Prog (10 * kBlk))
  let r2L := Prod.fst r2
  let a : FastSetupA :=
    ⟨s1, N, m, pow2m, Prod.fst agR, pow2m * pow2m, f.k1 + 2 * m + 1, Prod.snd agR⟩
  let b : FastSetupB :=
    ⟨kBlk, Prod.fst r1, Prod.fst r1R, Prod.snd r1R, Prod.fst r2L, Prod.snd r2L, Prod.snd r2⟩
  2 * f.k1 + 300 * (Nat.log 2 f.n + f.k1 + Nat.log 2 (f.d + 1) + 16) ^ 2 +
    2 * fastOVBodyWork ((f, a), b) s + 64
/-- Local register-work bound for `fastOVProg`. -/
def fastOVWork (f : FastOVArgs) (s : Memory.State) : ℕ := fastOVWorkImpl f s
/-- Uniform `Realizes .exact` certificate for `fastOVProg`. -/
theorem fastOVProg_realizes : Realizes .exact fastOVProg WordEncoding.encode
  WordEncoding.encode FastOVSafe fastOVWork := by
  unfold fastOVProg fastOVProgImpl FastOVSafe FastOVSafeImpl fastOVWork fastOVWorkImpl
  realize [powProg_realizes, setupAGHPProg_realizes,
   chooseBlockLevelProg_realizes_op, setupRect1Prog_realizes, setupRect2Prog_realizes,
   fastOVBodyProg_realizes]
  all_goals
    rcases h with ⟨hn_pos, hN_le, hp2m_eq, h10kB, h10, hns1, hS_fit, hk_fit, hL_fit, hp1, hag,
     hcbl_s, hr1_s, hr2_s, hr_p1, hst_p1, hst_ag, hst_cbl, hst_r1, hst_r2, hbody⟩
    have hs1_pos : 0
     < 2 ^ d.k1 := Nat.two_pow_pos d.k1
    first
    | assumption
    | fits
    | omega
    | ((repeat' (first
         | rw [hr_p1] | rw [hst_p1] | rw [hst_ag]
         | rw [hst_cbl] | rw [hst_r1] | rw [hst_r2]))
       first
       | assumption
       | (rw [hp2m_eq]; exact hS_fit)
       | omega
       | (unfold setupAGHPWork chooseBlockLevelWork setupRect1Work; dsimp only
          have hlogN : Nat.log 2 ((d.n + 2 ^ d.k1 - 1) / 2 ^ d.k1) ≤ Nat.log 2 d.n + 1 := by
            calc _ ≤ Nat.log 2 (2 * d.n) := Nat.log_mono_right hN_le
              _ = Nat.log 2 d.n + 1 := by rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
          generalize (Memory.spec 0).clientResult s (chooseBlockLevelProg ((d.n + 2 ^ d.k1 - 1) / 2
           ^ d.k1)) = kB at h10kB ⊢
          generalize Nat.log 2 ((d.n + 2 ^ d.k1 - 1) / 2 ^ d.k1) = lgN
           at hlogN h10kB ⊢
          generalize Nat.log 2 d.n = lgn at hlogN ⊢
          generalize Nat.log 2 (d.d +
           1) = lgd at ⊢
          generalize fastOVBodyWork _ s = bw
          have h0_bw := Nat.zero_le bw
          have
           h0_k1 := Nat.zero_le d.k1
          have h0_lgd := Nat.zero_le lgd
          have h0_kB := Nat.zero_le kB
          have h0_lgn := Nat.zero_le lgn
          nlinarith only [hlogN, h10kB, h0_bw, h0_k1, h0_lgd, h0_kB, h0_lgn]))
private theorem setupAGHPProg_spec {w : ℕ} (d k1 : ℕ) (s : Memory.State)
    (hfit : Fits w (2 ^ (k1 + 6 * (k1 + Nat.log 2 (d + 1) + 2) + 4) + d + 128)) :
    let ag := (Memory.spec 0).clientResult s (setupAGHPProg (d, k1))
    let m := Prod.fst (Prod.fst ag)
    let pow2m := Prod.snd (Prod.fst ag)
    pow2m = 2 ^ m ∧ Fits w (2 ^ m * 2 ^ m) ∧ Fits w (k1 + 2 * m + 1) ∧
    SetupAGHPSafe w (d, k1) s ∧
    Memory.FramedTriple w s (setupAGHPProg (d, k1)) 0 ∅ (fun r t => r = ag ∧ t = s) ∧
    (∃ tParam : ℕ, k1 + Nat.log 2 (d + 1) + 2 ≤ 2 * 3 ^ tParam ∧
      2 * 3 ^ tParam ≤ 3 * (k1 + Nat.log 2 (d + 1) + 2) ∧ m = 2 * 3 ^ tParam ∧
      Prod.fst (Prod.snd ag) = 2 ^ m + 2 ^ (m / 2) + 1 ∧
      Prod.snd (Prod.snd ag) = 2 ^ (k1 + 2 * m + 1)) := by
  intro ag m pow2m
  set tgt := k1 + Nat.log 2 (d + 1) + 2
  set Kexp := k1 + 6 * tgt + 4
  have hpowK_ge : 9 * tgt ≤ 2 ^ Kexp := by
    have h1 : tgt < 2 ^ tgt := Nat.lt_two_pow_self
    have h2 : 16 * 2 ^ tgt = 2 ^ (tgt + 4) := by rw [pow_add]; ring
    have h3 : 2 ^ (tgt + 4) ≤ 2 ^ Kexp :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [Kexp, tgt]; omega)
    omega
  have hlg_tr :=
    (natLog2Prog_spec w (d + 1) s).mono le_rfl fun r t ⟨ht, hr⟩ => And.intro hr ht
  obtain ⟨hftp_s, hftp_tr⟩ :=
    findThreePowProg_spec (target := tgt) (by dsimp only [tgt]; omega) s (hfit.of_le (by omega))
  obtain ⟨hv_f, hmc_f, hmod_f, hst_ftp, hr_p3, hr_lo, hr_hi⟩ :=
    framedTriple_iff_realization.mp hftp_tr
  set tr := (Memory.spec 0).clientResult s (findThreePowProg tgt)
  set tParam := tr.1
  set p3 := tr.2
  set m0 := 2 * p3
  set k := k1 + 2 * m0 + 1
  have hm_le : 2 * m0 ≤ 6 * tgt := by dsimp only [m0, p3, tr] at hr_hi ⊢; omega
  have h2k_le : 2 ^ k ≤ 2 ^ Kexp :=
    Nat.pow_le_pow_right (by decide) (by dsimp only [k, Kexp]; omega)
  have h22m_le : 2 ^ m0 * 2 ^ m0 + 2 ^ m0 + 2 ^ p3 + 4 ≤ 2 ^ Kexp := by
    have h1 : 2 ^ m0 * 2 ^ m0 = 2 ^ (2 * m0) := by rw [← pow_add, two_mul]
    have h2 : 2 ^ m0 ≤ 2 ^ (2 * m0) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ p3 ≤ 2 ^ (2 * m0) := Nat.pow_le_pow_right (by decide) (by dsimp only [m0]; omega)
    have h4 : 8 * 2 ^ (2 * m0) = 2 ^ (2 * m0 + 3) := by rw [pow_add]; ring
    have h5 : 2 ^ (2 * m0 + 3) ≤ 2 ^ Kexp :=
      Nat.pow_le_pow_right (by decide) (by dsimp only [Kexp, tgt]; omega)
    have h6 : 1 ≤ 2 ^ (2 * m0) := Nat.one_le_two_pow
    omega
  have hm0_lt : m0 < 2 ^ m0 := Nat.lt_two_pow_self
  have hp3_lt : p3 < 2 ^ p3 := Nat.lt_two_pow_self
  obtain ⟨hp2_s, hp2_tr⟩ := powProg_spec 2 m0 s (hfit.of_le (by omega))
  obtain ⟨hp3_s, hp3_tr⟩ := powProg_spec 2 p3 s (hfit.of_le (by omega))
  obtain ⟨hp4_s, hp4_tr⟩ := powProg_spec 2 k s (hfit.of_le (by omega))
  obtain ⟨_, _, _, hr_p2, hst_p2⟩ := framedTriple_iff_realization.mp hp2_tr
  obtain ⟨_, _, _, hr_p3p, hst_p3⟩ := framedTriple_iff_realization.mp hp3_tr
  obtain ⟨_, _, _, _, hst_p4⟩ := framedTriple_iff_realization.mp hp4_tr
  have hk_fit : Fits w k := hfit.of_le (by have : k < 2 ^ k := Nat.lt_two_pow_self; omega)
  have hftp_tr' : Memory.FramedTriple w s (findThreePowProg tgt) 0 ∅ fun res t' =>
      res = tr ∧ t' = s := framedTriple_iff_realization.mpr ⟨hv_f, hmc_f, hmod_f, rfl, hst_ftp⟩
  have hag_tr : Memory.FramedTriple w s (setupAGHPProg (d, k1)) 0 ∅ fun res t =>
      res = ((m0, 2 ^ m0), (2 ^ m0 + 2 ^ p3 + 1, 2 ^ k)) ∧ t = s := by
    unfold setupAGHPProg; dsimp only
    exact (Memory.FramedTriple.call_eq hlg_tr (Set.empty_subset _) (c₂ := 0)
      (Memory.FramedTriple.call_eq hftp_tr' (Set.empty_subset _) (c₂ := 0)
      (Memory.FramedTriple.call_eq hp2_tr (Set.empty_subset _) (c₂ := 0)
      (Memory.FramedTriple.call_eq hp3_tr (Set.empty_subset _) (c₂ := 0)
      (Memory.FramedTriple.call hp4_tr (Set.empty_subset _) (c₂ := 0) fun _ _ ⟨hr, ht⟩ _ =>
        Memory.FramedTriple.pure (c := 0) (And.intro (by rw [hr]) ht)))))).mono
      (by simp) fun _ _ => id
  obtain ⟨hv_ag, hmc_ag, hmod_ag, hr_ag, hst_ag⟩ := framedTriple_iff_realization.mp hag_tr
  have hag_eq : ag = ((m0, 2 ^ m0), (2 ^ m0 + 2 ^ p3 + 1, 2 ^ k)) := hr_ag
  have hm_eq : m = m0 := by dsimp only [m]; rw [hag_eq]
  have hag_safe : SetupAGHPSafe w (d, k1) s := by
    unfold SetupAGHPSafe; dsimp only
    exact ⟨hr_hi, hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by change 2 ^ m0 + 2 ^ p3 + 1 ≤ _; omega), hk_fit, hftp_s, hp2_s, hp3_s,
      hp4_s, hst_ftp, hr_p2, hst_p2, hr_p3p, hst_p3, hst_p4⟩
  refine ⟨by dsimp only [pow2m]; rw [hag_eq, hm_eq], by rw [hm_eq]; exact hfit.of_le (by omega),
    by rw [hm_eq]; exact hk_fit, hag_safe,
    framedTriple_iff_realization.mpr ⟨hv_ag, hmc_ag, hmod_ag, rfl, hst_ag⟩,
    tParam, by rwa [← hr_p3], by rwa [← hr_p3], by rw [hm_eq, ← hr_p3],
    by rw [hag_eq, hm_eq]; dsimp only [m0]; rw [Nat.mul_div_right p3 (by decide)],
    by rw [hag_eq, hm_eq]⟩

private theorem setupRectProgs_bounds (N kB0 : ℕ) (hN2 : 2 ≤ N)
    (h10kB : 10 * kB0 ≤ 10 + Nat.log 2 N)
    (h10pow : 10 ^ (10 * kB0) ≤ 4 * 10 ^ 10 * (10 * kB0 + 1) * N ^ 2) :
    let lgN := Nat.log 2 N
    let L := 10 * kB0
    10 ^ L ≤ 10 ^ 12 * (lgN + 12) * N ^ 3 ∧ L ≤ 10 ^ 12 * (lgN + 12) * N ^ 3 ∧
    (L + 2) * 2 ^ L ≤ 10 ^ 14 * (lgN + 12) * N ^ 3 ∧ 4 ^ kB0 ≤ 10 ^ L ∧ 3 ^ (9 * kB0) ≤ 10 ^ L ∧
    2 ^ L ≤ 10 ^ L ∧ 7 ^ L ≤ 10 ^ L ∧ 10 ^ (L - 1) ≤ 10 ^ L := by
  intro lgN L
  have hlog_le_N : lgN + 12 ≤ 13 * N := by have := Nat.log_le_self 2 N; omega
  have h10L_le : 10 ^ L ≤ 4 * 10 ^ 10 * (lgN + 12) * N ^ 2 :=
    h10pow.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  have h10L_N3 : 10 ^ L ≤ 10 ^ 12 * (lgN + 12) * N ^ 3 := by
    have h1 : N ^ 2 ≤ N ^ 3 := by
      rw [show N ^ 3 = N ^ 2 * N from pow_succ N 2]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (h10L_le.trans (Nat.mul_le_mul_left _ h1)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hck0 : (L + 2) * 2 ^ L ≤ 10 ^ 14 * (lgN + 12) * N ^ 3 := by
    have hmul := Nat.mul_le_mul (by dsimp only [L]; omega : L + 2 ≤ 12 * (lgN + 12))
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) L).trans h10L_le)
    have hmul2 : (lgN + 12) * N ^ 2 ≤ 13 * N ^ 3 := by
      calc (lgN + 12) * N ^ 2 ≤ (13 * N) * N ^ 2 := Nat.mul_le_mul_right _ hlog_le_N
        _ = 13 * N ^ 3 := by ring
    calc (L + 2) * 2 ^ L ≤ (12 * (lgN + 12)) * (4 * 10 ^ 10 * (lgN + 12) * N ^ 2) := hmul
      _ = 48 * 10 ^ 10 * (lgN + 12) * ((lgN + 12) * N ^ 2) := by ring
      _ ≤ 48 * 10 ^ 10 * (lgN + 12) * (13 * N ^ 3) := Nat.mul_le_mul_left _ hmul2
      _ = (624 * 10 ^ 10) * ((lgN + 12) * N ^ 3) := by ring
      _ ≤ 10 ^ 14 * ((lgN + 12) * N ^ 3) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ 14 * (lgN + 12) * N ^ 3 := by ring
  refine ⟨h10L_N3, (Nat.lt_pow_self (by decide : 1 < 10)).le.trans h10L_N3, hck0,
    (Nat.pow_le_pow_left (by decide) kB0).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    Nat.pow_le_pow_left (by decide) L, Nat.pow_le_pow_left (by decide) L,
    Nat.pow_le_pow_right (by decide) (Nat.sub_le L 1)⟩

private theorem setupRectProgs_spec {w : ℕ} (N : ℕ) (s : Memory.State) (hN2 : 2 ≤ N)
    (hfit : Fits w (10 ^ 15 * (Nat.log 2 N + 12) * N ^ 3 + 128)) :
    let kBlk := (Memory.spec 0).clientResult s (chooseBlockLevelProg N)
    let r1 := (Memory.spec 0).clientResult s (setupRect1Prog kBlk)
    let r2 := (Memory.spec 0).clientResult s (setupRect2Prog (10 * kBlk))
    10 * kBlk ≤ 10 + Nat.log 2 N ∧ kBlk = chooseBlockLevel N ∧ Fits w (10 * kBlk) ∧
    ChooseBlockLevelSafe w N s ∧ SetupRect1Safe w kBlk s ∧ SetupRect2Safe w (10 * kBlk) s ∧
    Memory.FramedTriple w s (chooseBlockLevelProg N) 0 ∅ (fun r t => r = kBlk ∧ t = s) ∧
    Memory.FramedTriple w s (setupRect1Prog kBlk) 0 ∅ (fun r t => r = r1 ∧ t = s) ∧
    Memory.FramedTriple w s (setupRect2Prog (10 * kBlk)) 0 ∅ (fun r t => r = r2 ∧ t = s) ∧
    Prod.fst r1 = D kBlk ∧ Prod.fst (Prod.snd r1) = K0 (10 * kBlk) kBlk ∧
    Prod.snd (Prod.snd r1) = N0 (10 * kBlk) kBlk ∧ Prod.fst (Prod.fst r2) = 2 ^ (10 * kBlk) ∧
    Prod.snd (Prod.fst r2) = 7 ^ (10 * kBlk) ∧ Prod.snd r2 = 10 ^ (10 * kBlk - 1) := by
  intro kBlk r1 r2
  obtain ⟨hkB1, h10kB, _, _, h10pow⟩ := chooseBlockLevel_spec hN2
  obtain ⟨hcbl_s, hcbl_tr⟩ := chooseBlockLevelProg_spec hN2 s (hfit.of_le (by
    have hN3 : N ≤ N ^ 3 := by
      have : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
      calc N = N * 1 := (Nat.mul_one N).symm
        _ ≤ N * (N * N) := Nat.mul_le_mul_left N this
        _ = N ^ 3 := by ring
    have hmul : N ^ 3 ≤ 10 ^ 15 * (Nat.log 2 N + 12) * N ^ 3 :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega))
  generalize hkB0_def : chooseBlockLevel N = kB0 at hkB1 h10kB h10pow hcbl_tr ⊢
  obtain ⟨h10L_N3, hL_le_N3, hck0_bound, h4kB_le, h3_9kB, h2L, h7L, h10Prev⟩ :=
    setupRectProgs_bounds N kB0 hN2 h10kB h10pow
  set lgN := Nat.log 2 N
  set L := 10 * kB0
  have h10_12_15 : 10 ^ 12 * (lgN + 12) * N ^ 3 ≤ 10 ^ 15 * (lgN + 12) * N ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have h10_14_15 : 10 ^ 14 * (lgN + 12) * N ^ 3 ≤ 10 ^ 15 * (lgN + 12) * N ^ 3 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨hp5_s, hp5_tr⟩ := powProg_spec 4 kB0 s (hfit.of_le (by omega))
  obtain ⟨hck0_s, hck0_tr⟩ := computeK0Prog_spec kB0 s
    (hfit.of_le (by dsimp only [L] at hck0_bound; omega))
  obtain ⟨hp6_s, hp6_tr⟩ := powProg_spec 3 (9 * kB0) s (hfit.of_le (by omega))
  obtain ⟨hp7_s, hp7_tr⟩ := powProg_spec 2 L s (hfit.of_le (by omega))
  obtain ⟨hp8_s, hp8_tr⟩ := powProg_spec 7 L s (hfit.of_le (by omega))
  obtain ⟨hp9_s, hp9_tr⟩ := powProg_spec 10 (L - 1) s (hfit.of_le (by omega))
  obtain ⟨hv_cbl, hmc_cbl, hmod_cbl, hr_cbl, hst_cbl⟩ := framedTriple_iff_realization.mp hcbl_tr
  obtain ⟨_, _, _, _, hst_p5⟩ := framedTriple_iff_realization.mp hp5_tr
  obtain ⟨_, _, _, _, hst_ck0⟩ := framedTriple_iff_realization.mp hck0_tr
  obtain ⟨_, _, _, _, hst_p7⟩ := framedTriple_iff_realization.mp hp7_tr
  obtain ⟨_, _, _, _, hst_p8⟩ := framedTriple_iff_realization.mp hp8_tr
  have hkB_eq : kBlk = kB0 := hr_cbl
  have hL_eq : 10 * kBlk = L := by rw [hkB_eq]
  have hr1_tr : Memory.FramedTriple w s (setupRect1Prog kB0) 0 ∅ fun res t =>
      res = (D kB0, (K0 L kB0, 3 ^ (9 * kB0))) ∧ t = s := by
    unfold setupRect1Prog
    exact (Memory.FramedTriple.call_eq hp5_tr (Set.empty_subset _) (c₂ := 0)
      (Memory.FramedTriple.call_eq hck0_tr (Set.empty_subset _) (c₂ := 0)
      (Memory.FramedTriple.call hp6_tr (Set.empty_subset _) (c₂ := 0) fun _ _ ⟨hr, ht⟩ _ =>
        Memory.FramedTriple.pure (c := 0) (And.intro (by rw [hr]; rfl) ht)))).mono
      (by simp) fun _ _ => id
  obtain ⟨hv_r1, hmc_r1, hmod_r1, hr_r1, hst_r1⟩ := framedTriple_iff_realization.mp hr1_tr
  have hr1_eq : r1 = (D kB0, (K0 L kB0, 3 ^ (9 * kB0))) := by
    dsimp only [r1]; rw [hkB_eq]; exact hr_r1
  have hr2_tr : Memory.FramedTriple w s (setupRect2Prog L) 0 ∅ fun res t =>
      res = ((2 ^ L, 7 ^ L), 10 ^ (L - 1)) ∧ t = s := by
    unfold setupRect2Prog
    exact (Memory.FramedTriple.call_eq hp7_tr (Set.empty_subset _) (c₂ := 0)
      (Memory.FramedTriple.call_eq hp8_tr (Set.empty_subset _) (c₂ := 0)
      (Memory.FramedTriple.call hp9_tr (Set.empty_subset _) (c₂ := 0) fun _ _ ⟨hr, ht⟩ _ =>
        Memory.FramedTriple.pure (c := 0) (And.intro (by rw [hr]) ht)))).mono
      (by simp) fun _ _ => id
  obtain ⟨hv_r2, hmc_r2, hmod_r2, hr_r2, hst_r2⟩ := framedTriple_iff_realization.mp hr2_tr
  have hr2_eq : r2 = ((2 ^ L, 7 ^ L), 10 ^ (L - 1)) := by dsimp only [r2]; rw [hL_eq]; exact hr_r2
  refine ⟨by rw [hkB_eq]; exact h10kB, hkB_eq, by rw [hL_eq]; exact hfit.of_le (by omega), hcbl_s,
    by rw [hkB_eq]; exact ⟨hfit.of_le (by omega), hfit.of_le (by dsimp only [L] at hL_le_N3; omega),
      hp5_s, hck0_s, hp6_s, hst_p5, hst_ck0⟩,
    by rw [hL_eq]; exact ⟨by dsimp only [L]; omega, hfit.of_le (by omega), hfit.of_le (by omega),
      hp7_s, hp8_s, hp9_s, hst_p7, hst_p8⟩,
    framedTriple_iff_realization.mpr ⟨hv_cbl, hmc_cbl, hmod_cbl, rfl, hst_cbl⟩,
    by dsimp only [r1]; rw [hkB_eq]
       exact framedTriple_iff_realization.mpr ⟨hv_r1, hmc_r1, hmod_r1, rfl, hst_r1⟩,
    by dsimp only [r2]; rw [hL_eq]
       exact framedTriple_iff_realization.mpr ⟨hv_r2, hmc_r2, hmod_r2, rfl, hst_r2⟩,
    by rw [hr1_eq, hkB_eq], by rw [hr1_eq, hkB_eq],
    by rw [hr1_eq, hkB_eq]; dsimp only [N0]; rw [show 10 * kB0 - kB0 = 9 * kB0 by omega],
    by rw [hr2_eq, hL_eq], by rw [hr2_eq, hL_eq], by rw [hr2_eq, hL_eq]⟩

private theorem fastOVSetup_spec {w : ℕ} (n d k1 : ℕ) (s : Memory.State)
    (hN2 : 2 ≤ (n + 2 ^ k1 - 1) / 2 ^ k1)
    (hfit : Fits w (10 ^ 15 * (Nat.log 2 ((n + 2 ^ k1 - 1) / 2 ^ k1) + 12) *
      ((n + 2 ^ k1 - 1) / 2 ^ k1) ^ 3 +
      2 ^ (k1 + 6 * (k1 + Nat.log 2 (d + 1) + 2) + 4) + n + d + 128)) : let s1 := 2 ^ k1
    let N := (n + s1 - 1) / s1
    let ag := (Memory.spec 0).clientResult s (setupAGHPProg (d, k1))
    let m := Prod.fst (Prod.fst ag)
    let pow2m := Prod.snd (Prod.fst ag)
    let kBlk := (Memory.spec 0).clientResult s (chooseBlockLevelProg N)
    let r1 := (Memory.spec 0).clientResult s (setupRect1Prog kBlk)
    let r2 := (Memory.spec 0).clientResult s (setupRect2Prog (10 * kBlk))
    1 ≤ n ∧ N ≤ 2 * n ∧ pow2m = 2 ^ m ∧ 10 * kBlk ≤ 10 + Nat.log 2 N ∧ kBlk = chooseBlockLevel N ∧
    Fits w 10 ∧ Fits w (n + s1) ∧ Fits w (2 ^ m * 2 ^ m) ∧ Fits w (k1 + 2 * m + 1) ∧ Fits w
    (10 * kBlk) ∧ PowProgSafe w (2, k1) s ∧ SetupAGHPSafe w (d, k1) s ∧ ChooseBlockLevelSafe w N s ∧
    SetupRect1Safe w kBlk s ∧ SetupRect2Safe w (10 * kBlk) s ∧
    Memory.FramedTriple w s (powProg (2, k1)) 0 ∅ (fun r t => r = s1 ∧ t = s) ∧
    Memory.FramedTriple w s (setupAGHPProg (d, k1)) 0 ∅ (fun r t => r = ag ∧ t = s) ∧
    Memory.FramedTriple w s (chooseBlockLevelProg N) 0 ∅ (fun r t => r = kBlk ∧ t = s) ∧
    Memory.FramedTriple w s (setupRect1Prog kBlk) 0 ∅ (fun r t => r = r1 ∧ t = s) ∧
    Memory.FramedTriple w s (setupRect2Prog (10 * kBlk)) 0 ∅ (fun r t => r = r2 ∧ t = s) ∧
    (∃ tParam : ℕ, k1 + Nat.log 2 (d + 1) + 2 ≤ 2 * 3 ^ tParam ∧
      2 * 3 ^ tParam ≤ 3 * (k1 + Nat.log 2 (d + 1) + 2) ∧ m = 2 * 3 ^ tParam ∧ Prod.fst
      (Prod.snd ag) = 2 ^ m + 2 ^ (m / 2) + 1 ∧ Prod.snd (Prod.snd ag) = 2 ^ (k1 + 2 * m + 1) ∧
      Prod.fst r1 = D kBlk ∧ Prod.fst (Prod.snd r1) = K0 (10 * kBlk) kBlk ∧ Prod.snd (Prod.snd r1) =
      N0 (10 * kBlk) kBlk ∧ Prod.fst (Prod.fst r2) = 2 ^ (10 * kBlk) ∧ Prod.snd (Prod.fst r2) = 7 ^
      (10 * kBlk) ∧
      Prod.snd r2 = 10 ^ (10 * kBlk - 1)) := by
  intro s1 N ag m pow2m kBlk r1 r2
  have hs1_pos : 0 < s1 := Nat.two_pow_pos k1
  have hn_pos : 1 ≤ n := by
    by_contra hn0; have h0 : n = 0 := by omega
    have hN_le1 : N ≤ 1 := by
      dsimp only [N]; rw [h0, zero_add]
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    dsimp only [N, s1] at hN_le1; omega
  have hN_le_2n : N ≤ 2 * n := by
    have h1 : N * s1 ≤ n + s1 - 1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
    have h2 : n ≤ n * s1 := Nat.le_mul_of_pos_right n hs1_pos
    have h3 : (2 * n + 1) * s1 = 2 * (n * s1) + s1 := by ring
    by_contra hgt; have h4 : (2 * n + 1) * s1 ≤ N * s1 := Nat.mul_le_mul_right _ (by omega)
    omega
  have hs1_le_K : s1 ≤ 2 ^ (k1 + 6 * (k1 + Nat.log 2 (d + 1) + 2) + 4) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hp1_s, hp1_tr⟩ := powProg_spec 2 k1 s (hfit.of_le (by omega))
  obtain ⟨hp2m_eq, hS_fit, hk_fit, hag_safe, hag_tr, tParam, hlo, hhi, hm_eq, hpoly, h2k⟩ :=
    setupAGHPProg_spec d k1 s (hfit.of_le (by omega))
  obtain ⟨h10kB, hkB_eq, hL_fit, hcbl_s, hr1_s, hr2_s, hcbl_tr, hr1_tr, hr2_tr,
    hdT, hk0, hn0, hp2L, hp7L, hp10P⟩ :=
    setupRectProgs_spec N s hN2 (hfit.of_le (by dsimp only [N, s1]; omega))
  exact ⟨hn_pos, hN_le_2n, hp2m_eq, h10kB, hkB_eq, hfit.of_le (by omega), hfit.of_le (by omega),
    hS_fit, hk_fit, hL_fit, hp1_s, hag_safe, hcbl_s, hr1_s, hr2_s, hp1_tr, hag_tr, hcbl_tr,
    hr1_tr, hr2_tr, tParam, hlo, hhi, hm_eq, hpoly, h2k, hdT, hk0, hn0, hp2L, hp7L, hp10P⟩
private theorem fastOV_work_poly_aux {n d k1 tParam m k s1 N M kBlk : ℕ}
    (hs1 : s1 = 2 ^ k1) (hLn_ge : 2000000 ≤ Nat.log 2 n)
    (hpow_Ln : 2 ^ (Nat.log 2 n) ≤ n) (hn_cov : n ≤ s1 * N) (hk1_le : k1 ≤ Nat.log 2 n / 3600)
    (h2m_le : 2 * (2 * 3 ^ tParam) ≤ Nat.log 2 n / 400) (hm : m = 2 * 3 ^ tParam)
    (hk_le_Ln : k ≤ Nat.log 2 n) (hd1_pow100 : d + 1 ≤ 2 ^ (Nat.log 2 n / 100))
    (hM_le20 : M ≤ 2 ^ (Nat.log 2 n / 20)) (h10kB_Ln_early : 10 * kBlk ≤ Nat.log 2 n + 11)
    (h10pow : 10 ^ (10 * kBlk) ≤ 4 * 10 ^ 10 * (10 * kBlk + 1) * N ^ 2) :
    let L_n := Nat.log 2 n
    let S_aghp := 2 ^ (2 * m)
    (S_aghp + 2) * (d + 1) * (k + 12) * (M + 1) ≤ 6 * N ∧
    (d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 4 * M + 5 ≤ 10 * ((d + 1) * (k + 12) * (M + 1)) ∧
    (d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 4 * M + 5 ≤ 20 * N ∧
    (k + 1) * (k + 10) ≤ 2 * N ∧
    10 ^ (10 * kBlk) ≤ 8 * 10 ^ 10 * (L_n + 16) * (N * N) ∧
    (d + 1) * ((4 * k + 2) * M + 5 * k + 8) ≤ (d + 1) * ((4 * k + 2) * M + 5 * k + 12) ∧
    d * (k + 2) + M + 5 ≤ 20 * N := by
  intro L_n S_aghp
  set P := 2 ^ (L_n / 20)
  have hs1_pos : 0 < s1 := hs1 ▸ Nat.two_pow_pos k1
  have hP_pos : 1 ≤ P := Nat.one_le_two_pow
  have hP9_le_N : P ^ 9 ≤ N := by
    have hmul : s1 * 2 ^ (L_n - k1) ≤ s1 * N := calc
      s1 * 2 ^ (L_n - k1) = 2 ^ L_n := by rw [hs1, ← pow_add]; congr 1; omega
      _ ≤ n := hpow_Ln
      _ ≤ s1 * N := hn_cov
    have hN_pow : 2 ^ (L_n - k1) ≤ N := Nat.le_of_mul_le_mul_left hmul hs1_pos
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega : L_n / 20 * 9 ≤ L_n - k1)).trans hN_pow
  have hS_P : S_aghp ≤ P := by
    dsimp only [S_aghp]; rw [hm]
    exact Nat.pow_le_pow_right (by decide) (by omega : 2 * (2 * 3 ^ tParam) ≤ L_n / 20)
  have hd1_P : d + 1 ≤ P :=
    hd1_pow100.trans (Nat.pow_le_pow_right (by decide) (by omega : L_n / 100 ≤ L_n / 20))
  have hk_P : k + 12 ≤ P := by
    have hsq := sq_linear_lt_two_pow (q := L_n / 20) (by omega)
    have hlin : L_n + 16 ≤ (10 * (L_n / 20) + 11) ^ 2 := by
      have h1 : L_n ≤ 20 * (L_n / 20) + 19 := by omega
      have hq0 := Nat.zero_le (L_n / 20)
      nlinarith only [h1, hq0]
    have hLn_lt_P : L_n + 16 ≤ P := hlin.trans hsq.le
    omega
  have hM_P : M + 1 ≤ 2 * P := by linarith only [hM_le20, hP_pos]
  have hP4_le_N : P * P * P * P ≤ N := calc
    P * P * P * P = P ^ 4 := by ring
    _ ≤ P ^ 9 := Nat.pow_le_pow_right hP_pos (by decide)
    _ ≤ N := hP9_le_N
  have hprod4_N : (S_aghp + 2) * (d + 1) * (k + 12) * (M + 1) ≤ 6 * N := by
    have hS2 : S_aghp + 2 ≤ 3 * P := by omega
    calc (S_aghp + 2) * (d + 1) * (k + 12) * (M + 1) ≤ (3 * P) * P * P * (2 * P) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hS2 hd1_P) hk_P) hM_P
      _ = 6 * (P * P * P * P) := by ring
      _ ≤ 6 * N := Nat.mul_le_mul_left 6 hP4_le_N
  have hprod3_N : (d + 1) * (k + 12) * (M + 1) ≤ 2 * N := calc
    (d + 1) * (k + 12) * (M + 1)
      ≤ P * P * (2 * P) := Nat.mul_le_mul (Nat.mul_le_mul hd1_P hk_P) hM_P
    _ = 2 * P ^ 3 := by ring
    _ ≤ 2 * P ^ 9 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hP_pos (by decide))
    _ ≤ 2 * N := Nat.mul_le_mul_left 2 hP9_le_N
  have h10 : (d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 4 * M + 5 ≤
      10 * ((d + 1) * (k + 12) * (M + 1)) := by
    have hp : 1 ≤ (d + 1) * (k + 12) := Nat.mul_pos (by omega) (by omega)
    have hm1 : (4 * k + 2) * M + 5 * k + 12 ≤ 5 * ((k + 12) * (M + 1)) := by
      nlinarith only [Nat.zero_le k, Nat.zero_le M]
    have hm2 := Nat.mul_le_mul_left (d + 1) hm1
    have hm3 : (d + 1) * (5 * ((k + 12) * (M + 1))) = 5 * ((d + 1) * (k + 12) * (M + 1)) := by ring
    rw [hm3] at hm2
    have hm5 : 5 * (M + 1) ≤ 5 * ((d + 1) * (k + 12) * (M + 1)) :=
      Nat.mul_le_mul_left 5 (Nat.le_mul_of_pos_left _ hp)
    omega
  have hdkM_20N : (d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 4 * M + 5 ≤ 20 * N := by
    nlinarith only [h10, hprod3_N]
  have hkk_sN : (k + 1) * (k + 10) ≤ 2 * N := by
    have hp24 : P * P ≤ P ^ 4 := (sq P).symm ▸ Nat.pow_le_pow_right hP_pos (by decide)
    have h4 : P ^ 4 = P * P * P * P := by ring
    calc (k + 1) * (k + 10) ≤ (k + 12) * (k + 12) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ P * P := Nat.mul_le_mul hk_P hk_P
      _ ≤ 2 * N := by omega
  have h10L_LnN2 : 10 ^ (10 * kBlk) ≤ 8 * 10 ^ 10 * (L_n + 16) * (N * N) := calc
    10 ^ (10 * kBlk) ≤ 4 * 10 ^ 10 * (10 * kBlk + 1) * N ^ 2 := h10pow
    _ ≤ 4 * 10 ^ 10 * (2 * (L_n + 16)) * N ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 8 * 10 ^ 10 * (L_n + 16) * (N * N) := by ring
  have hd_inner_le : d * (k + 2) + M + 5 ≤ 20 * N := by
    have h1 : d * (k + 2) ≤ (d + 1) * ((4 * k + 2) * M + 5 * k + 12) :=
      Nat.mul_le_mul (Nat.le_succ d) (by omega)
    omega
  exact ⟨hprod4_N, h10, hdkM_20N, hkk_sN, h10L_LnN2,
    Nat.mul_le_mul_left (d + 1) (by omega), hd_inner_le⟩

private theorem fastOV_work_le {n d k1 m k s1 N M kBlk : ℕ}
    (hs1_pos : 0 < s1) (hN_ge16 : 16 ≤ N) (hn_cov : n ≤ s1 * N) (hk : k = k1 + 2 * m + 1)
    (h10kB_Ln_early : 10 * kBlk ≤ Nat.log 2 n + 11)
    (hprod4_N : (2 ^ (2 * m) + 2) * (d + 1) * (k + 12) * (M + 1) ≤ 6 * N)
    (hkk_sN : (k + 1) * (k + 10) ≤ 2 * N)
    (h10L_LnN2 : 10 ^ (10 * kBlk) ≤ 8 * 10 ^ 10 * (Nat.log 2 n + 16) * (N * N))
    (hd_inner_le : d * (k + 2) + M + 5 ≤ 20 * N)
    (hw1 : 2 * k1 + 300 * (Nat.log 2 n + k1 + Nat.log 2 (d + 1) + 16) ^ 2 ≤
      2702 * (Nat.log 2 n + 16) ^ 2 * (s1 * (N * N))) :
    let L_n := Nat.log 2 n
    let S_aghp := 2 ^ (2 * m)
    2 * k1 + 300 * (L_n + k1 + Nat.log 2 (d + 1) + 16) ^ 2 +
      2 * ((S_aghp + 1) * (d * (2 * m + k + 8) + 6) + (k + 1) * (k + 10) +
        n * (d * (k + 2) + M + 5) + s1 * (N * (d * (k + 2) + 5) + (10 * kBlk + 2) *
            (2 ^ (10 * kBlk) + 2 * 7 ^ (10 * kBlk) + 2 * 10 ^ (10 * kBlk) + N * N + 6) +
          N * (N + 3) + 8) + 64) + 64 ≤ 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) := by
  intro L_n S_aghp
  set X := (L_n + 16) ^ 2 * (s1 * (N * N))
  have hX_pos : 1 ≤ X := Nat.mul_pos (by positivity) (Nat.mul_pos hs1_pos (Nat.mul_pos (by omega)
    (by omega)))
  have hsNN_X : s1 * (N * N) ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  generalize Nat.log 2 (d + 1) = lgd1 at hw1 ⊢
  have hw2 : (S_aghp + 1) * (d * (2 * m + k + 8) + 6) + (k + 1) * (k + 10) ≤
      100 * (s1 * (N * N)) := by
    have h2m_k : 2 * m + k + 8 ≤ 2 * (k + 12) := by rw [hk]; omega
    have hterm : (S_aghp + 1) * (d * (2 * m + k + 8) + 6) ≤
        6 * ((S_aghp + 2) * (d + 1) * (k + 12) * (M + 1)) := by
      have h1 : d * (2 * m + k + 8) + 6 ≤ 6 * ((d + 1) * (k + 12)) := by
        have hd_mul := Nat.mul_le_mul_left d h2m_k; nlinarith only [hd_mul]
      have h2 : (S_aghp + 1) * (6 * ((d + 1) * (k + 12))) ≤
          6 * ((S_aghp + 2) * (d + 1) * (k + 12)) := calc
        (S_aghp + 1) * (6 * ((d + 1) * (k + 12))) = 6 * ((S_aghp + 1) * ((d + 1) * (k + 12))) := by
          ring
        _ ≤ 6 * ((S_aghp + 2) * ((d + 1) * (k + 12))) :=
          Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right _ (by omega))
        _ = 6 * ((S_aghp + 2) * (d + 1) * (k + 12)) := by ring
      calc _ ≤ (S_aghp + 1) * (6 * ((d + 1) * (k + 12))) := Nat.mul_le_mul_left _ h1
        _ ≤ 6 * ((S_aghp + 2) * (d + 1) * (k + 12)) := h2
        _ ≤ 6 * ((S_aghp + 2) * (d + 1) * (k + 12) * (M + 1)) :=
          Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_right _ (by omega))
    have hN_sN : N ≤ s1 * (N * N) := by
      have : 1 ≤ s1 * N := Nat.mul_pos hs1_pos (by omega)
      calc N = 1 * N := (Nat.one_mul N).symm
        _ ≤ (s1 * N) * N := Nat.mul_le_mul_right N this
        _ = s1 * (N * N) := by ring
    dsimp only [S_aghp] at hterm ⊢
    linarith only [hterm, hprod4_N, hkk_sN, hN_sN]
  have hw3 : n * (d * (k + 2) + M + 5) ≤ 20 * (s1 * (N * N)) := calc
    n * (d * (k + 2) + M + 5) ≤ (s1 * N) * (20 * N) := Nat.mul_le_mul hn_cov hd_inner_le
    _ = 20 * (s1 * (N * N)) := by ring
  have hw4 : s1 * (N * (d * (k + 2) + 5) + (10 * kBlk + 2) *
        (2 ^ (10 * kBlk) + 2 * 7 ^ (10 * kBlk) + 2 * 10 ^ (10 * kBlk) + N * N + 6) +
      N * (N + 3) + 8) ≤ 10 ^ 13 * X := by
    have hp2_10 : 2 ^ (10 * kBlk) ≤ 10 ^ (10 * kBlk) := Nat.pow_le_pow_left (by decide) _
    have hp7_10 : 7 ^ (10 * kBlk) ≤ 10 ^ (10 * kBlk) := Nat.pow_le_pow_left (by decide) _
    have hsum_10 : 2 ^ (10 * kBlk) + 2 * 7 ^ (10 * kBlk) + 2 * 10 ^ (10 * kBlk) + N * N + 6 ≤
        6 * (8 * 10 ^ 10 * (L_n + 16) * (N * N)) := by
      have hNN : N * N + 6 ≤ 8 * 10 ^ 10 * (L_n + 16) * (N * N) := calc
        N * N + 6 ≤ 7 * (N * N) := by nlinarith only [hN_ge16]
        _ ≤ (8 * 10 ^ 10 * (L_n + 16)) * (N * N) := Nat.mul_le_mul_right _ (by omega)
      linarith only [hp2_10, hp7_10, h10L_LnN2, hNN]
    have hrect_w : (10 * kBlk + 2) * (2 ^ (10 * kBlk) + 2 * 7 ^ (10 * kBlk) +
        2 * 10 ^ (10 * kBlk) + N * N + 6) ≤ 10 ^ 12 * ((L_n + 16) ^ 2 * (N * N)) := by
      have hm := Nat.mul_le_mul (by omega : 10 * kBlk + 2 ≤ 2 * (L_n + 16)) hsum_10
      have heq : (2 * (L_n + 16)) * (6 * (8 * 10 ^ 10 * (L_n + 16) * (N * N))) =
        (96 * 10 ^ 10) * ((L_n + 16) ^ 2 * (N * N)) := by ring
      rw [heq] at hm; exact hm.trans (Nat.mul_le_mul_right _ (by decide))
    have hfl_w : N * (d * (k + 2) + 5) ≤ 20 * (N * N) := calc
      N * (d * (k + 2) + 5) ≤ N * (20 * N) := Nat.mul_le_mul_left N (by omega)
      _ = 20 * (N * N) := by ring
    have hrc_w : N * (N + 3) + 8 ≤ 3 * (N * N) := by nlinarith only [hN_ge16]
    have hbatch_tot : N * (d * (k + 2) + 5) + (10 * kBlk + 2) * (2 ^ (10 * kBlk) +
        2 * 7 ^ (10 * kBlk) + 2 * 10 ^ (10 * kBlk) + N * N + 6) + N * (N + 3) + 8 ≤
        10 ^ 13 * ((L_n + 16) ^ 2 * (N * N)) := by
      have h23 : 23 * (N * N) ≤ 23 * ((L_n + 16) ^ 2 * (N * N)) :=
        Nat.mul_le_mul_left 23 (Nat.le_mul_of_pos_left _ (by positivity))
      have hc : (23 + 10 ^ 12) * ((L_n + 16) ^ 2 * (N * N)) ≤
          10 ^ 13 * ((L_n + 16) ^ 2 * (N * N)) := Nat.mul_le_mul_right _ (by decide)
      rw [Nat.add_mul] at hc; linarith only [hfl_w, hrect_w, hrc_w, h23, hc]
    calc s1 * _ ≤ s1 * (10 ^ 13 * ((L_n + 16) ^ 2 * (N * N))) := Nat.mul_le_mul_left s1 hbatch_tot
      _ = 10 ^ 13 * X := by dsimp only [X]; ring
  have hX1 : 2702 * (L_n + 16) ^ 2 * (s1 * (N * N)) = 2702 * X := by dsimp only [X]; ring
  rw [hX1] at hw1
  have hXb : 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N)) = 10 ^ 15 * X := by dsimp only [X]; ring
  rw [hXb]
  have hX2 : 100 * (s1 * (N * N)) ≤ 100 * X := Nat.mul_le_mul_left 100 hsNN_X
  have hX3 : 20 * (s1 * (N * N)) ≤ 20 * X := Nat.mul_le_mul_left 20 hsNN_X
  have hcoef : (2702 + 200 + 40 + 2 * 10 ^ 13 + 192) * X ≤ 10 ^ 15 * X :=
    Nat.mul_le_mul_right X (by decide)
  have hexp : (2702 + 200 + 40 + 2 * 10 ^ 13 + 192) * X =
      2702 * X + 2 * (100 * X) + 2 * (20 * X) + 2 * (10 ^ 13 * X) + 192 * X := by ring
  rw [hexp] at hcoef
  linarith only [hw1, hw2, hw3, hw4, hX2, hX3, hX_pos, hcoef]

private theorem fastOV_work_and_cost_le {n d k1 tParam m k s1 N M dThin kBlk : ℕ} (hs1 : s1 = 2 ^
  k1) (hN_ge16 : 16 ≤ N) (hLn_ge : 2000000 ≤ Nat.log 2 n) (hpow_Ln : 2 ^ (Nat.log 2 n) ≤ n) (hn_cov
  : n ≤ s1 * N) (hk1_le : k1 ≤ Nat.log 2 n / 3600) (h2m_le : 2 * (2 * 3 ^ tParam) ≤ Nat.log 2 n /
  400) (hm : m = 2 * 3 ^ tParam) (hk : k = k1 + 2 * m + 1) (hk_le_Ln : k ≤ Nat.log 2 n) (hd1_pow100
  : d + 1 ≤ 2 ^ (Nat.log 2 n / 100)) (hM_le20 : M ≤ 2 ^ (Nat.log 2 n / 20)) (h10kB_Ln_early : 10 *
  kBlk ≤ Nat.log 2 n + 11) (h10pow : 10 ^ (10 * kBlk) ≤ 4 * 10 ^ 10 * (10 * kBlk + 1) * N ^ 2)
  (hD_le_4N : dThin ≤ 4 * N) (hw1 : 2 * k1 + 300 * (Nat.log 2 n + k1 + Nat.log 2 (d + 1) + 16) ^ 2 ≤
  2702 * (Nat.log 2 n + 16) ^ 2 * (s1 * (N * N))) :
    let L_n := Nat.log 2 n
    let S_aghp := 2 ^ (2 * m)
    let budget := 10 ^ 15 * (L_n + 16) ^ 2 * (s1 * (N * N))
    let c1 := (S_aghp + 2) * ((d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 3 * M + 4)
    let c2 := dThin * N
    let c3 := ((d + 1) * ((4 * k + 2) * M + 5 * k + 8) + 4 * M) * n
    let cBatch := N * dThin + ((d + 1) * ((4 * k + 2) * M + 5 * k + 8) + 3 * M) * N + ((100 * kBlk +
     12) * 10 ^ (10 * kBlk) + 3 * (N * N)) + (N + 1) * N
    (2 * k1 + 300 * (L_n + k1 + Nat.log 2 (d + 1) + 16) ^ 2 +
      2 * ((S_aghp + 1) * (d * (2 * m + k + 8) + 6) + (k + 1) * (k + 10) +
        n * (d * (k + 2) + M + 5) + s1 * (N * (d * (k + 2) + 5) + (10 * kBlk + 2) *
            (2 ^ (10 * kBlk) + 2 * 7 ^ (10 * kBlk) + 2 * 10 ^ (10 * kBlk) + N * N + 6) +
          N * (N + 3) + 8) + 64) + 64 ≤ budget) ∧
    (0 + (c1 + (c2 + (c3 + ((cBatch * s1 + 0) + 1)))) ≤ budget) := by
  intro L_n S_aghp budget c1 c2 c3 cBatch
  have hs1_pos : 0 < s1 := hs1 ▸ Nat.two_pow_pos k1
  obtain ⟨hprod4_N, h10, hdkM_20N, hkk_sN, h10L_LnN2, h8_12, hd_inner_le⟩ :=
    fastOV_work_poly_aux hs1 hLn_ge hpow_Ln hn_cov hk1_le h2m_le hm hk_le_Ln hd1_pow100
      hM_le20 h10kB_Ln_early h10pow
  refine ⟨fastOV_work_le hs1_pos hN_ge16 hn_cov hk h10kB_Ln_early hprod4_N hkk_sN h10L_LnN2
    hd_inner_le hw1, ?_⟩
  set X := (L_n + 16) ^ 2 * (s1 * (N * N))
  have hX_pos : 1 ≤ X := Nat.mul_pos (by positivity) (Nat.mul_pos hs1_pos (Nat.mul_pos (by omega)
    (by omega)))
  have hN_X : N ≤ X := by
    have : 1 ≤ (L_n + 16) ^ 2 * (s1 * N) := Nat.mul_pos (by positivity) (Nat.mul_pos hs1_pos
      (by omega))
    calc N = 1 * N := (Nat.one_mul N).symm
      _ ≤ ((L_n + 16) ^ 2 * (s1 * N)) * N := Nat.mul_le_mul_right N this
      _ = X := by dsimp only [X]; ring
  have hNN_X : N * N ≤ X := by
    have : 1 ≤ (L_n + 16) ^ 2 * s1 := Nat.mul_pos (by positivity) hs1_pos
    calc N * N = 1 * (N * N) := (Nat.one_mul _).symm
      _ ≤ ((L_n + 16) ^ 2 * s1) * (N * N) := Nat.mul_le_mul_right _ this
      _ = X := by dsimp only [X]; ring
  have hsNN_X : s1 * (N * N) ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  have hXb : budget = 10 ^ 15 * X := by dsimp only [budget, X]; ring
  dsimp only [c1, c2, c3, cBatch]
  have hc1_le : (S_aghp + 2) * ((d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 3 * M + 4) ≤ 60 * X := by
    have h60N : (S_aghp + 2) * ((d + 1) * ((4 * k + 2) * M + 5 * k + 12) + 3 * M + 4) ≤ 60 * N :=
      calc _ ≤ (S_aghp + 2) * (10 * ((d + 1) * (k + 12) * (M + 1))) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 10 * ((S_aghp + 2) * (d + 1) * (k + 12) * (M + 1)) := by ring
        _ ≤ 10 * (6 * N) := Nat.mul_le_mul_left 10 hprod4_N
        _ = 60 * N := by ring
    exact h60N.trans (Nat.mul_le_mul_left 60 hN_X)
  have hc2_N : dThin * N ≤ 4 * (N * N) := calc
    dThin * N ≤ (4 * N) * N := Nat.mul_le_mul_right N hD_le_4N
    _ = 4 * (N * N) := by ring
  have hc2_le : dThin * N ≤ 4 * X := hc2_N.trans (Nat.mul_le_mul_left 4 hNN_X)
  have hc3_le : ((d + 1) * ((4 * k + 2) * M + 5 * k + 8) + 4 * M) * n ≤ 20 * X := by
    have h20 : ((d + 1) * ((4 * k + 2) * M + 5 * k + 8) + 4 * M) * n ≤ 20 * (s1 * (N * N)) := calc
      _ ≤ (20 * N) * (s1 * N) := Nat.mul_le_mul (by omega) hn_cov
      _ = 20 * (s1 * (N * N)) := by ring
    exact h20.trans (Nat.mul_le_mul_left 20 hsNN_X)
  have hcB_le : (N * dThin + ((d + 1) * ((4 * k + 2) * M + 5 * k + 8) + 3 * M) * N +
      ((100 * kBlk + 12) * 10 ^ (10 * kBlk) + 3 * (N * N)) + (N + 1) * N) * s1 ≤
      2 * 10 ^ 13 * X := by
    have hb1 : N * dThin ≤ 4 * (N * N) := by rw [Nat.mul_comm]; exact hc2_N
    have hb2 : ((d + 1) * ((4 * k + 2) * M + 5 * k + 8) + 3 * M) * N ≤ 20 * (N * N) := calc
      _ ≤ (20 * N) * N := Nat.mul_le_mul_right N (by omega)
      _ = 20 * (N * N) := by ring
    have hb3 : (100 * kBlk + 12) * 10 ^ (10 * kBlk) ≤
        16 * 10 ^ 12 * ((L_n + 16) ^ 2 * (N * N)) := by
      have hm := Nat.mul_le_mul (by omega : 100 * kBlk + 12 ≤ 20 * (L_n + 16)) h10L_LnN2
      have heq : (20 * (L_n + 16)) * (8 * 10 ^ 10 * (L_n + 16) * (N * N)) =
        (160 * 10 ^ 10) * ((L_n + 16) ^ 2 * (N * N)) := by ring
      rw [heq] at hm; exact hm.trans (Nat.mul_le_mul_right _ (by decide))
    have hb4 : (N + 1) * N ≤ 2 * (N * N) := by nlinarith only [hN_ge16]
    have h29 : 29 * (N * N) ≤ 29 * ((L_n + 16) ^ 2 * (N * N)) :=
      Nat.mul_le_mul_left 29 (Nat.le_mul_of_pos_left _ (by positivity))
    have hsum_b : N * dThin + ((d + 1) * ((4 * k + 2) * M + 5 * k + 8) + 3 * M) * N +
        ((100 * kBlk + 12) * 10 ^ (10 * kBlk) + 3 * (N * N)) + (N + 1) * N ≤
        2 * 10 ^ 13 * ((L_n + 16) ^ 2 * (N * N)) := by
      have hc : (29 + 16 * 10 ^ 12) * ((L_n + 16) ^ 2 * (N * N)) ≤
          2 * 10 ^ 13 * ((L_n + 16) ^ 2 * (N * N)) := Nat.mul_le_mul_right _ (by decide)
      rw [Nat.add_mul] at hc; linarith only [hb1, hb2, hb3, hb4, h29, hc]
    calc _ ≤ (2 * 10 ^ 13 * ((L_n + 16) ^ 2 * (N * N))) * s1 := Nat.mul_le_mul_right s1 hsum_b
      _ = 2 * 10 ^ 13 * X := by dsimp only [X]; ring
  rw [hXb]
  have hcoef : (60 + 4 + 20 + 2 * 10 ^ 13 + 1) * X ≤ 10 ^ 15 * X :=
    Nat.mul_le_mul_right X (by decide)
  have hexp : (60 + 4 + 20 + 2 * 10 ^ 13 + 1) * X =
      60 * X + 4 * X + 20 * X + 2 * 10 ^ 13 * X + X := by ring
  rw [hexp] at hcoef
  linarith only [hc1_le, hc2_le, hc3_le, hcB_le, hX_pos, hcoef]
private theorem fastOV_setup_bound {n d k1 N M_in : ℕ} (hM_eq : n + d + 2 = M_in) (hN_le_2n : N ≤ 2
  * n) (hs1_le_n : 2 ^ k1 ≤ n) : 10 ^ 15 * (Nat.log 2 N + 12) * N ^ 3 + 2 ^ (k1 + 6 * (k1 + Nat.log
  2 (d + 1) + 2) + 4) + n + d + 128 ≤ 10 ^ 45 * M_in ^ 20 := by
  have hM_pos : 1 ≤ M_in := (by omega)
  have hM_pow : ∀ {a b : ℕ}, a ≤ b → M_in ^ a ≤ M_in ^ b :=
   fun h => Nat.pow_le_pow_right hM_pos h
  have hlogN : Nat.log 2 N + 12 ≤ 14 * M_in :=
   (by have := (Nat.log_le_self 2 N).trans hN_le_2n; omega)
  have hN3 : N ^ 3 ≤ 8 * M_in ^ 3 :=
   (calc
    N ^ 3 ≤ (2 * M_in) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * M_in ^ 3 := (by ring))
  have hterm1 : 10 ^ 15 * (Nat.log 2 N + 12) * N ^ 3 ≤ 10 ^ 20 * M_in ^ 20 := by
    have hm : (Nat.log 2 N + 12) * N ^ 3 ≤ 112 * M_in ^ 4 := (calc
      (Nat.log 2 N + 12) * N ^ 3 ≤ (14 * M_in) * (8 * M_in ^ 3) := Nat.mul_le_mul hlogN hN3
      _ = 112 * M_in ^ 4 := (by ring))
    calc 10 ^ 15 * (Nat.log 2 N + 12) * N ^ 3 = 10 ^ 15 * ((Nat.log 2 N + 12) * N ^ 3) := by ring
      _ ≤ 10 ^ 15 * (112 * M_in ^ 4) := Nat.mul_le_mul_left _ hm
      _ = (10 ^ 15 * 112) * M_in ^ 4 := by ring
      _ ≤ 10 ^ 20 * M_in ^ 20 := Nat.mul_le_mul (by decide) (hM_pow (by decide))
  have hterm2 : 2 ^ (k1 + 6 * (k1 + Nat.log 2 (d + 1) + 2) + 4) ≤ 10 ^ 10 * M_in ^ 20 := by
    have hp1 : 2 ^ k1 ≤ M_in := hs1_le_n.trans (by omega)
    have hp2 : 2 ^ (Nat.log 2 (d + 1)) ≤ M_in
     := (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
    have hexp : k1 + 6 * (k1 + Nat.log 2 (d
     + 1) + 2) + 4 = 16 + k1 * 7 + Nat.log 2 (d + 1) * 6 := (by ring)
    rw [hexp, pow_add, pow_add,
     pow_mul, pow_mul]
    calc 2 ^ 16 * (2 ^ k1) ^ 7 * (2 ^ Nat.log 2 (d + 1)) ^ 6 ≤ 10 ^ 10 * M_in ^ 7 * M_in ^ 6 :=
          Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hp1 7))
            (Nat.pow_le_pow_left hp2 6)
      _ = 10 ^ 10 * M_in ^ 13 := by ring
      _ ≤ 10 ^ 10 * M_in ^ 20 := Nat.mul_le_mul_left _ (hM_pow (by decide))
  have hM1 : M_in ≤ M_in ^ 20 := (by simpa only [pow_one] using hM_pow (by decide : 1 ≤ 20))
  have
   h1_20 : 1 ≤ M_in ^ 20 := Nat.one_le_pow 20 M_in hM_pos
  have hId20 : n + d ≤ M_in ^ 20 :=
   (by omega : n + d ≤ M_in).trans hM1
  linarith only [hterm1, hterm2, hId20, h1_20]
private theorem fastOV_batch_bound {n d s1 N k S_aghp kBlk dThin k0 n0 M_in : ℕ} (hM_eq : n + d + 2
  = M_in) (hN_le_2n : N ≤ 2 * n) (hs1_le_n : s1 ≤ n) (hk_le_n : k ≤ n) (h2k_le_M : 2 ^ k ≤ M_in)
  (hS_le_M : S_aghp ≤ M_in) (h10L_M4 : 10 ^ (10 * kBlk) ≤ 2 * 10 ^ 12 * M_in ^ 4) (hdT_M : dThin ≤ 8
  * M_in) (hk0 : k0 = K0 (10 * kBlk) kBlk) (hn0 : n0 = N0 (10 * kBlk) kBlk) : 32 * (10 ^ (10 * kBlk)
  * ((7 ^ (10 * kBlk) * 2 ^ k) * (7 ^ (10 * kBlk) * 2 ^ k))) + 32 * 10 ^ (10 * kBlk) + dThin * (2 ^
  k * 2 ^ k) + k0 * n0 + (3 * 2 ^ k + S_aghp + 2 * ((N + 1) * s1) + 2 * dThin + n + N + d + k + 64)
  ≤ 10 ^ 45 * M_in ^ 20 := by
  have hM_pos : 1 ≤ M_in := (by omega)
  have hM_pow : ∀ {a b : ℕ}, a ≤ b → M_in ^ a ≤ M_in ^ b :=
   fun h => Nat.pow_le_pow_right hM_pos h
  have h7L_M4 : 7 ^ (10 * kBlk) ≤ 2 * 10 ^ 12 * M_in ^ 4 :=
   (Nat.pow_le_pow_left (by decide) _).trans h10L_M4
  have h7A : 7 ^ (10 * kBlk) * 2 ^ k ≤ 2 * 10 ^
   12 * M_in ^ 5 := (calc
    7 ^ (10 * kBlk) * 2 ^ k ≤ (2 * 10 ^ 12 * M_in ^ 4) * M_in := Nat.mul_le_mul h7L_M4 h2k_le_M
    _ = 2 * 10 ^ 12 * M_in ^ 5 := (by ring))
  have hbig : 32 * (10 ^ (10 * kBlk) * ((7 ^ (10 * kBlk) * 2 ^ k) * (7 ^ (10 * kBlk) * 2 ^ k))) ≤
      256 * 10 ^ 36 * M_in ^ 20 := by
    have h1 := Nat.mul_le_mul h10L_M4 (Nat.mul_le_mul h7A h7A)
    have h2 : (2 * 10 ^ 12 * M_in ^ 4) *
     ((2 * 10 ^ 12 * M_in ^ 5) * (2 * 10 ^ 12 * M_in ^ 5)) = 8 * 10 ^ 36 * M_in ^ 14 := (by ring)
    rw [h2] at h1
    calc 32 * _ ≤ 32 * (8 * 10 ^ 36 * M_in ^ 14) := Nat.mul_le_mul_left 32 h1
      _ = 256 * 10 ^ 36 * M_in ^ 14 := by ring
      _ ≤ 256 * 10 ^ 36 * M_in ^ 20 := Nat.mul_le_mul_left _ (hM_pow (by decide))
  have h10L_20 : 32 * 10 ^ (10 * kBlk) ≤ 64 * 10 ^ 12 * M_in ^ 20 := (calc
    32 * 10 ^ (10 * kBlk) ≤ 32 * (2 * 10 ^ 12 * M_in ^ 4) := Nat.mul_le_mul_left 32 h10L_M4
    _ = 64 * 10 ^ 12 * M_in ^ 4 := (by ring)
    _ ≤ 64 * 10 ^ 12 * M_in ^ 20 := Nat.mul_le_mul_left _ (hM_pow (by decide)))
  have hdT_2k : dThin
   * (2 ^ k * 2 ^ k) ≤ 8 * M_in ^ 20 := (calc
    dThin * (2 ^ k * 2 ^ k) ≤ (8 * M_in) * (M_in * M_in) :=
      Nat.mul_le_mul hdT_M (Nat.mul_le_mul h2k_le_M h2k_le_M)
    _ = 8 * M_in ^ 3 := (by ring)
    _ ≤ 8 * M_in ^ 20 := Nat.mul_le_mul_left 8 (hM_pow (by decide)))
  have hk0n0_20 : k0 * n0 ≤ 2 * 10 ^ 12 * M_in ^ 20 := by
    have h1 : k0 * n0 = bandSize (10 * kBlk) kBlk := (by rw [hk0, hn0]; rfl)
    have h2 : bandSize (10 * kBlk) kBlk ≤ 10 ^ (10 * kBlk) := by
      have hk0_le : K0 (10 * kBlk) kBlk ≤ 2 ^ (10 * kBlk) := (Nat.sqrt_le_self _).trans
       (Nat.choose_le_two_pow _ _)
      have hn0_le : N0 (10 * kBlk) kBlk ≤ 3 ^ (10 * kBlk) :=
       Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      calc bandSize (10 * kBlk) kBlk ≤ 2 ^ (10 * kBlk) * 3 ^ (10 * kBlk) :=
            Nat.mul_le_mul hk0_le hn0_le
        _ = 6 ^ (10 * kBlk) := (Nat.mul_pow 2 3 _).symm
        _ ≤ 10 ^ (10 * kBlk) := Nat.pow_le_pow_left (by decide) _
    rw [h1]
    exact (h2.trans h10L_M4).trans (Nat.mul_le_mul_left _ (hM_pow (by decide)))
  have hNs1_20 : (N + 1) * s1 ≤ 4 * M_in ^ 20 := (calc
    (N + 1) * s1 ≤ (3 * M_in) * M_in := Nat.mul_le_mul (by omega) (by omega)
    _ = 3 * M_in ^ 2 := (by ring)
    _ ≤ 4 * M_in ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 4 * M_in ^ 20 := Nat.mul_le_mul_left 4 (hM_pow (by decide)))
  have hM1 : M_in ≤ M_in ^ 20 :=
   (by simpa only [pow_one] using hM_pow (by decide : 1 ≤ 20))
  have h1_20 : 1 ≤ M_in ^ 20 :=
   Nat.one_le_pow 20 M_in hM_pos
  have hrest : 3 * 2 ^ k + S_aghp + 2 * ((N + 1) * s1) + 2 * dThin +
   n + N + d + k + 64 ≤ 100 * M_in ^ 20 := (by
   have hsum_lin : n + N + d + k ≤ 5 * M_in := (by omega); linarith only [h2k_le_M, hS_le_M,
    hNs1_20, hdT_M, hsum_lin, hM1, h1_20])
  have htot_45 : 256 * 10 ^ 36 * M_in ^ 20 + 64 * 10 ^ 12
   * M_in ^ 20 + 8 * M_in ^ 20 + 2 * 10 ^ 12 * M_in ^ 20 + 100 * M_in ^ 20 ≤ 10 ^ 45 * M_in ^ 20 :=
   (calc
    _ = (256 * 10 ^ 36 + 64 * 10 ^ 12 + 8 + 2 * 10 ^ 12 + 100) * M_in ^ 20 := (by ring)
    _ ≤ 10 ^ 45 * M_in ^ 20 := Nat.mul_le_mul_right _ (by decide))
  linarith only [hbig, h10L_20,
   hdT_2k, hk0n0_20, hrest, htot_45]
private theorem fastOV_prep_bounds {n d k1 tParam m k s1 N dThin kBlk : ℕ}
    (hs1 : s1 = 2 ^ k1) (hN_ge16 : 16 ≤ N) (hN_le_2n : N ≤ 2 * n)
    (hLn_ge : 2000000 ≤ Nat.log 2 n) (hpow_Ln : 2 ^ Nat.log 2 n ≤ n)
    (hk1_le : k1 ≤ Nat.log 2 n / 3600) (hm : m = 2 * 3 ^ tParam)
    (h2m_le : 2 * m ≤ Nat.log 2 n / 400)
    (hk_le_Ln : k ≤ Nat.log 2 n) (hd1_pow100 : d + 1 ≤ 2 ^ (Nat.log 2 n / 100))
    (h10kB_Ln : 10 * kBlk ≤ Nat.log 2 n + 11)
    (h10pow : 10 ^ (10 * kBlk) ≤ 4 * 10 ^ 10 * (10 * kBlk + 1) * N ^ 2)
    (hD_le_4N : dThin ≤ 4 * N) :
    let L_n := Nat.log 2 n
    let M_in := n + d + 2
    (2 * k1 + 300 * (L_n + k1 + Nat.log 2 (d + 1) + 16) ^ 2 ≤
      2702 * (L_n + 16) ^ 2 * (s1 * (N * N))) ∧
    (d + 5 * dThin + 4 * (k + 1) + N * dThin + dThin * N + 5 * 10 ^ (10 * kBlk) + N * N ≤
      10 ^ 13 * (n + 2) ^ 4 + 2 * d + 128) ∧
    2 ^ k ≤ M_in ∧ 2 ^ (2 * m) ≤ M_in ∧ 10 ^ (10 * kBlk) ≤ 2 * 10 ^ 12 * M_in ^ 4 ∧
    dThin ≤ 8 * M_in ∧ 10 ^ 45 * M_in ^ 20 ≤ M_in ^ 180 := by
  intro L_n M_in
  have hs1_pos : 0 < s1 := hs1 ▸ Nat.two_pow_pos k1
  have hLn_le_n : L_n ≤ n := Nat.log_le_self 2 n
  have hM_ge2 : 2 ≤ M_in := by omega
  have hM_pos : 1 ≤ M_in := by omega
  have h10_45 : 10 ^ 45 * M_in ^ 20 ≤ M_in ^ 180 := by
    have h1 : (10 : ℕ) ^ 45 ≤ 2 ^ 160 := by decide
    have h2 : 2 ^ 160 ≤ M_in ^ 160 := Nat.pow_le_pow_left hM_ge2 160
    calc 10 ^ 45 * M_in ^ 20 ≤ M_in ^ 160 * M_in ^ 20 := Nat.mul_le_mul_right _ (h1.trans h2)
      _ = M_in ^ 180 := (pow_add M_in 160 20).symm
  have hw1_early : 2 * k1 + 300 * (L_n + k1 + Nat.log 2 (d + 1) + 16) ^ 2 ≤
      2702 * (L_n + 16) ^ 2 * (s1 * (N * N)) := by
    have hlgd_Ln : Nat.log 2 (d + 1) ≤ L_n := by
      have h1 : d + 1 ≤ 2 ^ L_n := hd1_pow100.trans (Nat.pow_le_pow_right (by decide) (by omega))
      calc Nat.log 2 (d + 1) ≤ Nat.log 2 (2 ^ L_n) := Nat.log_mono_right h1
        _ = L_n := Nat.log_pow (by decide) L_n
    generalize Nat.log 2 (d + 1) = lgd1 at hlgd_Ln ⊢
    have hsq : (L_n + k1 + lgd1 + 16) ^ 2 ≤ 9 * (L_n + 16) ^ 2 := calc
      _ ≤ (3 * (L_n + 16)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 9 * (L_n + 16) ^ 2 := by ring
    have hsN_pos : 1 ≤ s1 * (N * N) := Nat.mul_pos hs1_pos (Nat.mul_pos (by omega) (by omega))
    have hk1_sq : 2 * k1 ≤ 2 * (L_n + 16) ^ 2 := calc
      2 * k1 ≤ 2 * (L_n + 16) := by omega
      _ ≤ 2 * (L_n + 16) ^ 2 := Nat.mul_le_mul_left 2 (by rw [sq]; exact Nat.le_mul_self _)
    exact (by linarith only [hk1_sq, hsq] : 2 * k1 + 300 * (L_n + k1 + lgd1 + 16) ^ 2 ≤
      2702 * (L_n + 16) ^ 2).trans (Nat.le_mul_of_pos_right _ hsN_pos)
  have hprod_fr : d + 5 * dThin + 4 * (k + 1) + N * dThin + dThin * N + 5 * 10 ^ (10 * kBlk) +
      N * N ≤ 10 ^ 13 * (n + 2) ^ 4 + 2 * d + 128 := by
    have hN2 : N ^ 2 ≤ 4 * (n + 2) ^ 2 := calc
      N ^ 2 ≤ (2 * (n + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (n + 2) ^ 2 := by ring
    have h5_10 : 5 * 10 ^ (10 * kBlk) ≤ 5 * 10 ^ 12 * (n + 2) ^ 4 := by
      have h1 : 10 ^ (10 * kBlk) ≤ 4 * 10 ^ 10 * (n + 12) * (4 * (n + 2) ^ 2) :=
        h10pow.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hN2)
      have h3 : 4 * 10 ^ 10 * (n + 12) * (4 * (n + 2) ^ 2) ≤ 4 * 10 ^ 10 * (5 * (n + 2)) *
          (4 * (n + 2) ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      have h4 : 4 * 10 ^ 10 * (5 * (n + 2)) * (4 * (n + 2) ^ 2) = 80 * 10 ^ 10 * (n + 2) ^ 3 := by
        ring
      have h6 := h1.trans h3; rw [h4] at h6
      have h5 : (n + 2) ^ 3 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h7 : 5 * (80 * 10 ^ 10 * (n + 2) ^ 4) ≤ 5 * 10 ^ 12 * (n + 2) ^ 4 :=
        Nat.mul_le_mul_right _ (by decide : 5 * (80 * 10 ^ 10) ≤ 5 * 10 ^ 12) |> fun h => by
          simpa only [Nat.mul_assoc] using h
      exact (Nat.mul_le_mul_left 5 h6).trans ((Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _
        h5)).trans h7)
    have hdT_le : dThin ≤ 8 * (n + 2) := by omega
    have hNdT_le : N * dThin ≤ 16 * (n + 2) ^ 2 := calc
      N * dThin ≤ (2 * (n + 2)) * (8 * (n + 2)) := Nat.mul_le_mul (by omega) hdT_le
      _ = 16 * (n + 2) ^ 2 := by ring
    have hsq_le4 : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hlin_le4 : n + 2 ≤ (n + 2) ^ 4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (by decide : 1 ≤ 4)
    have hcomm : dThin * N = N * dThin := Nat.mul_comm _ _
    have hNN_sq : N * N = N ^ 2 := (sq N).symm
    linarith only [h5_10, hdT_le, hNdT_le, hsq_le4, hlin_le4, hcomm, hNN_sq, hN2, hk_le_Ln,
      hLn_le_n]
  have h10L_M4 : 10 ^ (10 * kBlk) ≤ 2 * 10 ^ 12 * M_in ^ 4 := by
    have h2 : N ^ 2 ≤ 4 * M_in ^ 2 := calc
      N ^ 2 ≤ (2 * M_in) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * M_in ^ 2 := by ring
    have h3 := h10pow.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 10 * kBlk + 1 ≤
      12 * M_in)) h2)
    have h4 : 4 * 10 ^ 10 * (12 * M_in) * (4 * M_in ^ 2) = (192 * 10 ^ 10) * M_in ^ 3 := by ring
    rw [h4] at h3
    exact h3.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hM_pos (by decide)))
  refine ⟨hw1_early, hprod_fr, (Nat.pow_le_pow_right (by decide) hk_le_Ln).trans
    (hpow_Ln.trans (by omega)), ?_, h10L_M4, by omega, h10_45⟩
  exact (Nat.pow_le_pow_right (by decide) (by omega : 2 * m ≤ L_n)).trans (hpow_Ln.trans (by omega))

private theorem fastOV_prep_fits {w n d m k dThin M sfr : ℕ}
    (h2m_le : 2 * m ≤ Nat.log 2 n / 400) (hk_le_Ln : k ≤ Nat.log 2 n)
    (hpow_Ln : 2 ^ Nat.log 2 n ≤ n) (hdT_M : dThin ≤ 8 * (n + d + 2))
    (hM_le_D : M ≤ dThin) (h10_45 : 10 ^ 45 * (n + d + 2) ^ 20 ≤ (n + d + 2) ^ 180)
    (hfit : Fits w ((n + d + 2) ^ 180 + 2 * sfr)) :
    Fits w (2 ^ k * (2 ^ m * 2 ^ m + 4) + 4 * 2 ^ m + sfr + 2 * dThin + d + m + k + 32) ∧
    Fits w (sfr + 2) ∧
    Fits w (2 * 2 ^ k + sfr + 2 * dThin + n + d + k + 16) ∧
    Fits w M := by
  set M_in := n + d + 2
  have hM_pos : 1 ≤ M_in := by omega
  have hM1 : M_in ≤ M_in ^ 20 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hM_pos (by decide : 1 ≤ 20)
  have h1_20 : 1 ≤ M_in ^ 20 := Nat.one_le_pow 20 M_in hM_pos
  have h2k_le_M : 2 ^ k ≤ M_in :=
    (Nat.pow_le_pow_right (by decide) hk_le_Ln).trans (hpow_Ln.trans (by omega))
  have hp2m_M : 2 ^ m ≤ M_in :=
    (Nat.pow_le_pow_right (by decide) (by omega : m ≤ Nat.log 2 n)).trans (hpow_Ln.trans (by omega))
  have hLn_le_n : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hsf0 := Nat.zero_le sfr
  have hmul1 : 2 ^ k * (2 ^ m * 2 ^ m + 4) ≤ M_in * (M_in * M_in + 4) :=
    Nat.mul_le_mul h2k_le_M (Nat.add_le_add_right (Nat.mul_le_mul hp2m_M hp2m_M) 4)
  have hM3 : M_in * (M_in * M_in + 4) ≤ 5 * M_in ^ 20 :=
    (by nlinarith only [Nat.one_le_pow 2 M_in hM_pos] : _ ≤ 5 * M_in ^ 3).trans
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right hM_pos (by decide)))
  have hsum1 : 5 * M_in ^ 20 + 23 * M_in + 32 ≤ 10 ^ 45 * M_in ^ 20 := by linarith only [hM1, h1_20]
  have h2m_M : m ≤ M_in := by omega
  have hk_M : k ≤ M_in := by omega
  have hd_M : d ≤ M_in := by omega
  have hP2 : 2 ≤ M_in ^ 180 :=
    (by decide : 2 ≤ 10 ^ 45 * 1).trans ((Nat.mul_le_mul_left _ h1_20).trans h10_45)
  have hn_M : n ≤ M_in := by omega
  have hsum2 : 2 * 2 ^ k + 2 * dThin + n + d + k + 16 ≤ 10 ^ 45 * M_in ^ 20 := by
    linarith only [h2k_le_M, hdT_M, hM1, h1_20, hn_M, hd_M, hk_M]
  have h8 : 8 * M_in ≤ 10 ^ 45 * M_in ^ 20 :=
    (Nat.mul_le_mul_left 8 hM1).trans (Nat.mul_le_mul_right _ (by decide))
  have hMp := hM_le_D.trans (hdT_M.trans (h8.trans h10_45))
  exact ⟨hfit.of_le (by linarith only [hmul1, hM3, hsum1, h10_45, hsf0, hdT_M, h2k_le_M, hp2m_M,
      h2m_M, hk_M, hd_M]),
    hfit.of_le (by linarith only [hP2, hsf0]),
    hfit.of_le (by linarith only [hsum2, h10_45, hsf0]),
    hfit.of_le (by linarith only [hMp, hsf0])⟩

private theorem fastOV_prep_stage_spec {w : ℕ} (tParam : ℕ) (f : FastOVArgs) (a : FastSetupA)
    (b : FastSetupB) (I : ChanOVInstance) (s : Memory.State) (hn : f.n = I.n) (hd : f.d = I.d)
    (ha_s1 : a.s1 = 2 ^ f.k1) (ha_m : a.m = 2 * 3 ^ tParam) (ha_p2m : a.pow2m = 2 ^ a.m)
    (ha_poly : a.modPoly = 2 ^ a.m + 2 ^ (a.m / 2) + 1) (ha_2k : a.mod2k = 2 ^ a.k)
    (hn_cov : I.n ≤ a.s1 * a.N) (hM_le_D : monomialCount I.d a.k ≤ b.dThin)
    (h2m_le : 2 * a.m ≤ Nat.log 2 I.n / 400) (hk_le_Ln : a.k ≤ Nat.log 2 I.n)
    (hpow_Ln : 2 ^ Nat.log 2 I.n ≤ I.n) (hdT_M : b.dThin ≤ 8 * (I.n + I.d + 2))
    (h10_45 : 10 ^ 45 * (I.n + I.d + 2) ^ 20 ≤ (I.n + I.d + 2) ^ 180)
    (hdisjL : f.leftBase + I.n * I.d ≤ f.outHeader) (hdisjR : f.rightBase + I.n * I.d ≤ f.outHeader)
    (hout_wb : f.outHeader + 1 + I.n ≤ f.workBase)
    (hprod_fr : f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1) + b.dThin + b.dThin +
      b.dThin + (a.k + 1) + (a.k + 1) + a.N * b.dThin + b.dThin * a.N + 5 * (10 * b.pow10Prev) +
      a.N * a.N ≤ s.frontier)
    (hmemL : ∀ (i : Fin I.n) (coord : Fin I.d),
      s.mem (f.leftBase + (i.val * I.d + coord.val)) = ((I.left[i.val]'i.isLt) coord).toNat)
    (hmemR : ∀ (j : Fin I.n) (coord : Fin I.d),
      s.mem (f.rightBase + (j.val * I.d + coord.val)) = ((I.right[j.val]'j.isLt) coord).toNat)
    (hfit : Fits w ((I.n + I.d + 2) ^ 180 + 2 * s.frontier)) :
    let muBase := f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1)
    let mvScratch := muBase + b.dThin
    let matLBase := mvScratch + b.dThin + b.dThin + (a.k + 1) + (a.k + 1)
    let matRBase := matLBase + a.N * b.dThin
    let bmu : BuildMuArgs := ⟨a.m, f.d, a.k, a.pow2m, a.modPoly, a.mod2k, b.dThin, f.workBase⟩
    let mMon := (Memory.spec 0).clientResult s (buildMuCoeffProg bmu)
    let st1 := (Memory.spec 0).clientState s (buildMuCoeffProg bmu)
    let s2 := (Memory.spec 0).clientState st1 (zeroFillProg (matRBase, b.dThin * a.N))
    let ar : AccumRightArgs := ⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon, b.dThin,
      muBase, mvScratch⟩
    let c1 := (a.pow2m * a.pow2m + 2) * ((f.d + 1) * ((4 * a.k + 2) * monomialCount f.d a.k +
      5 * a.k + 12) + 3 * monomialCount f.d a.k + 4)
    let c2 := b.dThin * a.N
    let c3 := ((I.d + 1) * ((4 * a.k + 2) * mMon + 5 * a.k + 8) + 4 * mMon) * I.n
    mMon = monomialCount I.d a.k ∧ Fits w mMon ∧ BuildMuSafe w bmu s ∧
    ZeroFillSafe w (matRBase, b.dThin * a.N) st1 ∧
    iterationSafe accumRightStep AccumRightStepSafe w ar f.n 0 s2 ∧
    Memory.FramedTriple w s (do
        let mMon ← buildMuCoeffProg bmu
        zeroFillProg (matRBase, b.dThin * a.N)
        let _ ← iterate accumRightStep ⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon, b.dThin,
          muBase, mvScratch⟩ f.n 0
        pure mMon) (c1 + (c2 + c3)) (Set.Ico f.outHeader s.frontier)
      fun res s3 => res = mMon ∧ s3.frontier = s.frontier ∧
        (∀ (i : Fin I.n) (coord : Fin I.d),
          s3.mem (f.leftBase + (i.val * I.d + coord.val)) = ((I.left[i.val]'i.isLt) coord).toNat) ∧
        (∀ u < b.dThin, ∀ J < a.N, s3.mem (matRBase + (u * a.N + J)) < 2 ^ a.k) ∧
        (∀ u (hu : u < monomialCount I.d a.k), ∀ J < a.N, s3.mem (matRBase + (u * a.N + J)) ≡
          ∑ b' : Fin I.n, (if b'.val / a.s1 = J then
            (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff]; exact hu) *
            (monomialVec I.d a.k (I.right[b'.val]'b'.isLt))[u]'(by
              rw [length_monomialVec]; exact hu)
            else 0) [MOD 2 ^ a.k]) ∧
        (∀ u, monomialCount I.d a.k ≤ u → u < b.dThin → ∀ J < a.N,
          s3.mem (matRBase + (u * a.N + J)) = 0) := by
  intro muBase mvScratch matLBase matRBase bmu mMon st1 s2 ar c1 c2 c3
  obtain ⟨hfit_bmu, hfit_zf, hfit_ar, hfit_M⟩ :=
    fastOV_prep_fits h2m_le hk_le_Ln hpow_Ln hdT_M hM_le_D h10_45 hfit
  have hM_f : monomialCount f.d a.k = monomialCount I.d a.k := by rw [hd]
  obtain ⟨hbmu_s, hbmu_tr⟩ := buildMuCoeffProg_spec tParam bmu s ha_m ha_p2m ha_poly ha_2k
    (by dsimp only [bmu]; rw [hM_f]; exact hM_le_D)
    (by dsimp only [bmu]; rw [hM_f]; omega)
    (by dsimp only [bmu]; rw [hd]; exact hfit_bmu)
  obtain ⟨_, _, hmod_bmu, hs1_fr, hmMon_eq, hs1_mu⟩ := framedTriple_iff_realization.mp hbmu_tr
  generalize hmMon_def : (Memory.spec 0).clientResult s (buildMuCoeffProg bmu) = mMon' at hmMon_eq
  generalize hs1_def : (Memory.spec 0).clientState s (buildMuCoeffProg bmu) = st1'
    at hmod_bmu hs1_fr hs1_mu
  dsimp only [bmu] at hmMon_eq hs1_mu
  have hmMon_M : mMon' = monomialCount I.d a.k := hmMon_eq.trans hM_f
  have hmatR_fr : matRBase + b.dThin * a.N ≤ s.frontier := by
    dsimp only [matRBase, matLBase, mvScratch, muBase] at hprod_fr ⊢; omega
  obtain ⟨hzf_s, hzf_tr⟩ := zeroFillProg_spec matRBase (b.dThin * a.N) st1'
    (by rw [hs1_fr]; exact hmatR_fr) (hfit_zf.of_le (by omega))
  obtain ⟨_, _, hmod_zf, hs2_fr, hs2_matR0⟩ := framedTriple_iff_realization.mp hzf_tr
  generalize hs2_def : (Memory.spec 0).clientState st1' (zeroFillProg (matRBase, b.dThin * a.N)) =
    s2' at hmod_zf hs2_fr hs2_matR0
  have hs2_fr_eq : s2'.frontier = s.frontier := hs2_fr.trans hs1_fr
  let ar' : AccumRightArgs := ⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon', b.dThin,
    muBase, mvScratch⟩
  have hs2_memR : ∀ (j : Fin I.n) (coord : Fin I.d), s2'.mem (f.rightBase +
      (j.val * I.d + coord.val)) = ((I.right[j.val]'j.isLt) coord).toNat := fun j coord => by
    have hlt := grid_idx_lt j.isLt coord.isLt
    rw [hmod_zf.2 _ (by rw [hs1_fr]; omega)
        (by dsimp only [matRBase, matLBase, mvScratch, muBase]; simp; omega),
      hmod_bmu.2 _ (by omega) (by dsimp only [bmu]; simp; omega)]
    exact hmemR j coord
  have hs2_mu : ∀ u (hu : u < mMon'), s2'.mem (muBase + u) =
      (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff, ← hmMon_M]; exact hu) := fun u hu => by
    rw [hmod_zf.2 _ (by rw [hs1_fr]; omega)
      (by dsimp only [matRBase, matLBase, mvScratch]; simp; omega)]
    dsimp only [muBase]; rw [hs1_mu u (hmMon_eq ▸ hu)]; exact list_getElem_eq_of_eq (by rw [hd])
  obtain ⟨har_s, har_tr⟩ := accumRight_spec tParam ar' I s2' hd
    (by dsimp only [ar']; rw [ha_s1]; exact Nat.two_pow_pos f.k1)
    hn_cov ha_2k hmMon_M (by dsimp only [ar']; rw [hmMon_M]; exact hM_le_D)
    (by dsimp only [ar', muBase]; omega)
    (by dsimp only [ar', mvScratch]; omega)
    (by dsimp only [ar', matRBase, matLBase, mvScratch]; rw [hs2_fr_eq]; omega)
    hs2_memR hs2_mu hs2_matR0 (by dsimp only [ar']; rw [hs2_fr_eq]; exact hfit_ar)
  have har_s' : iterationSafe accumRightStep AccumRightStepSafe w ar' f.n 0 s2' := by rwa [hn]
  have har_tr' := har_tr; conv at har_tr' => pattern (iterate accumRightStep ar' _ 0); rw [← hn]
  have hmM_fit : Fits w mMon' := hmMon_M ▸ hfit_M
  refine ⟨by dsimp only [mMon]; rw [hmMon_def]; exact hmMon_M,
    by dsimp only [mMon]; rw [hmMon_def]; exact hmM_fit, hbmu_s,
    by dsimp only [st1]; rw [hs1_def]; exact hzf_s,
    by dsimp only [ar, s2, st1, mMon]; rw [hmMon_def, hs1_def, hs2_def]; exact har_s', ?_⟩
  refine Memory.FramedTriple.seq (c₂ := c2 + c3) hbmu_tr
    (Set.Ico_subset_Ico (by dsimp only [bmu]; omega) (by dsimp only [bmu]; rw [hM_f]; omega)) ?_
  rw [hmMon_def, hs1_def]
  refine Memory.FramedTriple.seq (c₂ := c3) hzf_tr
    (Set.Ico_subset_Ico (by dsimp only [matRBase, matLBase, mvScratch, muBase]; omega) (by omega))
    ?_
  rw [hs2_def]
  refine (Memory.FramedTriple.call har_tr'
    (Set.Ico_subset_Ico (by dsimp only [ar', mvScratch, muBase]; omega)
      (by dsimp only [ar', mvScratch, muBase]; omega))
    fun _ s3 ⟨hs3_fr, hs3_lt, hs3_mod, hs3_zero⟩ hmod_ar =>
      Memory.FramedTriple.pure (c := 0) ⟨hmMon_def.symm, hs3_fr.trans hs2_fr_eq,
        fun i coord => by
          have hlt := grid_idx_lt i.isLt coord.isLt
          rw [hmod_ar.2 _ (by rw [hs2_fr_eq]; omega)
              (by dsimp only [ar', mvScratch, muBase]; simp; omega),
            hmod_zf.2 _ (by rw [hs1_fr]; omega)
              (by dsimp only [matRBase, matLBase, mvScratch, muBase]; simp; omega),
            hmod_bmu.2 _ (by omega) (by dsimp only [bmu]; simp; omega)]
          exact hmemL i coord,
        hs3_lt,
        fun u hu J hJ => hs3_mod u (by dsimp only [ar']; rwa [hmMon_M]) J hJ,
        fun u hMu hu J hJ => hs3_zero u (by dsimp only [ar']; rwa [hmMon_M]) hu J hJ⟩).mono
    (by dsimp only [ar', c3, mMon]; rw [hmMon_def]; omega) fun _ _ => id

private theorem fastOV_batch_stage_spec {w : ℕ} (tParam : ℕ) (f : FastOVArgs) (a : FastSetupA)
    (b : FastSetupB) (I : ChanOVInstance) (s s3 : Memory.State) (hn : f.n = I.n) (hd : f.d = I.d)
    (ha_s1 : a.s1 = 2 ^ f.k1) (ha_m : a.m = 2 * 3 ^ tParam) (ha_S : a.S_aghp = 2 ^ (2 * a.m))
    (ha_k : a.k = f.k1 + 2 * a.m + 1) (ha_2k : a.mod2k = 2 ^ a.k)
    (hkB1 : 1 ≤ b.kBlk) (hN_pos : 0 < a.N) (hN_band : a.N ≤ bandSize (10 * b.kBlk) b.kBlk)
    (hdT_r1 : b.dThin = D b.kBlk) (hk0_r1 : b.k0 = K0 (10 * b.kBlk) b.kBlk)
    (hn0_r1 : b.n0 = N0 (10 * b.kBlk) b.kBlk) (hp2L_r2 : b.pow2L = 2 ^ (10 * b.kBlk))
    (hp7L_r2 : b.pow7L = 7 ^ (10 * b.kBlk)) (hp10P_r2 : b.pow10Prev = 10 ^ (10 * b.kBlk - 1))
    (hn_cov : I.n ≤ a.s1 * a.N) (hbias : 2 * a.s1 * ((I.d - 1) * 2 ^ a.m) < a.S_aghp)
    (hM_le_D : monomialCount I.d a.k ≤ b.dThin) (hN_le_2n : a.N ≤ 2 * I.n)
    (hs1_le_n : a.s1 ≤ I.n) (hk_le_Ln : a.k ≤ Nat.log 2 I.n)
    (h2k_le_M : 2 ^ a.k ≤ I.n + I.d + 2) (hS_le_M : 2 ^ (2 * a.m) ≤ I.n + I.d + 2)
    (h10L_M4 : 10 ^ (10 * b.kBlk) ≤ 2 * 10 ^ 12 * (I.n + I.d + 2) ^ 4)
    (hdT_M : b.dThin ≤ 8 * (I.n + I.d + 2))
    (h10_45 : 10 ^ 45 * (I.n + I.d + 2) ^ 20 ≤ (I.n + I.d + 2) ^ 180)
    (hdisjL : f.leftBase + I.n * I.d ≤ f.outHeader) (hout_wb : f.outHeader + 1 + I.n ≤ f.workBase)
    (h10Prev_eq : 10 * b.pow10Prev = 10 ^ (10 * b.kBlk))
    (hprod_fr : f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1) + b.dThin + b.dThin +
      b.dThin + (a.k + 1) + (a.k + 1) + a.N * b.dThin + b.dThin * a.N + 5 * (10 * b.pow10Prev) +
      a.N * a.N ≤ s.frontier)
    (mMon : ℕ) (hmMon_M : mMon = monomialCount I.d a.k) (hs3_fr_eq : s3.frontier = s.frontier)
    (hs3_memL : ∀ (i : Fin I.n) (coord : Fin I.d),
      s3.mem (f.leftBase + (i.val * I.d + coord.val)) = ((I.left[i.val]'i.isLt) coord).toNat)
    (hs3_lt : ∀ u < b.dThin, ∀ J < a.N,
      s3.mem (f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1) + b.dThin + b.dThin +
        b.dThin + (a.k + 1) + (a.k + 1) + a.N * b.dThin + (u * a.N + J)) < 2 ^ a.k)
    (hs3_mod : ∀ u (hu : u < monomialCount I.d a.k), ∀ J < a.N,
      s3.mem (f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1) + b.dThin + b.dThin +
        b.dThin + (a.k + 1) + (a.k + 1) + a.N * b.dThin + (u * a.N + J)) ≡
        ∑ b' : Fin I.n, (if b'.val / a.s1 = J then
          (muCoeff tParam I.d a.k)[u]'(by rw [length_muCoeff]; exact hu) *
          (monomialVec I.d a.k (I.right[b'.val]'b'.isLt))[u]'(by
            rw [length_monomialVec]; exact hu)
          else 0) [MOD 2 ^ a.k])
    (hfit : Fits w ((I.n + I.d + 2) ^ 180 + 2 * s.frontier)) :
    let muBase := f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1)
    let mvScratch := muBase + b.dThin
    let matLBase := mvScratch + b.dThin + b.dThin + (a.k + 1) + (a.k + 1)
    let matRBase := matLBase + a.N * b.dThin
    let rectScratch := matRBase + b.dThin * a.N
    let prodBase := rectScratch + 5 * (10 * b.pow10Prev)
    let bm : BatchMeta := ⟨f.leftBase, f.outHeader, f.n, f.d, a.k, a.s1, a.mod2k, a.S_aghp, mMon,
      mvScratch⟩
    let fr : FullRectArgs := ⟨a.N, b.kBlk, b.dThin, b.k0, b.n0, b.pow2L, b.pow7L, b.pow10Prev,
      matLBase, matRBase, rectScratch, prodBase⟩
    let s4 : Memory.State := ⟨Function.update s3.mem f.outHeader f.n, s3.frontier⟩
    let cBatch := a.N * b.dThin + ((I.d + 1) * ((4 * a.k + 2) * mMon + 5 * a.k + 8) + 3 * mMon) *
      a.N + ((100 * b.kBlk + 12) * 10 ^ (10 * b.kBlk) + 3 * (a.N * a.N)) + (a.N + 1) * a.N
    iterationSafe batchStep BatchStepSafe w (bm, fr) a.s1 0 s4 ∧
    Memory.FramedTriple w s3 (do
        Memory.write f.outHeader f.n
        let _ ← iterate batchStep (bm, fr) a.s1 0
        pure ()) ((cBatch * a.s1 + 0) + 1) (Set.Ico f.outHeader s.frontier)
      fun _ t => t.frontier = s.frontier ∧ outputList t.mem f.outHeader = I.perQueryCounts := by
  intro muBase mvScratch matLBase matRBase rectScratch prodBase bm fr s4 cBatch
  have h0_n := Nat.zero_le I.n; have h0_d := Nat.zero_le f.d; have h0_D := Nat.zero_le b.dThin
  have h0_k := Nat.zero_le a.k; have h0_ND := Nat.zero_le (a.N * b.dThin)
  have h0_DN := Nat.zero_le (b.dThin * a.N); have h0_10 := Nat.zero_le b.pow10Prev
  have h0_NN := Nat.zero_le (a.N * a.N)
  have hout_lt_fr : f.outHeader < s.frontier := by
    linarith only [hout_wb, hprod_fr, h0_n, h0_d, h0_D, h0_k, h0_ND, h0_DN, h0_10, h0_NN]
  have hs4_memL : ∀ (i : Fin I.n) (coord : Fin I.d),
      s4.mem (f.leftBase + (i.val * I.d + coord.val)) = ((I.left[i.val]'i.isLt) coord).toNat :=
    fun i c => by
      have hlt := grid_idx_lt i.isLt c.isLt
      change Function.update s3.mem f.outHeader f.n _ = _
      rw [Function.update_of_ne (Nat.ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hdisjL))]
      exact hs3_memL i c
  have hs4_matR : ∀ idx < b.dThin * a.N, s4.mem (matRBase + idx) = s3.mem (matRBase + idx) := by
    intro idx _
    change Function.update s3.mem f.outHeader f.n (matRBase + idx) = s3.mem (matRBase + idx)
    have h0_idx := Nat.zero_le idx
    rw [Function.update_of_ne (Nat.ne_of_gt (by
      dsimp only [matRBase, matLBase, mvScratch, muBase]
      linarith only [hout_wb, h0_n, h0_d, h0_D, h0_k, h0_ND, h0_idx]))]
  obtain ⟨hbat_s, hbat_tr⟩ := batchLoop_spec tParam f.k1 a.m bm fr I s4 hn hd ha_m ha_s1 ha_S ha_k
    ha_2k hmMon_M (by dsimp only [bm]; rw [hmMon_M]; exact hM_le_D) hkB1 hN_pos hN_band hdT_r1
    hk0_r1 hn0_r1 hp2L_r2 hp7L_r2 hp10P_r2 hn_cov hbias hdisjL
    (by dsimp only [bm, mvScratch, muBase]; linarith only [hout_wb, h0_d, h0_D, h0_k]) rfl rfl rfl
    (by dsimp only [fr, prodBase]; rw [h10Prev_eq])
    (by dsimp only [fr, s4]; rw [hs3_fr_eq]; exact hprod_fr)
    (by change Function.update s3.mem f.outHeader f.n f.outHeader = I.n
        rw [Function.update_self, hn])
    hs4_memL
    (fun u hu J hJ => by rw [hs4_matR _ (grid_idx_lt hu hJ)]; exact hs3_lt u hu J hJ)
    (fun u hu J hJ => by
      rw [hs4_matR _ (grid_idx_lt (lt_of_lt_of_le (hmMon_M ▸ hu) hM_le_D) hJ)]
      exact hs3_mod u (hmMon_M ▸ hu) J hJ)
    (hfit.of_le (by
      dsimp only [bm, fr, s4]; rw [hs3_fr_eq]
      have hbb' := (fastOV_batch_bound (n := I.n) (d := I.d) (s1 := a.s1) (N := a.N) (k := a.k)
        (S_aghp := a.S_aghp) (kBlk := b.kBlk) (dThin := b.dThin) (k0 := b.k0) (n0 := b.n0)
        rfl hN_le_2n hs1_le_n (hk_le_Ln.trans (Nat.log_le_self 2 I.n)) h2k_le_M (ha_S ▸ hS_le_M)
        h10L_M4 hdT_M hk0_r1 hn0_r1).trans h10_45
      generalize (I.n + I.d + 2) ^ 180 = B180 at hbb' ⊢
      have hsf0 := Nat.zero_le s.frontier
      linarith only [hbb', hsf0]))
  refine ⟨hbat_s, Memory.FramedTriple.write_bind_of_mem
    (k := fun _ => do let _ ← iterate batchStep (bm, fr) a.s1 0; pure ())
    (hs3_fr_eq.symm ▸ hout_lt_fr)
    (hfit.of_le (by
      have h0_Id := Nat.zero_le I.d
      have hM_le : f.n ≤ (I.n + I.d + 2) ^ 180 :=
        (by rw [hn]; linarith only [h0_Id] : f.n ≤ I.n + I.d + 2).trans
          (by simpa only [pow_one] using Nat.pow_le_pow_right
                (by linarith only [h0_n, h0_Id] : 1 ≤ I.n + I.d + 2) (by decide : 1 ≤ 180))
      exact hM_le.trans (Nat.le_add_right _ _)))
    (show f.outHeader ∈ Set.Ico f.outHeader s.frontier from ⟨le_rfl, hout_lt_fr⟩)
    (Memory.FramedTriple.call hbat_tr
      (Set.Ico_subset_Ico (Nat.le_succ f.outHeader) hprod_fr)
      fun _ t ⟨htfr, hout⟩ _ => Memory.FramedTriple.pure (c := 0) ⟨htfr.trans hs3_fr_eq, hout⟩)⟩

private theorem fastOV_body_spec {w : ℕ} (tParam : ℕ) (f : FastOVArgs) (a : FastSetupA)
    (b : FastSetupB) (I : ChanOVInstance) (s : Memory.State) (hn : f.n = I.n) (hd : f.d = I.d)
    (ha_s1 : a.s1 = 2 ^ f.k1)
    (ha_m : a.m = 2 * 3 ^ tParam) (ha_p2m : a.pow2m = 2 ^ a.m)
    (ha_poly : a.modPoly = 2 ^ a.m + 2 ^ (a.m / 2) + 1) (ha_S : a.S_aghp = 2 ^ (2 * a.m))
    (ha_k : a.k = f.k1 + 2 * a.m + 1) (ha_2k : a.mod2k = 2 ^ a.k)
    (hkB1 : 1 ≤ b.kBlk) (hN_ge16 : 16 ≤ a.N) (hN_le_2n : a.N ≤ 2 * I.n) (hs1_le_n : a.s1 ≤ I.n)
    (hN_band : a.N ≤ bandSize (10 * b.kBlk) b.kBlk)
    (hdT_r1 : b.dThin = D b.kBlk) (hk0_r1 : b.k0 = K0 (10 * b.kBlk) b.kBlk)
    (hn0_r1 : b.n0 = N0 (10 * b.kBlk) b.kBlk) (hp2L_r2 : b.pow2L = 2 ^ (10 * b.kBlk))
    (hp7L_r2 : b.pow7L = 7 ^ (10 * b.kBlk)) (hp10P_r2 : b.pow10Prev = 10 ^ (10 * b.kBlk - 1))
    (hLn_ge : 2000000 ≤ Nat.log 2 I.n) (hpow_Ln : 2 ^ Nat.log 2 I.n ≤ I.n)
    (hn_cov : I.n ≤ a.s1 * a.N) (hk1_le : f.k1 ≤ Nat.log 2 I.n / 3600)
    (h2m_le : 2 * a.m ≤ Nat.log 2 I.n / 400) (hk_le_Ln : a.k ≤ Nat.log 2 I.n)
    (hd1_pow100 : I.d + 1 ≤ 2 ^ (Nat.log 2 I.n / 100))
    (hbias : 2 * a.s1 * ((I.d - 1) * 2 ^ a.m) < a.S_aghp)
    (hM_le20 : monomialCount I.d a.k ≤ 2 ^ (Nat.log 2 I.n / 20))
    (hM_le_D : monomialCount I.d a.k ≤ b.dThin) (hD_le_4N : b.dThin ≤ 4 * a.N)
    (h10kB_Ln : 10 * b.kBlk ≤ Nat.log 2 I.n + 11)
    (h10pow : 10 ^ (10 * b.kBlk) ≤ 4 * 10 ^ 10 * (10 * b.kBlk + 1) * a.N ^ 2)
    (hdisjL : f.leftBase + I.n * I.d ≤ f.outHeader) (hdisjR : f.rightBase + I.n * I.d ≤ f.outHeader)
    (hout_wb : f.outHeader + 1 + I.n ≤ f.workBase)
    (hfr : f.workBase + 10 ^ 13 * (I.n + 2) ^ 4 + 2 * I.d + 128 ≤ s.frontier)
    (hmemL : ∀ (i : Fin I.n) (coord : Fin I.d),
      s.mem (f.leftBase + (i.val * I.d + coord.val)) = ((I.left[i.val]'i.isLt) coord).toNat)
    (hmemR : ∀ (j : Fin I.n) (coord : Fin I.d),
      s.mem (f.rightBase + (j.val * I.d + coord.val)) = ((I.right[j.val]'j.isLt) coord).toNat)
    (hfit : Fits w ((I.n + I.d + 2) ^ 180 + 2 * s.frontier)) :
    let muBase := f.workBase + f.d + b.dThin + b.dThin + (a.k + 1) + (a.k + 1)
    let mvScratch := muBase + b.dThin
    let matLBase := mvScratch + b.dThin + b.dThin + (a.k + 1) + (a.k + 1)
    let matRBase := matLBase + a.N * b.dThin
    let rectScratch := matRBase + b.dThin * a.N
    let prodBase := rectScratch + 5 * (10 * b.pow10Prev)
    let bmu : BuildMuArgs := ⟨a.m, f.d, a.k, a.pow2m, a.modPoly, a.mod2k, b.dThin, f.workBase⟩
    let mMon := (Memory.spec 0).clientResult s (buildMuCoeffProg bmu)
    let st1 := (Memory.spec 0).clientState s (buildMuCoeffProg bmu)
    let s2 := (Memory.spec 0).clientState st1 (zeroFillProg (matRBase, b.dThin * a.N))
    let ar : AccumRightArgs := ⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon, b.dThin,
      muBase, mvScratch⟩
    let s3 := (Memory.spec 0).clientState s2 (iterate accumRightStep ar f.n 0)
    let s4 : Memory.State := ⟨Function.update s3.mem f.outHeader f.n, s3.frontier⟩
    let bm : BatchMeta := ⟨f.leftBase, f.outHeader, f.n, f.d, a.k, a.s1, a.mod2k, a.S_aghp, mMon,
      mvScratch⟩
    let fr : FullRectArgs := ⟨a.N, b.kBlk, b.dThin, b.k0, b.n0, b.pow2L, b.pow7L, b.pow10Prev,
      matLBase, matRBase, rectScratch, prodBase⟩
    let budget := 10 ^ 15 * (Nat.log 2 I.n + 16) ^ 2 * (a.s1 * (a.N * a.N))
    Fits w prodBase ∧ Fits w mMon ∧ BuildMuSafe w bmu s ∧
    ZeroFillSafe w (matRBase, b.dThin * a.N) st1 ∧
    iterationSafe accumRightStep AccumRightStepSafe w ar f.n 0 s2 ∧
    iterationSafe batchStep BatchStepSafe w (bm, fr) a.s1 0 s4 ∧
    2 * f.k1 + 300 * (Nat.log 2 f.n + f.k1 + Nat.log 2 (f.d + 1) + 16) ^ 2 +
      2 * fastOVBodyWork ((f, a), b) s + 64 ≤ budget ∧
    Memory.FramedTriple w s (fastOVBodyProg ((f, a), b)) budget (Set.Ico f.outHeader s.frontier)
      fun _ t => t.frontier = s.frontier ∧ outputList t.mem f.outHeader = I.perQueryCounts := by
  intro muBase mvScratch matLBase matRBase rectScratch prodBase bmu mMon st1 s2 ar s3 s4 bm fr
    budget
  obtain ⟨hw1_early, hprod_sz, h2k_le_M, hS_le_M, h10L_M4, hdT_M, h10_45⟩ :=
    fastOV_prep_bounds (n := I.n) (d := I.d) (k1 := f.k1) (tParam := tParam) (m := a.m) (k := a.k)
      (s1 := a.s1) (N := a.N) (dThin := b.dThin) (kBlk := b.kBlk) ha_s1 hN_ge16 hN_le_2n hLn_ge
      hpow_Ln hk1_le ha_m h2m_le hk_le_Ln hd1_pow100 h10kB_Ln h10pow hD_le_4N
  have h10Prev_eq : 10 * b.pow10Prev = 10 ^ (10 * b.kBlk) := by
    rw [hp10P_r2, ← pow_succ', show 10 * b.kBlk - 1 + 1 = 10 * b.kBlk by omega]
  have hprod_fr : prodBase + a.N * a.N ≤ s.frontier := by
    dsimp only [prodBase, rectScratch, matRBase, matLBase, mvScratch, muBase]
    rw [h10Prev_eq, hd]; linarith only [hprod_sz, hfr]
  have hprod_fit : Fits w prodBase := hfit.of_le
    ((Nat.le_add_right prodBase (a.N * a.N)).trans
      (hprod_fr.trans ((Nat.le_mul_of_pos_left s.frontier (by decide)).trans
        (Nat.le_add_left _ _))))
  obtain ⟨hmMon_M, hmM_fit, hbmu_s, hzf_s, har_s', hprep_tr⟩ :=
    fastOV_prep_stage_spec tParam f a b I s hn hd ha_s1 ha_m ha_p2m ha_poly ha_2k hn_cov hM_le_D
      h2m_le hk_le_Ln hpow_Ln hdT_M h10_45 hdisjL hdisjR hout_wb hprod_fr hmemL hmemR hfit
  obtain ⟨_, _, _, hmMon_r, hs3_fr_eq, hs3_memL, hs3_lt, hs3_mod, _⟩ :=
    framedTriple_iff_realization.mp hprep_tr
  generalize hs3_def : (Memory.spec 0).clientState s (do
      let mMon ← buildMuCoeffProg bmu
      zeroFillProg (matRBase, b.dThin * a.N)
      let _ ← iterate accumRightStep ⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon, b.dThin,
        muBase, mvScratch⟩ f.n 0
      pure mMon) = s3' at hs3_fr_eq hs3_memL hs3_lt hs3_mod
  obtain ⟨hbat_s, hbat_tr⟩ := fastOV_batch_stage_spec tParam f a b I s s3' hn hd ha_s1 ha_m ha_S
    ha_k ha_2k hkB1 (by linarith only [hN_ge16]) hN_band hdT_r1 hk0_r1 hn0_r1 hp2L_r2 hp7L_r2
    hp10P_r2 hn_cov hbias hM_le_D hN_le_2n hs1_le_n hk_le_Ln h2k_le_M hS_le_M h10L_M4 hdT_M h10_45
    hdisjL hout_wb h10Prev_eq hprod_fr mMon hmMon_M hs3_fr_eq hs3_memL hs3_lt hs3_mod hfit
  obtain ⟨hw_raw, hc_raw⟩ := fastOV_work_and_cost_le (n := I.n) (d := I.d) (k1 := f.k1)
    (tParam := tParam) (m := a.m) (k := a.k) (s1 := a.s1) (N := a.N) (M := monomialCount I.d a.k)
    (dThin := b.dThin) (kBlk := b.kBlk) ha_s1 hN_ge16 hLn_ge hpow_Ln hn_cov hk1_le (ha_m ▸ h2m_le)
    ha_m ha_k hk_le_Ln hd1_pow100 hM_le20 h10kB_Ln h10pow hD_le_4N hw1_early
  have hp2m_sq : a.pow2m * a.pow2m = 2 ^ (2 * a.m) := by rw [ha_p2m, ← pow_add, two_mul]
  have hs3_eq : s3 = s3' := by
    rw [← hs3_def]; dsimp only [s3, s2, st1, ar, mMon]
    simp only [(Memory.spec 0).clientState_bind, (Memory.spec 0).clientState_pure]
  have hwork_le : 2 * f.k1 + 300 * (Nat.log 2 f.n + f.k1 + Nat.log 2 (f.d + 1) + 16) ^ 2 +
      2 * fastOVBodyWork ((f, a), b) s + 64 ≤ budget := by
    unfold fastOVBodyWork; dsimp only
    rw [show (Memory.spec 0).clientResult s (buildMuCoeffProg bmu) = monomialCount I.d a.k from
      hmMon_M, hn, hd, hp2m_sq, hp2L_r2, hp7L_r2]; exact hw_raw
  refine ⟨hprod_fit, hmM_fit, hbmu_s, hzf_s, har_s', by dsimp only [s4]; rw [hs3_eq]; exact hbat_s,
    hwork_le, ?_⟩
  unfold fastOVBodyProg; dsimp only
  have hreassoc : (do
      let mMon ← buildMuCoeffProg bmu
      zeroFillProg (matRBase, b.dThin * a.N)
      let _ ← iterate accumRightStep ⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon, b.dThin,
        muBase, mvScratch⟩ f.n 0
      Memory.write f.outHeader f.n
      let _ ← iterate batchStep (⟨f.leftBase, f.outHeader, f.n, f.d, a.k, a.s1, a.mod2k, a.S_aghp,
        mMon, mvScratch⟩, fr) a.s1 0
      pure ()) =
    (do
      let mMon ← (do
        let mMon ← buildMuCoeffProg bmu
        zeroFillProg (matRBase, b.dThin * a.N)
        let _ ← iterate accumRightStep ⟨f.rightBase, f.d, a.k, a.s1, a.N, a.mod2k, mMon, b.dThin,
          muBase, mvScratch⟩ f.n 0
        pure mMon)
      Memory.write f.outHeader f.n
      let _ ← iterate batchStep (⟨f.leftBase, f.outHeader, f.n, f.d, a.k, a.s1, a.mod2k, a.S_aghp,
        mMon, mvScratch⟩, fr) a.s1 0
      pure ()) := by simp only [bind_assoc, pure_bind]
  rw [hreassoc]
  refine (Memory.FramedTriple.seq hprep_tr subset_rfl (by
    rw [hs3_def, hmMon_r]; exact hbat_tr)).mono (by
      have hM_f : monomialCount f.d a.k = monomialCount I.d a.k := by rw [hd]
      dsimp only [mMon, budget]; rw [hmMon_M, hM_f, hd, hp2m_sq]
      simpa only [Nat.zero_add, Nat.add_assoc] using hc_raw) fun _ _ => id

/-- Exact correctness and memory-cost specification for `fastOVProg`. -/
theorem fastOVProg_spec {w : ℕ} (f : FastOVArgs) (I : ChanOVInstance) (s : Memory.State) (hn
  : f.n = I.n) (hd : f.d = I.d) (hn64 : 65536 ≤ I.n) (hk1 : f.k1 = Nat.log 2 I.n / (1800 * (Nat.log
  2 (I.d / Nat.log 2 I.n + 2) + 1))) (hgate : 500000 * ((Nat.log 2 (I.d / Nat.log 2 I.n + 2) + 1) *
  (Nat.log 2 (I.d / Nat.log 2 I.n + 2) + 1)) ≤ Nat.log 2 I.n) (hdisjL : f.leftBase + I.n * I.d ≤
  f.outHeader) (hdisjR : f.rightBase + I.n * I.d ≤ f.outHeader) (hout_wb : f.outHeader + 1 + I.n ≤
  f.workBase) (hfr : f.workBase + 10 ^ 13 * (I.n + 2) ^ 4 + 2 * I.d + 128 ≤ s.frontier) (hmemL : ∀
  (i : Fin I.n) (coord : Fin I.d), s.mem (f.leftBase + (i.val * I.d + coord.val)) = (I.left[i.val]
  coord).toNat) (hmemR : ∀ (j : Fin I.n) (coord : Fin I.d), s.mem (f.rightBase + (j.val * I.d +
  coord.val)) = (I.right[j.val] coord).toNat)
    (hfit : Fits w ((I.n + I.d + 2) ^ 180 + 2 * s.frontier)) : let s1 := 2 ^ f.k1
    let N := (I.n + s1 - 1) / s1
    let budget := 10 ^ 15 * (Nat.log 2 I.n + 16) ^ 2 * (s1 * (N * N))
    FastOVSafe w f s ∧ fastOVWork f s ≤ budget ∧
    Memory.FramedTriple w s (fastOVProg f) budget (Set.Ico f.outHeader s.frontier)
      fun _ t => t.frontier = s.frontier ∧ outputList t.mem f.outHeader = I.perQueryCounts := by
  intro s1 N budget
  set L_n := Nat.log 2 I.n
  obtain ⟨_, hLn_ge, _, _, hk1_le, _, hN_ge16, hn_cov, _, _, _, _⟩ :=
    fastGate_log_bounds (d := I.d) hn64 hgate
  rw [← hk1] at hk1_le hN_ge16 hn_cov
  have hpow_Ln : 2 ^ L_n ≤ I.n := Nat.pow_log_le_self 2 (by omega)
  have hs1_le_n : s1 ≤ I.n :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : f.k1 ≤ L_n)) hpow_Ln
  have hN_le_2n : N ≤ 2 * I.n :=
    (Nat.le_mul_of_pos_left N (Nat.two_pow_pos f.k1)).trans
      ((Nat.mul_div_le (I.n + s1 - 1) s1).trans (by omega))
  have h10_45_early : 10 ^ 45 * (I.n + I.d + 2) ^ 20 ≤ (I.n + I.d + 2) ^ 180 := by
    calc 10 ^ 45 * (I.n + I.d + 2) ^ 20 ≤ (I.n + I.d + 2) ^ 160 * (I.n + I.d + 2) ^ 20 :=
          Nat.mul_le_mul_right _ ((by decide : 10 ^ 45 ≤ 2 ^ 160).trans
            (Nat.pow_le_pow_left (by omega) 160))
      _ = (I.n + I.d + 2) ^ 180 := (pow_add _ 160 20).symm
  have hsetup_fit : Fits w (10 ^ 15 * (Nat.log 2 ((f.n + 2 ^ f.k1 - 1) / 2 ^ f.k1) + 12) *
      ((f.n + 2 ^ f.k1 - 1) / 2 ^ f.k1) ^ 3 + 2 ^ (f.k1 + 6 * (f.k1 + Nat.log 2 (f.d + 1) + 2) +
      4) + f.n + f.d + 128) := by
    rw [hn, hd]
    have hsb := fastOV_setup_bound (n := I.n) (d := I.d) (k1 := f.k1)
      (N := (I.n + 2 ^ f.k1 - 1) / 2 ^ f.k1) rfl hN_le_2n hs1_le_n
    exact hfit.of_le (hsb.trans (h10_45_early.trans (Nat.le_add_right _ _)))
  obtain ⟨hfn_pos, hN_le_f, hp2m_eq_setup, h10kB_setup, hkB_eq_setup, h10_fit, hns1_fit,
    hS_fit_setup, hk_fit_setup, hL_fit_setup, hp1_s, hag_s, hcbl_s, hr1_s, hr2_s, hp1_tr, hag_tr,
    hcbl_tr, hr1_tr, hr2_tr, tParam, ht_lo', ht_hi', hm_ag, hpoly_ag, h2k_ag, hdT_r1, hk0_r1,
    hn0_r1, hp2L_r2, hp7L_r2, hp10P_r2⟩ :=
    fastOVSetup_spec f.n f.d f.k1 s
      (by rw [hn]; exact (by decide : 2 ≤ 16).trans hN_ge16) hsetup_fit
  obtain ⟨_, _, _, hr_p1, hst_p1⟩ := framedTriple_iff_realization.mp hp1_tr
  obtain ⟨_, _, _, _, hst_ag⟩ := framedTriple_iff_realization.mp hag_tr
  obtain ⟨_, _, _, _, hst_cbl⟩ := framedTriple_iff_realization.mp hcbl_tr
  obtain ⟨_, _, _, _, hst_r1⟩ := framedTriple_iff_realization.mp hr1_tr
  obtain ⟨_, _, _, _, hst_r2⟩ := framedTriple_iff_realization.mp hr2_tr
  generalize hag_def : (Memory.spec 0).clientResult s (setupAGHPProg (f.d, f.k1)) = ag
  rw [hag_def] at hp2m_eq_setup hS_fit_setup hk_fit_setup hag_tr hm_ag hpoly_ag h2k_ag
  generalize hkB_def :
    (Memory.spec 0).clientResult s (chooseBlockLevelProg ((f.n + 2 ^ f.k1 - 1) / 2 ^ f.k1)) = kBlk0
  rw [hkB_def] at h10kB_setup hkB_eq_setup hL_fit_setup hr1_s hr2_s hcbl_tr hr1_tr hr2_tr
  rw [hkB_def] at hst_r1 hst_r2 hdT_r1 hk0_r1 hn0_r1 hp2L_r2 hp7L_r2 hp10P_r2
  generalize hr1_def : (Memory.spec 0).clientResult s (setupRect1Prog kBlk0) = r1
  rw [hr1_def] at hr1_tr hdT_r1 hk0_r1 hn0_r1
  generalize hr2_def : (Memory.spec 0).clientResult s (setupRect2Prog (10 * kBlk0)) = r2
  rw [hr2_def] at hr2_tr hp2L_r2 hp7L_r2 hp10P_r2
  let a : FastSetupA := ⟨2 ^ f.k1, (f.n + 2 ^ f.k1 - 1) / 2 ^ f.k1, ag.1.1, ag.1.2, ag.2.1,
    ag.1.2 * ag.1.2, f.k1 + 2 * ag.1.1 + 1, ag.2.2⟩
  let b : FastSetupB := ⟨kBlk0, r1.1, r1.2.1, r1.2.2, r2.1.1, r2.1.2, r2.2⟩
  have ha_N_eq : a.N = N := by dsimp only [a]; rw [hn]
  have ha_S : a.S_aghp = 2 ^ (2 * a.m) := by
    change ag.1.2 * ag.1.2 = _; rw [hp2m_eq_setup, ← pow_add, two_mul]
  have hb_kBlk_eq : b.kBlk = chooseBlockLevel N := by change kBlk0 = _; rw [hkB_eq_setup, hn]
  rw [hd] at ht_lo' ht_hi'
  have hfg := fastGate_params (t := tParam) hn64 hgate
    (by change _ ≤ _; rwa [← hk1]) (by change _ ≤ _; rwa [← hk1])
  dsimp only at hfg; rw [← hk1] at hfg
  obtain ⟨_, _, _, _, hk_le_Ln, h2m_le, hd1_pow100, hbias, hM_le20, hM_le_D, hD_le_4N, _⟩ := hfg
  obtain ⟨hkB1, h10kB, hN_band, _, h10pow⟩ :=
    chooseBlockLevel_spec ((by decide : 2 ≤ 16).trans hN_ge16)
  have ha_k_eq : a.k = f.k1 + 2 * (2 * 3 ^ tParam) + 1 := by dsimp only [a]; rw [hm_ag]
  rw [← ha_k_eq] at hk_le_Ln hM_le20 hM_le_D
  rw [← hb_kBlk_eq] at hM_le_D hD_le_4N hkB1 h10kB hN_band h10pow
  rw [← hdT_r1] at hM_le_D hD_le_4N
  have h10kB_Ln_early : 10 * b.kBlk ≤ L_n + 11 := by
    have hlogN : Nat.log 2 N ≤ L_n + 1 := (Nat.log_mono_right hN_le_2n).trans_eq
      (by rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)])
    dsimp only [N, s1] at hlogN
    omega
  obtain ⟨hprod_fit, hmM_fit, hbmu_s, hzf_s, har_s', hbat_s, hbody_work, hbody_tr⟩ :=
    fastOV_body_spec tParam f a b I s hn hd rfl hm_ag hp2m_eq_setup hpoly_ag ha_S rfl h2k_ag
      hkB1 (ha_N_eq ▸ hN_ge16) (ha_N_eq ▸ hN_le_2n) hs1_le_n (ha_N_eq ▸ hN_band) hdT_r1 hk0_r1
      hn0_r1 hp2L_r2 hp7L_r2 hp10P_r2 hLn_ge hpow_Ln (ha_N_eq ▸ hn_cov) hk1_le
      (by dsimp only [a]; rw [hm_ag]; exact h2m_le) hk_le_Ln hd1_pow100
      (by rw [ha_S]; dsimp only [a]; rw [hm_ag]; exact hbias)
      hM_le20 hM_le_D (ha_N_eq ▸ hD_le_4N)
      h10kB_Ln_early (ha_N_eq ▸ h10pow) hdisjL hdisjR hout_wb hfr hmemL hmemR hfit
  have hfastSafe : FastOVSafe w f s := by
    unfold FastOVSafe FastOVSafeImpl; dsimp only; rw [hag_def, hkB_def, hr1_def, hr2_def]
    exact ⟨hfn_pos, hN_le_f, hp2m_eq_setup, h10kB_setup, h10_fit, hns1_fit, hS_fit_setup,
      hk_fit_setup, hL_fit_setup, hp1_s, hag_s, hcbl_s, hr1_s, hr2_s, hr_p1, hst_p1, hst_ag,
      hst_cbl, hst_r1, hst_r2, h10_fit, hprod_fit, hmM_fit, hbmu_s, hzf_s, har_s', hbat_s⟩
  have hwork_le : fastOVWork f s ≤ budget := by
    unfold fastOVWork fastOVWorkImpl; dsimp only; rw [hag_def, hkB_def, hr1_def, hr2_def]
    simpa only [ha_N_eq] using hbody_work
  refine ⟨hfastSafe, hwork_le, ?_⟩
  let S_out : Set ℕ := Set.Ico f.outHeader s.frontier
  unfold fastOVProg fastOVProgImpl
  refine (Memory.FramedTriple.call_eq hp1_tr (Set.empty_subset S_out) (c₂ := budget)
    ((Memory.FramedTriple.call_eq hag_tr (Set.empty_subset S_out) (c₂ := budget)
    ((Memory.FramedTriple.call_eq hcbl_tr (Set.empty_subset S_out) (c₂ := budget)
    ((Memory.FramedTriple.call_eq hr1_tr (Set.empty_subset S_out) (c₂ := budget)
    ((Memory.FramedTriple.call_eq hr2_tr (Set.empty_subset S_out) (c₂ := budget)
      (by simpa only [ha_N_eq] using hbody_tr)).mono (Nat.zero_add budget).le fun _ _ => id)).mono
      (Nat.zero_add budget).le fun _ _ => id)).mono (Nat.zero_add budget).le fun _ _ => id)).mono
      (Nat.zero_add budget).le fun _ _ => id)).mono (Nat.zero_add budget).le fun _ _ => id
end
end Cslib.Algorithms.WordRAM.OrthogonalVectors.ChanWilliams
