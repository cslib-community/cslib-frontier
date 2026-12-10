/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Tape.Spec

/-! Boundary witnesses for `Cslib.WordRAM.Tape.Defs` and `Cslib.WordRAM.Tape.Spec`. -/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMTapeCPU

open Cslib.WordRAM (Basis Cond Fits TapeSig TapeStore WordTape fits_one fits_zero)
open Cslib.WordRAM.Tape

private inductive IOPort where
  | inp
  | out
  deriving DecidableEq

private def ioSig : TapeSig IOPort
  | .inp => .readOnly
  | .out => .readWrite .fixed

private def addOp : Basis.additive.Op :=
  ⟨.bin .add, by decide⟩

private def popcountProg : Program ioSig .additive 5 :=
  [ .op (.tapeLen 1 .inp)
  , .op (.const 4 1)
  , .branch (.eq 0 1) 7
  , .op (.load 3 .inp 0)
  , .op (.alu addOp 2 ![2, 3])
  , .op (.alu addOp 0 ![0, 4])
  , .jump 2
  , .op (.const 0 0)
  , .op (.store .out rfl 0 2)
  , .halt
  ]

private def popcountSpec : ProblemSpec ioSig where
  pre s :=
    (s .inp).width = 1 ∧ (s .out).frontier = 1 ∧ 1 ≤ (s .out).width ∧
      Fits (s .out).width (s .inp).frontier
  post s fin := (fin .out).read? 0 = some ((s .inp).toList.count 1)

private def popcountAllowed (w : ℕ) (s : TapeStore IOPort) : Prop :=
  (s .out).width ≤ w

private theorem count_take_succ_bit {t : WordTape} (ht : t.Bounded) (hw : t.width = 1)
    {i : ℕ} (hi : i < t.frontier) :
    (t.toList.take (i + 1)).count 1 = (t.toList.take i).count 1 + t.mem i := by
  have hi' : i < t.toList.length := by simpa using hi
  have hbit : t.mem i < 2 := by simpa [Fits, hw] using ht.1 i hi
  rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.count_append,
    WordTape.getElem_toList]
  match hval : t.mem i with
  | 0 => simp
  | 1 => simp
  | n + 2 => omega

private theorem popcount_loop {w : ℕ} {s : TapeStore IOPort}
    (hw1 : 1 ≤ w) (hn : Fits w (s .inp).frontier) (hnOut : Fits (s .out).width (s .inp).frontier)
    (hb : s.Bounded) (hinpW : (s .inp).width = 1) (houtF : (s .out).frontier = 1)
    (rem i v : ℕ) (hrem : i + rem = (s .inp).frontier) :
    DemonicHalts w popcountProg
      ⟨2, ⟨![i, (s .inp).frontier, ((s .inp).toList.take i).count 1, v, 1], s⟩⟩
      (popcountSpec.post s) (5 * rem + 4) := by
  induction rem generalizing i v with
  | zero =>
    have hi : i = (s .inp).frontier := by omega
    subst hi
    have hcountFit : Fits (s .out).width ((s .inp).toList.count 1) :=
      hnOut.of_le (by simpa using List.count_le_length (a := 1) (l := (s .inp).toList))
    let out' : WordTape :=
      ⟨(s .out).width, (s .out).frontier, Function.update (s .out).mem 0 ((s .inp).toList.count 1)⟩
    have hwrite : (s .out).write? 0 ((s .inp).toList.count 1) = some out' :=
      WordTape.write?_eq_some.mpr ⟨by omega, hcountFit, rfl⟩
    refine .branch rfl ?_
    simp only [Cond.holds_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    refine .op rfl (Data.put_eq_some.mpr ⟨fits_zero w, rfl⟩) ?_
    have htake : (s .inp).toList.take (s .inp).frontier = (s .inp).toList := by simp
    apply DemonicHaltsPeak.op rfl
    · simp [Op.eval, Data.set, htake, hwrite]
      rfl
    · exact .halt rfl
        (by simpa [popcountSpec, Data.setTape] using WordTape.read?_write?_self hwrite)
  | succ rem ih =>
    have hi : i < (s .inp).frontier := by omega
    have hne : ¬ i = (s .inp).frontier := Nat.ne_of_lt hi
    have hbit : (s .inp).mem i < 2 := by simpa [Fits, hinpW] using (hb .inp).1 i hi
    have hbitFit : Fits w ((s .inp).mem i) :=
      lt_of_lt_of_le hbit (by simpa using Nat.pow_le_pow_right Nat.two_pos hw1)
    have hstep := count_take_succ_bit (hb .inp) hinpW hi
    have haccFit : Fits w (((s .inp).toList.take i).count 1 + (s .inp).mem i) := by
      rw [← hstep]
      have hle : ((s .inp).toList.take (i + 1)).count 1 ≤ i + 1 :=
        (List.count_le_length (a := 1)).trans (by simp)
      exact hn.of_le (hle.trans (by omega))
    have hiFit : Fits w (i + 1) := hn.of_le (by omega)
    have hread : (s .inp).read? i = some ((s .inp).mem i) := WordTape.read?_eq_some.mpr ⟨hi, rfl⟩
    let r0 : Fin 5 → ℕ := ![i, (s .inp).frontier, ((s .inp).toList.take i).count 1, v, 1]
    let x1 : Data IOPort 5 := Data.set ⟨r0, s⟩ 3 ((s .inp).mem i)
    let x2 : Data IOPort 5 := x1.set 2 (((s .inp).toList.take i).count 1 + (s .inp).mem i)
    let x3 : Data IOPort 5 := x2.set 0 (i + 1)
    refine .branch rfl ?_
    simp only [Cond.holds_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hne, ↓reduceIte]
    refine .op (x := x1) rfl (by simp [Op.eval, r0, x1, hread, Data.put, hbitFit]) ?_
    refine .op (x := x2) rfl
      (by simp [Op.eval, addOp, Basis.additive, Basis.restrict, Cslib.WordRAM.StandardOp.eval, r0,
        x1, x2, Data.put, Data.set, haccFit]) ?_
    refine .op (x := x3) rfl
      (by simp [Op.eval, addOp, Basis.additive, Basis.restrict, Cslib.WordRAM.StandardOp.eval, r0,
        x1, x2, x3, Data.put, Data.set, hiFit]) ?_
    refine .jump rfl ?_
    have hx3 : x3 = ⟨![i + 1, (s .inp).frontier, ((s .inp).toList.take (i + 1)).count 1,
        (s .inp).mem i, 1], s⟩ := by
      refine Data.ext (funext fun j => ?_) rfl
      match j with
      | 0 | 1 | 2 | 3 | 4 => simp [r0, x1, x2, x3, Data.set, hstep]
    rw [hx3]
    exact ih (i + 1) ((s .inp).mem i) (by omega)

private theorem popcount_uniform :
    UniformSolves .additive 5 popcountAllowed popcountSpec
      (fun _ s => 5 * (s .inp).frontier + 6) := by
  refine ⟨fun s _ _ => ⟨(s .out).width, le_rfl⟩,
    popcountProg, fun w s hw hb ⟨hinpW, houtF, houtW1, hnOut⟩ => ?_⟩
  have hw1 : 1 ≤ w := houtW1.trans hw
  have hn : Fits w (s .inp).frontier := hnOut.mono hw
  have h1 : Fits w 1 := fits_one (by omega)
  let x1 : Data IOPort 5 := (Data.init s).set 1 (s .inp).frontier
  let x2 : Data IOPort 5 := x1.set 4 1
  refine .op (x := x1) rfl (by simp [Op.eval, State.init, Data.init, x1, Data.put, hn]) ?_
  refine .op (x := x2) rfl (by simp [Op.eval, x1, x2, Data.put, h1]) ?_
  have hx2 : x2 = ⟨![0, (s .inp).frontier, 0, 0, 1], s⟩ := by
    refine Data.ext (funext fun j => ?_) rfl
    match j with
    | 0 | 1 | 2 | 3 | 4 => simp [x1, x2, Data.init, Data.set]
  rw [hx2]
  exact popcount_loop hw1 hn hnOut hb hinpW houtF (s .inp).frontier 0 0 (Nat.zero_add _)

example :
    UniformSolves .standard 5 popcountAllowed popcountSpec
      (fun _ s => 5 * (s .inp).frontier + 6) :=
  popcount_uniform.mapOp Basis.additiveHomStandard

example {ι : Type*} [DecidableEq ι] {σ : TapeSig ι} :
    ¬ UniformSolves .standard 0 (fun _ _ => False)
      (⟨fun _ => True, fun _ _ => True⟩ : ProblemSpec σ) (fun _ _ => 0) := by
  rintro ⟨hadm, -⟩
  have hb : TapeStore.Bounded (fun _ : ι => WordTape.empty 0) :=
    fun _ => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨_, h⟩ := hadm _ hb trivial
  exact h

private def fullSig : TapeSig Unit :=
  fun _ => .readWrite .full

private def singleStore (t : WordTape) : TapeStore Unit :=
  fun _ => t

example :
    (Op.load (σ := fullSig) (B := .standard) (r := 1) 0 () 0).eval 3
      (.init (singleStore (WordTape.ofList 4 [9]))) = none := rfl

example :
    ¬ ∃ b, DemonicHalts 3 (B := .standard) (r := 1) (σ := fullSig)
      [.op (.load 0 () 0), .halt] (.init (singleStore (WordTape.ofList 4 [9])))
      (fun _ => True) b := by
  rintro ⟨b, h⟩
  cases h with
  | op hpc heval =>
    cases hpc
    cases heval
  | halt hpc | grow hpc | jump hpc | branch hpc => cases hpc

example :
    (Op.store (σ := fullSig) (B := .standard) (r := 2) () rfl 0 1).eval 4
      ⟨![0, 4], singleStore (WordTape.ofList 2 [0])⟩ = none := rfl

example :
    (Op.tapeLen (σ := fullSig) (B := .standard) (r := 1) 0 ()).eval 3
      (.init (singleStore (WordTape.ofList 1 (List.replicate 8 0)))) = none := rfl

example :
    (Op.tapeWidth (σ := fullSig) (B := .standard) (r := 1) 0 ()).eval 3
      (.init (singleStore (WordTape.empty 8))) = none := rfl

example :
    ¬ ∃ b, DemonicHalts 3 (B := .standard) (r := 1) (σ := fullSig)
      [.grow 0 () rfl, .halt] (.init (singleStore (WordTape.ofList 1 (List.replicate 7 0))))
      (fun _ => True) b := by
  rintro ⟨b, h⟩
  cases h with
  | grow _ hfit =>
    simp [State.init, Data.init, singleStore, WordTape.ofList, Fits] at hfit
  | halt hpc | op hpc | jump hpc | branch hpc => cases hpc

private def growOverwriteShrinkProg : Program fullSig .standard 2 :=
  [ .grow 0 () rfl
  , .op (.const 1 5)
  , .op (.store () rfl 0 1)
  , .op (.load 1 () 0)
  , .grow 0 () rfl
  , .op (.store () rfl 0 1)
  , .op (.shrink () rfl)
  , .halt
  ]

example :
    DemonicHaltsPeak 4 growOverwriteShrinkProg (.init (singleStore (WordTape.empty 4)))
      (fun fin peak => (fin ()).read? 0 = some 5 ∧ peak () = 2 ∧ (fin ()).frontier = 1) 8 := by
  let t0 : WordTape := WordTape.empty 4
  refine .grow rfl (by decide) fun v₁ t₁ hpush₁ => ?_
  obtain ⟨-, rfl⟩ := WordTape.push?_eq_some.mp hpush₁
  let t1' : WordTape := ⟨4, 1, Function.update (Function.update t0.mem 0 v₁) 0 5⟩
  let x1 : Data Unit 2 :=
    ((Data.init (singleStore t0)).setTape () ⟨4, 1, Function.update t0.mem 0 v₁⟩).set 0 0
  let x2 : Data Unit 2 := x1.set 1 5
  let x3 : Data Unit 2 := x2.setTape () t1'
  let x4 : Data Unit 2 := x3.set 1 5
  refine .op (x := x2) rfl
    (by simp [Op.eval, x1, x2, t0, State.init, Data.init, singleStore, WordTape.empty, Data.put,
      Fits]) ?_
  refine .op (x := x3) rfl (by simp [Op.eval, x1, x2, x3, t1', t0, Data.init,
    WordTape.empty, Data.set, Data.setTape, WordTape.write?, Fits]) ?_
  refine .op (x := x4) rfl (by simp [Op.eval, x1, x2, x3, x4, t1', Data.set, Data.setTape,
    WordTape.read?, Data.put, Fits]) ?_
  refine .grow rfl (by simp [x3, x4, t1', Data.set, Data.setTape, Fits]) fun v₂ t₂ hpush₂ => ?_
  obtain ⟨-, rfl⟩ := WordTape.push?_eq_some.mp hpush₂
  let t2' : WordTape := ⟨4, 2, Function.update (Function.update t1'.mem 1 v₂) 1 5⟩
  let x5 : Data Unit 2 := (x4.setTape () ⟨4, 2, Function.update t1'.mem 1 v₂⟩).set 0 1
  let x6 : Data Unit 2 := x5.setTape () t2'
  let x7 : Data Unit 2 := x6.setTape () ⟨4, 1, Function.update t2'.mem 1 0⟩
  refine .op (x := x6) rfl (by simp [Op.eval, x3, x4, x5, x6, t1', t2', Data.set, Data.setTape,
    WordTape.write?, Fits]) ?_
  refine .op (x := x7) rfl (by simp [Op.eval, x6, x7, t2', Data.setTape, WordTape.pop?]) ?_
  exact .halt rfl (by simp [x1, x2, x3, x4, x6, x7, t0, t1', t2', State.init, Data.init,
    singleStore, WordTape.empty, Data.set, Data.setTape, WordTape.read?])

example {width w b : ℕ} (hw : 1 ≤ width) :
    ¬ DemonicHalts w (B := .standard) (r := 1) (σ := fullSig)
      [.grow 0 () rfl, .halt] (.init (singleStore (WordTape.empty width)))
      (fun fin => (fin ()).read? 0 = some 0) b := by
  intro h
  cases h with
  | grow _ _ hnext =>
    have h1 : Fits width 1 := fits_one (by omega)
    have hpush : (WordTape.empty width).push? 1 =
        some ⟨width, 1, Function.update (fun _ => 0) 0 1⟩ := by
      simp [WordTape.push?, WordTape.empty, h1]
    have h2 := hnext 1 _ hpush
    cases h2 with
    | halt _ hpost =>
      simp [Data.set, Data.setTape, WordTape.read?] at hpost
    | op hpc | grow hpc | jump hpc | branch hpc => cases hpc
  | halt hpc | op hpc | jump hpc | branch hpc => cases hpc

example :
    ∃ s', stepWith 1 (fun _ => 7) (B := .standard) (r := 1) (σ := fullSig)
      [.grow 0 () rfl, .halt] (.init (singleStore (WordTape.empty 0))) = .next s' ∧
      (s'.data.tapes ()).read? 0 = some 0 :=
  ⟨_, rfl, rfl⟩

example :
    ¬ ∃ b, DemonicHalts 4 (B := .standard) (r := 2) (σ := fullSig)
      [.rand 0 1, .halt] (.init (singleStore (WordTape.empty 4))) (fun _ => True) b := by
  rintro ⟨b, h⟩
  cases h with
  | halt hpc | op hpc | grow hpc | jump hpc | branch hpc => cases hpc

end CslibFrontierTests.WordRAMTapeCPU
