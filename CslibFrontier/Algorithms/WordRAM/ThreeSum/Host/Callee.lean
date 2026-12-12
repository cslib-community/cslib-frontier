/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Cell
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Parameters
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall

/-!
# Convolution-3SUM host preparation, instance loop, and Exact Triangle callee interface

This module prepares the native Convolution-3SUM host parameters and matrix layout, executes the
instance loop invoking a finite Exact Triangle solver in a disjoint register bank, and defines the
`Callee` contract specifying a certified finite solver block.

The setup and instance loop directly adapt Anthropic's pinned
[`c3Round` and `c3Body`](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem21a/Convolution/Host.lean).
The `Callee` calling convention and composition interface are original. No fast solver is assumed
to have been constructed.

## Main definitions

* `Host.ParametersAt`, `Host.Parameters`: caller-owned and standalone register interfaces.
* `Host.prepare`: native header, magnitude, square-root, and layout computation.
* `Host.instanceArgsAt`, `Host.instanceArgs`: caller-owned and standalone matrix layouts.
* `Host.hit`: the mathematical verdict for one instance.
* `Host.round`, `Host.loop`: single instance round and complete instance loop.
* `Host.Callee`: concrete solver code with explicit width, frame, correctness, and time contract.

## Main results

* `Host.exec_prepare`: exact prepared parameters and a charged setup bound.
* `Host.exec_fill_at`, `Host.exec_round_at`, `Host.exec_loop_at`: caller-layout matrix filling,
  single-round execution, and complete instance-loop execution.

## References

* [V. Vassilevska Williams and R. Williams, *Finding, minimizing, and counting weighted
  subgraphs*][VassilevskaWilliamsWilliams2013]
-/

@[expose] public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Host

open Cslib.WordRAM

/-- Input length. -/
abbrev len : Fin 64 := 34
/-- Polynomial magnitude bound. -/
abbrev upper : Fin 64 := 35
/-- Input base address. -/
abbrev base : Fin 64 := 36
/-- AB matrix base address. -/
abbrev matAB : Fin 64 := 37
/-- BC matrix base address. -/
abbrev matBC : Fin 64 := 38
/-- AC matrix base address. -/
abbrev matAC : Fin 64 := 39
/-- Solver workspace starts after the three matrices. -/
abbrev free : Fin 64 := 40
/-- Number of vertices per part. -/
abbrev side : Fin 64 := 41
/-- Current instance number. -/
abbrev inst : Fin 64 := 42
/-- Number of instances. -/
abbrev stop : Fin 64 := 43
/-- Accumulated Boolean verdict. -/
abbrev found : Fin 64 := 44
/-- Constant one. -/
abbrev one : Fin 64 := 45
/-- Unsigned filler magnitude. -/
abbrev filler : Fin 64 := 47
/-- Signed-encoded positive filler. -/
abbrev encodedFiller : Fin 64 := 48
/-- Number of entries per matrix. -/
abbrev area : Fin 64 := 49
/-- Square-root argument. -/
abbrev sqrtArg : Fin 64 := 28
/-- Square-root output. -/
abbrev sqrtRoot : Fin 64 := 29

/-- Register embedding for the existing parameter routine. -/
def parameterRegisters (i : Fin 24) : Fin 64 := ⟨i.val, by omega⟩

/-- Register embedding for successive squares. -/
def sqrtRegisters (i : Fin 6) : Fin 64 := ⟨28 + i.val, by omega⟩

private theorem parameter_injective : parameterRegisters.Injective := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 64 => k.val) h)

private theorem sqrt_injective : sqrtRegisters.Injective := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  dsimp only [sqrtRegisters] at this
  omega

/-- The mathematical side length used by the reduction. -/
abbrev sideLength (N : ℕ) : ℕ := Nat.sqrt N + 1

/-- Runtime source and caller-owned matrix workspace retained throughout the instance loop. -/
structure ParametersAt (N U src workspace : ℕ) (x : Data 64) : Prop where
  /-- Input length. -/
  len : x.regs len = N
  /-- Magnitude bound. -/
  upper : x.regs upper = U
  /-- Caller-supplied input pointer. -/
  base : x.regs base = src
  /-- AB starts in the caller-owned matrix workspace. -/
  ab : x.regs matAB = workspace
  /-- BC follows AB. -/
  bc : x.regs matBC = workspace + sideLength N * sideLength N
  /-- AC follows BC. -/
  ac : x.regs matAC = workspace + 2 * (sideLength N * sideLength N)
  /-- Solver scratch follows AC. -/
  free : x.regs free = workspace + 3 * (sideLength N * sideLength N)
  /-- Side length. -/
  side : x.regs side = sideLength N
  /-- Two instances per possible low-index sum. -/
  stop : x.regs stop = 2 * sideLength N
  /-- Positive invalid-index filler. -/
  filler : x.regs filler = 2 * U + 1
  /-- Sign-and-magnitude representation of that filler. -/
  encodedFiller : x.regs encodedFiller = 4 * U + 2
  /-- Loop increment. -/
  one : x.regs one = 1

/-- Standalone layout: input starts after header zero and matrices immediately follow it. -/
abbrev Parameters (N U : ℕ) (x : Data 64) : Prop := ParametersAt N U 1 (N + 1) x

/-- Input-length output of the parameter bank. -/
abbrev parameterLen : Fin 64 := 0
/-- Magnitude output of the parameter bank. -/
abbrev parameterUpper : Fin 64 := 1

/-- Copy the two needed parameter outputs and initialize constants. -/
def setup : Code .standard 64 := ram[
  len ← parameterLen; upper ← parameterUpper;
  base ← #1; one ← #1; sqrtArg ← len ]

/-- Consecutive output blocks and the two loop counters. -/
def layout : Code .standard 64 := ram[
  side ← sqrtRoot + one; area ← side * side; stop ← side + side;
  matAB ← base + len; matBC ← matAB + area; matAC ← matBC + area; free ← matAC + area;
  filler ← upper + upper; filler ← filler + one; encodedFiller ← filler + filler;
  inst ← #0; found ← #0 ]

/-- All initialization consists of actual native subprograms and charged register operations. -/
def prepare (κ : ℕ) : Code .standard 64 :=
  .seq ((ChanHe.Parameters.program κ).rename parameterRegisters)
    (.seq setup (.seq (NatSqrt.program.rename sqrtRegisters) layout))

/-- Existing layout code also supports arbitrary source placement. -/
theorem exec_layout_at {w N U src : ℕ} (x : Data 64)
    (hN : x.regs len = N) (hU : x.regs upper = U) (hb : x.regs base = src)
    (ho : x.regs one = 1)
    (hr : x.regs sqrtRoot = Nat.sqrt N)
    (hsize : Fits w (N + src + 3 * (sideLength N * sideLength N)))
    (hfill : Fits w (4 * U + 2)) :
    ∃ y, ExecWithin w layout x y 12 ∧ ParametersAt N U src (N + src) y ∧
      y.regs inst = 0 ∧ y.regs found = 0 ∧ y.mem = x.mem := by
  dsimp only [sideLength] at hsize
  have ht2 : Nat.sqrt N + 1 ≤ (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.le_mul_self _
  wram_exec [layout, hr, ho, hN, hU, hb]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by wram_simp, by wram_simp, by wram_simp⟩
  all_goals wram_simp [hN, hU, hb, ho, sideLength]
  all_goals omega

/-- Exact initialization from the ordinary length header. The existing parameter program
computes `U = (N+2)^κ`; its entire execution is charged, including the unused extra parameters.
The additional fit premises cover matrix addresses and the encoded filler, and are independent
of any solver execution contract. -/
theorem exec_prepare {w : ℕ} (κ : ℕ) (x : Data 64)
    (hbudget : Fits w (ChanHe.Parameters.Math.budget (x.mem 0) ((x.mem 0 + 2) ^ κ)))
    (hsize : Fits w (x.mem 0 + 1 + 3 * (sideLength (x.mem 0) * sideLength (x.mem 0))))
    (hfill : Fits w (4 * ((x.mem 0 + 2) ^ κ) + 2)) :
    ∃ y, ExecWithin w (prepare κ) x y
        (ChanHe.Parameters.time κ (x.mem 0) ((x.mem 0 + 2) ^ κ) +
          5 * Nat.sqrt (x.mem 0) + 24) ∧
      Parameters (x.mem 0) ((x.mem 0 + 2) ^ κ) y ∧
      y.regs inst = 0 ∧ y.regs found = 0 ∧ y.mem = x.mem := by
  have h1 : Fits w 1 := hfill.of_le (by omega)
  unfold prepare setup
  wram_exec
  wram_call (ChanHe.Parameters.exec κ _ hbudget) canonical parameter_injective with
    a ⟨hout, ham⟩
  wram_exec [parameterRegisters, ChanHe.Parameters.len, ChanHe.Parameters.magnitude,
    hout.len, hout.magnitude, h1]
  wram_call (NatSqrt.exec _ (by
    wram_simp [NatSqrt.arg, sqrtRegisters]
    exact hbudget.of_le (by dsimp [ChanHe.Parameters.Math.budget]; omega))) canonical
    sqrt_injective with c ⟨hcr, _, hcm, _⟩
  wram_call (exec_layout_at _
    (by wram_simp) (by wram_simp) (by wram_simp) (by wram_simp)
    (by wram_simp [sqrtRegisters, NatSqrt.root, hcr, NatSqrt.arg])
    hsize hfill) with y ⟨hparams, hi, hf, hym⟩
  refine ⟨?_, hparams, hi, hf, ?_⟩
  · wram_simp [NatSqrt.arg, sqrtRegisters]
    omega
  · wram_simp [hym, hcm, ham]

end Cslib.Algorithms.WordRAM.ThreeSum.Host

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Host

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.ThreeSum

/-- The matrices occupy a caller-supplied workspace; the input has its own source pointer. -/
def instanceArgsAt (N U src workspace s : ℕ) (μ : ℕ → ℤ) : Fill.Args :=
  ⟨N, sideLength N, s, src, workspace,
    workspace + sideLength N * sideLength N,
    workspace + 2 * (sideLength N * sideLength N), μ, 2 * U + 1⟩

/-- The standalone input and matrix placement is one caller-layout specialization. -/
abbrev instanceArgs (N U s : ℕ) (μ : ℕ → ℤ) : Fill.Args :=
  instanceArgsAt N U 1 (N + 1) s μ

/-- The exact-triangle answer for one instance of the explicit reduction. -/
def hit (N U s : ℕ) (μ : ℕ → ℤ) : Prop :=
  Cslib.Algorithms.ExactTriangle.HasZeroTriangle
    (weightAB (t := sideLength N) N μ (2 * U + 1))
    (weightBC N s μ (2 * U + 1)) (weightAC N s μ (2 * U + 1))

/-- Embed the fixed matrix-builder register bank. -/
def fillRegisters (i : Fin 28) : Fin 64 := ⟨i.val, by omega⟩

/-- Copy every matrix-builder argument; the builder bank occupies the first 28 registers. -/
def fillSetup : Code .standard 64 :=
  let fLen := fillRegisters Cell.len
  let fBase := fillRegisters Cell.base
  let fFiller := fillRegisters Cell.filler
  let fSide := fillRegisters Cell.side
  let fInst := fillRegisters Cell.inst
  let fAB := fillRegisters Cell.matAB
  let fBC := fillRegisters Cell.matBC
  let fAC := fillRegisters Cell.matAC
  ram[ fLen ← len; fBase ← base; fFiller ← encodedFiller;
    fSide ← side; fInst ← inst; fAB ← matAB; fBC ← matBC; fAC ← matAC ]

/-- Matrix construction, including its argument copies. -/
def fill : Code .standard 64 := .seq fillSetup (Fill.program.rename fillRegisters)

/-- Host registers precede the solver bank. -/
def hostRegisters {r : ℕ} (i : Fin 64) : Fin (64 + r) := ⟨i.val, by omega⟩

/-- The solver bank is disjoint from every host register. -/
def solverRegisters {r : ℕ} (i : Fin r) : Fin (64 + r) := ⟨64 + i.val, by omega⟩

/-- One of the seven fixed protocol registers in the solver bank. -/
def solverArg {r : ℕ} (i : Fin 7) : Fin (r + 7) := ⟨i.val, by omega⟩

/-- Protocol registers after placing the solver after the host. -/
def callRegisters {r : ℕ} (i : Fin 7) : Fin (64 + (r + 7)) :=
  solverRegisters (solverArg i)

/-- Prepare the solver's side, unsigned bound, AB/BC/AC pointers and free pointer. -/
def solverSetup {r : ℕ} : Code .standard (64 + (r + 7)) :=
  .seq (.op (.copy (callRegisters 0) (hostRegisters side)))
  (.seq (.op (.copy (callRegisters 1) (hostRegisters filler)))
  (.seq (.op (.copy (callRegisters 2) (hostRegisters matAB)))
  (.seq (.op (.copy (callRegisters 3) (hostRegisters matBC)))
  (.seq (.op (.copy (callRegisters 4) (hostRegisters matAC)))
    (.op (.copy (callRegisters 5) (hostRegisters free)))))))

/-- Accumulate the unsigned Boolean result and advance the instance counter. -/
def finish {r : ℕ} : Code .standard (64 + (r + 7)) :=
  .seq (.branch (.eq (callRegisters 6) (hostRegisters one))
    (.op (.copy (hostRegisters found) (hostRegisters one)))
    (.op (.copy (hostRegisters found) (hostRegisters found))))
    (.op (.bin .add (hostRegisters inst) (hostRegisters inst) (hostRegisters one)))

/-- One complete instance, invoking the supplied finite solver in its own register bank. -/
def round {r : ℕ} (solver : Code .standard (r + 7)) : Code .standard (64 + (r + 7)) :=
  .seq (fill.rename hostRegisters)
    (.seq solverSetup (.seq (solver.rename solverRegisters) finish))

/-- Every one of the `2t` instances is examined, without an uncharged early-exit operation. -/
def loop {r : ℕ} (solver : Code .standard (r + 7)) : Code .standard (64 + (r + 7)) :=
  .loop (.lt (hostRegisters inst) (hostRegisters stop)) (round solver)

private theorem fill_injective : fillRegisters.Injective :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 64 → ℕ) h)

/-- All eight argument copies and the complete matrix builder are charged. Memory before
the matrix blocks is preserved; the result contains the three actual serialized matrices. -/
theorem exec_fill_at {w N U src workspace s : ℕ} (μ : ℕ → ℤ) (x : Data 64)
    (hp : ParametersAt N U src workspace x) (hs : x.regs inst = s)
    (hmem : ∀ i < N, x.mem (src + i) = encode (μ i))
    (hidx : GenericRAM.Signed.Fits w ((2 * (sideLength N * sideLength N) + s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w (2 * (U : ℤ) + 1))
    (hnF : GenericRAM.Signed.Fits w (-(2 * (U : ℤ) + 1)))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (hsize : Fits (w + 2) (workspace + 3 * (sideLength N * sideLength N)))
    (hbelow : src + N ≤ workspace) :
    ∃ y, ExecWithin (w + 2) fill x y (131 * (sideLength N * sideLength N) + 13) ∧
      ParametersAt N U src workspace y ∧ y.regs inst = s ∧ y.regs found = x.regs found ∧
      y.mem = (instanceArgsAt N U src workspace s μ).filled x.mem (sideLength N * sideLength N) ∧
      (∀ a < workspace, y.mem a = x.mem a) := by
  have henc : encode (2 * (U : ℤ) + 1) = 4 * U + 2 := by
    simp only [encode, show ¬(2 * (U : ℤ) + 1 < 0) from by omega, ↓reduceIte]; omega
  wram_exec [fill, fillSetup, hp.len, hp.base, hp.encodedFiller, hp.side, hs, hp.ab, hp.bc, hp.ac]
  wram_call (Fill.exec (instanceArgsAt N U src workspace s μ) _ ..)
      canonical fill_injective [fillRegisters, instanceArgsAt, henc, hmem, hidx, hF, hnF, hμ,
        hsize, hbelow] with a ⟨hm, _⟩
  refine ⟨by dsimp only [instanceArgsAt]; omega, ?_, by wram_simp [hs], by wram_simp,
    by wram_simp [hm]; rfl, fun addr haddr => by
      wram_simp [hm]; apply Fill.Args.outside_filled <;> (dsimp [instanceArgsAt]; omega)⟩
  constructor <;> wram_simp [hp.len, hp.upper, hp.base, hp.ab, hp.bc, hp.ac, hp.free,
    hp.side, hp.stop, hp.filler, hp.encodedFiller, hp.one]

/-- The host register bank is embedded injectively. -/
theorem hostRegisters_injective {r : ℕ} : (hostRegisters (r := r)).Injective :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (64 + r) → ℕ) h)

private theorem solver_injective {r : ℕ} : (solverRegisters (r := r)).Injective :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin (64 + r) → ℕ) h))

/-- One generated instance, with the concrete solver's native execution proof supplied by the
caller. The solver may overwrite matrices and scratch, but preserves the memory prefix below
the workspace, including the supplied input.
The matrices in its premise are produced by the native builder, with no supplied layout oracle. -/
theorem exec_round_at {w r N U src workspace s T : ℕ} (μ : ℕ → ℤ)
    (solver : Code .standard (r + 7)) (x : Data (64 + (r + 7)))
    (hp : ParametersAt N U src workspace (x.comap hostRegisters))
    (hs : x.regs (hostRegisters inst) = s) (hslt : s < 2 * sideLength N)
    (hf : x.regs (hostRegisters found) ≤ 1)
    (hmem : ∀ i < N, x.mem (src + i) = encode (μ i))
    (hidx : GenericRAM.Signed.Fits w ((2 * (sideLength N * sideLength N) + s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w (2 * (U : ℤ) + 1))
    (hnF : GenericRAM.Signed.Fits w (-(2 * (U : ℤ) + 1)))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (hsize : Fits (w + 2) (workspace + 3 * (sideLength N * sideLength N)))
    (hbelow : src + N ≤ workspace)
    (hsolver : ∀ (a : Data (r + 7)) (mem : ℕ → ℕ),
      a.regs (solverArg 0) = sideLength N → a.regs (solverArg 1) = 2 * U + 1 →
      a.regs (solverArg 2) = workspace →
      a.regs (solverArg 3) = workspace + sideLength N * sideLength N →
      a.regs (solverArg 4) = workspace + 2 * (sideLength N * sideLength N) →
      a.regs (solverArg 5) = workspace + 3 * (sideLength N * sideLength N) →
      a.mem = (instanceArgsAt N U src workspace s μ).filled mem (sideLength N * sideLength N) →
      ∃ b, ExecWithin (w + 2) solver a b T ∧ b.regs (solverArg 6) ≤ 1 ∧
        (b.regs (solverArg 6) = 1 ↔ hit N U s μ) ∧
        (∀ a < workspace, b.mem a = mem a)) :
    ∃ y, ExecWithin (w + 2) (round solver) x y
        (131 * (sideLength N * sideLength N) + T + 23) ∧
      ParametersAt N U src workspace (y.comap hostRegisters) ∧ y.regs (hostRegisters inst) = s + 1 ∧
      y.regs (hostRegisters found) ≤ 1 ∧
      (y.regs (hostRegisters found) = 1 ↔ x.regs (hostRegisters found) = 1 ∨ hit N U s μ) ∧
      (∀ a < workspace, y.mem a = x.mem a) := by
  have hinc : Fits (w + 2) (s + 1) := by fits [Nat.le_mul_self (sideLength N)]
  have hdisj (j : Fin 64) (k : Fin (r + 7)) : solverRegisters k ≠ hostRegisters j :=
    Fin.ne_of_val_ne (by dsimp [solverRegisters, hostRegisters]; omega)
  have hne (i : Fin 7) (j : Fin 64) : hostRegisters (r := r + 7) j ≠ callRegisters (r := r) i :=
    (hdisj j (solverArg i)).symm
  have hhost_ext (s : Data (64 + (r + 7))) (z : Data (r + 7)) (j : Fin 64) :
      (z.extend solverRegisters s).regs (hostRegisters j) = s.regs (hostRegisters j) :=
    Data.extend_regs_of_forall_ne _ _ _ (hdisj j)
  have hcall_ext (s : Data (64 + (r + 7))) (z : Data (r + 7)) (i : Fin 7) :
      (z.extend solverRegisters s).regs (callRegisters i) = z.regs (solverArg i) :=
    solver_injective.extend_apply ..
  refine WP.exists_execWithin ?_
  unfold round solverSetup finish
  wram_call (exec_fill_at μ (x.comap hostRegisters) hp hs hmem hidx hF hnF hμ hsize hbelow)
    canonical hostRegisters_injective with y ⟨hyp, hysi, hyf, ham, -⟩
  wram_exec [hyp.side, hyp.filler, hyp.ab, hyp.bc, hyp.ac, hyp.free,
    callRegisters, solverRegisters, solverArg, hostRegisters]
  wram_call (hsolver _ x.mem ..) canonical solver_injective
      [callRegisters, solverRegisters, solverArg, hostRegisters, ham] with z ⟨hcans, hchit, hcm⟩
  wram_exec [hhost_ext, hcall_ext, hne, hyp.one, hysi, hyf, hinc, hostRegisters_injective.eq_iff]
  all_goals
    refine ⟨?_, by wram_simp [hostRegisters_injective.eq_iff],
      by wram_simp [hostRegisters_injective.eq_iff, hf], ?_, fun a ha => by wram_simp [hcm a ha]⟩
    · constructor <;>
        wram_simp [hostRegisters_injective.eq_iff, hhost_ext, hne, hyp.len, hyp.upper, hyp.base,
          hyp.ab, hyp.bc, hyp.ac, hyp.free, hyp.side, hyp.stop, hyp.filler, hyp.encodedFiller,
          hyp.one]
    · wram_simp [hostRegisters_injective.eq_iff, hchit.mp, hchit.not.mp, hc]; tauto

/-- The complete native instance loop. Its invariant records exactly the instances already
examined, retains the original input, and charges every solver call and loop instruction. -/
theorem exec_loop_at {w r N U src workspace T : ℕ} (μ : ℕ → ℤ)
    (solver : Code .standard (r + 7)) (x : Data (64 + (r + 7)))
    (hp : ParametersAt N U src workspace (x.comap hostRegisters))
    (hi : x.regs (hostRegisters inst) = 0) (hf : x.regs (hostRegisters found) = 0)
    (hmem : ∀ i < N, x.mem (src + i) = encode (μ i))
    (hidx : ∀ s < 2 * sideLength N,
      GenericRAM.Signed.Fits w ((2 * (sideLength N * sideLength N) + s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w (2 * (U : ℤ) + 1))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (hsize : Fits (w + 2) (workspace + 3 * (sideLength N * sideLength N)))
    (hbelow : src + N ≤ workspace)
    (hsolver : ∀ s < 2 * sideLength N, ∀ (a : Data (r + 7)) (mem : ℕ → ℕ),
      a.regs (solverArg 0) = sideLength N → a.regs (solverArg 1) = 2 * U + 1 →
      a.regs (solverArg 2) = workspace →
      a.regs (solverArg 3) = workspace + sideLength N * sideLength N →
      a.regs (solverArg 4) = workspace + 2 * (sideLength N * sideLength N) →
      a.regs (solverArg 5) = workspace + 3 * (sideLength N * sideLength N) →
      a.mem = (instanceArgsAt N U src workspace s μ).filled mem (sideLength N * sideLength N) →
      ∃ b, ExecWithin (w + 2) solver a b T ∧ b.regs (solverArg 6) ≤ 1 ∧
        (b.regs (solverArg 6) = 1 ↔ hit N U s μ) ∧
        (∀ a < workspace, b.mem a = mem a)) :
    ∃ y, ExecWithin (w + 2) (loop solver) x y
        (2 * sideLength N * (131 * (sideLength N * sideLength N) + T + 25) + 2) ∧
      ParametersAt N U src workspace (y.comap hostRegisters) ∧
      y.regs (hostRegisters inst) = 2 * sideLength N ∧
      y.regs (hostRegisters found) ≤ 1 ∧
      (y.regs (hostRegisters found) = 1 ↔ ∃ s < 2 * sideLength N, hit N U s μ) ∧
      (∀ a < workspace, y.mem a = x.mem a) := by
  have hnF : GenericRAM.Signed.Fits w (-(2 * (U : ℤ) + 1)) := by fits
  let P (j : ℕ) (y : Data (64 + (r + 7))) : Prop :=
    ParametersAt N U src workspace (y.comap hostRegisters) ∧
      y.regs (hostRegisters found) ≤ 1 ∧
      (y.regs (hostRegisters found) = 1 ↔ ∃ s < j, hit N U s μ) ∧
      (∀ a < workspace, y.mem a = x.mem a)
  have hbody (y : Data (64 + (r + 7))) (hy : P (y.regs (hostRegisters inst)) y)
      (hlt : y.regs (hostRegisters inst) < 2 * sideLength N) :
      ∃ z, ExecWithin (w + 2) (round solver) y z
          (131 * (sideLength N * sideLength N) + T + 23) ∧
        P (y.regs (hostRegisters inst) + 1) z ∧
        z.regs (hostRegisters inst) = y.regs (hostRegisters inst) + 1 := by
    obtain ⟨hyp, hyf, hyans, hym⟩ := hy
    obtain ⟨z, hz, hzp, hzsi, hzf, hzans, hzm⟩ := exec_round_at μ solver y hyp rfl hlt hyf
      (fun i hi => (hym _ (by omega)).trans (hmem i hi)) (hidx _ hlt) hF hnF hμ hsize hbelow
      (hsolver _ hlt)
    refine ⟨z, hz, ⟨hzp, hzf, ?_, fun a ha => (hzm a ha).trans (hym a ha)⟩, hzsi⟩
    simp only [hzans, hyans, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
  obtain ⟨y, he, ⟨hyp, hyf, hyans, hym⟩, hend⟩ := ExecWithin.loop_count P
    (fun _ hy => hy.1.stop) hbody (by simp [hi]) ⟨hp, by omega, by simp [hi, hf], fun _ _ => rfl⟩
  exact ⟨y, by simpa only [loop, hi, Nat.sub_zero, Nat.add_assoc, Nat.reduceAdd] using he,
    hyp, hend, hyf, hyans, hym⟩

/-- Standalone specialization of the caller-layout execution theorem. -/
theorem exec_fill {w N U s : ℕ} (μ : ℕ → ℤ) (x : Data 64)
    (hp : Parameters N U x) (hs : x.regs inst = s)
    (hmem : ∀ i < N, x.mem (1 + i) = encode (μ i))
    (hidx : GenericRAM.Signed.Fits w ((2 * (sideLength N * sideLength N) + s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w (2 * (U : ℤ) + 1))
    (hnF : GenericRAM.Signed.Fits w (-(2 * (U : ℤ) + 1)))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (hsize : Fits (w + 2) (N + 1 + 3 * (sideLength N * sideLength N))) :
    ∃ y, ExecWithin (w + 2) fill x y (131 * (sideLength N * sideLength N) + 13) ∧
      Parameters N U y ∧ y.regs inst = s ∧ y.regs found = x.regs found ∧
      y.mem = (instanceArgs N U s μ).filled x.mem (sideLength N * sideLength N) ∧
      (∀ a < N + 1, y.mem a = x.mem a) :=
  exec_fill_at μ x hp hs hmem hidx hF hnF hμ hsize (by omega)

/-- Standalone specialization of the caller-layout execution theorem. -/
theorem exec_round {w r N U s T : ℕ} (μ : ℕ → ℤ)
    (solver : Code .standard (r + 7)) (x : Data (64 + (r + 7)))
    (hp : Parameters N U (x.comap hostRegisters))
    (hs : x.regs (hostRegisters inst) = s) (hslt : s < 2 * sideLength N)
    (hf : x.regs (hostRegisters found) ≤ 1)
    (hmem : ∀ i < N, x.mem (1 + i) = encode (μ i))
    (hidx : GenericRAM.Signed.Fits w ((2 * (sideLength N * sideLength N) + s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w (2 * (U : ℤ) + 1))
    (hnF : GenericRAM.Signed.Fits w (-(2 * (U : ℤ) + 1)))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (hsize : Fits (w + 2) (N + 1 + 3 * (sideLength N * sideLength N)))
    (hsolver : ∀ (a : Data (r + 7)) (mem : ℕ → ℕ),
      a.regs (solverArg 0) = sideLength N → a.regs (solverArg 1) = 2 * U + 1 →
      a.regs (solverArg 2) = N + 1 →
      a.regs (solverArg 3) = N + 1 + sideLength N * sideLength N →
      a.regs (solverArg 4) = N + 1 + 2 * (sideLength N * sideLength N) →
      a.regs (solverArg 5) = N + 1 + 3 * (sideLength N * sideLength N) →
      a.mem = (instanceArgs N U s μ).filled mem (sideLength N * sideLength N) →
      ∃ b, ExecWithin (w + 2) solver a b T ∧ b.regs (solverArg 6) ≤ 1 ∧
        (b.regs (solverArg 6) = 1 ↔ hit N U s μ) ∧
        (∀ a < N + 1, b.mem a = mem a)) :
    ∃ y, ExecWithin (w + 2) (round solver) x y
        (131 * (sideLength N * sideLength N) + T + 23) ∧
      Parameters N U (y.comap hostRegisters) ∧ y.regs (hostRegisters inst) = s + 1 ∧
      y.regs (hostRegisters found) ≤ 1 ∧
      (y.regs (hostRegisters found) = 1 ↔ x.regs (hostRegisters found) = 1 ∨ hit N U s μ) ∧
      (∀ a < N + 1, y.mem a = x.mem a) :=
  exec_round_at μ solver x hp hs hslt hf hmem hidx hF hnF hμ hsize (by omega) hsolver

/-- Standalone specialization of the caller-layout execution theorem. -/
theorem exec_loop {w r N U T : ℕ} (μ : ℕ → ℤ)
    (solver : Code .standard (r + 7)) (x : Data (64 + (r + 7)))
    (hp : Parameters N U (x.comap hostRegisters))
    (hi : x.regs (hostRegisters inst) = 0) (hf : x.regs (hostRegisters found) = 0)
    (hmem : ∀ i < N, x.mem (1 + i) = encode (μ i))
    (hidx : ∀ s < 2 * sideLength N,
      GenericRAM.Signed.Fits w ((2 * (sideLength N * sideLength N) + s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w (2 * (U : ℤ) + 1))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (hsize : Fits (w + 2) (N + 1 + 3 * (sideLength N * sideLength N)))
    (hsolver : ∀ s < 2 * sideLength N, ∀ (a : Data (r + 7)) (mem : ℕ → ℕ),
      a.regs (solverArg 0) = sideLength N → a.regs (solverArg 1) = 2 * U + 1 →
      a.regs (solverArg 2) = N + 1 →
      a.regs (solverArg 3) = N + 1 + sideLength N * sideLength N →
      a.regs (solverArg 4) = N + 1 + 2 * (sideLength N * sideLength N) →
      a.regs (solverArg 5) = N + 1 + 3 * (sideLength N * sideLength N) →
      a.mem = (instanceArgs N U s μ).filled mem (sideLength N * sideLength N) →
      ∃ b, ExecWithin (w + 2) solver a b T ∧ b.regs (solverArg 6) ≤ 1 ∧
        (b.regs (solverArg 6) = 1 ↔ hit N U s μ) ∧
        (∀ a < N + 1, b.mem a = mem a)) :
    ∃ y, ExecWithin (w + 2) (loop solver) x y
        (2 * sideLength N * (131 * (sideLength N * sideLength N) + T + 25) + 2) ∧
      Parameters N U (y.comap hostRegisters) ∧
      y.regs (hostRegisters inst) = 2 * sideLength N ∧
      y.regs (hostRegisters found) ≤ 1 ∧
      (y.regs (hostRegisters found) = 1 ↔ ∃ s < 2 * sideLength N, hit N U s μ) ∧
      (∀ a < N + 1, y.mem a = x.mem a) :=
  exec_loop_at μ solver x hp hi hf hmem hidx hF hμ hsize (by omega) hsolver

end Cslib.Algorithms.WordRAM.ThreeSum.Host

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Host

open Cslib.WordRAM

/-- A certified finite solver block. Unused registers and old workspace contents are arbitrary.
The caller delivers all six arguments; the solver establishes its own scratch initialization. -/
structure Callee (r : ℕ) where
  /-- The one fixed native code block, including its seven protocol registers. -/
  code : Code .standard (r + 7)
  /-- Charged instruction budget, independent of physical width, layout and matrix contents. -/
  time : ℕ → ℕ → ℕ
  /-- Multiplier for a logarithmic width guarantee, including addresses and scratch arithmetic. -/
  widthCoefficient : ℕ
  /-- The guarantee gives a positive width at every admitted call. -/
  coefficient_pos : 0 < widthCoefficient
  /-- Wider words do not change the mathematical execution. -/
  not_readsWidth : ¬code.ReadsWidth
  /-- Actual execution, exact verdict and caller-prefix preservation for arbitrary old memory. -/
  exec : ∀ (w t F ab bc ac free : ℕ) (x : Data (r + 7))
    (A B C : Fin t → Fin t → ℤ),
    0 < t → 0 < F →
    ab + t * t ≤ bc → bc + t * t ≤ ac → ac + t * t ≤ free →
    widthCoefficient * Nat.clog 2 (free + F + t + 2) ≤ w →
    x.regs (solverArg 0) = t → x.regs (solverArg 1) = F →
    x.regs (solverArg 2) = ab → x.regs (solverArg 3) = bc →
    x.regs (solverArg 4) = ac → x.regs (solverArg 5) = free →
    (∀ i j, x.mem (ab + i.val * t + j.val) = Signed.encode (A i j)) →
    (∀ i j, x.mem (bc + i.val * t + j.val) = Signed.encode (B i j)) →
    (∀ i j, x.mem (ac + i.val * t + j.val) = Signed.encode (C i j)) →
    (∀ i j, |A i j| ≤ F) → (∀ i j, |B i j| ≤ F) → (∀ i j, |C i j| ≤ F) →
    ∃ y, ExecWithin w code x y (time t F) ∧ y.regs (solverArg 6) ≤ 1 ∧
      (y.regs (solverArg 6) = 1 ↔ Cslib.Algorithms.ExactTriangle.HasZeroTriangle A B C) ∧
      ∀ a < ab, y.mem a = x.mem a

end Cslib.Algorithms.WordRAM.ThreeSum.Host

end
