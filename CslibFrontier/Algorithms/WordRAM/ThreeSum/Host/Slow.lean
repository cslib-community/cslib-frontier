/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Host.Callee
import Batteries.Data.Fin.Lemmas
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Computability.WordRAM.Width

/-!
# Caller-owned Convolution-3SUM host execution and exhaustive Exact Triangle callee

This module provides caller-owned source and workspace initialization (`prepareAt`), complete
register-argument host execution against any certified `Callee` (`bodyAt`, `exec_at`), and the
concrete finite exhaustive cubic-time Exact Triangle callee (`Slow.program`, `Slow.callee`) that
witnesses `Host.Callee` with actual native instructions.

These native ABI composition proofs and the exhaustive reference callee are original.

## Main definitions

* `Host.prepareAt`: prepare caller-owned source and matrix blocks from register arguments.
* `Host.bodyAt`: complete register-argument host using setup, builder, and instance loop.
* `Host.callerTime`: setup, matrix, loop, and finite-callee instruction bound, excluding halt.
* `Host.Slow.program`: fixed 24-register native triple scan.
* `Host.Slow.callee`: certified finite callee with charged cubic time and logarithmic width.

## Main results

* `Host.exec_prepare_at`: charged caller-layout setup with exact parameters and memory frame.
* `Host.Callee.exec_instance`: discharge the generated matrix call for any `Callee`.
* `Host.exec_at`: exact Convolution verdict and protected-prefix frame.
* `Host.Slow.exec_at`: charged execution and correctness of the exhaustive triple scan.
-/

@[expose] public section

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Host

open Cslib.WordRAM

/-- Saved caller input pointer; the existing layout and square-root banks do not change it. -/
abbrev savedSource : Fin 64 := 50

/-- Adapt the existing adjacent-block layout to the caller's chosen matrix start. -/
def callerSetup : Code .standard 64 := ram[
  savedSource ← base; base ← matAB - len; one ← #1; sqrtArg ← len ]

/-- Restore the actual source pointer after computing the caller's matrix layout. -/
def restoreSource : Code .standard 64 := ram[ base ← savedSource ]

/-- Initialize from actual register arguments, without touching any memory cell. -/
def prepareAt : Code .standard 64 :=
  .seq callerSetup (.seq (NatSqrt.program.rename sqrtRegisters) (.seq layout restoreSource))

/-- Every source/layout operation is charged. The source and all other caller memory are kept. -/
theorem exec_prepare_at {w N U src workspace : ℕ} (x : Data 64)
    (hN : x.regs len = N) (hU : x.regs upper = U)
    (hb : x.regs base = src) (hab : x.regs matAB = workspace)
    (hbelow : src + N ≤ workspace)
    (hsize : Fits w (workspace + 3 * (sideLength N * sideLength N)))
    (hfill : Fits w (4 * U + 2)) (hsqrt : Fits w (4 * N + 4)) :
    ∃ y, ExecWithin w prepareAt x y (5 * Nat.sqrt N + 24) ∧
      ParametersAt N U src workspace y ∧ y.regs inst = 0 ∧ y.regs found = 0 ∧
      y.mem = x.mem := by
  have hw : N + (workspace - N) = workspace := by omega
  have hsi : sqrtRegisters.Injective := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  unfold prepareAt callerSetup restoreSource
  wram_exec *
  wram_call (NatSqrt.exec _ (by wram_simp [sqrtRegisters, NatSqrt.arg]; exact hsqrt))
    canonical hsi with s ⟨hsr, _, hsm, _⟩
  wram_call (exec_layout_at (N := N) (U := U) (src := workspace - N) _
    (by wram_simp [hN]) (by wram_simp [hU]) (by wram_simp) (by wram_simp)
    (by wram_simp [sqrtRegisters, NatSqrt.root, hsr, NatSqrt.arg])
    (by simpa only [hw] using hsize) hfill) framed with v m ⟨hp, hi, hf, hcm⟩
  wram_exec *
  rw [hw] at hp
  exact ⟨by struct_frame hp, by wram_simp [hi], by wram_simp [hf], by wram_simp [hcm, hsm]⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Host

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Host

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.Algorithms.ThreeSum

/-- The same finite loop, initialized from caller-provided raw register arguments. -/
def bodyAt {r : ℕ} (solver : Code .standard (r + 7)) : Code .standard (64 + (r + 7)) :=
  .seq (prepareAt.rename hostRegisters) (loop solver)

/-- Complete caller-entry instruction budget; the caller charges its final halt separately. -/
def callerTime (N T : ℕ) : ℕ :=
  5 * Nat.sqrt N + 26 +
    2 * sideLength N * (131 * (sideLength N * sideLength N) + T + 25)

/-- Caller initialization and the reused native kernels do not observe physical width. -/
theorem Callee.not_readsWidth_bodyAt {r : ℕ} (c : Callee r) : ¬(bodyAt c.code).ReadsWidth := by
  have hp : ¬prepareAt.ReadsWidth := by decide
  have hf : ¬fill.ReadsWidth := by decide
  simp [bodyAt, loop, round, solverSetup, finish, Code.ReadsWidth, Code.readsWidth_rename,
    Op.ReadsWidth, Op.bin, hp, hf, c.not_readsWidth]

/-- The finite callee's matrix contract applies to the exact memory written by the builder. -/
theorem Callee.exec_instance {r w N U src workspace s : ℕ} (c : Callee r) (μ : ℕ → ℤ)
    (hvalues : ∀ i < N, |μ i| ≤ (U : ℤ))
    (hw : c.widthCoefficient * Nat.clog 2
      (workspace + 3 * (sideLength N * sideLength N) + (2 * U + 1) + sideLength N + 2) ≤ w)
    (a : Data (r + 7)) (mem : ℕ → ℕ)
    (ht : a.regs (solverArg 0) = sideLength N) (hF : a.regs (solverArg 1) = 2 * U + 1)
    (hab : a.regs (solverArg 2) = workspace)
    (hbc : a.regs (solverArg 3) = workspace + sideLength N * sideLength N)
    (hac : a.regs (solverArg 4) = workspace + 2 * (sideLength N * sideLength N))
    (hfree : a.regs (solverArg 5) = workspace + 3 * (sideLength N * sideLength N))
    (hm : a.mem = (instanceArgsAt N U src workspace s μ).filled mem
      (sideLength N * sideLength N)) :
    ∃ b, ExecWithin w c.code a b (c.time (sideLength N) (2 * U + 1)) ∧
      b.regs (solverArg 6) ≤ 1 ∧ (b.regs (solverArg 6) = 1 ↔ hit N U s μ) ∧
      ∀ p < workspace, b.mem p = mem p := by
  let t := sideLength N
  let A : Fill.Args := instanceArgsAt N U src workspace s μ
  let v : Fin t := ⟨0, by dsimp only [t, sideLength]; omega⟩
  have hmat := A.matrices_filled mem (by dsimp only [A, instanceArgsAt]; omega)
    (by dsimp only [A, instanceArgsAt]; omega)
  have hb := weights_abs_le (t := t) (s := s) (show (0 : ℤ) ≤ U by positivity) hvalues
  obtain ⟨b, he, hbool, hans, hframe⟩ := c.exec w t (2 * U + 1) workspace
    (workspace + t * t) (workspace + 2 * (t * t)) (workspace + 3 * (t * t)) a
    (weightAB N μ (2 * U + 1)) (weightBC N s μ (2 * U + 1))
    (weightAC N s μ (2 * U + 1)) (by dsimp only [t, sideLength]; omega) (by omega)
    (by omega) (by omega) (by omega) hw ht hF hab hbc hac hfree
    (fun i j => hm ▸ (hmat i j v).1) (fun i j => hm ▸ (hmat v i j).2.1)
    (fun i j => hm ▸ (hmat i v j).2.2) (fun i j => by exact_mod_cast (hb i j v).1)
    (fun i j => by exact_mod_cast (hb v i j).2.1) (fun i j => by exact_mod_cast (hb i v j).2.2)
  refine ⟨b, he, hbool, hans, fun p hp => (hframe p hp).trans ?_⟩
  rw [hm]
  apply Fill.Args.outside_filled
  all_goals dsimp only [instanceArgsAt]; omega

/-- Actual caller-argument execution with a Boolean Convolution verdict and a full prefix frame. -/
theorem exec_at {r w N U src workspace : ℕ} (c : Callee r) (μ : ℕ → ℤ)
    (x : Data (64 + (r + 7)))
    (hN : x.regs (hostRegisters len) = N) (hU : x.regs (hostRegisters upper) = U)
    (hb : x.regs (hostRegisters base) = src) (hab : x.regs (hostRegisters matAB) = workspace)
    (hbelow : src + N ≤ workspace)
    (hvalues : ∀ i < N, |μ i| ≤ (U : ℤ))
    (hmem : ∀ i < N, x.mem (src + i) = encode (μ i))
    (hidx : ∀ s < 2 * sideLength N,
      GenericRAM.Signed.Fits w ((2 * (sideLength N * sideLength N) + s + 1 : ℕ) : ℤ))
    (hF : GenericRAM.Signed.Fits w (2 * (U : ℤ) + 1))
    (hμ : ∀ i < N, GenericRAM.Signed.Fits w (μ i))
    (hsize : Fits (w + 2) (workspace + 3 * (sideLength N * sideLength N)))
    (hfill : Fits (w + 2) (4 * U + 2)) (hsqrt : Fits (w + 2) (4 * N + 4))
    (hcw : c.widthCoefficient * Nat.clog 2
      (workspace + 3 * (sideLength N * sideLength N) + (2 * U + 1) + sideLength N + 2) ≤ w + 2) :
    ∃ y, ExecWithin (w + 2) (bodyAt c.code) x y
        (callerTime N (c.time (sideLength N) (2 * U + 1))) ∧
      y.regs (hostRegisters found) ≤ 1 ∧
      (y.regs (hostRegisters found) = 1 ↔ Convolution N μ) ∧
      ∀ p < workspace, y.mem p = x.mem p := by
  obtain ⟨a, ha, ⟨hap, hai, haf, hpm⟩, -⟩ :=
    ExecWithin.rename_post (hostRegisters_injective (r := r + 7))
      (exec_prepare_at (x.comap hostRegisters) hN hU hb hab hbelow hsize hfill hsqrt)
  obtain ⟨y, hy, _, _, hyf, hyans, hym⟩ := exec_loop_at μ c.code a hap hai haf
    (fun i hi => (congrFun hpm (src + i)).trans (hmem i hi)) hidx hF hμ hsize hbelow
    fun s _ => c.exec_instance μ hvalues hcw
  exact ⟨y, (ha.seq hy).mono (by dsimp only [callerTime]; omega), hyf,
    hyans.trans (convolution_iff_sqrt (U := (U : ℤ)) (by positivity) hvalues).symm,
    fun p hp => (hym p hp).trans (congrFun hpm p)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Host

end

section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Host.Slow

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Raw number of vertices per part. -/
abbrev side : Fin 24 := 0
/-- AB matrix pointer. -/
abbrev ab : Fin 24 := 2
/-- BC matrix pointer. -/
abbrev bc : Fin 24 := 3
/-- AC matrix pointer. -/
abbrev ac : Fin 24 := 4
/-- The free-pointer argument is overwritten by zero after entry. -/
abbrev zero : Fin 24 := 5
/-- Raw Boolean return value. -/
abbrev out : Fin 24 := 6
/-- Next flattened triple. -/
abbrev current : Fin 24 := 7
/-- Number of cells per matrix. -/
abbrev area : Fin 24 := 8
/-- Number of triples. -/
abbrev stop : Fin 24 := 9
/-- Loop increment. -/
abbrev one : Fin 24 := 10
/-- Sign-and-magnitude radix. -/
abbrev two : Fin 24 := 11
/-- First vertex index. -/
abbrev iReg : Fin 24 := 12
/-- Second vertex index. -/
abbrev jReg : Fin 24 := 13
/-- Third vertex index. -/
abbrev kReg : Fin 24 := 14
/-- Actual matrix-load address. -/
abbrev address : Fin 24 := 15
/-- The three actual loaded edge words. -/
def word (j : Fin 3) : Fin 24 := ⟨16 + j.val, by omega⟩
/-- Sum of positive magnitudes. -/
abbrev positive : Fin 24 := 19
/-- Sum of negative magnitudes. -/
abbrev negative : Fin 24 := 20
/-- Magnitude of the current encoded edge. -/
abbrev magnitude : Fin 24 := 21
/-- Sign bit of the current encoded edge. -/
abbrev sign : Fin 24 := 22
/-- Flattened second and third vertex indices. -/
abbrev remainder : Fin 24 := 23

private def positivePart (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else 0
private def negativePart (v : ℕ) : ℕ := if v % 2 = 0 then 0 else v / 2

private theorem zero_iff (a b c : ℕ) : decode a + decode b + decode c = 0 ↔
    positivePart a + positivePart b + positivePart c =
      negativePart a + negativePart b + negativePart c := by
  unfold decode positivePart negativePart
  split_ifs <;> omega

private theorem parts_le (v : ℕ) : positivePart v ≤ v / 2 ∧ negativePart v ≤ v / 2 := by
  unfold positivePart negativePart
  split_ifs <;> omega

/-- Add one encoded edge to its positive or negative magnitude sum. -/
def accumulate (j : Fin 3) : Code .standard 24 :=
  let v := word j
  ram[ magnitude ← v / two; sign ← v % two;
    if sign = zero then [ positive ← positive + magnitude ]
      else [ negative ← negative + magnitude ] ]

/-- Compute three indices and load the three corresponding matrix cells. -/
def loadTriple : Code .standard 24 :=
  let va := word 0
  let vb := word 1
  let vc := word 2
  ram[ iReg ← current / area; remainder ← current % area;
    jReg ← remainder / side; kReg ← remainder % side;
    address ← iReg * side; address ← address + jReg; address ← ab + address; va ← *address;
    address ← jReg * side; address ← address + kReg; address ← bc + address; vb ← *address;
    address ← iReg * side; address ← address + kReg; address ← ac + address; vc ← *address;
    positive ← #0; negative ← #0 ]

/-- Retain a found zero-weight triangle and advance to the next triple. -/
def finish : Code .standard 24 := ram[
  if positive = negative then [ out ← one ] else [ out ← out ];
  current ← current + one ]

/-- One fully charged triple scan. -/
def body : Code .standard 24 :=
  .seq loadTriple (.seq (accumulate 0) (.seq (accumulate 1) (.seq (accumulate 2) finish)))

/-- Initialize every scratch value used before the first triple. -/
def setup : Code .standard 24 := ram[
  current ← #0; area ← side * side; stop ← area * side;
  one ← #1; two ← #2; zero ← #0; out ← #0 ]

/-- Exhaust all `t³` triples using native division/remainder and actual matrix loads. -/
def program : Code .standard 24 := .seq setup (.loop (.lt current stop) body)

private def triangleAt {t : ℕ} (A B C : Fin t → Fin t → ℤ)
    (q : Fin (t * (t * t))) : Prop :=
  A q.divNat q.modNat.divNat + B q.modNat.divNat q.modNat.modNat +
    C q.divNat q.modNat.modNat = 0

private theorem exists_triangleAt {t : ℕ} (A B C : Fin t → Fin t → ℤ) :
    (∃ q, triangleAt A B C q) ↔ Cslib.Algorithms.ExactTriangle.HasZeroTriangle A B C := by
  refine ⟨fun ⟨q, hq⟩ => ⟨q.divNat, q.modNat.divNat, q.modNat.modNat, hq⟩, fun ⟨i, j, k, h⟩ =>
    ⟨Fin.mkDivMod i (Fin.mkDivMod j k), ?_⟩⟩
  simpa only [triangleAt, Fin.divNat_mkDivMod, Fin.modNat_mkDivMod] using h

private theorem exec_accumulate {w v : ℕ} (j : Fin 3) (x : Data 24)
    (hv : x.regs (word j) = v) (h2 : x.regs two = 2) (h0 : x.regs zero = 0)
    (h2fit : Fits w 2) (hmag : Fits w (v / 2))
    (hp : Fits w (x.regs positive + v / 2))
    (hn : Fits w (x.regs negative + v / 2)) :
    ∃ y, ExecWithin w (accumulate j) x y 5 ∧
      y.regs positive = x.regs positive + positivePart v ∧
      y.regs negative = x.regs negative + negativePart v ∧ y.mem = x.mem := by
  have hne : (word j : Fin 24) ≠ magnitude :=
    (by decide : ∀ j : Fin 3, (word j : Fin 24) ≠ magnitude) j
  wram_exec [accumulate, hv, h2, h0, hmag, show Fits w (v % 2) by fits, hp, hn, hne]
  all_goals exact ⟨by wram_simp [positivePart, hc], by wram_simp [negativePart, hc], rfl⟩

private theorem exec_loadTriple {w t F abp bcp acp free v₀ v₁ v₂ : ℕ}
    (x : Data 24) (hs : x.regs side = t) (hab : x.regs ab = abp)
    (hbc' : x.regs bc = bcp) (hac' : x.regs ac = acp) (harea : x.regs area = t * t)
    (q : Fin (t * (t * t))) (hq : x.regs current = q.val)
    (hbc : abp + t * t ≤ free) (hac : bcp + t * t ≤ free) (hf : acp + t * t ≤ free)
    (hfit : Fits w (free + t * (t * t) + 6 * F + 10))
    (hv₀ : x.mem (abp + q.divNat.val * t + q.modNat.divNat.val) = v₀)
    (hv₁ : x.mem (bcp + q.modNat.divNat.val * t + q.modNat.modNat.val) = v₁)
    (hv₂ : x.mem (acp + q.divNat.val * t + q.modNat.modNat.val) = v₂) :
    ∃ y, ExecWithin w loadTriple x y 18 ∧
      y.regs (word 0) = v₀ ∧ y.regs (word 1) = v₁ ∧ y.regs (word 2) = v₂ ∧
      y.regs positive = 0 ∧ y.regs negative = 0 ∧ y.mem = x.mem := by
  have hcell (a b : Fin t) : a.val * t + b.val < t * t := by
    simpa only [Fin.coe_mkDivMod, Nat.mkDivMod_def, Nat.mul_comm] using (Fin.mkDivMod a b).isLt
  have := q.divNat.isLt; have := q.modNat.isLt
  have := q.modNat.divNat.isLt; have := q.modNat.modNat.isLt
  have := hcell q.divNat q.modNat.divNat
  have := hcell q.modNat.divNat q.modNat.modNat
  have := hcell q.divNat q.modNat.modNat
  simp only [Fin.coe_divNat, Fin.coe_modNat, Nat.add_assoc] at hv₀ hv₁ hv₂ this
  have htfree : t ≤ free := (Nat.le_mul_self t).trans (by omega)
  wram_exec [loadTriple, hs, harea, hab, hbc', hac', hq, hv₀, hv₁, hv₂]
  · exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
  all_goals simp only [Fin.coe_divNat, Fin.coe_modNat] at *; fits

private theorem magnitude_le {F : ℕ} {z : ℤ} (h : |z| ≤ (F : ℤ)) : encode z / 2 ≤ F := by
  rw [encode_div_two]
  exact_mod_cast (by simpa only [Int.natCast_natAbs] using h : (z.natAbs : ℤ) ≤ F)

private theorem exec_body {w t F abp bcp acp free : ℕ}
    (A B C : Fin t → Fin t → ℤ) (x : Data 24)
    (hs : x.regs side = t) (hab : x.regs ab = abp) (hbc' : x.regs bc = bcp)
    (hac' : x.regs ac = acp) (harea : x.regs area = t * t)
    (h1 : x.regs one = 1) (h2 : x.regs two = 2) (h0 : x.regs zero = 0)
    (q : Fin (t * (t * t))) (hq : x.regs current = q.val) (hbool : x.regs out ≤ 1)
    (hbc : abp + t * t ≤ free) (hac : bcp + t * t ≤ free) (hf : acp + t * t ≤ free)
    (hfit : Fits w (free + t * (t * t) + 6 * F + 10))
    (hmA : ∀ i j, x.mem (abp + i.val * t + j.val) = encode (A i j))
    (hmB : ∀ i j, x.mem (bcp + i.val * t + j.val) = encode (B i j))
    (hmC : ∀ i j, x.mem (acp + i.val * t + j.val) = encode (C i j))
    (hA : ∀ i j, |A i j| ≤ (F : ℤ)) (hB : ∀ i j, |B i j| ≤ (F : ℤ))
    (hC : ∀ i j, |C i j| ≤ (F : ℤ)) :
    ∃ y, ExecWithin w body x y 37 ∧
      y.regs current = q.val + 1 ∧ y.regs out ≤ 1 ∧
      (y.regs out = 1 ↔ x.regs out = 1 ∨ triangleAt A B C q) ∧ y.mem = x.mem := by
  let za := A q.divNat q.modNat.divNat
  let zb := B q.modNat.divNat q.modNat.modNat
  let zc := C q.divNat q.modNat.modNat
  have hva : encode za / 2 ≤ F := magnitude_le (hA _ _)
  have hvb : encode zb / 2 ≤ F := magnitude_le (hB _ _)
  have hvc : encode zc / 2 ≤ F := magnitude_le (hC _ _)
  have ⟨hpa₁, hpa₂⟩ := parts_le (encode za)
  have ⟨hpb₁, hpb₂⟩ := parts_le (encode zb)
  have hqlt := q.isLt
  refine WP.exists_execWithin ?_
  unfold body
  wram_call (exec_loadTriple (v₀ := encode za) (v₁ := encode zb) (v₂ := encode zc) x
      hs hab hbc' hac' harea q hq hbc hac hf hfit (hmA _ _) (hmB _ _) (hmC _ _))
    framed with v₁ m₁ ⟨ha₀, ha₁, ha₂, hap, han, ham⟩
  wram_call (exec_accumulate (v := encode za) 0 _ ..) framed [ha₀, h2, h0, hap, han]
    with v₂ m₂ ⟨hbp, hbn, hbm⟩
  wram_call (exec_accumulate (v := encode zb) 1 _ ..) framed [ha₁, h2, h0, hbp, hbn, hap, han]
    with v₃ m₃ ⟨hcp, hcn, hcm⟩
  wram_call (exec_accumulate (v := encode zc) 2 _ ..)
      framed [ha₂, h2, h0, hcp, hcn, hbp, hbn, hap, han]
    with v₄ m₄ ⟨hdp, hdn, hdm⟩
  have hhit : v₄ positive = v₄ negative ↔ triangleAt A B C q := by
    simpa only [hdp, hcp, hbp, hap, hdn, hcn, hbn, han, Nat.zero_add, decode_encode,
      za, zb, zc, triangleAt] using (zero_iff (encode za) (encode zb) (encode zc)).symm
  wram_exec [finish, h1, hq]
  · refine ⟨by wram_simp, by wram_simp, by wram_simp [hhit.mp, hc]; tauto,
      by wram_simp [hdm, hcm, hbm, ham]⟩
  · refine ⟨by wram_simp, by wram_simp [hbool], by wram_simp [hhit.not.mp, hc]; tauto,
      by wram_simp [hdm, hcm, hbm, ham]⟩

/-- Execute the real exhaustive block from arbitrary old registers and memory. Source spans
may alias: each only needs to end below the supplied address bound. Every memory cell survives,
including dirty scratch. Empty input returns zero through the actual zero-iteration loop. -/
theorem exec_at {w t F abp bcp acp free : ℕ}
    (A B C : Fin t → Fin t → ℤ) (x : Data 24)
    (ht : x.regs side = t) (hab : x.regs ab = abp)
    (hbc : x.regs bc = bcp) (hac : x.regs ac = acp)
    (hAB : abp + t * t ≤ free) (hBC : bcp + t * t ≤ free)
    (hAC : acp + t * t ≤ free)
    (hfit : Fits w (free + t * (t * t) + 6 * F + 10))
    (hmA : ∀ i j, x.mem (abp + i.val * t + j.val) = encode (A i j))
    (hmB : ∀ i j, x.mem (bcp + i.val * t + j.val) = encode (B i j))
    (hmC : ∀ i j, x.mem (acp + i.val * t + j.val) = encode (C i j))
    (hA : ∀ i j, |A i j| ≤ (F : ℤ)) (hB : ∀ i j, |B i j| ≤ (F : ℤ))
    (hC : ∀ i j, |C i j| ≤ (F : ℤ)) :
    ∃ y, ExecWithin w program x y (39 * (t * (t * t)) + 9) ∧ y.regs out ≤ 1 ∧
      (y.regs out = 1 ↔ Cslib.Algorithms.ExactTriangle.HasZeroTriangle A B C) ∧
      y.mem = x.mem := by
  have hstop : Fits w (t * t * t) := by rw [Nat.mul_assoc]; fits
  wram_exec [program, setup, ht, hstop]
  wram_fold (fun rest y =>
      y.regs current + rest.length = t * (t * t) ∧ y.regs out ≤ 1 ∧
      (y.regs out = 1 ↔ ∃ q : Fin (t * (t * t)), q.val < y.regs current ∧ triangleAt A B C q) ∧
      y.mem = x.mem)
    over (List.replicate (t * (t * t)) ()) cost (fun _ => 37)
  case init => wram_simp; exact ⟨List.length_replicate, by simp⟩
  case exit => rintro v m ⟨hc, -⟩; rw [Nat.mul_assoc]; omega
  case step =>
    rintro _ as v m ⟨hcur, hyb, hyo, hym⟩
    have hlt : v current < t * (t * t) := by omega
    refine ⟨by rw [Nat.mul_assoc]; omega, ?_⟩
    let q : Fin (t * (t * t)) := ⟨v current, hlt⟩
    wram_call (exec_body (F := F) (free := free) (q := q) A B C _ ..)
        [ht, hab, hbc, hac, hAB, hBC, hAC, hfit, hym, hmA, hmB, hmC, hA, hB, hC, hyb]
      with z ⟨hzq, hzb, hzo, hzm⟩
    wram_simp [hym] at hzq hzb hzo hzm
    refine ⟨le_rfl, by dsimp [q] at hzq; omega, hzb, ?_, hzm⟩
    rw [hzo, hyo, hzq]
    constructor
    · rintro (⟨p, hp, hh⟩ | hh)
      · exact ⟨p, by dsimp [q]; omega, hh⟩
      · exact ⟨q, by dsimp [q]; omega, hh⟩
    · rintro ⟨p, hp, hh⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt' | heq
      · exact Or.inl ⟨p, hlt', hh⟩
      · exact Or.inr ((Fin.ext heq : p = q) ▸ hh)
  case post =>
    rintro v m ⟨hcur, hyb, hyo, hym⟩
    rw [hcur] at hyo
    refine ⟨by simp only [List.map_const', List.sum_replicate, List.length_replicate,
        Nat.nsmul_eq_mul]; omega,
      hyb, (hyo.trans ⟨fun ⟨q, _, hq⟩ => ⟨q, hq⟩, fun ⟨q, hq⟩ => ⟨q, q.isLt, hq⟩⟩).trans
        (exists_triangleAt A B C), hym⟩

private theorem fits_budget {w t F abp bcp acp free : ℕ}
    (ht : 0 < t) (hF : 0 < F)
    (hABBC : abp + t * t ≤ bcp) (hBCAC : bcp + t * t ≤ acp)
    (hfree : acp + t * t ≤ free)
    (hw : 8 * Nat.clog 2 (free + F + t + 2) ≤ w) :
    Fits w (free + t * (t * t) + 6 * F + 10) := by
  let S := free + F + t + 2
  have hs : 7 ≤ S := by have := Nat.mul_pos ht ht; omega
  have ht3 : t * (t * t) ≤ S ^ 3 := by
    simpa only [pow_succ, pow_zero, one_mul, Nat.mul_assoc] using
      Nat.pow_le_pow_left (by omega : t ≤ S) 3
  have hs3 : S ≤ S ^ 3 := Nat.le_self_pow (by decide) S
  have h10 : 10 ≤ S ^ 3 := (by decide : 10 ≤ 7 ^ 3).trans (Nat.pow_le_pow_left hs 3)
  have h9 : 9 ≤ S ^ 2 := (by decide : 9 ≤ 7 ^ 2).trans (Nat.pow_le_pow_left hs 2)
  have hbound : free + t * (t * t) + 6 * F + 10 < S ^ 6 :=
    calc _ ≤ 9 * S ^ 3 := by omega
      _ ≤ S ^ 2 * S ^ 3 := Nat.mul_le_mul_right _ h9
      _ = S ^ 5 := by ring
      _ < S ^ 6 := Nat.pow_lt_pow_right (by omega) (by decide)
  exact hbound.trans_le <|
    calc S ^ 6 ≤ (2 ^ Nat.clog 2 S) ^ 6 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) S) 6
      _ = 2 ^ (6 * Nat.clog 2 S) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by change 8 * Nat.clog 2 S ≤ w at hw; omega)

/-- Actual finite cubic-time solver used to inhabit the complete host's callee contract.
It preserves all memory, works on arbitrary signed matrices, and never reads physical width. -/
def callee : Callee 17 where
  code := program
  time t _ := 40 * (t * (t * t)) + 16
  widthCoefficient := 8
  coefficient_pos := by decide
  not_readsWidth := by decide
  exec := by
    intro w t F abp bcp acp free x A B C ht hF hABBC hBCAC hfree hw
      hside _ hab hbc hac _ hmA hmB hmC hA hB hC
    have hfit := fits_budget ht hF hABBC hBCAC hfree hw
    obtain ⟨y, he, hb, hans, hm⟩ := exec_at A B C x hside hab hbc hac
      (by omega) (by omega) hfree hfit hmA hmB hmC hA hB hC
    exact ⟨y, he.mono (by omega), hb, hans, fun a _ => congrFun hm a⟩

end Cslib.Algorithms.WordRAM.ThreeSum.Host.Slow

end
