/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Copy
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.InputSpec
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall

/-!
# Complete original-array adaptation and actual word accumulation

All three real copy calls operate only on original squares. Their sum and memory effects
are composed without a clean destination, a supplied list of words or a layout certificate.
The implementation interfaces here retain numerical fits; the complete caller derives them
from original input bounds and the computed virtual-window threshold.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime

open Cslib.WordRAM

/-- Original raw-word sum computed while copying the three source squares. -/
@[expose] def matrixWordSum (mem : ℕ → ℕ) (n ab bc ac : ℕ) : ℕ :=
  ArrayCopySum.wordSum mem ab (n * n) + ArrayCopySum.wordSum mem bc (n * n) +
    ArrayCopySum.wordSum mem ac (n * n)

/-- Original canonical source words identify the actual native sum with the original list
sum used by source-width admission. No additional matrix traversal is performed. -/
theorem matrixWordSum_eq_rawTotal {n ab bc ac : ℕ} (mem : ℕ → ℕ) (values : List ℤ)
    (vab : ∀ q < n * n, mem (ab + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, mem (bc + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, mem (ac + q) = Signed.encode (values.getD (2 * (n * n) + q) 0)) :
    matrixWordSum mem n ab bc ac = rawTotal n values := by
  dsimp only [matrixWordSum, ArrayCopySum.wordSum]
  rw [Finset.sum_congr rfl fun q hq => vab q (Finset.mem_range.mp hq),
    Finset.sum_congr rfl fun q hq => vbc q (Finset.mem_range.mp hq),
    Finset.sum_congr rfl fun q hq => vac q (Finset.mem_range.mp hq), rawTotal_split]

/-- Actual stores/copies and their complete linear charge. The three sources may alias each
other, but precede workspace. Only original source/end/sum quantities occur in the fits. -/
theorem exec_adapt {W : ℕ} (x : Data 640)
    (hab : x.regs Reg.ab + x.regs Reg.n * x.regs Reg.n ≤ x.regs Reg.base)
    (hbc : x.regs Reg.bc + x.regs Reg.n * x.regs Reg.n ≤ x.regs Reg.base)
    (hac : x.regs Reg.ac + x.regs Reg.n * x.regs Reg.n ≤ x.regs Reg.base)
    (hfit : Fits W (x.regs Reg.base + 4 * (x.regs Reg.n * x.regs Reg.n) +
      matrixWordSum x.mem (x.regs Reg.n) (x.regs Reg.ab) (x.regs Reg.bc) (x.regs Reg.ac) +
      1024)) :
    ∃ y, ExecWithin W adapt x y (24 * (x.regs Reg.n * x.regs Reg.n) + 38) ∧
      y.mem = copyMemory x.mem (x.regs Reg.base) (x.regs Reg.n) (x.regs Reg.dimension)
        (x.regs Reg.groups) (x.regs Reg.prime) (x.regs Reg.ab) (x.regs Reg.bc) (x.regs Reg.ac) ∧
      y.regs Reg.total = matrixWordSum x.mem (x.regs Reg.n)
        (x.regs Reg.ab) (x.regs Reg.bc) (x.regs Reg.ac) ∧
      ∀ j : Fin 640, j.val < 608 → y.regs j = x.regs j := by
  set n := x.regs Reg.n
  set b := x.regs Reg.base
  set ab := x.regs Reg.ab
  set bc := x.regs Reg.bc
  set ac := x.regs Reg.ac
  let N := n * n
  let Sa := ArrayCopySum.wordSum x.mem ab N
  let Sb := ArrayCopySum.wordSum x.mem bc N
  let Sc := ArrayCopySum.wordSum x.mem ac N
  dsimp only [matrixWordSum] at hfit ⊢
  have h1 : Fits W 1 := hfit.of_le (by omega)
  have hsum {m : ℕ → ℕ} (hm : ∀ q < b, m q = x.mem q) {s : ℕ} (hs : s + N ≤ b) :
      ArrayCopySum.wordSum m s N = ArrayCopySum.wordSum x.mem s N :=
    Finset.sum_congr rfl fun q hq => hm _ (by have := Finset.mem_range.mp hq; omega)
  refine WP.exists_execWithin ?_
  unfold adapt
  wram_call (exec_header x ..) with h ⟨harea, hconst, hmem, hregs⟩
  have hbelow0 (q : ℕ) (hq : q < b) : h.mem q = x.mem q :=
    hmem ▸ headerMemory_below _ _ _ _ _ _ _ hq
  have hsumA : ArrayCopySum.wordSum h.mem (x.regs Reg.ab) (x.regs Reg.n * x.regs Reg.n) = Sa :=
    hsum hbelow0 hab
  wram_exec [firstCopy, harea, hconst, hregs Reg.ab (by decide), hregs Reg.base (by decide)]
  wram_call (ArrayCopySum.exec _ h1 ..) canonical [hsumA, hab, Sa]
    with c₁ ⟨cm₁, -, c₁_dst, c₁_len, c₁_total⟩
  wram_simp [id, hsumA] at cm₁ c₁_dst c₁_len c₁_total
  have hbelow1 (q : ℕ) (hq : q < b) : c₁.mem q = x.mem q := by
    rw [cm₁, ArrayCopy.copyPrefix_outside (by omega)]; exact hbelow0 q hq
  have hsumB : ArrayCopySum.wordSum c₁.mem (x.regs Reg.bc) (x.regs Reg.n * x.regs Reg.n) = Sb :=
    hsum hbelow1 hbc
  wram_exec [nextCopy, hregs Reg.bc (by decide), c₁_dst, c₁_len]
  wram_call (ArrayCopySum.exec _ h1 ..) canonical [hsumB, hbc, c₁_total, c₁_len, Sa, Sb]
    with c₂ ⟨cm₂, -, c₂_dst, c₂_len, c₂_total⟩
  wram_simp [id, hsumB, c₁_total, c₁_len] at cm₂ c₂_dst c₂_len c₂_total
  have hbelow2 (q : ℕ) (hq : q < b) : c₂.mem q = x.mem q := by
    rw [cm₂, ArrayCopy.copyPrefix_outside (by omega)]; exact hbelow1 q hq
  have hsumC : ArrayCopySum.wordSum c₂.mem (x.regs Reg.ac) (x.regs Reg.n * x.regs Reg.n) = Sc :=
    hsum hbelow2 hac
  wram_exec [nextCopy, hregs Reg.ac (by decide), c₂_dst, c₂_len]
  wram_call (ArrayCopySum.exec _ h1 ..) canonical [hsumC, hac, c₂_total, c₂_len, Sa, Sb, Sc]
    with c₃ ⟨cm₃, -, -, -, c₃_total⟩
  wram_simp [id, hsumC, c₂_total, c₂_len] at cm₃ c₃_total
  wram_exec [c₃_total]
  refine ⟨by wram_simp [c₁_len, c₂_len]; dsimp only [n]; omega, ?_,
    by wram_simp [Sa, Sb, Sc]; rfl, fun j hj => ?_⟩
  · wram_simp [cm₃, cm₂, cm₁, hmem, copyMemory]; rfl
  · have hnot : ∀ i : Fin 8, copyBank i ≠ j := fun i h => by
      have := congrArg Fin.val h; change 620 + i.val = j.val at this; omega
    have hne : j ≠ Reg.total := Fin.ne_of_val_ne (by change j.val ≠ 608; omega)
    wram_simp [hne, hnot, hregs j (by omega)]

end Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime
