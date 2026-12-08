/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TwoSAT.EquivDFS
public import CslibFrontier.Algorithms.WordRAM.TwoSAT.Layout
import CslibFrontier.Algorithms.WordRAM.TwoSAT.ImplDeg
import CslibFrontier.Algorithms.WordRAM.TwoSAT.ImplFill
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Implication-graph CSR assembly (`buildImplCSRCode`, `buildImplCSRCode_spec`)

Combines degree counting, prefix sums, and edge backfilling to establish `CSRAt G.adjFin`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TwoSAT

open Cslib.Logic.PL Cslib.WordRAM
open Cslib.Algorithms.Lean.TwoSAT
open Cslib.Algorithms.WordRAM.ClauseCode
open Reg Cslib.Algorithms.WordRAM.DFS Cslib.Algorithms.WordRAM.DFS.Reg

/-- Build the CSR representation of `G.adjFin` at `(offB, edgeB)` in `O(n + |φ|)` steps. -/
def buildImplCSRCode : Code .standard 28 :=
  (zeroBlockCode curB).seq
    ((ram[ iReg ← cZero; pReg ← cThree ]).seq
      ((Code.loop (.lt iReg mClauses) implDegBody).seq
        (prefixSumCode.seq
          ((ram[ iReg ← cZero; pReg ← cThree ]).seq
            (Code.loop (.lt iReg mClauses) implFillBody)))))

attribute [local wram_arith] Instance.workBase kOffAddr kEdgeAddr kCurAddr

theorem buildImplCSRCode_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound)
    (hcs : ∀ c ∈ G.φ, 1 ≤ c.length ∧ c.length ≤ 2) {x : Data 28}
    (hcm : ClauseMemAt x.mem 3 G.φ)
    (hc0 : x.regs cZero = 0) (hc1 : x.regs cOne = 1) (hc3 : x.regs cThree = 3)
    (hm : x.regs mClauses = G.φ.length) (hNv : x.regs nVerts = 2 * G.n)
    (hoffB : x.regs offB = kOffAddr G.workBase)
    (hedgeB : x.regs edgeB = kEdgeAddr G.workBase (2 * G.n))
    (hcurB : x.regs curB = kCurAddr G.workBase (2 * G.n) (2 * G.φ.length)) :
    ∃ y, ExecWithin w buildImplCSRCode x y (26 * G.n + 49 * G.φ.length + 18) ∧
      CSRAt G.adjFin (kOffAddr G.workBase) (kEdgeAddr G.workBase (2 * G.n)) y.mem ∧
      (∀ a, a < G.workBase → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  have hfit_ps : Fits w (kCurAddr G.workBase (2 * G.n) (2 * G.φ.length) + 2 * G.n +
      2 * G.φ.length + 2) :=
    G.fits_of_le hfit (by
      simp only [kCurAddr, Instance.workBase, Instance.outAddrBase, G.encode_length,
        Instance.wordBound]; omega)
  have hlen_enc : 3 + (G.φ.flatMap (encodeClauseBy Fin.val)).length = G.encode.length + 1 := by
    simp only [Instance.encode, List.length_cons]; omega
  -- The encoded clauses lie below `G.workBase`, which no stage writes.
  have hcm_of {m : ℕ → ℕ} (hm : ∀ a < G.workBase, m a = x.mem a) : ClauseMemAt m 3 G.φ :=
    fun k hk => (hm _ (by simp only [Instance.workBase, Instance.outAddrBase]; omega)).trans
      (hcm k hk)
  refine WP.exists_execWithin ?_
  wram_exec [buildImplCSRCode]
  have himpl : G.φ = [] ∨ G.φ.foldl addClauseEdges (fun _ => []) = implicationAdj G.φ := .inr rfl
  wram_call (zeroBlockCode_spec curB) with x₁ ⟨hx₁_zero, hx₁_out, hx₁_fr⟩
  have hcm₁ : ClauseMemAt x₁.mem 3 G.φ := hcm_of fun a ha => hx₁_out a (by wram_omega)
  wram_exec [hx₁_fr, hc0, hc3]
  wram_call (implDegLoop_spec G hfit G.φ (fun _ => []) 0 3) [hx₁_fr, hc1, hm, hcurB, hcs,
    hlen_enc, himpl, hcm₁] with x₃ ⟨hx₃_deg, hx₃_out, hx₃_fr⟩
  wram_call (prefixSumCode_spec G.adjFin (kCurAddr G.workBase (2 * G.n) (2 * G.φ.length))
    (kOffAddr G.workBase) (2 * G.φ.length) (by wram_omega) (csrOffset_adjFin_le G) hfit_ps
    (hdeg := hx₃_deg)) [hx₃_fr, hx₁_fr, hc0, hc1, hcurB, hoffB, hNv]
    with x₄ ⟨hx₄_off, hx₄_cur, hx₄_out, hx₄_fr⟩
  have hlow₄ (a : ℕ) (ha : a < G.workBase) : x₄.mem a = x.mem a := by
    wram_simp [hx₄_out a (by wram_omega), hx₃_out a (by wram_omega), hx₁_out a (by wram_omega)]
  have hcm₄ : ClauseMemAt x₄.mem 3 G.φ := hcm_of hlow₄
  have hpcsr := partialCSRAt_init G.adjFin _ (kEdgeAddr G.workBase (2 * G.n)) x₄.mem hx₄_cur
  wram_exec [hx₄_fr, hx₃_fr, hx₁_fr, hc0, hc3]
  wram_call (implFillLoop_spec G hfit G.φ (fun _ => []) 0 3) [hx₄_fr, hx₃_fr, hx₁_fr, hc1, hm,
    hcurB, hedgeB, hcs, hlen_enc, himpl, hcm₄, hpcsr] with y ⟨hy_pcsr, hy_out, hy_fr⟩
  refine ⟨by omega, csrAt_of_partialCSRAt G.adjFin _ _ _ y.mem (fun u hu => ?_) hy_pcsr,
    fun a ha => ?_, fun r hr => ?_⟩
  · wram_simp [hy_out (kOffAddr G.workBase + u) (by wram_omega), hx₄_off u hu]
  · wram_simp [hy_out a (by wram_omega), hlow₄ a ha]
  · wram_simp [hy_fr, hx₄_fr, hx₃_fr, hx₁_fr]

theorem not_readsWidth_buildImplCSRCode : ¬ buildImplCSRCode.ReadsWidth := by
  simp [buildImplCSRCode, Code.ReadsWidth, Op.ReadsWidth,
    not_readsWidth_zeroBlockCode, not_readsWidth_implDegBody,
    not_readsWidth_prefixSumCode, not_readsWidth_implFillBody]

theorem isRandFree_buildImplCSRCode : buildImplCSRCode.IsRandFree := by
  simp only [buildImplCSRCode, Code.IsRandFree,
    isRandFree_zeroBlockCode, isRandFree_implDegBody,
    isRandFree_prefixSumCode, isRandFree_implFillBody, and_self]

end Cslib.Algorithms.WordRAM.TwoSAT
