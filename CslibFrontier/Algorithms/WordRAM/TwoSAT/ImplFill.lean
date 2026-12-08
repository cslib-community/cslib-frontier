/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TwoSAT.EquivDFS
public import CslibFrontier.Algorithms.WordRAM.TwoSAT.Layout
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Implication-graph CSR edge backfill (`implFillBody`, `implFillLoop_spec`)

Internal Pass 2b loop populating the CSR edge array of `G.adjFin` in `O(|φ|)` steps.
-/

public section

namespace Cslib.Algorithms.WordRAM.TwoSAT

open Cslib.Logic.PL Cslib.WordRAM
open Cslib.Algorithms.Lean.TwoSAT
open Cslib.Algorithms.WordRAM.ClauseCode
open Reg Cslib.Algorithms.WordRAM.DFS Cslib.Algorithms.WordRAM.DFS.Reg

/-- Loop body backfilling implication-graph CSR arcs for one clause of width `1` or `2`. -/
def implFillBody : Code .standard 28 := ram[
  jReg ← *pReg;
  pReg ← pReg + cOne; oldFinReg ← *pReg;
  if jReg = cOne then [
    vReg ← oldFinReg ^^^ cOne; uReg ← oldFinReg;
    ⟪backfillStepCode⟫;
    pReg ← pReg + cOne ]
  else [
    pReg ← pReg + cOne; jReg ← *pReg;
    vReg ← oldFinReg ^^^ cOne; uReg ← jReg;
    ⟪backfillStepCode⟫;
    vReg ← jReg ^^^ cOne; uReg ← oldFinReg;
    ⟪backfillStepCode⟫;
    pReg ← pReg + cOne ];
  iReg ← iReg + cOne ]

attribute [local wram_arith] Instance.wordBound Instance.workBase Instance.outAddrBase kCurAddr
  kEdgeAddr

theorem implFillLoop_spec (G : Instance) {w : ℕ} (hfit : Fits w G.wordBound) :
    ∀ (cs : CNF (Fin G.n)) (g : Literal (Fin G.n) → List (Literal (Fin G.n)))
      (idx p : ℕ) (x : Data 28),
      (∀ c ∈ cs, 1 ≤ c.length ∧ c.length ≤ 2) →
      G.φ = [] ∨ cs.foldl addClauseEdges g = implicationAdj G.φ →
      idx + cs.length = G.φ.length →
      p + (cs.flatMap (encodeClauseBy Fin.val)).length = G.encode.length + 1 →
      ClauseMemAt x.mem p cs →
      PartialCSRAt G.adjFin (mapAdj (litEquiv G.n) g)
        (kCurAddr G.workBase (2 * G.n) (2 * G.φ.length))
        (kEdgeAddr G.workBase (2 * G.n)) x.mem →
      x.regs cOne = 1 → x.regs mClauses = G.φ.length →
      x.regs curB = kCurAddr G.workBase (2 * G.n) (2 * G.φ.length) →
      x.regs edgeB = kEdgeAddr G.workBase (2 * G.n) →
      x.regs iReg = idx → x.regs pReg = p →
      ∃ y, ExecWithin w (.loop (.lt iReg mClauses) implFillBody) x y (28 * cs.length + 2) ∧
        PartialCSRAt G.adjFin (mapAdj (litEquiv G.n) (cs.foldl addClauseEdges g))
          (kCurAddr G.workBase (2 * G.n) (2 * G.φ.length))
          (kEdgeAddr G.workBase (2 * G.n)) y.mem ∧
        (∀ a, ¬ ((kCurAddr G.workBase (2 * G.n) (2 * G.φ.length) ≤ a ∧
              a < kCurAddr G.workBase (2 * G.n) (2 * G.φ.length) + 2 * G.n) ∨
            (kEdgeAddr G.workBase (2 * G.n) ≤ a ∧
              a < kEdgeAddr G.workBase (2 * G.n) + csrOffset G.adjFin (2 * G.n))) →
          y.mem a = x.mem a) ∧
        (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r)
  | [], g, idx, _, x, _, _, hidx, _, _, hpcsr, _, hm, _, _, hi, _ =>
    ⟨x, ExecWithin.loop_exit (by simp only [Cond.holds_lt, List.length_nil] at hidx ⊢; omega),
      hpcsr, fun _ _ => rfl, fun _ _ => rfl⟩
  | c :: cs, g, idx, p, x, hcs, htarget, hidx, hp, hcm, hpcsr, hc1, hm, hcur, hedge, hi, hpR => by
    obtain ⟨hc, hrest⟩ := List.forall_mem_cons.mp hcs
    set curBase := kCurAddr G.workBase (2 * G.n) (2 * G.φ.length)
    set edgeBase := kEdgeAddr G.workBase (2 * G.n)
    have hge := G.encode_length
    have hdisj : edgeBase + 2 * G.φ.length ≤ curBase := by
      simp only [edgeBase, curBase, kEdgeAddr, kCurAddr]; omega
    have hfit_cur : Fits w (curBase + 2 * G.n + 2 * G.φ.length + 1) := by wram_omega
    obtain ⟨hlen_p, hlit_p, hcm_rest⟩ := clauseMemAt_cons hcm
    simp only [List.flatMap_cons, List.length_append, length_encodeClauseBy] at hp
    have htarget' : cs.foldl addClauseEdges (addClauseEdges g c) = implicationAdj G.φ :=
      htarget.resolve_left fun hnil => by simp [hnil] at hidx
    have hroom (g' : Literal (Fin G.n) → List (Literal (Fin G.n))) (l : Literal (Fin G.n))
        (hle : (g' l).length + 1 ≤ (addClauseEdges g c l).length) :
        (mapAdj (litEquiv G.n) g' (litEquiv G.n l)).length + 1 ≤
          (G.adjFin (litEquiv G.n l)).length := by
      have hfold := htarget' ▸ length_le_foldl_addClauseEdges cs (addClauseEdges g c) l
      simpa [Instance.adjFin, mapAdj] using hle.trans hfold
    obtain ⟨x₁, hx₁_ex, hx₁_p_csr, hx₁_out, hx₁_i, hx₁_p, hx₁_fr⟩ :
        ∃ x₁, ExecWithin w implFillBody x x₁ 26 ∧
          PartialCSRAt G.adjFin (mapAdj (litEquiv G.n) (addClauseEdges g c))
            curBase edgeBase x₁.mem ∧
          (∀ a, ¬ ((curBase ≤ a ∧ a < curBase + 2 * G.n) ∨
              (edgeBase ≤ a ∧ a < edgeBase + csrOffset G.adjFin (2 * G.n))) → x₁.mem a = x.mem a) ∧
          x₁.regs iReg = idx + 1 ∧ x₁.regs pReg = p + 1 + c.length ∧
          (∀ r : Fin 28, r.val < 18 → x₁.regs r = x.regs r) := by
      rcases c with _ | ⟨a, rest⟩
      · simp at hc
      · have hmem_a : x.mem (p + 1) = litCodeBy Fin.val a := by
          simpa using hlit_p 0 (Nat.zero_lt_succ _)
        have hxor_a : litCodeBy Fin.val a ^^^ 1 = (litEquiv G.n a.negate).val :=
          litCodeBy_xor_one Fin.val a
        have ha_lt := (litEquiv G.n a.negate).isLt
        refine WP.exists_execWithin ?_
        rcases rest with _ | ⟨b, _ | _⟩
        · simp only [List.length_cons, List.length_nil] at hlen_p
          wram_exec * [implFillBody, hc1, hpR, hi, hlen_p, hmem_a, hxor_a]
          wram_call (backfillStepCode_spec G.adjFin (mapAdj (litEquiv G.n) g) curBase edgeBase
            (2 * G.φ.length) hdisj (csrOffset_adjFin_le G) hfit_cur
            (litEquiv G.n a.negate) (litEquiv G.n a) (hroom g a.negate (by simp [addClauseEdges])))
            [hc1, hcur, hedge, litEquiv, hpcsr] with y₁ ⟨hy₁_p, hy₁_out, hy₁_fr⟩
          wram_exec * [hy₁_fr, hc1, hi]
          refine ⟨?_, fun addr_a ha => by wram_simp [hy₁_out addr_a ha], by wram_simp,
            by wram_simp [List.length_cons, List.length_nil],
            fun r hr => by wram_simp [hy₁_fr r (by reg_ne) (by reg_ne)]⟩
          wram_simp
          rwa [mapAdj_addClauseEdges_one]
        · have hmem_b : x.mem (p + 1 + 1) = litCodeBy Fin.val b := by
            simpa [Nat.add_assoc] using hlit_p 1 (by simp)
          have hxor_b : litCodeBy Fin.val b ^^^ 1 = (litEquiv G.n b.negate).val :=
            litCodeBy_xor_one Fin.val b
          have hb_lt := (litEquiv G.n b.negate).isLt
          simp only [List.length_cons, List.length_nil] at hlen_p
          let g₁ := Function.update g a.negate (b :: g a.negate)
          have hg₁_map := (mapAdj_update_cons (litEquiv G.n) g a.negate b).symm
          wram_exec * [implFillBody, hc1, hpR, hi, hlen_p, hmem_a, hmem_b, hxor_a]
          wram_call (backfillStepCode_spec G.adjFin (mapAdj (litEquiv G.n) g) curBase edgeBase
            (2 * G.φ.length) hdisj (csrOffset_adjFin_le G) hfit_cur (litEquiv G.n a.negate)
            (litEquiv G.n b) (hroom g a.negate
              (by by_cases hab : a.negate = b.negate <;> simp [addClauseEdges, hab])))
            [hc1, hcur, hedge, litEquiv, hpcsr] with y₁ ⟨hy₁_p, hy₁_out, hy₁_fr⟩
          wram_exec * [hy₁_fr, hc1, hxor_b]
          wram_call (backfillStepCode_spec G.adjFin (mapAdj (litEquiv G.n) g₁) curBase edgeBase
            (2 * G.φ.length) hdisj (csrOffset_adjFin_le G) hfit_cur
            (litEquiv G.n b.negate) (litEquiv G.n a)
            (hroom g₁ b.negate (by simp [addClauseEdges, g₁])))
            [hy₁_fr, hc1, hcur, hedge, litEquiv, hg₁_map.symm ▸ hy₁_p]
            with y₂ ⟨hy₂_p, hy₂_out, hy₂_fr⟩
          wram_exec * [hy₂_fr, hy₁_fr, hc1, hi]
          refine ⟨?_,
            fun addr_a ha => by wram_simp [(hy₂_out addr_a ha).trans (hy₁_out addr_a ha)],
            by wram_simp, by wram_simp [List.length_cons, List.length_nil],
            fun r hr => by
              wram_simp [hy₂_fr r (by reg_ne) (by reg_ne), hy₁_fr r (by reg_ne) (by reg_ne)]⟩
          wram_simp
          rwa [mapAdj_addClauseEdges_two, ← hg₁_map]
        · simp at hc
    have hcm_x₁ : ClauseMemAt x₁.mem (p + 1 + c.length) cs := fun k hk => by
      refine (hx₁_out _ ?_).trans (hcm_rest k hk)
      simp only [curBase, edgeBase, kCurAddr, kEdgeAddr, Instance.workBase, Instance.outAddrBase]
      omega
    have hlt : (Cond.lt iReg mClauses).Holds x := by
      simp only [Cond.holds_lt, List.length_cons] at hidx ⊢; omega
    obtain ⟨y, hy_ex, hy_p_csr, hy_out, hy_fr⟩ := implFillLoop_spec G hfit cs
      (addClauseEdges g c) (idx + 1) (p + 1 + c.length) x₁ hrest (.inr htarget')
      (by simp only [List.length_cons] at hidx; omega)
      (by lia) hcm_x₁ hx₁_p_csr
      ((hx₁_fr cOne (by decide)).trans hc1)
      ((hx₁_fr mClauses (by decide)).trans hm)
      ((hx₁_fr curB (by decide)).trans hcur)
      ((hx₁_fr edgeB (by decide)).trans hedge)
      hx₁_i hx₁_p
    refine ⟨y, (hx₁_ex.loop_iter hlt hy_ex).mono (by simp only [List.length_cons]; omega), hy_p_csr,
      fun a ha => (hy_out a ha).trans (hx₁_out a ha),
      fun r hr => (hy_fr r hr).trans (hx₁_fr r hr)⟩

theorem not_readsWidth_implFillBody : ¬ implFillBody.ReadsWidth := by
  simp [implFillBody, Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_readsWidth_backfillStepCode]

theorem isRandFree_implFillBody : implFillBody.IsRandFree := by
  simp only [implFillBody, Code.IsRandFree, isRandFree_backfillStepCode, and_self]

end Cslib.Algorithms.WordRAM.TwoSAT
