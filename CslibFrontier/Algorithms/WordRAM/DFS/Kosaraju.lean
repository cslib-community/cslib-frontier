/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.DFS.Visit
-- Reads private `visitRootCode`, `visitRootCode_spec`, `VisAt`, and `dfsRegs_of_frame` from
-- `DFS.Visit`.
import all CslibFrontier.Algorithms.WordRAM.DFS.Visit
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop

/-!
# Word-RAM Kosaraju SCC peeling and indexing (`O(N + M)`)

## Main definitions

* `Cslib.Algorithms.WordRAM.DFS.kosarajuIndexCode`: peels the transposed CSR graph in reverse
  finishing order.

## Main results

* `Cslib.Algorithms.WordRAM.DFS.kosarajuIndexCode_spec`: writes
  `indexComponents (sccs adj (List.finRange N))` in `102 * N + 36 * Mc + 9` instructions.
-/

public section

namespace Cslib.Algorithms.WordRAM.DFS

open Cslib.WordRAM
open Cslib.Algorithms.Lean.DFS
open Reg

/-! ### Pass 3: Kosaraju SCC peeling and component indexing (`O(N + M)`) -/

/-- Write the current component index for one newly finished vertex. -/
private def writeCompBody : Code .standard 28 := ram[
  addr ← finB + pReg; vReg ← *addr;
  addr ← compB + vReg; *addr ← compIdxReg;
  pReg ← pReg + cOne ]

/-- Index the vertices finished since `oldFinReg` as one component, if there are any. -/
private def indexCompCode : Code .standard 28 :=
  .branch (.lt oldFinReg finCnt)
    ((ram[ pReg ← oldFinReg ]).seq
      ((Code.loop (.lt pReg finCnt) writeCompBody).seq
        (ram[ compIdxReg ← compIdxReg + cOne ])))
    (ram[ compIdxReg ← compIdxReg ])

/-- Kosaraju peeling step: visit the next vertex in reverse finishing order in the transpose and
index the vertices finished as one component. -/
private def peelStepBody : Code .standard 28 :=
  (ram[ addr ← nVerts - cOne; addr ← addr - iReg; addr ← ordB + addr; uReg ← *addr;
        oldFinReg ← finCnt ]).seq
    (visitRootCode.seq (indexCompCode.seq (ram[ iReg ← iReg + cOne ])))

/-- Second Kosaraju pass: peel the transpose in reverse finishing order, writing component indices
at `compB`. -/
def kosarajuIndexCode : Code .standard 28 :=
  (zeroBlockCode visB).seq
    ((ram[ finCnt ← cZero; compIdxReg ← cZero; iReg ← cZero ]).seq
      (.loop (.lt iReg nVerts) peelStepBody))

/-- `kosarajuIndexCode` does not read the word width. -/
theorem not_readsWidth_kosarajuIndexCode : ¬ kosarajuIndexCode.ReadsWidth := by
  have hv : ¬ visitRootCode.ReadsWidth := by decide +kernel
  simp [kosarajuIndexCode, peelStepBody, indexCompCode, writeCompBody, Code.ReadsWidth,
    Op.ReadsWidth, Op.bin, not_readsWidth_zeroBlockCode, hv]

/-- `kosarajuIndexCode` is `rand`-free. -/
theorem isRandFree_kosarajuIndexCode : kosarajuIndexCode.IsRandFree := by
  have hv : visitRootCode.IsRandFree := by decide +kernel
  simp [kosarajuIndexCode, peelStepBody, indexCompCode, writeCompBody, Code.IsRandFree,
    isRandFree_zeroBlockCode, hv]

/-- `indexCompCode` writes `cIdx` at `compAddr + u` for the vertices `u` of `comp`, stored at
`finAddr + F₀` on, and moves to the next component index if `comp` is not empty. -/
private theorem indexCompCode_spec {N w finAddr compAddr F₀ cIdx : ℕ} {comp : List (Fin N)}
    {x : Data 28} (hdisj : finAddr + N ≤ compAddr) (hFL : F₀ + comp.length ≤ N) (hcF : cIdx ≤ F₀)
    (hfit : Fits w (compAddr + N + 2))
    (hfin : ∀ q (hq : q < comp.length), x.mem (finAddr + F₀ + q) = comp[q].val)
    (h1 : x.regs cOne = 1) (hfb : x.regs finB = finAddr) (hcb : x.regs compB = compAddr)
    (hci : x.regs compIdxReg = cIdx) (hof : x.regs oldFinReg = F₀)
    (hfc : x.regs finCnt = F₀ + comp.length) :
    ∃ y, ExecWithin w indexCompCode x y (7 * comp.length + 5) ∧
      y.regs compIdxReg = (if comp.isEmpty then cIdx else cIdx + 1) ∧
      (∀ u : Fin N, y.mem (compAddr + u.val) =
        if u ∈ comp then cIdx else x.mem (compAddr + u.val)) ∧
      ∀ a, ¬(compAddr ≤ a ∧ a < compAddr + N) → y.mem a = x.mem a := by
  have hf (t : ℕ) (ht : t ≤ compAddr + N + 2) : Fits w t := hfit.of_le ht
  apply WP.exists_execWithin
  wram_exec [indexCompCode, hof, hfc]
  · wram_fold (fun rest y => ∃ k, y.regs pReg = F₀ + k ∧ comp.drop k = rest ∧
        (∀ u : Fin N, y.mem (compAddr + u.val) =
          if u ∈ comp.take k then cIdx else x.mem (compAddr + u.val)) ∧
        ∀ a, ¬(compAddr ≤ a ∧ a < compAddr + N) → y.mem a = x.mem a)
      over comp cost (fun _ => 5)
    case init => exact ⟨0, by wram_simp, by simp, by simp, fun _ _ => by wram_simp⟩
    case exit =>
      rintro v m ⟨k, hk, hdrop, -⟩
      have := List.drop_eq_nil_iff.mp hdrop
      omega
    case step =>
      rintro a as v m ⟨k, hk, hdrop, hmem, hout⟩
      have hk_lt : k < comp.length := by
        by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hdrop; cases hdrop
      rw [List.drop_eq_getElem_cons hk_lt, List.cons_eq_cons] at hdrop
      obtain ⟨rfl, hdrop⟩ := hdrop
      have hv : m (finAddr + (F₀ + k)) = comp[k].val := by
        rw [hout _ (by omega), ← Nat.add_assoc]; exact hfin k hk_lt
      refine ⟨by omega, ?_⟩
      wram_exec [writeCompBody, hk, hv, h1, hfb, hcb, hci, hf, comp[k].isLt]
      refine ⟨k + 1, by wram_simp; omega, hdrop, fun u => ?_, fun a ha => ?_⟩ <;>
        simp only [Data.set_mem, Data.write_mem, Data.havoc_mem]
      · simp only [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
          List.mem_append, List.mem_singleton]
        by_cases huv : u = comp[k]
        · simp [huv]
        · rw [Function.update_of_ne (by omega), hmem u]
          simp [huv]
      · rw [Function.update_of_ne (by omega), hout a ha]
    case post =>
      rintro v m ⟨k, hk, hdrop, hmem, hout⟩
      have hk_le := List.drop_eq_nil_iff.mp hdrop
      wram_exec [h1, hci, hf]
      wram_simp
      refine ⟨by simp; omega, by simp [List.isEmpty_iff, ← List.length_eq_zero_iff]; omega,
        fun u => by simpa [List.take_of_length_le hk_le] using hmem u, hout⟩
  · obtain rfl : comp = [] := List.eq_nil_of_length_eq_zero (by omega)
    wram_simp [hci]
    simp

/-- Peeling from the roots `r :: rs` peels the vertices `s.finished` of the visit from `r`, as one
component if there are any, then from the roots `rs`. -/
private theorem peelSCCs_cons {N : ℕ} {revAdj : Fin N → List (Fin N)} {vis : Finset (Fin N)}
    {r : Fin N} {rs : List (Fin N)} {s : State (Fin N)} (hs : s = visit revAdj N r ⟨vis, []⟩) :
    (peelSCCs revAdj N vis (r :: rs)).flatten =
        s.finished ++ (peelSCCs revAdj N s.visited rs).flatten ∧
      ∀ cIdx f, indexComponentsAux cIdx (peelSCCs revAdj N vis (r :: rs)) f =
        indexComponentsAux (if s.finished.isEmpty then cIdx else cIdx + 1)
          (peelSCCs revAdj N s.visited rs)
          (s.finished.foldl (fun g v => Function.update g v cIdx) f) := by
  subst hs
  simp only [peelSCCs]
  split_ifs with he
  · simp [List.isEmpty_iff.1 he]
  · simp [indexComponentsAux]

/-- The peeling loop on the roots `rs = ord.drop idx` left, after visiting `vis`: it indexes the
components `peelSCCs revAdj N vis rs` from `cIdx` on, over the indices `f` of `vis`. -/
private theorem peelLoop_spec {N w wb Mc idx cIdx : ℕ} (hN : 0 < N)
    {revAdj : Fin N → List (Fin N)} {ord rs : List (Fin N)} {vis : Finset (Fin N)}
    {f : Fin N → ℕ} {x : Data 28} (hord_len : ord.length = N) (hrs : ord.drop idx = rs)
    (hmc : csrOffset revAdj N ≤ Mc) (hfit : Fits w (kTopAddr wb N Mc + Mc + 4))
    (hcIdx_le : cIdx ≤ vis.card)
    (hregs : DfsRegs (kRevOffAddr wb N Mc) (kRevEdgeAddr wb N Mc) (kVisAddr wb N Mc)
      (kFinAddr wb N Mc) (kStkAddr wb N Mc) x)
    (hNv : x.regs nVerts = N) (hordB : x.regs ordB = kOrdAddr wb N Mc)
    (hcompB : x.regs compB = kCompAddr wb N Mc) (hi : x.regs iReg = idx)
    (hfc : x.regs finCnt = vis.card) (hcIdx : x.regs compIdxReg = cIdx)
    (hcsr : CSRAt revAdj (kRevOffAddr wb N Mc) (kRevEdgeAddr wb N Mc) x.mem)
    (hord_mem : ∀ q (hq : q < N), x.mem (kOrdAddr wb N Mc + (N - 1 - q)) = (ord[q]'(by omega)).val)
    (hvis : VisAt vis (kVisAddr wb N Mc) x.mem)
    (hf_vis : ∀ u ∈ vis, x.mem (kCompAddr wb N Mc + u.val) = f u) :
    ∃ y,
      let comps := peelSCCs revAdj N vis rs
      ExecWithin w (.loop (.lt iReg nVerts) peelStepBody) x y
        (30 * rs.length + 68 * comps.flatten.length + 36 * outDegreeSum revAdj comps.flatten + 2) ∧
      (∀ u : Fin N, u ∈ vis ∨ u ∈ comps.flatten →
        y.mem (kCompAddr wb N Mc + u.val) = indexComponentsAux cIdx comps f u) ∧
      ∀ a, a < kVisAddr wb N Mc → y.mem a = x.mem a := by
  simp only [kRevOffAddr, kRevEdgeAddr, kVisAddr, kOrdAddr, kFinAddr, kStkAddr, kCompAddr,
    kTopAddr] at *
  have hf (t : ℕ) (ht : t ≤ wb + 10 * N + 3 + 2 * Mc + Mc + 4) : Fits w t := hfit.of_le ht
  induction rs generalizing idx cIdx vis f x with
  | nil =>
    have := List.drop_eq_nil_iff.mp hrs
    refine ⟨x, (ExecWithin.loop_exit (by simp only [Cond.holds_lt]; omega)).mono (by simp),
      fun u hu => ?_, fun _ _ => rfl⟩
    simpa [peelSCCs, indexComponentsAux] using hf_vis u (by simpa [peelSCCs] using hu)
  | cons r rs ih =>
    have hidx : idx < N := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hrs; cases hrs
    rw [List.drop_eq_getElem_cons (by omega), List.cons_eq_cons] at hrs
    obtain ⟨hr, hrs⟩ := hrs
    have hm_ord : x.mem (wb + 4 * N + 3 + 2 * Mc + (N - 1 - idx)) = r.val := hr ▸ hord_mem idx hidx
    obtain ⟨-, -, hvis_s⟩ := visit_nil_struct revAdj N r vis
    have hcard_s := card_visit_nil revAdj N r vis
    have hcard := (visit revAdj N r ⟨vis, []⟩).visited.card_le_univ
    rw [Fintype.card_fin] at hcard
    apply WP.exists_execWithin
    refine WP.loop_iter (by simp only [Cond.holds_lt]; omega) ?_
    wram_exec [peelStepBody, hNv, hregs.cone, hi, hordB, hm_ord, hfc, hf]
    wram_call (visitRootCode_spec hN revAdj (wb + N + 1 + Mc) (wb + 2 * N + 2 + Mc)
        (wb + 3 * N + 3 + 2 * Mc) (wb + 5 * N + 3 + 2 * Mc) (wb + 6 * N + 3 + 2 * Mc) Mc
        (by omega) (by omega) (by omega) (by omega) hmc (hf _ (by omega)) r vis.card vis
        (by omega) ..) framed
      with v m ⟨hregs₁, hcsr₁, hvis₁, hfc₁, hfin₁, hout₁, -⟩
    case wram_call_1 => regs_frame
    set s := visit revAdj N r ⟨vis, []⟩ with hs
    apply WP.seq
    wram_call (indexCompCode_spec (finAddr := wb + 5 * N + 3 + 2 * Mc)
        (compAddr := wb + 9 * N + 3 + 2 * Mc) (comp := s.finished.reverse) (by omega)
        (by simp; omega) hcIdx_le (hf _ (by omega))
        (hfc := by wram_simp [hfc₁, List.length_reverse]) ..)
      framed [hregs.cone, hregs.hfin, hcompB, hcIdx] with v' m' ⟨hci₂, hcomp₂, hout₂⟩
    simp only [List.isEmpty_reverse, List.mem_reverse] at hci₂ hcomp₂
    wram_exec [hi, hregs.cone, hf]
    wram_call (ih (idx := idx + 1) (cIdx := if s.finished.isEmpty then cIdx else cIdx + 1)
        (vis := s.visited) (f := s.finished.foldl (fun g v => Function.update g v cIdx) f) hrs
        (by cases hfin : s.finished <;> simp [hfin] at hcard_s ⊢ <;> omega) ..)
      framed [hNv, hordB, hcompB, hci₂, hfc₁, hcard_s] with v'' m'' ⟨hcomp₃, hout₃⟩
    · obtain ⟨hflat, hidxc⟩ := peelSCCs_cons (rs := rs) hs
      rw [hflat, hidxc]
      refine ⟨by simp [outDegreeSum_append]; omega, fun u hu => hcomp₃ u ?_, fun a ha => ?_⟩
      · rcases hu with hu | hu
        · exact .inl ((hvis_s u).2 (.inl hu))
        · rcases List.mem_append.1 hu with hu | hu
          exacts [.inl ((hvis_s u).2 (.inr hu)), .inr hu]
      · rw [hout₃ a ha, hout₂ a (by omega), hout₁ a (by omega)]
    · regs_frame
    · exact hcsr₁.of_eqOn (fun _ _ => hout₂ _ (by omega)) (fun _ _ => hout₂ _ (by omega))
    · exact fun q hq => by rw [hout₂ _ (by omega), hout₁ _ (by omega)]; exact hord_mem q hq
    · exact fun z => by rw [hout₂ _ (by omega)]; exact hvis₁ z
    · intro u hu
      rw [hcomp₂ u, foldl_update_const]
      split_ifs with hfin
      · rfl
      · rw [hout₁ _ (by omega)]
        exact hf_vis u (((hvis_s u).1 hu).resolve_right hfin)

theorem kosarajuIndexCode_spec {N w : ℕ} (hN : 0 < N) (adj : Fin N → List (Fin N))
    (wb Mc : ℕ) (hmc : csrOffset adj N ≤ Mc)
    (hfit : Fits w (kTopAddr wb N Mc + Mc + 4)) {x : Data 28}
    (hregs : DfsRegs (kRevOffAddr wb N Mc) (kRevEdgeAddr wb N Mc) (kVisAddr wb N Mc)
      (kFinAddr wb N Mc) (kStkAddr wb N Mc) x)
    (hNv : x.regs nVerts = N) (hordB : x.regs ordB = kOrdAddr wb N Mc)
    (hcompB : x.regs compB = kCompAddr wb N Mc)
    (hcsr : CSRAt (transposeAdj adj (List.finRange N))
      (kRevOffAddr wb N Mc) (kRevEdgeAddr wb N Mc) x.mem)
    (hord_len : (topologicalSort adj (List.finRange N)).length = N)
    (hord_mem : ∀ idx (hidx : idx < N),
      x.mem (kOrdAddr wb N Mc + (N - 1 - idx)) =
        ((topologicalSort adj (List.finRange N))[idx]'(by
          rw [length_topologicalSort_finRange]; exact hidx)).val) :
    ∃ y, ExecWithin w kosarajuIndexCode x y (102 * N + 36 * Mc + 9) ∧
      (∀ u : Fin N, y.mem (kCompAddr wb N Mc + u.val) =
        indexComponents (sccs adj (List.finRange N)) u) ∧
      (∀ a, a < kVisAddr wb N Mc → y.mem a = x.mem a) ∧
      (∀ r : Fin 28, r.val < 18 → y.regs r = x.regs r) := by
  set revAdj := transposeAdj adj (List.finRange N)
  set ord := topologicalSort adj (List.finRange N)
  have hmc_rev : csrOffset revAdj N ≤ Mc := by
    dsimp only [revAdj]; rwa [csrOffset_transposeAdj_eq]
  have hcond : IsSCCCondensation adj (sccs adj (List.finRange N)) :=
    isSCCCondensation_sccs List.mem_finRange
  have hsccs_eq : peelSCCs revAdj N ∅ ord = sccs adj (List.finRange N) := by
    simp [sccs, revAdj, ord]
  have hflat_len : (sccs adj (List.finRange N)).flatten.length = N := by
    simpa using hcond.length_flatten_eq_card
  have hout_flat : outDegreeSum revAdj (sccs adj (List.finRange N)).flatten = csrOffset adj N := by
    rw [outDegreeSum, ← List.sum_toFinset _ hcond.nodup_flatten]
    have huniv : (sccs adj (List.finRange N)).flatten.toFinset = Finset.univ := by
      ext v; simp [hcond.mem_flatten v]
    rw [huniv, sum_length_transposeAdj, ← csrOffset_eq_outDegreeSum]
  obtain ⟨x₁, hx₁_ex, hzero, hout₁, hx₁_fr⟩ :=
    zeroBlockCode_spec visB (by decide) (kVisAddr wb N Mc) N
      (hfit.of_le (by simp only [kVisAddr, kTopAddr]; omega))
      hregs.czero hregs.cone hregs.hvis hNv
  have hx₁_r := dfsRegs_of_frame hregs hx₁_fr
  obtain ⟨y, hy, hcomp, hout⟩ : ∃ y,
      ExecWithin w ((ram[ finCnt ← cZero; compIdxReg ← cZero; iReg ← cZero ]).seq
        (.loop (.lt iReg nVerts) peelStepBody)) x₁ y (98 * N + 36 * Mc + 5) ∧
      (∀ u : Fin N, y.mem (kCompAddr wb N Mc + u.val) =
        indexComponents (sccs adj (List.finRange N)) u) ∧
      ∀ a, a < kVisAddr wb N Mc → y.mem a = x.mem a := by
    apply WP.exists_execWithin
    wram_exec [hx₁_r.czero]
    wram_call (peelLoop_spec (wb := wb) (Mc := Mc) (rs := ord) (idx := 0) (cIdx := 0) (vis := ∅)
        (f := fun _ => 0) hN hord_len rfl hmc_rev hfit (Nat.zero_le _) ..)
      framed [hx₁_r.cone, (hx₁_fr nVerts (by decide)).trans hNv,
        (hx₁_fr ordB (by decide)).trans hordB, (hx₁_fr compB (by decide)).trans hcompB,
        Finset.card_empty] with v' m' ⟨hcomp, hout⟩
    · rw [hsccs_eq, hord_len, hflat_len, hout_flat] at *
      exact ⟨by omega, fun u => hcomp u (.inr (hcond.mem_flatten u)),
        fun a ha => (hout a ha).trans (hout₁ a (by omega))⟩
    · regs_frame
    · exact hcsr.of_eqOn (fun _ _ => hout₁ _ (by simp only [kRevOffAddr, kVisAddr]; omega))
        (fun _ _ => hout₁ _ (by simp only [kRevEdgeAddr, kVisAddr]; omega))
    · exact fun q hq => (hout₁ _ (by simp only [kVisAddr, kOrdAddr]; omega)).trans (hord_mem q hq)
    · exact fun u => by simp [hzero u.val u.isLt]
    · simp
  exact ⟨y, (hx₁_ex.seq hy).mono (by omega), hcomp, hout,
    fun r hr => (hy.regs_eq (by revert r; decide +kernel)).trans (hx₁_fr r hr)⟩

end Cslib.Algorithms.WordRAM.DFS
