/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Auction.Workspace
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Matrix.PairChunks
import CslibFrontier.Tactic.Realize

/-!
# Scattering object-owner map to output memory for Word-RAM auction

Writes the length-prefixed assignment list `[objectOf 0, …, objectOf (n - 1)]` at `ws.outBase`
by scattering the inverse array `owner[0..n)`. Preserves the unsigned cost matrix `C` at `ws.bC`
so `sumScaledCostProg` can read it afterward.

## Main definitions

* `Cslib.Algorithms.WordRAM.Auction.scatterProg`,
  `Cslib.Algorithms.WordRAM.Auction.ScatterProgSafe`: output-scattering program and safety
  predicate.

## Main results

* `Cslib.Algorithms.WordRAM.Auction.scatterProg_realizes`,
  `Cslib.Algorithms.WordRAM.Auction.scatterProg_spec`: Word-RAM realization and specification of
  `scatterProg`.
-/

namespace Cslib.Algorithms.WordRAM.Auction

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.Assignment

private def scatterBody (x : AuctionWS × ℕ) : Memory.Prog Unit := do
  let i ← Memory.read (x.1.bOwner + x.2)
  Memory.write (x.1.outBase + 1 + i) x.2

public section

/-- Scatter the completed `owner[0..n)` array to the length-prefixed output list at `ws.outBase`. -/
def scatterProg (ws : AuctionWS) : Memory.Prog ℕ := do
  Memory.write ws.outBase ws.n
  forRangeProg scatterBody ws ws.n
  pure ws.outBase

/-- Word-width safety predicate for `scatterProg`. -/
def ScatterProgSafe (w : ℕ) (_ : AuctionWS) (_ : Memory.State) : Prop :=
  Fits w 1

/-- `realize` certificate for `scatterProg`. -/
theorem scatterProg_realizes :
    Realizes .exact scatterProg encAuctionWS wordWords ScatterProgSafe (fun _ _ => 0) := by
  have hloop := realizes_forRangeProg_stateless (body := scatterBody)
    (bodySafe := fun w _ _ => Fits w 1) (pre := fun w _ _ => Fits w 1)
    (by
      unfold scatterBody
      realize with hv
      all_goals
        obtain ⟨⟨(hr : _ < s.frontier), -⟩, ⟨⟨(hw : _ + _ + s.mem _ < s.frontier), -⟩, -⟩⟩ :=
          (validHistory_bind' ..).mp hv
        fits [hmem.frontier_fits])
    (fun _ _ => (memoryCost_bind' ..).symm ▸ Nat.le_add_right 1 _)
    fun _ _ _ _ _ h1 _ _ _ => h1
  unfold scatterProg
  realize [hloop]
  exact h

/-- Specification of `scatterProg`: preserves the unsigned cost matrix `C` at `ws.bC` and writes
`[objectOf 0, …, objectOf (n - 1)]` as a length-prefixed list at `ws.outBase`. -/
theorem scatterProg_spec {w : ℕ} (ws : AuctionWS) {C : Fin ws.n × Fin ws.n → ℕ}
    {st : AuctionState ws.n} (hinv : AuctionInv (fun e => (C e : ℤ)) (ws.eps : ℤ) st)
    (hfree : st.free = [])
    (s₀ : Memory.State) (hws : ValidWS ws s₀) (ham : AuctionMem ws C st s₀)
    (hfit1 : Fits w 1) (hfit_ws : Fits w (ws.outBase + ws.n + 1)) :
    let s' := (Memory.spec 0).clientState s₀ (scatterProg ws)
    ScatterProgSafe w ws s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (scatterProg ws)) ∧
      memoryCost (scatterProg ws) s₀ ≤ 2 * ws.n + 1 ∧
      s'.frontier = s₀.frontier ∧
      (Memory.spec 0).clientResult s₀ (scatterProg ws) = ws.outBase ∧
      (∀ i j : Fin ws.n, s'.mem (ws.bC + (i.val * ws.n + j.val)) = C (i, j)) ∧
      outputList s'.mem ws.outBase = (List.finRange ws.n).map fun i => (st.objectOf i).val := by
  obtain ⟨hbO, hbP, hbS, hout, hfr⟩ := hws
  have hloop := forRangeProg_framed_triple (w := w) (body := scatterBody)
    (s := ⟨Function.update s₀.mem ws.outBase ws.n, s₀.frontier⟩) (env := ws) (n := ws.n)
    (c := 2) (S := Set.Ico (ws.outBase + 1) (ws.outBase + ws.n + 1))
    (fun k t => t.frontier = s₀.frontier ∧ ∀ j : Fin ws.n, j.val < k →
      ∀ i : Fin ws.n, st.owner j = some i → t.mem (ws.outBase + 1 + i.val) = j.val)
    ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk t ⟨hsfr, hscat⟩ hmod => by
      let ik : Fin ws.n := st.personOf ⟨k, hk⟩
      have hik : st.owner ⟨k, hk⟩ = some ik :=
        hinv.objectOf_personOf hfree ⟨k, hk⟩ ▸ hinv.owner_objectOf hfree ik
      have hik_lt := ik.isLt
      have ho_k : t.mem (ws.bOwner + k) = ik.val := by
        simpa [Function.update_of_ne (show ws.bOwner + k ≠ ws.outBase by omega), ham.hOwner ⟨k, hk⟩,
          hik] using hmod.2 (ws.bOwner + k) (by dsimp only; omega) (by region_omega)
      unfold scatterBody
      framed_triple
      refine ⟨hsfr, fun j hj i hi => ?_⟩
      simp only [ho_k]
      by_cases hii : i = ik
      · subst hii
        obtain rfl : j = ⟨k, hk⟩ := hinv.owner_inj j ⟨k, hk⟩ ik hi hik
        exact Function.update_self _ _ _
      · have hjk : j.val ≠ k := Fin.val_ne_of_ne
          fun (h : j = ⟨k, hk⟩) => hii (Option.some_injective _ (hi.symm.trans (h ▸ hik)))
        rw [Function.update_of_ne (by have := Fin.val_ne_of_ne hii; omega)]
        exact hscat j (by omega) i hi)
    fun _ h hm => And.intro h.1 <| And.intro
      ((hm.2 ws.outBase (Nat.lt_of_lt_of_le (by omega) hfr) (by region_omega)).trans
        (Function.update_self ..)) fun j => h.2 j j.isLt
  obtain ⟨hv, hc, hm, hfr', hr, hhdr, hscat⟩ := framedTriple_iff_realization.mp <|
    Memory.FramedTriple.write_bind_of_mem (w := w) (s := s₀) (a := ws.outBase) (v := ws.n)
      (k := fun _ => forRangeProg scatterBody ws ws.n >>= fun _ => pure ws.outBase)
      (S := Set.Ico ws.outBase (ws.outBase + ws.n + 1)) (by omega) (by fits) (by region_omega)
      (hloop.call (c₂ := 0) (S := Set.Ico ws.outBase (ws.outBase + ws.n + 1)) (by region_omega)
        fun _ _ h _ => Memory.FramedTriple.pure (Q := fun r t => t.frontier = s₀.frontier ∧
          r = ws.outBase ∧ t.mem ws.outBase = ws.n ∧ ∀ j i : Fin ws.n, st.owner j = some i →
            t.mem (ws.outBase + 1 + i.val) = j.val) ⟨h.1, rfl, h.2⟩)
  refine ⟨hfit1, hv, hc.trans (by omega), hfr', hr, fun i j => ?_, outputList_eq_iff.mpr
    ⟨by simpa only [scatterProg, List.length_map, List.length_finRange] using hhdr, fun idx => ?_⟩⟩
  · have hlt_ij : i.val * ws.n + j.val < ws.n * ws.n := Cslib.Matrix.pairIndex_lt (i, j)
    exact (hm.2 _ (by omega) (by region_omega)).trans (ham.hC i j)
  · simp only [Fin.getElem_fin, List.getElem_map, List.getElem_finRange]
    exact hscat _ ⟨idx.val, by simpa using idx.isLt⟩ (hinv.owner_objectOf hfree _)

end

end Cslib.Algorithms.WordRAM.Auction
