/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.TimeSpaceTradeoff

set_option linter.privateModule false

/-!
# Tests for Resolution pebbling space and unconditional time–space tradeoffs

Concrete non-vacuity and boundary witnesses covering
`CslibFrontier.Logics.Propositional.Resolution.PebblingSpace` and
`CslibFrontier.Logics.Propositional.Resolution.TimeSpaceTradeoff`.
-/

namespace CslibFrontierTests.Logics.Propositional.Resolution.TimeSpaceTradeoff

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.CNF.PebblingSpace Cslib.Pebbling

section PyramidSeparationTests

/-- Exact vertex counts for small Cook pyramids. -/
example : Fintype.card (PyramidVertex 4) = 15 ∧ Fintype.card (PyramidVertex 12) = 91 := by
  rw [PyramidVertex.card, PyramidVertex.card]
  decide

/-- Concrete unsatisfiability witness on `pyramid 2`. -/
example : ¬ (xorPebbling (pyramid 2) (PyramidVertex.top 2)).Satisfiable :=
  (refutableInSize_xorPebbling_pyramid 2).refutableInSpace.not_satisfiable

/-- Concrete constant-width (`≤ 6`) and linear-size (`≤ 395`) upper bounds on `pyramid 4`. -/
example : (xorPebbling (pyramid 4) (PyramidVertex.top 4)).RefutableInWidth 6 ∧
    (xorPebbling (pyramid 4) (PyramidVertex.top 4)).RefutableInSize 395 :=
  ⟨refutableInWidth_xorPebbling_pyramid 4, refutableInSize_xorPebbling_pyramid 4⟩

/-- Concrete clause-space separation on `pyramid 20`: width `≤ 6`, yet space exceeds `3`. -/
example : (xorPebbling (pyramid 20) (PyramidVertex.top 20)).RefutableInWidth 6 ∧
    ¬ (xorPebbling (pyramid 20) (PyramidVertex.top 20)).RefutableInSpace 3 := by
  refine ⟨refutableInWidth_xorPebbling_pyramid 20, fun h => ?_⟩
  have hlb := le_clauseSpace_xorPebbling_pyramid (h := 20) (by decide) h
  omega

/-- Concrete instantiation of the `Ω(√N)` separation on `pyramid 12` (`N = 182` variables). -/
example :
    let φ := xorPebbling (pyramid 12) (PyramidVertex.top 12)
    Fintype.card (PyramidVertex 12 × Bool) = 182 ∧
    (∀ c ∈ φ, c.width ≤ 6) ∧
    φ.RefutableInWidth 6 ∧
    φ.RefutableInSize 2371 ∧
    ∀ s, φ.RefutableInSpace s → 12 ≤ 4 * s + 4 ∧ 182 ≤ (4 * s + 6) ^ 2 := by
  obtain ⟨hN, h1, h2, h3, h4⟩ := exists_resolution_width_size_space_separation 12 (by decide)
  rw [hN] at h3 h4
  exact ⟨hN, h1, h2, h3, h4⟩

end PyramidSeparationTests

section ConcreteSpaceAndPebblingTests

private def unitContraCNF : CNF Unit :=
  [[((), true)], [((), false)]]

private theorem unitContra_refutableInSpaceAndTime :
    unitContraCNF.RefutableInSpaceAndTime 3 3 := by
  let c₁ : Clause Unit := [((), true)]
  let c₂ : Clause Unit := [((), false)]
  have hc1 : c₁ ∈ unitContraCNF := by simp [unitContraCNF, c₁]
  have hc2 : c₂ ∈ unitContraCNF := by simp [unitContraCNF, c₂]
  have hres : c₁.resolvent c₂ () = [] := by decide
  refine ⟨[.download c₁, .download c₂, .infer c₁ c₂ ()], {[], c₂, c₁}, ?_, by simp, by decide⟩
  refine .stepL ⟨ConfigStep.download hc1, by decide⟩ ?_
  refine .stepL ⟨ConfigStep.download hc2, by decide⟩ ?_
  have h1 : c₁ ∈ insert c₂ (insert c₁ (∅ : Finset (Clause Unit))) := by simp
  have h2 : c₂ ∈ insert c₂ (insert c₁ (∅ : Finset (Clause Unit))) := by simp
  have hstep := ConfigStep.infer (φ := unitContraCNF) () h1 h2 (by simp [c₁]) (by simp [c₂])
  rw [hres] at hstep
  have hcard : Finset.card (insert ([] : Clause Unit) (insert c₂ (insert c₁ ∅))) ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))
  exact .stepL ⟨hstep, hcard⟩ .refl

example : unitContraCNF.RefutableInSpace 3 ∧ unitContraCNF.RefutableInSpaceAndTime 4 5 :=
  ⟨unitContra_refutableInSpaceAndTime.refutableInSpace,
   unitContra_refutableInSpaceAndTime.mono (by decide) (by decide)⟩

private def twoChainDAG : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

private instance : DecidableRel twoChainDAG.Adj :=
  fun u v => inferInstanceAs (Decidable (u = 0 ∧ v = 1))

private theorem twoChain_step0 :
    (blackWhitePebbleGame twoChainDAG 2).Tr .empty (.placeBlack 0)
      { black := {0}, white := ∅ } := by
  refine ⟨.placeBlack (fun u hu => ?_), by simp [BWConfig.card]⟩
  exact absurd hu.2 (by decide)

private theorem twoChain_step1 :
    (blackWhitePebbleGame twoChainDAG 2).Tr { black := {0}, white := ∅ } (.placeBlack 1)
      { black := {0, 1}, white := ∅ } := by
  have hset : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by decide
  rw [← hset]
  refine ⟨.placeBlack (fun u hu => ?_), by simp [BWConfig.card]⟩
  obtain ⟨rfl, _⟩ := hu
  simp [BWConfig.pebbles]

private theorem twoChain_step2 :
    (blackWhitePebbleGame twoChainDAG 2).Tr { black := {0, 1}, white := ∅ } (.removeBlack 0)
      { black := {1}, white := ∅ } := by
  have hset : ({0, 1} : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [← hset]
  exact ⟨.removeBlack, by simp [BWConfig.card]⟩

private theorem twoChain_step3 :
    (blackWhitePebbleGame twoChainDAG 2).Tr { black := {1}, white := ∅ } (.removeBlack 1)
      .empty := by
  have hset : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
  have heq : ({ black := ({1} : Finset (Fin 2)).erase 1, white := ∅ } : BWConfig (Fin 2)) =
      .empty := by
    simp [BWConfig.empty, hset]
  rw [← heq]
  exact ⟨.removeBlack, by simp [BWConfig.card]⟩

/-- Concrete non-vacuity witness for `ChunkedBWPebbling` on a 2-vertex chain. -/
example : ChunkedBWPebbling twoChainDAG 2 1 4 1 := by
  refine ⟨[[.placeBlack 0], [.placeBlack 1], [.removeBlack 0], [.removeBlack 1]],
    by decide, ?_, [.placeBlack 0, .placeBlack 1], [.removeBlack 0, .removeBlack 1],
    { black := {0, 1}, white := ∅ }, rfl, .stepL twoChain_step0 (.stepL twoChain_step1 .refl),
    by simp [BWConfig.pebbles], .stepL twoChain_step2 (.stepL twoChain_step3 .refl)⟩
  intro ch hch
  rcases List.mem_cons.1 hch with rfl | hch
  · exact ⟨{0}, by decide, fun m hm => by rw [List.mem_singleton.1 hm]; simp [BWMove.vertex]⟩
  · rcases List.mem_cons.1 hch with rfl | hch
    · exact ⟨{1}, by decide, fun m hm => by rw [List.mem_singleton.1 hm]; simp [BWMove.vertex]⟩
    · rcases List.mem_cons.1 hch with rfl | hch
      · exact ⟨{0}, by decide, fun m hm => by rw [List.mem_singleton.1 hm]; simp [BWMove.vertex]⟩
      · rw [List.mem_singleton.1 hch]
        exact ⟨{1}, by decide, fun m hm => by rw [List.mem_singleton.1 hm]; simp [BWMove.vertex]⟩

/-- Concrete black-pebbling simulation and chunked black-white extraction on `twoChainDAG`. -/
example : (xorPebbling twoChainDAG 1).RefutableInSpace 10 ∧
    ∀ L, (xorPebbling twoChainDAG 1).RefutableInSpaceAndTime 10 L →
      ChunkedBWPebbling twoChainDAG 24 23 (L + 1) 1 := by
  have hirr : ∀ v : Fin 2, ¬ twoChainDAG.Adj v v := fun v hv => by
    have h0 := hv.1
    have h1 := hv.2
    omega
  have hdeg : ∀ v : Fin 2, (Finset.univ.filter (twoChainDAG.Adj · v)).card ≤ 2 := fun _ =>
    (Finset.card_le_univ _).trans (by decide)
  have hbp0 : BlackPebblable twoChainDAG 1 0 :=
    blackPebblable_one_of_source fun u hu => absurd hu.2 (by decide)
  have hbp1 : BlackPebblable twoChainDAG 2 1 :=
    BlackPebblable.of_forall_adj {0} (fun u hu => by obtain ⟨rfl, _⟩ := hu; simp)
      (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hbp0) (by decide) (by decide)
  exact ⟨refutableInSpace_xorPebbling_of_blackPebblable hirr hdeg hbp1,
    fun _ h => chunkedBWPebbling_of_refutableInSpaceAndTime_xorPebbling hirr hdeg h⟩

end ConcreteSpaceAndPebblingTests

section LayeredExpanderTests

/-- Exact vertex counts and black-pebbling witness for small `layeredExpanderDAG` instances. -/
example : Fintype.card (LayeredVertex 1 2 20) = 41 ∧
    Fintype.card (LayeredVertex 2 3 20) = 119 ∧
    BlackPebblable (layeredExpanderDAG 1 2 (by decide) (fun _ _ => 0)) 8
      (layeredExpanderDAGSink 1 2 (by decide)) := by
  refine ⟨by rw [card_layeredVertex], by rw [card_layeredVertex], ?_⟩
  have h := blackPebblable_layeredExpanderDAG 1 2 (by decide) (fun _ _ => 0)
  simpa only [show 5 * 1 + Nat.clog 2 2 + 2 = 8 by decide] using h

/-- Concrete `(1, 6)`-vertex expander witness at `m = 100`. -/
example :
    ∃ f : Fin 100 → Fin 20 → Fin 100,
      Cslib.Bipartite.IsLeftBounded (fun u v => ∃ j, f u j = v) 20 ∧
      Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) 1 6 := by
  simpa only [show (100 : ℕ) / 100 = 1 by decide] using exists_bipartite_vertex_expander 100

/-- Concrete instantiation of `unconditional_resolution_time_space_tradeoff` at `k = 1`,
`m = 131072`. -/
example :
    ∃ f : Fin 131072 → Fin 20 → Fin 131072,
      let G := layeredExpanderDAG 1 131072 (by decide) f
      let t := layeredExpanderDAGSink 1 131072 (by decide)
      let φ := xorPebbling G t
      φ.RefutableInWidth 6 ∧ φ.RefutableInSpace 54 ∧
        ∀ L, φ.RefutableInSpaceAndTime 54 L → 3 ≤ L := by
  obtain ⟨f, _, _, hwid, _, hsp, hlb⟩ :=
    unconditional_resolution_time_space_tradeoff 1 131072 (by decide)
  refine ⟨f, hwid, ?_, ?_⟩
  · simpa only [show 10 * 1 + 2 * Nat.clog 2 131072 + 10 = 54 by decide] using hsp
  · intro L hst
    have := hlb 54 L hst (by decide)
    omega

/-- Concrete non-vacuity check of `exists_exponential_time_space_tradeoff` at `n = 3`: the small
clause-space upper bound `86` lies strictly inside the constrained regime `s ≤ 576`, while every
refutation in clause space `≤ 576` requires at least `63` steps (`4 ^ 3 - 1`). -/
example :
    let m := 131072 * 3 ^ 2
    ∃ f : Fin m → Fin 20 → Fin m,
      let G := layeredExpanderDAG 3 m (by decide) f
      let φ := xorPebbling G (layeredExpanderDAGSink 3 m (by decide))
      (∀ c ∈ φ, c.width ≤ 6) ∧ φ.RefutableInSpace 86 ∧ (86 : ℕ) ≤ 576 ∧
        ∀ L, φ.RefutableInSpaceAndTime 576 L → 63 ≤ L := by
  obtain ⟨f, _, hw, _, _, hsp, hlb⟩ := exists_exponential_time_space_tradeoff 3 (by decide)
  refine ⟨f, hw, hsp, by decide, ?_⟩
  intro L hst
  have := hlb 576 L hst (by decide)
  omega

end LayeredExpanderTests

end CslibFrontierTests.Logics.Propositional.Resolution.TimeSpaceTradeoff
