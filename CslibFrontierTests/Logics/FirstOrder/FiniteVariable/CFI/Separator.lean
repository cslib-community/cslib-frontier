/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.Separator
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Concrete tests for Seymour–Thomas havens and general CFI separation
-/

set_option linter.privateModule false

open FirstOrder Language Structure SimpleGraph Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CFI.Separator

private def topHaven (m t : ℕ) (ht : t < m) : (⊤ : SimpleGraph (Fin m)).Haven t where
  β S := {v : Fin m | v ∉ S}
  disjoint _ _ hv := hv
  nonempty {S} hS := by
    have hcard : S.card < Fintype.card (Fin m) := by simpa using lt_of_le_of_lt hS ht
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨v, hv⟩
  connected _ u hu v hv := by
    by_cases huv : u = v
    · subst huv
      exact ⟨.nil, by simpa using hu⟩
    · refine ⟨.cons huv .nil, ?_⟩
      intro x hx
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl <;> assumption
  closed := by intro _ _ _ _ _ hv _; exact hv
  anti hsub _ _ hv hS := hv (hsub hS)

/-- A coloring mismatch immediately blocks `PartialIsoOn` in `coloredGraphLanguage`. -/
example :
    letI := coloredGraphStructure (⊤ : SimpleGraph (Fin 2)) id
    ¬ @PartialIsoOn (coloredGraphLanguage (Fin 2)) (Fin 2) (Fin 2) _ _ 1 {0}
        (fun _ => 0) (fun _ => 1) := by
  let := coloredGraphStructure (⊤ : SimpleGraph (Fin 2)) id
  rw [partialIsoOn_coloredGraph_iff]
  rintro ⟨hcol, -⟩
  have h := hcol 0 rfl
  simp at h

/-- On `K₅`, the order-`4` haven forces `1`-WL and `C²` indistinguishability alongside
non-isomorphism between `0` and `Pi.single 0 1` twists. -/
example :
    let B : SimpleGraph (Fin 5) := ⊤
    IsEmpty (cfiGraphOn B 0 ≃g cfiGraphOn B (Pi.single 0 1)) ∧
      (∀ n, (cfiGraphOn B 0).wlHistogram 1 n = (cfiGraphOn B (Pi.single 0 1)).wlHistogram 1 n) ∧
      ∀ φ : FiniteVariable.CountingFormula Language.graph 2,
        φ.freeVars = ∅ →
          ∀ (a : Fin 2 → CFIVertexOn B 0) (b : Fin 2 → CFIVertexOn B (Pi.single 0 1)),
            ((letI := (cfiGraphOn B 0).structure; φ.Realize a) ↔
              (letI := (cfiGraphOn B (Pi.single 0 1)).structure; φ.Realize b)) := by
  intro B
  have hconn : B.Connected := SimpleGraph.connected_top
  have H : B.Haven 4 := topHaven 5 4 (by omega)
  refine ⟨?_, wlHistogram_cfiGraphOn_eq hconn H le_rfl 0 (Pi.single 0 1), ?_⟩
  · refine isEmpty_iso_cfiGraphOn_of_sum_ne hconn ?_
    simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single']
    decide
  · intro φ hφ a b
    exact realize_countingFormula_cfiGraphOn_iff hconn H le_rfl hφ a b

/-- On `K₃`, the order-`2` haven produces non-isomorphic graphs indistinguishable by `0`-WL,
`1`-pebble bijective games, and `C¹`. -/
example :
    let B : SimpleGraph (Fin 3) := ⊤
    ∃ G G' : SimpleGraph (Fin (Fintype.card (CFIVertexOn B 0))),
      IsEmpty (G ≃g G') ∧
        (∀ n, G.wlHistogram 0 n = G'.wlHistogram 0 n) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph 1,
          φ.freeVars = ∅ →
            ∀ a b : Fin 1 → Fin (Fintype.card (CFIVertexOn B 0)),
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  intro B
  obtain ⟨G, G', hne, -, hwl, hC⟩ :=
    exists_nonisomorphic_cfiGraphOn_of_haven (d := 0) SimpleGraph.connected_top
      (topHaven 3 2 (by omega)) le_rfl
  exact ⟨G, G', hne, hwl, hC⟩

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CFI.Separator
