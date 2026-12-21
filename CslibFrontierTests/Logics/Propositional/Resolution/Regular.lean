/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.HypercubeTseitin
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrinciple
import CslibFrontier.Logics.Propositional.Resolution.OrderingPrincipleWidth
import CslibFrontier.Logics.Propositional.Resolution.Regular
import CslibFrontier.Logics.Propositional.Resolution.TimeSpaceTradeoff
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.RegularUB
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.SingleDefect
import CslibFrontier.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB
import Mathlib.Data.Fin.VecNotation

/-! # Tests for regular Resolution, Tseitin automatability, and tradeoffs -/

set_option linter.privateModule false

/-! ## Logics/Propositional/Resolution/Regular.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.Regular

open Cslib.Logic.PL Cslib.Pebbling

/-- Explicit 3-node regular `ResolutionDAG` refuting `[[(0, true)], [(0, false)]]`,
giving both regular and general Resolution size `3`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    CNF.RegularRefutableInSize φ 3 ∧ CNF.RefutableInSize φ 3 := by
  intro φ
  let step : (i : Fin 3) → DAGStep (Fin 1) i.val
    | ⟨0, _⟩ => .mem [(0, true)]
    | ⟨1, _⟩ => .mem [(0, false)]
    | ⟨2, _⟩ => .resolve 0 ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩
  have h0 : dagClause step ⟨0, by decide⟩ = [(0, true)] := dagClause_mem step rfl
  have h1 : dagClause step ⟨1, by decide⟩ = [(0, false)] := dagClause_mem step rfl
  let P : CNF.ResolutionDAG φ :=
    { size := 3
      step := step
      valid := fun
        | ⟨0, _⟩ => by simp [DAGStepValid, step, φ]
        | ⟨1, _⟩ => by simp [DAGStepValid, step, φ]
        | ⟨2, _⟩ => by
            simp only [DAGStepValid, step]
            exact ⟨by rw [h0]; simp, by rw [h1]; simp⟩
      root := ⟨2, by decide⟩
      root_eq_nil := by
        rw [dagClause_resolve step rfl, h0, h1]
        decide }
  have hreg : P.IsRegular := by
    intro vs hp
    cases hp with
    | mem hm => cases hm
    | resolve_left hm hp' =>
      cases hm
      cases hp' with
      | mem _ => decide
      | resolve_left hm' _ => cases hm'
      | resolve_right hm' _ => cases hm'
    | resolve_right hm hp' =>
      cases hm
      cases hp' with
      | mem _ => decide
      | resolve_left hm' _ => cases hm'
      | resolve_right hm' _ => cases hm'
  have hR : CNF.RegularRefutableInSize φ 3 := ⟨P, hreg, le_rfl⟩
  exact ⟨hR, hR.refutableInSize⟩

/-- Soundness / non-vacuity witness: a satisfiable unit CNF has no regular refutation
of any size. -/
example (s : ℕ) :
    let φ : CNF (Fin 1) := [[(0, true)]]
    ¬ CNF.RegularRefutableInSize φ s := by
  intro φ
  rintro ⟨P, -, -⟩
  obtain ⟨hc, heval⟩ := P.findsFalsifiedClause_toDecisionDAG (fun _ => true)
  simp only [φ, List.mem_singleton] at hc
  rw [hc] at heval
  exact Bool.false_ne_true heval.symm

/-- Read-once `DecisionDAG` equivalence witness on `[[(0, true)], [(0, false)]]`: the extracted
search DAG returns `[(0, false)]` on `true` and `[(0, true)]` on `false`. -/
example :
    let φ : CNF (Fin 1) := [[(0, true)], [(0, false)]]
    ∃ D : DecisionDAG (Fin 1) (Clause (Fin 1)),
      D.IsReadOnce ∧ D.FindsFalsifiedClause φ ∧ D.size ≤ 3 ∧
      D.eval (fun _ => true) = [(0, false)] ∧
      D.eval (fun _ => false) = [(0, true)] := by
  intro φ
  let hderiv : φ.Derivation [] :=
    CNF.Derivation.resolvent (c₁ := [(0, true)]) (c₂ := [(0, false)]) 0
      (.mem (by simp [φ])) (.mem (by simp [φ])) (by simp) (by simp)
  have hreg : CNF.RegularRefutableInSize φ 3 :=
    hderiv.exists_regularRefutableInSize.mono (by simp [hderiv, CNF.Derivation.size])
  obtain ⟨D, hro, hfind, hsz⟩ :=
    (CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG φ 3).1 hreg
  refine ⟨D, hro, hfind, hsz, ?_, ?_⟩
  · obtain ⟨hmem, heval⟩ := hfind (fun _ => true)
    rcases (by simpa [φ] using hmem : D.eval (fun _ => true) = [(0, true)] ∨
      D.eval (fun _ => true) = [(0, false)]) with h | h
    · rw [h] at heval; exact absurd heval (by decide)
    · exact h
  · obtain ⟨hmem, heval⟩ := hfind (fun _ => false)
    rcases (by simpa [φ] using hmem : D.eval (fun _ => false) = [(0, true)] ∨
      D.eval (fun _ => false) = [(0, false)]) with h | h
    · exact h
    · rw [h] at heval; exact absurd heval (by decide)

/-- Concrete parameter boundary witnesses for both hierarchy separations: `pyramid 1` admits a
size-`83` regular refutation, and `binaryStoneCNF` at `r = 10` forces regular size `≥ 256`. -/
example :
    (CNF.PebblingSpace.xorPebbling (pyramid 1) (PyramidVertex.top 1)).RegularRefutableInSize 83 ∧
    ∀ s, (binaryStoneCNF (xorPreds 10) (xorSink 10 (by decide))
      (stoneBits 10)).RegularRefutableInSize s → 256 ≤ s := by
  refine ⟨(regularRefutableInSize_xorPebbling_pyramid 1).mono (by decide), fun s hs => ?_⟩
  have hlb := two_pow_le_regularRefutableInSize_binaryStoneCNF (r := 10) (by decide) hs
  exact le_trans (by decide) hlb

end CslibFrontierTests.Logics.Propositional.Resolution.Regular
end

/-! ## Logics/Propositional/Resolution/TseitinAutomatability/RegularUB.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.RegularUB

open Finset Cslib Cslib.Logic.PL Cslib.Multigraph

/-- On the single-edge graph `K₂`, the odd-charge Tseitin formula admits the treewidth-parameterized
regular Resolution size and width upper bounds. -/
example :
    let ends : Unit → Sym2 (Fin 2) := fun _ => s(0, 1)
    let χ : Fin 2 → Bool := ![true, false]
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card (Fin 2) * 2 ^ (((toSimpleGraph ends).treewidth + 1) * 1)) ∧
    (CNF.tseitinFormula ends χ).RefutableInWidth (((toSimpleGraph ends).treewidth + 1) * 1) := by
  intro ends χ
  have hodd : parityOn Finset.univ χ = true := by decide
  have hdeg : ∀ v : Fin 2, (incidence ends v).card ≤ 1 := fun v => by fin_cases v <;> decide
  exact ⟨Tseitin.regularRefutableInSize_of_treewidth hodd hdeg,
    Tseitin.refutableInWidth_of_treewidth hodd hdeg⟩

/-- Non-simple multigraph boundary witness: on `Fin 3` with parallel edges `s(0, 1)`, a bridge
`s(1, 2)`, and a self-loop `s(0, 0)`, `incidence` counts parallel edges (`deg ≤ 3`) and excludes
the self-loop, while `toSimpleGraph` collapses parallel edges to a path. -/
example :
    let ends : Fin 4 → Sym2 (Fin 3) := ![s(0, 1), s(0, 1), s(1, 2), s(0, 0)]
    let χ : Fin 3 → Bool := ![true, false, false]
    (CNF.tseitinFormula ends χ).RegularRefutableInSize
      (2 * Fintype.card (Fin 3) * 2 ^ (((toSimpleGraph ends).treewidth + 1) * 3)) ∧
    (CNF.tseitinFormula ends χ).RefutableInWidth (((toSimpleGraph ends).treewidth + 1) * 3) := by
  intro ends χ
  have hodd : parityOn Finset.univ χ = true := by decide
  have hdeg : ∀ v : Fin 3, (incidence ends v).card ≤ 3 := fun v => by fin_cases v <;> decide
  exact ⟨Tseitin.regularRefutableInSize_of_treewidth hodd hdeg,
    Tseitin.refutableInWidth_of_treewidth hodd hdeg⟩

end CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.RegularUB
end

/-! ## Logics/Propositional/Resolution/TseitinAutomatability/SingleDefect.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.SingleDefect

open Cslib.Logic.PL.Tseitin Cslib.Multigraph

/-- On `Fin 2` with parallel edges `s(0, 1)`, self-loop `s(0, 0)`, and odd charge `![true, false]`,
`singleDefectSet` at vertex `0` has exact size `#(cycleSpace ends ∅) = 4`, fixing edge `0` to
`false` yields a nonempty coset of size `#(cycleSpace ends {0}) = 2`, while fixing all edges to
`false` gives an empty coset on `v₀ = 1` (strict inequality in `card_singleDefectExt_le`). -/
example :
    let ends : Fin 3 → Sym2 (Fin 2) := ![s(0, 1), s(0, 1), s(0, 0)]
    let χ : Fin 2 → Bool := ![true, false]
    (singleDefectSet ends χ 0).card = (cycleSpace ends ∅).card ∧
    (singleDefectExt ends χ 0 {0} (fun _ => false)).Nonempty ∧
    (singleDefectExt ends χ 0 {0} (fun _ => false)).card = (cycleSpace ends {0}).card ∧
    (singleDefectExt ends χ 1 Finset.univ (fun _ => false)).card <
      (cycleSpace ends Finset.univ).card := by
  intro ends χ
  have hconn : (toSimpleGraph ends).Connected :=
    (connected_toSimpleGraph_iff ends).2 ⟨⟨0⟩, by
      intro S hne hneU; revert S hne hneU; decide⟩
  have hodd : Cslib.parityOn Finset.univ χ = true := by decide
  have hcomp0 : compOf ends {0} 0 = Finset.univ := by
    ext v
    simp only [mem_compOf, Finset.mem_univ, iff_true]
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ⟨by decide, 1, by decide, rfl⟩
  have hne : (singleDefectExt ends χ 0 {0} (fun _ => false)).Nonempty :=
    singleDefectExt_nonempty_of_residualCharge
      (by rw [hcomp0]; decide)
      (fun U hU hneU => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hU
        have hv : v ∈ compOf ends {0} 0 := hcomp0 ▸ Finset.mem_univ v
        exact absurd (compOf_eq_of_mem hv) hneU)
  refine ⟨card_singleDefectSet_eq hconn hodd 0, hne, card_singleDefectExt_eq_of_nonempty hne, ?_⟩
  have hle := card_singleDefectExt_le ends χ 1 Finset.univ (fun _ => false)
  have hempty : (singleDefectExt ends χ 1 Finset.univ (fun _ => false)).card = 0 := by decide
  have hpos : 0 < (cycleSpace ends Finset.univ).card := card_cycleSpace_pos ends Finset.univ
  omega

end CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.SingleDefect
end

/-! ## Logics/Propositional/Resolution/TseitinAutomatability/TreewidthLB.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB

open Cslib.Logic.PL Cslib.Logic.PL.Tseitin Cslib.Logic.PL.HypercubeTseitin Cslib.Multigraph

/-- Lower bound `2 ^ d ≤ 3 * ((tw(Q_d) + 1) * d)` on the treewidth of the `d`-dimensional
hypercube, combining `Tseitin.refutableInWidth_of_treewidth` with `hypercubeTseitin_width_ge`. -/
private theorem treewidth_hypercubeEnds_ge {d : ℕ} (hd : 1 ≤ d) :
    2 ^ d ≤ 3 * (((toSimpleGraph (hypercubeEnds d)).treewidth + 1) * d) := by
  have hconn := connected_hypercubeEnds hd
  have hodd : Cslib.parityOn Finset.univ (hypercubeCharge d) = true :=
    Bool.eq_true_of_not_eq_false fun h =>
      hypercubeTseitin_not_satisfiable d ((CNF.satisfiable_tseitinFormula_iff hconn).2 h)
  exact hypercubeTseitin_width_ge hd <|
    Tseitin.refutableInWidth_of_treewidth hodd fun v => (card_incidence_hypercubeEnds d v).le

private theorem width_le_of_mem_tseitinFormula {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} {χ : V → Bool} {Δ : ℕ}
    (hΔ : ∀ v, (incidence ends v).card ≤ Δ) {c : Clause E}
    (hc : c ∈ CNF.tseitinFormula ends χ) : c.width ≤ Δ :=
  (List.toFinset_card_le c).trans (CNF.length_le_of_mem_tseitinFormula hΔ hc)

/-- On the `11`-dimensional hypercube `Q₁₁` (`Δ = 11`, `tw ≥ 62`) with any odd vertex charge `χ`,
every clause has width `≤ 11`, the Tseitin formula is unsatisfiable and regular-refutable, yet both
width-`15` (`11 ≤ 15`) and clause-space-`7` Resolution refutations are ruled out by
`treewidth_le_four_mul_of_refutableInWidth` and `treewidth_le_of_refutableInSpace`. -/
example (χ : (Fin 11 → Bool) → Bool) (hχ : Cslib.parityOn Finset.univ χ = true) :
    let φ := CNF.tseitinFormula (hypercubeEnds 11) χ
    (∀ c ∈ φ, c.width ≤ 11) ∧
    ¬ φ.Satisfiable ∧
    (∃ s, φ.RegularRefutableInSize s) ∧
    ¬ φ.RefutableInWidth 15 ∧
    ¬ φ.RefutableInSpace 7 := by
  intro φ
  have hconn : (toSimpleGraph (hypercubeEnds 11)).Connected :=
    connected_hypercubeEnds (by decide)
  have hΔ : ∀ v, (incidence (hypercubeEnds 11) v).card ≤ 11 :=
    fun v => (card_incidence_hypercubeEnds 11 v).le
  have htw : 62 ≤ (toSimpleGraph (hypercubeEnds 11)).treewidth := by
    have := treewidth_hypercubeEnds_ge (d := 11) (by decide)
    omega
  refine ⟨fun _ hc => width_le_of_mem_tseitinFormula hΔ hc,
    CNF.not_satisfiable_tseitinFormula hχ,
    ⟨_, Tseitin.regularRefutableInSize_of_treewidth hχ hΔ⟩, fun h => ?_, fun h => ?_⟩
  · have hle := treewidth_le_four_mul_of_refutableInWidth hconn h
    omega
  · have hle := treewidth_le_of_refutableInSpace hconn hΔ h
    omega

/-- Concrete `K₃` subgraph of `K₄`: `subgraphEnds_map` recovers original endpoints, and both
general and regular subgraph monotonicity restrict refutations onto the triangle without requiring
an external `parityOn` hypothesis. -/
example (s : ℕ)
    (hgen : (CNF.tseitinFormula
      (![s((0 : Fin 4), 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)] : Fin 6 → Sym2 (Fin 4))
      (fun v => v == 0)).RefutableInSize s)
    (hreg : (CNF.tseitinFormula
      (![s((0 : Fin 4), 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)] : Fin 6 → Sym2 (Fin 4))
      (fun v => v == 0)).RegularRefutableInSize s) :
    let ends : Fin 6 → Sym2 (Fin 4) := ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)]
    let S : Finset (Fin 4) := {0, 1, 2}
    let ES : Finset (Fin 6) := {0, 1, 3}
    let hES : ∀ e ∈ ES, ∀ v : Fin 4, v ∈ ends e → v ∈ S := by decide
    (subgraphEnds hES ⟨0, by decide⟩).map Subtype.val = s(0, 1) ∧
    (∃ χS, Cslib.parityOn Finset.univ χS = true ∧
      (CNF.tseitinFormula (subgraphEnds hES) χS).RefutableInSize s) ∧
    (∃ χS, Cslib.parityOn Finset.univ χS = true ∧
      (CNF.tseitinFormula (subgraphEnds hES) χS).RegularRefutableInSize s) := by
  intro ends S ES hES
  have htop : toSimpleGraph ends = ⊤ := by
    ext u v
    simp only [toSimpleGraph, SimpleGraph.fromEdgeSet_adj, SimpleGraph.top_adj, Set.mem_range]
    fin_cases u <;> fin_cases v <;> decide
  have hconn : (toSimpleGraph ends).Connected := htop ▸ SimpleGraph.connected_top
  exact ⟨by simpa [ends] using subgraphEnds_map hES ⟨0, by decide⟩,
    refutableInSize_of_subgraph hconn (by decide) hES hgen,
    regularRefutableInSize_of_subgraph hconn (by decide) hES hreg⟩

/-- Non-trivial regular Resolution lower bound on the `12`-dimensional hypercube `Q₁₂`
(`Δ = 12`, `tw ≥ 113`) with any odd vertex charge `χ`: every clause has width `≤ 12`, the formula
is unsatisfiable and regular-refutable, width `≤ 28` (`12 ≤ 28`) is impossible, and every regular
Resolution refutation has size at least `2 ^ ((113 - 1) / 12) = 512`. -/
example (χ : (Fin 12 → Bool) → Bool) (hχ : Cslib.parityOn Finset.univ χ = true) :
    let φ := CNF.tseitinFormula (hypercubeEnds 12) χ
    (∀ c ∈ φ, c.width ≤ 12) ∧
    ¬ φ.Satisfiable ∧
    (∃ s, φ.RegularRefutableInSize s) ∧
    ¬ φ.RefutableInWidth 28 ∧
    ∀ s, φ.RegularRefutableInSize s → 512 ≤ s := by
  intro φ
  have hconn : (toSimpleGraph (hypercubeEnds 12)).Connected :=
    connected_hypercubeEnds (by decide)
  have hΔ : ∀ v, (incidence (hypercubeEnds 12) v).card ≤ 12 :=
    fun v => (card_incidence_hypercubeEnds 12 v).le
  have htw : 113 ≤ (toSimpleGraph (hypercubeEnds 12)).treewidth := by
    have := treewidth_hypercubeEnds_ge (d := 12) (by decide)
    omega
  refine ⟨fun _ hc => width_le_of_mem_tseitinFormula hΔ hc,
    CNF.not_satisfiable_tseitinFormula hχ,
    ⟨_, Tseitin.regularRefutableInSize_of_treewidth hχ hΔ⟩, fun h => ?_, fun s hs => ?_⟩
  · have hle := treewidth_le_four_mul_of_refutableInWidth hconn h
    omega
  · have hle := two_pow_treewidth_le_of_regularRefutableInSize hconn hs
    have hpow : 512 ≤ 2 ^ (((toSimpleGraph (hypercubeEnds 12)).treewidth - 1) / 12) :=
      (by decide : 512 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact hpow.trans hle

/-- `Q_d` (`d ≥ 1`) augmented with a self-loop at `0^d` (`none`) and an extra parallel edge
duplicating the `0`-th coordinate edge from `0^d` (`some none`). -/
private def augHypercubeEnds (d : ℕ) (hd : 1 ≤ d) :
    Option (Option (HypercubeEdge d)) → Sym2 (Fin d → Bool)
  | none => s(fun _ => false, fun _ => false)
  | some none => s(fun _ => false, Function.update (fun _ => false) ⟨0, hd⟩ true)
  | some (some e) => hypercubeEnds d e

private theorem toSimpleGraph_augHypercubeEnds {d : ℕ} (hd : 1 ≤ d) :
    toSimpleGraph (augHypercubeEnds d hd) = toSimpleGraph (hypercubeEnds d) := by
  ext u v
  simp only [toSimpleGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_range]
  refine ⟨fun ⟨⟨e, he⟩, hne⟩ => ⟨?_, hne⟩, fun ⟨⟨e, he⟩, hne⟩ => ⟨⟨some (some e), he⟩, hne⟩⟩
  rcases e with _ | (_ | e)
  · exact absurd (Sym2.mk_isDiag_iff.1 (he ▸ Sym2.mk_isDiag_iff.2 rfl)) hne
  · exact ⟨⟨(fun _ => false, ⟨0, hd⟩), rfl⟩, he⟩
  · exact ⟨e, he⟩

private theorem card_incidence_augHypercubeEnds_le {d : ℕ} (hd : 1 ≤ d) (v : Fin d → Bool) :
    (incidence (augHypercubeEnds d hd) v).card ≤ d + 1 := by
  have hsub : incidence (augHypercubeEnds d hd) v ⊆
      insert (some none)
        ((incidence (hypercubeEnds d) v).image (Option.some ∘ Option.some)) := by
    intro e he
    rw [mem_incidence] at he
    rcases e with _ | (_ | e)
    · exact absurd (Sym2.mk_isDiag_iff.2 rfl) he.2
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (mem_incidence.2 he))
  calc (incidence (augHypercubeEnds d hd) v).card
      ≤ (insert (some none)
          ((incidence (hypercubeEnds d) v).image (Option.some ∘ Option.some))).card :=
        Finset.card_le_card hsub
    _ ≤ ((incidence (hypercubeEnds d) v).image (Option.some ∘ Option.some)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ (incidence (hypercubeEnds d) v).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = d + 1 := by rw [card_incidence_hypercubeEnds]

private theorem loop_notMem_and_card_incidence_zero_augHypercubeEnds {d : ℕ} (hd : 1 ≤ d) :
    none ∉ incidence (augHypercubeEnds d hd) (fun _ => false) ∧
    (incidence (augHypercubeEnds d hd) (fun _ => false)).card = d + 1 := by
  refine ⟨fun h => (mem_incidence.1 h).2 (Sym2.mk_isDiag_iff.2 rfl), ?_⟩
  have heq : incidence (augHypercubeEnds d hd) (fun _ => false) =
      insert (some none)
        ((incidence (hypercubeEnds d) (fun _ => false)).image (Option.some ∘ Option.some)) := by
    ext e
    simp only [mem_incidence, Finset.mem_insert, Finset.mem_image, Function.comp_apply]
    rcases e with _ | (_ | e)
    · simp [augHypercubeEnds]
    · constructor
      · intro _; exact Or.inl rfl
      · intro _
        refine ⟨Sym2.mem_mk_left _ _, fun h => ?_⟩
        have h0 := congrFun (Sym2.mk_isDiag_iff.1 h) ⟨0, hd⟩
        simp only [Function.update_self, Bool.false_eq_true] at h0
    · simp [augHypercubeEnds]
  rw [heq, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ ((Option.some_injective _).comp (Option.some_injective _)),
    card_incidence_hypercubeEnds]

/-- Non-simple multigraph boundary witness: `Q₁₂` (`Δ = 12`, `tw ≥ 113`) augmented with an extra
parallel edge and a self-loop at `0¹²` still has `toSimpleGraph = toSimpleGraph Q₁₂` (hence
`tw ≥ 113`) and exact non-loop degree `13` at `0¹²` (excluding the self-loop, counting the parallel
edge). Under any odd vertex charge `χ`, every clause has width `≤ 13`, the formula is unsatisfiable
and regular-refutable, width `≤ 28` and clause space `≤ 18` are impossible, and every regular
Resolution refutation has size at least `2 ^ ((113 - 1) / 12) = 512`. -/
example (χ : (Fin 12 → Bool) → Bool) (hχ : Cslib.parityOn Finset.univ χ = true) :
    let ends := augHypercubeEnds 12 (by decide)
    let φ := CNF.tseitinFormula ends χ
    none ∉ incidence ends (fun _ => false) ∧
    (incidence ends (fun _ => false)).card = 13 ∧
    (∀ c ∈ φ, c.width ≤ 13) ∧
    ¬ φ.Satisfiable ∧
    (∃ s, φ.RegularRefutableInSize s) ∧
    ¬ φ.RefutableInWidth 28 ∧
    ¬ φ.RefutableInSpace 18 ∧
    ∀ s, φ.RegularRefutableInSize s → 512 ≤ s := by
  intro ends φ
  have hsimple := toSimpleGraph_augHypercubeEnds (d := 12) (by decide)
  have hconn : (toSimpleGraph ends).Connected := hsimple ▸ connected_hypercubeEnds (by decide)
  have htw : 113 ≤ (toSimpleGraph ends).treewidth := by
    rw [hsimple]
    have := treewidth_hypercubeEnds_ge (d := 12) (by decide)
    omega
  have hΔ : ∀ v, (incidence ends v).card ≤ 13 :=
    card_incidence_augHypercubeEnds_le (d := 12) (by decide)
  obtain ⟨hloop, hdeg0⟩ :=
    loop_notMem_and_card_incidence_zero_augHypercubeEnds (d := 12) (by decide)
  refine ⟨hloop, hdeg0,
    fun _ hc => width_le_of_mem_tseitinFormula hΔ hc,
    CNF.not_satisfiable_tseitinFormula hχ,
    ⟨_, Tseitin.regularRefutableInSize_of_treewidth hχ hΔ⟩, fun h => ?_, fun h => ?_,
    fun s hs => ?_⟩
  · have hle := treewidth_le_four_mul_of_refutableInWidth hconn h
    omega
  · have hle := treewidth_le_of_refutableInSpace hconn hΔ h
    omega
  · have hle := two_pow_treewidth_le_of_regularRefutableInSize hconn hs
    have hpow : 512 ≤ 2 ^ (((toSimpleGraph ends).treewidth - 1) / 12) :=
      (by decide : 512 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact hpow.trans hle

end CslibFrontierTests.Logics.Propositional.Resolution.TseitinAutomatability.TreewidthLB
end

/-! ## Logics/Propositional/Resolution/TimeSpaceTradeoff.lean -/

section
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

/-- Concrete instantiation of the `Ω(√N)` separation on `pyramid 12` (`N = 182` variables),
checking that a single refutation simultaneously achieves size `≤ 2371` and width `≤ 6`. -/
example :
    let φ := xorPebbling (pyramid 12) (PyramidVertex.top 12)
    Fintype.card (PyramidVertex 12 × Bool) = 182 ∧
    (∀ c ∈ φ, c.width ≤ 6) ∧
    (∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 2371 ∧ ∀ c ∈ ls, c.width ≤ 6) ∧
    ∀ s, φ.RefutableInSpace s → 12 ≤ 4 * s + 4 ∧ 182 ≤ (4 * s + 6) ^ 2 := by
  obtain ⟨hN, h1, href, h4⟩ := exists_resolution_width_size_space_separation 12 (by decide)
  rw [hN] at href h4
  exact ⟨hN, h1, href, h4⟩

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

/-- Concrete `(4, 6)`-vertex expander witness at `m = 400` (`4 * 6 = 24 > 20`, ruling out any
constant or single-neighborhood `20`-left-bounded map). -/
example :
    ∃ f : Fin 400 → Fin 20 → Fin 400,
      Cslib.Bipartite.IsLeftBounded (fun u v => ∃ j, f u j = v) 20 ∧
      Cslib.Bipartite.IsVertexExpander (fun u v => ∃ j, f u j = v) 4 6 := by
  simpa only [show (400 : ℕ) / 100 = 4 by decide] using exists_bipartite_vertex_expander 400

/-- Concrete instantiation of `unconditional_resolution_time_space_tradeoff` at `k = 17`,
`m = 1048576`, witnessing a genuine time–space tradeoff: `φ` admits a simultaneous
linear-size (`≤ 13 * N + 5`) width-`6` refutation and a clause-space-`220` refutation, yet
every space-`220` refutation requires at least `4 ^ 17 - 1 = 17179869183 > 13 * N + 5` steps. -/
example :
    ∃ f : Fin 1048576 → Fin 20 → Fin 1048576,
      let G := layeredExpanderDAG 17 1048576 (by decide) f
      let t := layeredExpanderDAGSink 17 1048576 (by decide)
      let φ := xorPebbling G t
      let N := Fintype.card (LayeredVertex 17 1048576 20 × Bool)
      (∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 13 * N + 5 ∧ ∀ c ∈ ls, c.width ≤ 6) ∧
        φ.RefutableInSpace 220 ∧
        13 * N + 5 < 17179869183 ∧
        ∀ L, φ.RefutableInSpaceAndTime 220 L → 17179869183 ≤ L := by
  obtain ⟨f, hN, _, href, hsp, hlb⟩ :=
    unconditional_resolution_time_space_tradeoff 17 1048576 (by decide)
  refine ⟨f, href, ?_, by omega, ?_⟩
  · simpa only [show 10 * 17 + 2 * Nat.clog 2 1048576 + 10 = 220 by decide] using hsp
  · intro L hst
    have := hlb 220 L hst (by decide)
    omega

/-- Concrete non-vacuity check of `exists_exponential_time_space_tradeoff` at `n = 3`: the small
clause-space upper bound `86` lies strictly inside the constrained regime `s ≤ 576`, while every
refutation in clause space `≤ 576` requires at least `63` steps (`4 ^ 3 - 1`). -/
example :
    let m := 131072 * 3 ^ 2
    ∃ f : Fin m → Fin 20 → Fin m,
      let G := layeredExpanderDAG 3 m (by decide) f
      let φ := xorPebbling G (layeredExpanderDAGSink 3 m (by decide))
      let N := Fintype.card (LayeredVertex 3 m 20 × Bool)
      (∀ c ∈ φ, c.width ≤ 6) ∧
        (∃ ls, φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 13 * N + 5 ∧ ∀ c ∈ ls, c.width ≤ 6) ∧
        φ.RefutableInSpace 86 ∧ (86 : ℕ) ≤ 576 ∧
        ∀ L, φ.RefutableInSpaceAndTime 576 L → 63 ≤ L := by
  obtain ⟨f, _, hw, href, hsp, hlb⟩ := exists_exponential_time_space_tradeoff 3 (by decide)
  refine ⟨f, hw, href, hsp, by decide, ?_⟩
  intro L hst
  have := hlb 576 L hst (by decide)
  omega

end LayeredExpanderTests

end CslibFrontierTests.Logics.Propositional.Resolution.TimeSpaceTradeoff
end

/-! ## Logics/Propositional/Resolution/OrderingPrinciple.lean (boundary & quantitative bounds) -/

section
namespace CslibFrontierTests.Logics.Propositional.Resolution.OrderingPrinciple

open Cslib.Logic.PL CNF

example : (ordering 0).Satisfiable ∧ (orderingExt 0).Satisfiable ∧
    ¬ (ordering 1).Satisfiable ∧ ¬ (orderingExt 1).Satisfiable :=
  ⟨satisfiable_ordering_iff.2 rfl, satisfiable_orderingExt_iff.2 rfl,
    not_satisfiable_ordering (by decide), not_satisfiable_orderingExt (by decide)⟩

example :
    (∀ c ∈ orderingExt 10, c.width ≤ 3) ∧
      (orderingExt 10).vars.toFinset.card ≤ 200 ∧
      (orderingExt 10).RefutableInSize 5000 ∧
      ∀ w, (orderingExt 10).RefutableInWidth w → 5 ≤ w :=
  bonet_galesi_size_width_optimality (n := 10) (by decide)

example :
    (∀ c ∈ orderingExt 20, c.width ≤ 3) ∧
      (orderingExt 20).RefutableInSize 40000 ∧
      (∀ s, (orderingExt 20).RefutableInSpace s → 10 ≤ s) ∧
      (∀ d : (orderingExt 20).Derivation [], 512 ≤ d.size + 1) ∧
      512 ≤ minTreeSize (orderingExt 20) + 1 :=
  dag_vs_treelike_resolution_separation (n := 20) (by decide)

end CslibFrontierTests.Logics.Propositional.Resolution.OrderingPrinciple
end
