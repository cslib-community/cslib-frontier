/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.BinaryFinish
public import CslibFrontier.Algorithms.PRAM.Unification.MinCRCW

/-!
# Minimum-combining binary unification solver

Pairs `FinishLayout.solve` with the minimum-combining saturation backend
(`RoundLayout.crcwKernels`), keeping `Unification.BinaryFinish` independent
of the min-CRCW Liu–Tarjan implementation.

## Main results

* `FinishLayout.solve_minCrcw` decides finite binary solvability using
  minimum-combining writes with fuel `n + 1` for *n* vertices, charging for
  the first round attaining closure and the first stopping wave.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel

open PRAM FirstOrder PRAM.ComponentLabeling.LiuTarjan

variable {n s M P w : ℕ} {L : Language}

/-- Decide finite solvability by minimum-combining concurrent writes. The
labeler and the output table share a base address. Fuel depends only on the
vertex count, while the bound uses the first closure and first exit indices. -/
theorem FinishLayout.solve_minCrcw (layout : FinishLayout n s M)
    (room : layout.base + workspaceSize n s ≤ M) (lanes : n + (n + s) ≤ P)
    (reduction : 2 ^ layout.round.exponent ≤ P)
    (G : RankedTermGraph L (Fin n)) (arrow : L.Functions 2)
    (binary : ∀ i, G.node i = .var ∨ ∃ args, G.node i = .app arrow args)
    (requests : List (Fin n × Fin n)) (mem : Memory M w) (width : M ≤ 2 ^ w)
    (input : ChildRequests.Inputs n s) (packed : Packed G input) {tag : Fin n → ℕ}
    (encoding : TagEncoding G tag) (static : layout.round.StaticReads input tag mem)
    (labels : layout.round.graph.components.ReadsFlatLabels mem input.label)
    (initial : Setoid.ker input.label = G.rounds requests 0)
    (running : (mem layout.round.running).val = 1) (noClash : (mem layout.round.clash).val = 0) :
    let d := sInf {i | G.rounds requests i = G.closure requests}
    let kernels := layout.round.crcwKernels (w := w) layout.base layout.fresh room lanes
    ∃ waves, (layout.solve kernels (n + 1)).FramedSpec .minCrcw mem
      (Set.range layout.round.graph.static.cell)ᶜ
      ((layout.round.minCrcwLimit d).thenDo (layout.limit waves))
      (fun m => BinarySolveResult layout G arrow requests m waves) := by
  intro d kernels
  have stable : n ∈ {i | G.rounds requests i = G.closure requests} := by
    simpa using G.rounds_eq_closure_card requests
  have enough : d ≤ n := Nat.sInf_le stable
  have atD : G.rounds requests d = G.closure requests := Nat.sInf_mem ⟨n, stable⟩
  have done := layout.solve_spec G arrow binary requests .minCrcw kernels reduction mem width
    input packed encoding static labels initial running noClash (Nat.succ_le_succ enough) atD
  obtain ⟨waves, run⟩ := done
  refine ⟨waves, ?_⟩
  have weaker := run.mono Set.inter_subset_left le_rfl (fun {_} h => h)
  have ⟨pub, lab⟩ := layout.round.crcwKernels_limits (w := w) layout.base layout.fresh room lanes
  simpa only [kernels, RoundLayout.minCrcwLimit, pub, lab] using weaker

end Cslib.TermRewriting.RankedTermGraph.Parallel
