/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Resolution.CDCLSimulation

/-! # CDCL with restarts polynomially simulates resolution -/

register_result "cdcl-simulates-resolution" where
  title := "CDCL with restarts polynomially simulates resolution (Pipatsrisawat–Darwiche)"
  topic := "proof complexity"
  sources := [
    { paper := PipatsrisawatDarwiche2011, theorem := unverified, locator := unverified }
  ]
  theorems := [Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_of_refutableInSize]
  corollaries := [Cslib.Algorithms.Lean.CDCL.refutableInSize_of_relatesInSteps,
    Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_firstUIP,
    Cslib.Algorithms.Lean.CDCL.isAnalysisScheme_firstUIP,
    Cslib.Algorithms.Lean.CDCL.reflTransGen_eagerStep_fail_iff]
  scope := "CDCL is a transition system on trails and clause lists: unit propagation and restarts \
    only while no clause is false, decisions only when also no unit propagation applies, and at a \
    conflict, learning an asserting clause with backjumping to its assertion level; nothing is \
    forgotten. If a formula with n variables has a resolution refutation with s lines then, for \
    every learning scheme allowing an asserting clause (any consequence of the database that is \
    false with exactly one literal at the newest level) at every conflict, some run reaches fail \
    within 4 n² (n + 2) s + n + 2 steps; first-UIP analysis is such a scheme. Conversely, if the \
    scheme learns only clauses obtained from a false clause by resolving with reasons, a k-step \
    run to fail gives a refutation with at most |φ| + n k lines. Decisions, restarts and the \
    order of unit propagations are chosen by the proof, not by a heuristic. Sizes count steps and \
    proof lines, not literals: clauses are lists and may repeat a literal. Cook–Reckhow \
    p-simulation, with encodings and a polynomial-time translation, is not included. The \
    source was not read, so its statements have not been compared with these. The solver loop and \
    the conditions on learned clauses were compared with Atserias, Fichte and Thurley, JAIR 40, \
    Sections 2.2 and 2.3, which restarts only after a conflict (here also at any other state \
    without a false clause) and, without a restart, backtracks until the learned clause is no \
    longer false (here to its assertion level)."
