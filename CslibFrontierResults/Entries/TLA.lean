/-
Copyright (c) 2027 Evelyn Mitchell, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell, Renfei Zhou
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Temporal.TLA.Basic
import CslibFrontier.Logics.Temporal.TLA.Stuttering
import CslibFrontier.Logics.Temporal.TLA.Refinement

/-!
# Result registry entries for Lamport's Temporal Logic of Actions (TLA)
-/

register_result "lamport-tla-proof-rules" where
  title := "Soundness of Simple TLA temporal, invariance, and fairness proof rules (STL1-STL6, \
    LATTICE, TLA1-TLA2, INV1-INV2, WF1-WF2, SF1-SF2)"
  topic := "temporal logic"
  sources := [
    { paper := Lamport1994,
      theorem := "Figure 5 axioms and proof rules of Simple TLA (STL1-STL6, LATTICE, TLA1, TLA2, \
        INV1, INV2, WF1, WF2, SF1, SF2)",
      locator := "§5.6, Figures 4-5, pp. 887-888 (author PDF pp. 16-17)" }
  ]
  theorems := [
    Cslib.Logic.TLA.stl1,
    Cslib.Logic.TLA.stl2,
    Cslib.Logic.TLA.stl3,
    Cslib.Logic.TLA.stl4,
    Cslib.Logic.TLA.stl5,
    Cslib.Logic.TLA.stl6,
    Cslib.Logic.TLA.leadsTo_lattice,
    Cslib.Logic.TLA.tla1,
    Cslib.Logic.TLA.tla2,
    Cslib.Logic.TLA.inv1,
    Cslib.Logic.TLA.inv2,
    Cslib.Logic.TLA.wf1,
    Cslib.Logic.TLA.sf1,
    Cslib.Logic.TLA.wf2,
    Cslib.Logic.TLA.sf2
  ]
  corollaries := [
    Cslib.Logic.TLA.leadsTo_ofPred_iff,
    Cslib.Logic.TLA.strongFair.weakFair
  ]
  review := .recorded
  scope := "Shallow semantic embedding of Simple TLA over arbitrary state types σ and infinite \
    behaviors Cslib.ωSequence σ (without temporal existential quantification / variable hiding \
    from §8 or TLA+ surface syntax). All rules in Figure 5 are proved sound directly over \
    behavior semantics. In wf1 and sf1, the action premises carry an explicit ¬ Q s guard \
    (strictly weakening the hypotheses when P and Q overlap while immediately yielding Figure 5's \
    unguarded rules). wf2 and sf2 formalize the unbarred Figure 5 fairness-refinement rules."

register_result "lamport-tla-stuttering-invariance" where
  title := "Stuttering equivalence, stutter-free reduction (#σ), and stuttering invariance of \
    Simple TLA formulas"
  topic := "temporal logic"
  sources := [
    { paper := Lamport1994,
      theorem := "Stuttering invariance of Simple TLA formulas under #σ = #τ (including □[A]_f, \
        WF_f(A), and SF_f(A))",
      locator := "§§5.1-5.3, pp. 881-885 (author PDF pp. 10-14); §8.2 eq. (48), p. 904 \
        (author PDF p. 33)" }
  ]
  theorems := [
    Cslib.Logic.TLA.stutterEquiv_iff_stutterFree_eq,
    Cslib.Logic.TLA.stutterInvariant_alwaysStep,
    Cslib.Logic.TLA.stutterInvariant_weakFair,
    Cslib.Logic.TLA.stutterInvariant_strongFair,
    Cslib.Logic.TLA.IsSimpleTLA.stutterInvariant
  ]
  corollaries := [
    Cslib.Logic.TLA.stutterEquiv_equivalence,
    Cslib.Logic.TLA.stutterFree_stutterFree
  ]
  review := .recorded
  scope := "Proves that symmetric block-matching Cslib.ωSequence.StutterEquiv over arbitrary state \
    type σ coincides with equality of Lamport's stutter-free reduction stutterFree (#σ, §8.2 eq. \
    (48)), and that every Simple TLA formula (IsSimpleTLA, matching Figure 4's grammar and \
    covering □[A]_f, ◇⟨A⟩_f, WF_f(A), SF_f(A), □, ◇, ⇝, and Boolean connectives) is invariant \
    under Cslib.ωSequence.StutterEquiv. Flexible-variable hiding (∃ x : F, §8) is out of scope."

register_result "lamport-tla-program2-refinement" where
  title := "Lamport's Program 1 liveness and Program 2 semaphore-counter TLA refinement (Ψ ⇒ Φ)"
  topic := "temporal logic"
  sources := [
    { paper := Lamport1994,
      theorem := "Program 1 unbounded growth (eqs. 31-32), Program 2 implements Program 1 \
        (Ψ ⇒ Φ), and insufficiency of weak fairness in Program 2",
      locator := "§6.2, p. 894 (author PDF p. 23); §§7.1-7.2, Figs. 6-7, pp. 895-900 \
        (author PDF pp. 24-29)" }
  ]
  theorems := [
    Cslib.Logic.TLA.Program1.incX_leadsTo,
    Cslib.Logic.TLA.Program1.x_unbounded,
    Cslib.Logic.TLA.Program2.refines_program1,
    Cslib.Logic.TLA.Program2.exists_wf_starving_behavior
  ]
  corollaries := [
    Cslib.Logic.TLA.refinesUnder_reachable_iff_tlaSafety_imp,
    Cslib.Logic.TLA.Program2.x_unbounded,
    Cslib.Logic.TLA.Program1.satisfiable,
    Cslib.Logic.TLA.Program2.satisfiable
  ]
  review := .recorded
  scope := "Typed Lean formalization of Lamport's Program 1 (two-variable ℕ counter, Fig. 3) \
    and Program 2 (two-process semaphore-synchronized ℕ counter with control points PC.{a,b,g}, \
    Fig. 7). Because x, y, sem : ℕ are natively typed, type correctness (x ∈ Nat, §6.1.2) is \
    automatic rather than an explicit invariant; mutex/semaphore invariant inv (§7.2.2) is proved \
    via inv1, step simulation via tla2, and fairness refinement via inv2, sf1, and sf2."
