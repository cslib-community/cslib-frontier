/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.Resolution.FusionInterpolation

set_option linter.privateModule false

/-!
# Tests: Proof-Complexity Fusion (Resolution Pair-Cover & `MonRealDAG` Sublevel Fusion)

Non-vacuity witnesses for `CslibFrontier.Logics.Propositional.Resolution.FusionInterpolation`:

1. `Fin 2` XOR-vs-EQ split CNF with explicit Resolution refutation: monotone `pairCoverComplexity`
   equals `⊤` (witnessed by a principal semifilter), whereas `exists_literal_pairCover` yields a
   literal `PairCover` of length at most `ls.length`.
2. `Fin 2` strict-promise-gap monotone split CNF (`(false, true)` lies outside `U_yes ∪ V_no`),
   exercising `exists_monotone_pairCover_of_positive` and `PairCover.separates_toCircuit`.
3. Concrete `MonRealDAG 2 ℤ` using a `.unary` Chvátal–Gomory division gate `(· / 2)` and a single
   `.bin` addition gate, verifying `exists_pairCover_of_image_card_le` (`≤ 1` pair).
4. Unconditional `n = 14, t = 28` Rosenbloom slice crossover (`3249 < 3432 = Nat.choose 14 7`
   checked by `decide`), yielding a monotone slice function with `MonRealDAG` `binCount = 27` and
   non-monotone literal `pairCoverComplexity > 28`.
-/

open Cslib Cslib.Circuits Cslib.Circuits.Fusion Cslib.Logic.PL Cslib.Logic.PL.CuttingPlanes

namespace CslibFrontierTests.Logics.Propositional.Resolution.FusionInterpolation

/-! ### 1. `Fin 2` XOR-vs-EQ Split CNF: Monotone `⊤` vs. Factor-1 Literal `PairCover` -/

private def xorA : CNF (Fin 2 ⊕ Unit) :=
  [[(.inr (), true)],
   [(.inr (), false), (.inl 0, true), (.inl 1, true)],
   [(.inr (), false), (.inl 0, false), (.inl 1, false)]]

private def eqB : CNF (Fin 2 ⊕ Unit) :=
  [[(.inr (), true)],
   [(.inr (), false), (.inl 0, false), (.inl 1, true)],
   [(.inr (), false), (.inl 0, true), (.inl 1, false)]]

private abbrev vx0 : Fin 2 ⊕ (Unit ⊕ Unit) := .inl 0
private abbrev vx1 : Fin 2 ⊕ (Unit ⊕ Unit) := .inl 1
private abbrev vy : Fin 2 ⊕ (Unit ⊕ Unit) := .inr (.inl ())
private abbrev vz : Fin 2 ⊕ (Unit ⊕ Unit) := .inr (.inr ())

private theorem xorEq_isProof : (xorA.appendShared eqB).IsProof
    [[],
     [(vx1, false), (vx1, false)],
     [(vx1, true), (vx1, true)],
     [(vx0, false), (vx1, false)],
     [(vx0, true), (vx1, false)],
     [(vx0, false), (vx1, true)],
     [(vx0, true), (vx1, true)],
     [(vz, false), (vx0, true), (vx1, false)],
     [(vz, false), (vx0, false), (vx1, true)],
     [(vz, true)],
     [(vy, false), (vx0, false), (vx1, false)],
     [(vy, false), (vx0, true), (vx1, true)],
     [(vy, true)]] := by
  have h6 : (xorA.appendShared eqB).IsProof
      [[(vz, false), (vx0, true), (vx1, false)],
       [(vz, false), (vx0, false), (vx1, true)],
       [(vz, true)],
       [(vy, false), (vx0, false), (vx1, false)],
       [(vy, false), (vx0, true), (vx1, true)],
       [(vy, true)]] :=
    (((((CNF.IsProof.nil.mem (by decide)).mem (by decide)).mem (by decide)).mem (by decide)).mem
      (by decide)).mem (by decide)
  have h7 := h6.resolvent (c₁ := [(vy, true)])
    (c₂ := [(vy, false), (vx0, true), (vx1, true)]) vy
    (by decide) (by decide) (by decide) (by decide)
  have h8 := h7.resolvent (c₁ := [(vz, true)])
    (c₂ := [(vz, false), (vx0, false), (vx1, true)]) vz
    (by decide) (by decide) (by decide) (by decide)
  have h9 := h8.resolvent (c₁ := [(vz, true)])
    (c₂ := [(vz, false), (vx0, true), (vx1, false)]) vz
    (by decide) (by decide) (by decide) (by decide)
  have h10 := h9.resolvent (c₁ := [(vy, true)])
    (c₂ := [(vy, false), (vx0, false), (vx1, false)]) vy
    (by decide) (by decide) (by decide) (by decide)
  have h11 := h10.resolvent (c₁ := [(vx0, true), (vx1, true)])
    (c₂ := [(vx0, false), (vx1, true)]) vx0 (by decide) (by decide) (by decide) (by decide)
  have h12 := h11.resolvent (c₁ := [(vx0, true), (vx1, false)])
    (c₂ := [(vx0, false), (vx1, false)]) vx0 (by decide) (by decide) (by decide) (by decide)
  exact h12.resolvent (c₁ := [(vx1, true), (vx1, true)]) (c₂ := [(vx1, false), (vx1, false)]) vx1
    (by decide) (by decide) (by decide) (by decide)

/-- Literal `PairCover` extracted from the 13-line XOR-vs-EQ refutation has length `≤ 13`. -/
example : ∃ cover : PairCover (sepTarget xorA.sharedProj eqB.sharedProj)
    (sepSources xorA.sharedProj eqB.sharedProj Boolean.AltFormula.literals),
    cover.pairs.length ≤ 13 :=
  xorEq_isProof.exists_literal_pairCover (by decide)

/-- Over positive coordinates alone, no `PairCover` separates `xorA.sharedProj` from
`eqB.sharedProj`: the principal semifilter at `(true, true)` covers `(true, false)` and preserves
every pair. -/
example : pairCoverComplexity (sepTarget xorA.sharedProj eqB.sharedProj)
    (sepSources xorA.sharedProj eqB.sharedProj fun x i => x i) = ⊤ := by
  have hu : (fun i : Fin 2 => decide (i = 0)) ∈ xorA.sharedProj :=
    ⟨fun _ => true, by decide⟩
  have hvB : (fun _ : Fin 2 => true) ∈ eqB.sharedProj :=
    ⟨fun _ => true, by decide⟩
  have hvNotA : (fun _ : Fin 2 => true) ∉ xorA.sharedProj := by
    rintro ⟨y, hy⟩
    cases hy0 : y () <;> simp only [xorA, CNF.eval, Clause.eval, Literal.eval, List.all_cons,
      List.any_cons, List.all_nil, List.any_nil, Sum.elim_inl, Sum.elim_inr, hy0] at hy <;>
      exact Bool.noConfusion hy
  let vPt : ↥((sepTarget xorA.sharedProj eqB.sharedProj)ᶜ) :=
    ⟨⟨fun _ => true, Or.inr hvB⟩, hvNotA⟩
  let F : Semifilter ↥((sepTarget xorA.sharedProj eqB.sharedProj)ᶜ) :=
    { toFun := fun s => vPt ∈ s
      monotone' := fun _ _ h hmem => h hmem
      map_top' := eq_true trivial
      map_bot' := eq_false id }
  let w : SemifilterWitness (sepTarget xorA.sharedProj eqB.sharedProj)
      (sepSources xorA.sharedProj eqB.sharedProj fun x i => x i) :=
    { point := ⟨⟨fun i => decide (i = 0), Or.inl hu⟩, hu⟩
      filter := F
      admissible_filter := trivial
      above := fun _ _ => rfl }
  refine iInf_eq_top.mpr fun cover => False.elim (cover.isCover w fun _ _ h1 h2 => ⟨h1, h2⟩)

/-! ### 2. Strict-Promise-Gap Monotone Split CNF & `CliqueColoring` -/

private def monA : CNF (Fin 2 ⊕ Unit) :=
  [[(.inl 0, true)], [(.inl 1, true)]]

private def monB : CNF (Fin 2 ⊕ Unit) :=
  [[(.inl 0, false)], [(.inl 1, false)]]

private theorem mon_isProof : (monA.appendShared monB).IsProof
    [[], [(vx0, false)], [(vx0, true)]] := by
  have h2 : (monA.appendShared monB).IsProof [[(vx0, false)], [(vx0, true)]] :=
    (CNF.IsProof.nil.mem (by decide)).mem (by decide)
  exact h2.resolvent (c₁ := [(vx0, true)]) (c₂ := [(vx0, false)]) vx0
    (by decide) (by decide) (by decide) (by decide)

/-- `(false, true)` lies strictly outside `monA.sharedProj ∪ monB.sharedProj` (non-total promise),
and monotone Fusion extracts a cover of length `≤ 3` whose compiled circuit separates
`monA.sharedProj` from `monB.sharedProj`. -/
example : (fun i : Fin 2 => decide (i = 1)) ∉ monA.sharedProj ∪ monB.sharedProj ∧
    ∃ cover : PairCover (sepTarget monA.sharedProj monB.sharedProj)
      (sepSources monA.sharedProj monB.sharedProj fun x i => x i),
      cover.pairs.length ≤ 3 ∧
      (∀ u ∈ monA.sharedProj, cover.toCircuit.eval Monotone.interpretation u 0 = true) ∧
      (∀ v ∈ monB.sharedProj, cover.toCircuit.eval Monotone.interpretation v 0 = false) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨y, hy⟩ | ⟨z, hz⟩)
    · simp only [monA, CNF.eval, Clause.eval, Literal.eval, List.all_cons, List.any_cons,
        List.all_nil, List.any_nil, Sum.elim_inl] at hy
      exact Bool.noConfusion hy
    · simp only [monB, CNF.eval, Clause.eval, Literal.eval, List.all_cons, List.any_cons,
        List.all_nil, List.any_nil, Sum.elim_inl] at hz
      exact Bool.noConfusion hz
  · have hpos : ∀ d ∈ monA, ∀ i b, (.inl i, b) ∈ d → b = true := by decide
    obtain ⟨cover, hlen⟩ := mon_isProof.exists_monotone_pairCover_of_positive (by decide) hpos
    have hdisj : Disjoint monA.sharedProj monB.sharedProj := by
      rw [Set.disjoint_left]
      intro a ⟨y, hy⟩ ⟨z, hz⟩
      exact (CNF.IsProof.exists_interpolant mon_isProof (by decide)).elim fun _ hC =>
        Bool.noConfusion ((hC.right.left a y hy).symm.trans (hC.right.right a z hz))
    obtain ⟨hU, hV⟩ := cover.separates_toCircuit hdisj
    exact ⟨cover, hlen, hU, hV⟩

/-- `Clique(4, 3)` vs. `Color(4, 2)` is unsatisfiable. -/
example : ¬ (CNF.cliqueColoring 4 3 2).Satisfiable :=
  CNF.not_satisfiable_cliqueColoring (by omega)

/-! ### 3. `MonRealDAG` Sublevel Fusion with Chvátal–Gomory Division -/

private def cgAndDAG : MonRealDAG 2 ℤ where
  size := 4
  hPos := by decide
  gates t :=
    if h0 : t.val = 0 then .var 0 0 1 (by decide)
    else if h1 : t.val = 1 then .var 1 0 1 (by decide)
    else if h2 : t.val = 2 then
      .bin ⟨0, by omega⟩ ⟨1, by omega⟩ (· + ·) (fun _ _ _ _ ha hb => add_le_add ha hb)
    else
      .unary ⟨2, by omega⟩ (fun a => a / 2) (fun _ _ h => Int.ediv_le_ediv (by omega) h)

private theorem cgAndDAG_binCount : cgAndDAG.binCount = 1 := by decide

private theorem cgAndDAG_eval (x : BitString 2) :
    (1 : ℤ) ≤ cgAndDAG.eval x ↔ x 0 = true ∧ x 1 = true := by
  have h0 : cgAndDAG.evalWire x ⟨0, by decide⟩ = if x 0 then 1 else 0 :=
    cgAndDAG.evalWire_var x ⟨0, by decide⟩ 0 0 1 (by decide) rfl
  have h1 : cgAndDAG.evalWire x ⟨1, by decide⟩ = if x 1 then 1 else 0 :=
    cgAndDAG.evalWire_var x ⟨1, by decide⟩ 1 0 1 (by decide) rfl
  have h2 : cgAndDAG.evalWire x ⟨2, by decide⟩ =
      cgAndDAG.evalWire x ⟨0, by decide⟩ + cgAndDAG.evalWire x ⟨1, by decide⟩ :=
    cgAndDAG.evalWire_bin x ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ (· + ·)
      (fun _ _ _ _ ha hb => add_le_add ha hb) rfl
  have h3 : cgAndDAG.eval x = cgAndDAG.evalWire x ⟨2, by decide⟩ / 2 :=
    cgAndDAG.evalWire_unary x ⟨3, by decide⟩ ⟨2, by decide⟩ (fun a => a / 2)
      (fun _ _ h => Int.ediv_le_ediv (by omega) h) rfl
  rw [h3, h2, h0, h1]
  cases x 0 <;> cases x 1 <;> decide

/-- Bounded-range sublevel collapse on `cgAndDAG`: the `.unary (· / 2)` Chvátal–Gomory division
costs `0`, yielding a static Boolean `PairCover` of length `≤ 1 * 1 ^ 2 = 1`. -/
example : ∃ cover : PairCover
    (sepTarget {x : BitString 2 | x 0 = true ∧ x 1 = true}
      {x : BitString 2 | ¬ (x 0 = true ∧ x 1 = true)})
    (sepSources {x : BitString 2 | x 0 = true ∧ x 1 = true}
      {x : BitString 2 | ¬ (x 0 = true ∧ x 1 = true)} fun x i => x i),
    cover.pairs.length ≤ 1 := by
  let U : Set (BitString 2) := {x | x 0 = true ∧ x 1 = true}
  let V : Set (BitString 2) := {x | ¬ (x 0 = true ∧ x 1 = true)}
  have hrange : ∀ t : Fin cgAndDAG.size, ∃ S : Finset ℤ, S.card ≤ 1 ∧
      ∀ u ∈ U, cgAndDAG.evalWire u t ∈ S := by
    intro t
    refine ⟨{cgAndDAG.evalWire (fun _ => true) t}, (Finset.card_singleton _).le, fun u hu => ?_⟩
    have hueq : u = fun _ => true := funext fun i => by
      fin_cases i
      · exact hu.left
      · exact hu.right
    rw [hueq]
    exact Finset.mem_singleton_self _
  obtain ⟨cover, hlen⟩ := cgAndDAG.exists_pairCover_of_image_card_le (U_yes := U) (V_no := V)
    (1 : ℤ) (fun u hu => (cgAndDAG_eval u).mpr hu)
    (fun v hv hle => hv ((cgAndDAG_eval v).mp hle)) hrange
  rw [cgAndDAG_binCount] at hlen
  exact ⟨cover, hlen⟩

/-! ### 4. Concrete `n = 14, t = 28` Rosenbloom Slice Crossover (`27` vs. `≥ 29`) -/

/-- Unconditional finite crossover at `n = 14, t = 28`: `3249 < 3432 = Nat.choose 14 7`, yielding a
monotone slice function computed by a `MonRealDAG 14 ℤ` with `27` binary gates whose non-monotone
literal `pairCoverComplexity` strictly exceeds `28`. -/
example : ∃ (f : BitString 14 → Bool) (D : MonRealDAG 14 ℤ),
    Monotone f ∧ D.binCount = 27 ∧
    (∀ x, (1 : ℤ) ≤ D.eval x ↔ f x = true) ∧
    (28 : ℕ∞) < pairCoverComplexity {x | f x = true}
      (fun i => {x | Boolean.AltFormula.literals x i = true}) :=
  exists_monotone_slice_monRealDAG_linear_and_lt_pairCoverComplexity (n := 14) (t := 28)
    (by decide) (by decide)

end CslibFrontierTests.Logics.Propositional.Resolution.FusionInterpolation
