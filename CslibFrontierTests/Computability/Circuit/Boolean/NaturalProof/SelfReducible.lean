/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible
import CslibFrontier.Computability.Circuit.Boolean.PPolyHard
import CslibFrontier.Computability.Circuit.Boolean.TC0
import CslibFrontier.Computability.Complexity.Problems.CircuitSAT

/-!
# Tests for Natural Properties against One-Sided and Self-Certifying Solvers

Client-level non-vacuity and signature checks for
`CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible` using ordinary `import`
(not `import all`):

* A nontrivial polynomial-size one-sided `SAT` solver produced by
  `exists_selfCertifying_SAT_solver` that accepts `encCNF [[(0, true)]]` while rejecting
  `encCNF [[]]` and every word outside `encCNF '' SAT`.
* A concrete nonempty singleton solver `{encCNF []} ∈ OneSidedPPoly (encCNF '' SAT)`.
* An unconditional witness of `notMem_PPoly_iff_exists_isNatural_oneSidedPPoly` and its
  `TC⁰`-natural and `P/poly`-natural consequences on a Shannon-hard language `A ∉ PPoly`.
* Exact signature checks of `NP_not_subset_PPoly_iff_exists_isNatural_SAT`,
  `NP_not_subset_PPoly_iff_exists_isNatural_PPoly_SAT`, the `CircuitSAT` equivalence, and
  `forall_eventually_lt_complexity_iff_exists_isNatural_oneSidedPPoly`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.NaturalProof.SelfReducible

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.NaturalProof
  Cslib.Complexity Turing.MultiTapeTM Filter

/-- Upgrading the trivial all-true language `⊤ ∈ PPoly` via `exists_selfCertifying_SAT_solver`
yields a nontrivial one-sided `SAT` solver in `OneSidedPPoly (encCNF '' SAT)` that accepts
`encCNF [[(0, true)]]` while rejecting the unsatisfiable formula `encCNF [[]]` and every word
outside `encCNF '' SAT`. -/
example : ∃ L' ∈ OneSidedPPoly (encCNF '' SAT),
    encCNF [[(0, true)]] ∈ L' ∧ encCNF [[]] ∉ L' := by
  obtain ⟨L', hL', hspec, -⟩ := exists_selfCertifying_SAT_solver ⊤ PPoly.top_mem
  refine ⟨L', hL', (hspec _).2 ⟨[[(0, true)]], rfl, ?_⟩, fun hmem => ?_⟩
  · have htriv : (fun ψ : Cslib.Logic.PL.CNF ℕ =>
        @decide (encCNF ψ ∈ (⊤ : Language Bool)) (Classical.propDecidable _)) =
        fun _ => true :=
      funext fun _ => @decide_eq_true _ (Classical.propDecidable _) trivial
    rw [htriv]
    decide
  · obtain ⟨φ, ⟨σ, hσ⟩, heq⟩ := (mem_oneSidedPPoly_iff.1 hL').2 hmem
    cases encCNF.injective heq
    exact Bool.false_ne_true hσ

/-- The singleton language `{encCNF []}` (accepting only the empty, trivially satisfiable CNF) is a
strictly nonempty member of `OneSidedPPoly (encCNF '' SAT)` that rejects `encCNF [[]]`. -/
example : ∃ L ∈ OneSidedPPoly (encCNF '' SAT), L ≠ ⊥ ∧ encCNF [] ∈ L ∧ encCNF [[]] ∉ L := by
  let L : Language Bool := {w | w = encCNF []}
  have hP : L ∈ PPoly := by
    have hf : ComputableInPolyTime (fun w : List Bool => decide (w = encCNF [])) encBits encBool :=
      by fun_prop
    exact mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn ⟨_, hf, fun _ => decide_eq_true_iff.symm⟩)
  have hle : L ≤ (encCNF '' SAT : Language Bool) := by
    rintro w rfl
    exact ⟨[], ⟨fun _ => false, rfl⟩, rfl⟩
  have hmem : encCNF [] ∈ L := rfl
  refine ⟨L, mem_oneSidedPPoly_iff.2 ⟨hP, hle⟩, fun hbot => ?_, hmem, fun hbad => ?_⟩
  · rw [hbot] at hmem
    exact hmem
  · exact List.cons_ne_nil _ _ (encCNF.injective hbad)

/-- Unconditional witness of Chapman–Williams's equivalence: by Shannon's counting lower bound
(`PPoly.exists_not_mem`), there exist a language `A ∉ PPoly` and an `AC⁰`-natural (hence also
`TC⁰`-natural and `P/poly`-natural) property accepting `A.slice n` for every `n` and
infinitely-often useful against `OneSidedPPoly A`. -/
example : ∃ (A : Language Bool) (C : ∀ n, Set (BooleanFunction n)),
    IsNatural AC0 C ∧ IsNatural TC0 C ∧ IsNatural PPoly C ∧
    IsUsefulInfinitelyOften (OneSidedPPoly A) C ∧
    ∀ n, A.slice n ∈ C n := by
  obtain ⟨A, hA⟩ := PPoly.exists_not_mem
  obtain ⟨C, hnat, huseful, hacc⟩ := notMem_PPoly_iff_exists_isNatural_oneSidedPPoly.1 hA
  exact ⟨A, C, hnat, hnat.mono AC0_subset_TC0 fun _ => le_rfl,
    hnat.mono (AC_zero ▸ AC_subset_PPoly 0) fun _ => le_rfl, huseful, hacc⟩

/-- Equivalence signatures for `NP ⊄ P/poly` (`AC⁰`-natural and `P/poly`-natural forms) and
`CircuitSAT ∉ P/poly`. -/
example :
    (¬ (NP encBits ⊆ PPolyOn encBits) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        IsNatural AC0 C ∧ IsUsefulInfinitelyOften (OneSidedPPoly (encCNF '' SAT)) C ∧
        ∀ n, Language.slice (encCNF '' SAT) n ∈ C n) ∧
    (¬ (NP encBits ⊆ PPolyOn encBits) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        IsNatural PPoly C ∧ IsUsefulInfinitelyOften (OneSidedPPoly (encCNF '' SAT)) C ∧
        ∀ n, Language.slice (encCNF '' SAT) n ∈ C n) ∧
    (CircuitSAT ∉ PPolyOn (encCircuit 1) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        IsNatural AC0 C ∧ IsUsefulInfinitelyOften (OneSidedPPoly (encCNF '' SAT)) C ∧
        ∀ n, Language.slice (encCNF '' SAT) n ∈ C n) := by
  refine ⟨NP_not_subset_PPoly_iff_exists_isNatural_SAT,
    NP_not_subset_PPoly_iff_exists_isNatural_PPoly_SAT, ?_⟩
  rw [← NP_not_subset_PPoly_iff_exists_isNatural_SAT, NP_subset_PPolyOn_iff_SAT]
  exact not_congr ⟨SAT.polyTimeReducible_CircuitSAT.mem_PPolyOn, fun hSAT =>
    (NP_subset_PPolyOn_iff_SAT.2 hSAT |>
      fun hNP => SigmaP_subset_PPolyOn_of_NP_subset_PPoly hNP 1 (SigmaP_one ▸ CircuitSAT.mem_NP))⟩

/-- Almost-everywhere one-sided natural-proof equivalence signature check. -/
example (A : Language Bool) :
    (∀ s : ℕ → ℕ, PolynomiallyBounded s →
      ∀ᶠ n in atTop, s n < complexity interpretation (single (A.slice n))) ↔
    ∃ C : ∀ n, Set (BooleanFunction n),
      IsNatural AC0 C ∧ IsUseful (OneSidedPPoly A) C ∧ ∀ n, A.slice n ∈ C n :=
  forall_eventually_lt_complexity_iff_exists_isNatural_oneSidedPPoly

end CslibFrontierTests.Computability.Circuit.Boolean.NaturalProof.SelfReducible
