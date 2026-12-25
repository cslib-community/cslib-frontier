/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT.Paddable
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Conjecture
public import CslibFrontier.Computability.Complexity.Reduction.Mitoticity
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.CookLevin.Completeness

/-!
# Splitting NP-complete sets via mitoticity and paddability

Combines the equivalence between polynomial-time many-one autoreducibility and mitoticity
(`CslibFrontier.Computability.Complexity.Reduction.Mitoticity`,
[Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008], Theorem 3.1) with paddability and
`NP`-completeness.

Every `Paddable` set is `PolyTimeManyOneAutoreducible` and (when not universal)
`PolyTimeManyOneMitotic`. Unconditionally—even if `P = NP`—every `NPHard` set and its complement
are nonempty (`NPHard.nonempty`, `NPHard.compl_nonempty`, obtained by reducing `Set.univ` and `∅` on
`Unit` via `NPHard.reduce`). Hence every `PolyTimeManyOneMitotic`, `PolyTimeManyOneAutoreducible`,
or `Paddable` `NP`-complete set (including `SAT` and `ThreeSAT` unconditionally, and all
`NP`-complete bit-string sets under `BermanHartmanisConjecture`) splits via a `P`-separator into
two disjoint `NP`-complete sets.

In [Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008], Corollary 3.8 derives
mitoticity for nontrivial `NP`-complete sets from Theorem 3.1 and the earlier theorem of Glaßer,
Ogihara, Pavan, Selman, and Zhang that every nontrivial `NP`-complete set is many-one
autoreducible, and Corollary 3.9 characterizes nontrivial `NP`-complete sets as unions of two
disjoint `P`-separable `NP`-complete sets. Here nontriviality means at least two members and at
least two nonmembers (under `P = NP` a singleton can be `NP`-complete and cannot split; under
`P ≠ NP`, `NPComplete.nontrivial_of_P_ne_NP` discharges both bounds). Since that earlier general
`NP`-completeness-to-autoreducibility theorem is not yet formalized, the splitting theorems here
serve as derived corollaries and steps toward Corollaries 3.8–3.9.

## Main results

* `Cslib.Complexity.Paddable.polyTimeManyOneAutoreducible`,
  `Cslib.Complexity.Paddable.polyTimeManyOneMitotic`: paddable sets are `m`-autoreducible and
  (when `Aᶜ.Nonempty`) `m`-mitotic.
* `Cslib.Complexity.NPHard.nonempty`, `Cslib.Complexity.NPHard.compl_nonempty`: every `NP`-hard
  set has nonempty domain and nonempty complement unconditionally.
* `Cslib.Complexity.NPComplete.nontrivial_of_P_ne_NP`: nontriviality (`≥ 2` members and `≥ 2`
  nonmembers) of `NP`-complete sets under `P ≠ NP`.
* `Cslib.Complexity.NPComplete.exists_split_of_polyTimeManyOneMitotic`,
  `Cslib.Complexity.NPComplete.exists_split_of_polyTimeManyOneAutoreducible`,
  `Cslib.Complexity.NPComplete.exists_split_of_paddable`,
  `Cslib.Complexity.SAT_exists_split_NPComplete`,
  `Cslib.Complexity.ThreeSAT_exists_split_NPComplete`,
  `Cslib.Complexity.BermanHartmanisConjecture.NPComplete_exists_split`: `P`-separable splitting
  of `NP`-complete sets into two disjoint `NP`-complete sets (derived steps toward Corollaries
  3.8–3.9).

## References

* [K. Ambos-Spies, *P-mitotic sets*][AmbosSpies1984]
* [L. Berman, J. Hartmanis, *On isomorphisms and density of NP and other complete
  sets*][BermanHartmanis1975]
* [C. Gla{\ss}er, A. Pavan, A. L. Selman, L. Zhang, *Splitting NP-complete
  sets*][GlasserPavanSelmanZhang2008]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {encA : α ↪ List Bool} {A : Set α}

/-! ### Paddable sets are many-one autoreducible and mitotic -/

/-- **Every paddable set is polynomial-time many-one autoreducible**: among `pad a [false]` and
`pad a [true]`, recoverability via `unpad` ensures the two images are distinct, so at least one
differs from `a`. -/
theorem Paddable.polyTimeManyOneAutoreducible (h : Paddable encA A) :
    PolyTimeManyOneAutoreducible encA A := by
  obtain ⟨pad, unpad, hpad, -, hdec, hmem⟩ := h
  let f₀ : α → α := fun a => pad a [false]
  let f₁ : α → α := fun a => pad a [true]
  have hf₀ : ComputableInPolyTime f₀ encA encA := hpad.comp (.prod .id' (.const [false]))
  have hf₁ : ComputableInPolyTime f₁ encA encA := hpad.comp (.prod .id' (.const [true]))
  have henc : ComputableInPolyTime (fun a : α => encA a) encA encBits := .of_eq fun _ => rfl
  let f : α → α := fun a => if encA (f₀ a) = encA a then f₁ a else f₀ a
  have hf : ComputableInPolyTime f encA encA := by
    unfold f
    fun_prop
  refine ⟨f, ⟨hf, fun a => ?_⟩, fun a => ?_⟩
  · dsimp only [f]
    split_ifs with heq
    · intro h1
      have h0 : f₀ a = a := encA.injective heq
      have hcontra := congrArg unpad (h0.trans h1.symm)
      rw [hdec, hdec] at hcontra
      exact absurd hcontra (by decide)
    · exact fun h0 => heq (congrArg encA h0)
  · dsimp only [f]
    split_ifs
    · exact (hmem a [true]).symm
    · exact (hmem a [false]).symm

/-- **Every paddable set with nonempty complement is polynomial-time many-one mitotic**
([Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008]). -/
theorem Paddable.polyTimeManyOneMitotic (h : Paddable encA A) (hCompl : Aᶜ.Nonempty) :
    PolyTimeManyOneMitotic encA A :=
  h.polyTimeManyOneAutoreducible.polyTimeManyOneMitotic hCompl

/-! ### Nonemptiness and nontriviality of `NP`-complete sets -/

/-- Every `NP`-hard set is nonempty, obtained by reducing `(Set.univ : Set Unit) ∈ NP encUnit` via
`NPHard.reduce` and evaluating at `()`. This holds unconditionally, including when `P = NP`. -/
theorem NPHard.nonempty {α : Type*} {encA : α ↪ List Bool} {A : Set α}
    (hA : NPHard encA A) : A.Nonempty := by
  obtain ⟨f, -, hf⟩ := hA.reduce (encA := encUnit) univ_mem_NP
  exact ⟨f (), (hf ()).mp trivial⟩

/-- Every `NP`-hard set has a nonempty complement, obtained by reducing `(∅ : Set Unit)` from
`NP encUnit` via `NPHard.reduce` and evaluating at `()`. This holds unconditionally, including when
`P = NP`. -/
theorem NPHard.compl_nonempty {α : Type*} {encA : α ↪ List Bool} {A : Set α}
    (hA : NPHard encA A) : Aᶜ.Nonempty := by
  obtain ⟨f, -, hf⟩ := hA.reduce (encA := encUnit) empty_mem_NP
  exact ⟨f (), fun h => (hf ()).mpr h⟩

/-- Under `P ≠ NP`, an `NP`-complete set is neither empty, universal, a singleton, nor a
co-singleton, so both it and its complement have at least two elements. -/
theorem NPComplete.nontrivial_of_P_ne_NP (hA : NPComplete encA A) (hPNP : P encA ≠ NP encA) :
    A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ a ∈ A, ∃ y ∈ A, y ≠ a) ∧ (∀ a ∉ A, ∃ n ∉ A, n ≠ a) := by
  have hnotP : A ∉ P encA := fun hP => hPNP (hA.P_eq_NP_of_mem_P hP encA)
  refine ⟨hA.2.nonempty, hA.2.compl_nonempty, fun a ha => ?_, fun a ha => ?_⟩
  · by_contra hno
    push Not at hno
    have hEq : A = {a} := Set.ext fun x => ⟨fun hx => hno x hx, fun hx => hx ▸ ha⟩
    exact hnotP (hEq ▸ (Set.finite_singleton a).mem_P)
  · by_contra hno
    push Not at hno
    have hEq : A = {a}ᶜ := Set.ext fun x => ⟨fun hx hxa => ha (hxa ▸ hx), fun hx => by
      by_contra hnx
      exact hx (hno x hnx)⟩
    exact hnotP (hEq ▸ compl_mem_P (Set.finite_singleton a).mem_P)

/-! ### Splitting `NP`-complete sets -/

/-- **A polynomial-time many-one mitotic `NP`-complete set splits via a `P`-separator into two
disjoint `NP`-complete sets.** -/
theorem NPComplete.exists_split_of_polyTimeManyOneMitotic (hA : NPComplete encA A)
    (hmit : PolyTimeManyOneMitotic encA A) :
    ∃ S ∈ P encA, NPComplete encA (A ∩ S) ∧ NPComplete encA (A \ S) := by
  obtain ⟨S, hS, ⟨hA1, -⟩, ⟨hA2, -⟩⟩ := hmit
  refine ⟨S, hS,
    ⟨inter_mem_NP hA.1 (P_subset_NP hS), hA.2.trans hA1⟩,
    ⟨Set.sdiff_eq A S ▸ inter_mem_NP hA.1 (P_subset_NP (compl_mem_P hS)), hA.2.trans hA2⟩⟩

/-- **Every polynomial-time many-one autoreducible `NP`-complete set splits via a `P`-separator
into two disjoint `NP`-complete sets** (derived step toward Corollaries 3.8–3.9 of
[Glaßer, Pavan, Selman and Zhang][GlasserPavanSelmanZhang2008], using `NPHard.compl_nonempty`
unconditionally). -/
theorem NPComplete.exists_split_of_polyTimeManyOneAutoreducible (hA : NPComplete encA A)
    (hauto : PolyTimeManyOneAutoreducible encA A) :
    ∃ S ∈ P encA, NPComplete encA (A ∩ S) ∧ NPComplete encA (A \ S) :=
  hA.exists_split_of_polyTimeManyOneMitotic (hauto.polyTimeManyOneMitotic hA.2.compl_nonempty)

/-- **Every paddable `NP`-complete set splits via a `P`-separator into two disjoint `NP`-complete
sets** (derived from `Paddable.polyTimeManyOneMitotic` and `NPHard.compl_nonempty`). -/
theorem NPComplete.exists_split_of_paddable (hA : NPComplete encA A) (hpad : Paddable encA A) :
    ∃ S ∈ P encA, NPComplete encA (A ∩ S) ∧ NPComplete encA (A \ S) :=
  hA.exists_split_of_polyTimeManyOneMitotic (hpad.polyTimeManyOneMitotic hA.2.compl_nonempty)

/-- `SAT` is polynomial-time many-one autoreducible. -/
theorem SAT_polyTimeManyOneAutoreducible : PolyTimeManyOneAutoreducible encCNF SAT :=
  SAT_paddable.polyTimeManyOneAutoreducible

/-- `SAT` is polynomial-time many-one mitotic. -/
theorem SAT_polyTimeManyOneMitotic : PolyTimeManyOneMitotic encCNF SAT :=
  SAT_paddable.polyTimeManyOneMitotic CookLevin.SAT_npComplete.2.compl_nonempty

/-- **`SAT` splits unconditionally via a `P`-separator into two disjoint `NP`-complete sets.** -/
theorem SAT_exists_split_NPComplete :
    ∃ S ∈ P encCNF, NPComplete encCNF (SAT ∩ S) ∧ NPComplete encCNF (SAT \ S) :=
  CookLevin.SAT_npComplete.exists_split_of_polyTimeManyOneMitotic SAT_polyTimeManyOneMitotic

/-- `ThreeSAT` is polynomial-time many-one autoreducible. -/
theorem ThreeSAT_polyTimeManyOneAutoreducible : PolyTimeManyOneAutoreducible encCNF ThreeSAT :=
  ThreeSAT_paddable.polyTimeManyOneAutoreducible

/-- `ThreeSAT` is polynomial-time many-one mitotic. -/
theorem ThreeSAT_polyTimeManyOneMitotic : PolyTimeManyOneMitotic encCNF ThreeSAT :=
  ThreeSAT_paddable.polyTimeManyOneMitotic ThreeSAT_npComplete.2.compl_nonempty

/-- **`ThreeSAT` splits unconditionally via a `P`-separator into two disjoint `NP`-complete
sets.** -/
theorem ThreeSAT_exists_split_NPComplete :
    ∃ S ∈ P encCNF, NPComplete encCNF (ThreeSAT ∩ S) ∧ NPComplete encCNF (ThreeSAT \ S) :=
  ThreeSAT_npComplete.exists_split_of_polyTimeManyOneMitotic ThreeSAT_polyTimeManyOneMitotic

/-- Under the Berman–Hartmanis conjecture, every `NP`-complete bit-string set is polynomial-time
many-one autoreducible, mitotic, and splits via a `P`-separator into two disjoint `NP`-complete
sets. -/
theorem BermanHartmanisConjecture.NPComplete_exists_split (hBH : BermanHartmanisConjecture)
    {L : Set (List Bool)} (hL : NPComplete encBits L) :
    PolyTimeManyOneAutoreducible encBits L ∧ PolyTimeManyOneMitotic encBits L ∧
      ∃ S ∈ P encBits, NPComplete encBits (L ∩ S) ∧ NPComplete encBits (L \ S) := by
  have hpad : Paddable encBits L := (bermanHartmanisConjecture_iff_paddable.mp hBH) L hL
  have hauto := hpad.polyTimeManyOneAutoreducible
  have hmit := hauto.polyTimeManyOneMitotic hL.2.compl_nonempty
  exact ⟨hauto, hmit, hL.exists_split_of_polyTimeManyOneMitotic hmit⟩

end Cslib.Complexity
