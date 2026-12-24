/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Symmetric
public import CslibFrontier.Computability.USTCON.Space
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Symmetric

/-!
# Undirected connectivity, symmetric logarithmic space, and `SL = L`

**Reingold's theorem** [Reingold, Theorem 4.1][Reingold2008]
[Arora and Barak, Section 21.4][AroraBarak09]: undirected `s`–`t` connectivity, on simple graphs
given by their adjacency matrices (`Cslib.Complexity.encUSTCON`), is in `L`
(`Cslib.Complexity.USTCON_mem_L`).

The decider (`Cslib.USTCON.computableInLogSpace_decide`) walks in Reingold's graph of the input
along all label sequences of length `O(log n)` and evaluates its rotation map in place with a
constant number of labels per level, certified in `O(log m)` space on encodings of length `m`. As
for every problem in `L enc`, the decider is only required to be correct on the encodings of
instances; recognising which bit strings are encodings is not part of the statement.

Symmetric logarithmic space (`Cslib.Complexity.SL`) is defined directly by Lewis and
Papadimitriou's symmetric multi-tape Turing machine model (`Turing.MultiTapeSTM`)
[LewisPapadimitriou1982]: languages recognized by a finite-state binary symmetric multi-tape
Turing machine within `O(log n)` work-tape space. Combining the Lewis–Papadimitriou logspace
reduction of any symmetric logspace machine's configuration graph to `USTCON`
(`Cslib.Complexity.MultiTapeSTM.logSpaceReducible_USTCON`), the symmetrization of the reversible
Lange–McKenzie–Tapp simulation for deterministic logspace machines
(`Cslib.Complexity.exists_multiTapeSTM_of_mem_L`), and Reingold's theorem (`USTCON_mem_L`) yields:
* `USTCON` is logspace-complete for `SL` (`Cslib.Complexity.USTCON_logSpaceComplete_SL`),
* `SL` coincides with logspace many-one reducibility to `USTCON` (`Cslib.Complexity.mem_SL_iff`),
* **Reingold's corollary** `SL = L` (`Cslib.Complexity.SL_eq_L`)
  [Reingold, Theorem 4.2][Reingold2008].

Completeness of `USTCON` for `L` (`Cslib.Complexity.USTCON_logSpaceComplete_L`) says nothing beyond
`USTCON_mem_L`: under logspace many-one reductions, every problem in `L` with a member and a
non-member is complete for `L`, because the reduction can decide its input. A meaningful notion
of completeness for `L` needs weaker reductions, such as first-order reductions; this file does
not state one.

## Main definitions

* `Cslib.Complexity.SL`: symmetric logarithmic space, defined via finite-state binary symmetric
  multi-tape Turing machines (`Turing.MultiTapeSTM`) running in `O(log n)` space.

## Main results

* `Cslib.Complexity.USTCON_mem_L`: undirected connectivity is in `L`.
* `Cslib.Complexity.USTCON_logSpaceHard_SL`, `Cslib.Complexity.USTCON_logSpaceComplete_SL`:
  `USTCON` is logspace-complete for `SL` [LewisPapadimitriou1982].
* `Cslib.Complexity.USTCON_mem_SL`, `Cslib.Complexity.LogSpaceReducible.mem_SL`,
  `Cslib.Complexity.mem_SL_iff`: `USTCON ∈ SL`, closure of `SL` under logspace many-one reductions,
  and equivalence between `SL` and logspace many-one reducibility to `USTCON`.
* `Cslib.Complexity.USTCON_logSpaceHard_L`, `Cslib.Complexity.USTCON_logSpaceComplete_L`:
  `USTCON` is logspace-complete for `L`, immediately from `USTCON_mem_L`, as is every problem in
  `L` with a member and a non-member.
* `Cslib.Complexity.SL_subset_L`, `Cslib.Complexity.L_subset_SL`, `Cslib.Complexity.SL_eq_L`:
  symmetric logarithmic space coincides with deterministic logarithmic space (`SL = L`).
* `Cslib.Complexity.compl_mem_SL`: `SL` is closed under complement.

## References

* [O. Reingold, *Undirected connectivity in log-space*][Reingold2008]
* [H. R. Lewis, C. H. Papadimitriou, *Symmetric space-bounded computation*][LewisPapadimitriou1982]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- **Reingold's theorem**: undirected `s`–`t` connectivity is in deterministic logarithmic
space. -/
theorem USTCON_mem_L : USTCON ∈ L encUSTCON :=
  ⟨_, USTCON.computableInLogSpace_decide, fun _ ↦ by simp⟩

/-- **Symmetric logarithmic space** `SL`: languages recognized by a finite-state binary symmetric
multi-tape Turing machine (`Turing.MultiTapeSTM`) in `O(log n)` work-tape space
[LewisPapadimitriou1982]. -/
def SL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (stm : MultiTapeSTM k Bool State) (c : ℕ),
    stm.RecognizesInSpace enc A fun a => c * (Nat.log2 (enc a).length + 1)}

/-- **Lewis–Papadimitriou (1982)**: `USTCON` is logspace-hard for `SL`, via the logspace reduction
of a symmetric machine's bounded-space configuration graph to undirected reachability. -/
theorem USTCON_logSpaceHard_SL : LogSpaceHard SL encUSTCON USTCON := by
  rintro α enc A ⟨k, State, _, stm, c, hrec⟩
  exact MultiTapeSTM.logSpaceReducible_USTCON stm hrec

/-- **Symmetric logarithmic space is contained in deterministic logarithmic space**: every
symmetric logspace machine reduces in logarithmic space to `USTCON` (`USTCON_logSpaceHard_SL`),
which lies in `L` by Reingold's theorem (`USTCON_mem_L`) [Reingold, Theorem 4.2][Reingold2008]. -/
theorem SL_subset_L : SL enc ⊆ L enc :=
  USTCON_logSpaceHard_SL.subset_L USTCON_mem_L enc

/-- **Deterministic logarithmic space is contained in symmetric logarithmic space**: every
language in `L` is recognized by the symmetrized reversible Lange–McKenzie–Tapp simulation in
logarithmic space. -/
theorem L_subset_SL : L enc ⊆ SL enc :=
  fun _ hA ↦ exists_multiTapeSTM_of_mem_L hA

/-- **Reingold's corollary (`SL = L`)** [Reingold, Theorem 4.2][Reingold2008]: symmetric
logarithmic space coincides with deterministic logarithmic space. -/
theorem SL_eq_L : SL enc = L enc :=
  Set.Subset.antisymm SL_subset_L L_subset_SL

/-- Undirected `s`–`t` connectivity belongs to `SL`. -/
theorem USTCON_mem_SL : USTCON ∈ SL encUSTCON :=
  L_subset_SL USTCON_mem_L

/-- **`SL` is closed under logspace many-one reductions.** -/
theorem LogSpaceReducible.mem_SL (hAB : LogSpaceReducible enc encB A B) (hB : B ∈ SL encB) :
    A ∈ SL enc := by
  rw [SL_eq_L] at hB ⊢
  exact hAB.mem_L hB

/-- Membership in `SL` is equivalent to logspace many-one reducibility to `USTCON`
[LewisPapadimitriou1982]. -/
@[simp]
theorem mem_SL_iff : A ∈ SL enc ↔ LogSpaceReducible enc encUSTCON A USTCON :=
  ⟨USTCON_logSpaceHard_SL enc A, fun h ↦ h.mem_SL USTCON_mem_SL⟩

/-- **Lewis–Papadimitriou (1982)**: `USTCON` is logspace-complete for `SL`
[LewisPapadimitriou1982]. -/
theorem USTCON_logSpaceComplete_SL : LogSpaceComplete SL encUSTCON USTCON :=
  ⟨USTCON_mem_SL, USTCON_logSpaceHard_SL⟩

/-- `USTCON` is logspace-hard for `L`: compose a logspace decider with the finite map
`USTCONInstance.ofBool`. The same argument makes every problem with a member and a non-member
logspace-hard for `L`. -/
theorem USTCON_logSpaceHard_L : LogSpaceHard L encUSTCON USTCON := by
  rintro α enc A ⟨f, hf, hA⟩
  refine ⟨USTCONInstance.ofBool ∘ f,
    (ComputableInLogSpace.of_finite (encIn := encBool) USTCONInstance.ofBool).comp hf,
    fun a ↦ (hA a).trans USTCONInstance.ofBool_mem_USTCON.symm⟩

/-- `USTCON` is logspace-complete for `L`. The content is membership (`USTCON_mem_L`)
[Reingold, Theorem 4.1][Reingold2008]. Hardness under logspace many-one reductions holds for every
problem in `L` with a member and a non-member (`USTCON_logSpaceHard_L`). -/
theorem USTCON_logSpaceComplete_L : LogSpaceComplete L encUSTCON USTCON :=
  ⟨USTCON_mem_L, USTCON_logSpaceHard_L⟩

/-- **`SL` is closed under complement**, as a consequence of `SL = L` and `compl_mem_L`. -/
theorem compl_mem_SL (h : A ∈ SL enc) : Aᶜ ∈ SL enc := by
  rw [SL_eq_L] at h ⊢
  exact compl_mem_L h

end Cslib.Complexity
