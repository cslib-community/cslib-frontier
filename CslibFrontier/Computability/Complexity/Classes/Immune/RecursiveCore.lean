/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Immune.PolyTimeCore
public import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
import CslibFrontier.Computability.Complexity.Classes.P.Closure -- shake: keep
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.CourseOfValues -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat -- shake: keep
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Set.Finite.List

/-!
# Recursive polynomial complexity cores and shared delayed diagonalization

[Lynch, Lemma 1][Lynch1975] shows that a recursive set outside `P` has an infinite *recursive*
polynomial complexity core. This module proves it for problems on bit strings, with a core that is
also *proper*, that is, inside the set: a decidable problem `A` outside `P` has an infinite
decidable subset `X` on which every machine deciding `A` runs in superpolynomial time almost
everywhere (`Cslib.Complexity.exists_infinite_isDecidable_isPolyTimeCore`). Lynch's core need not
lie inside the set. The proper and recursive form is a strengthening proved here, by a standard
delayed diagonalization; we did not verify a primary source stating it in this form. The
class-generic core theorem (`Cslib.Complexity.exists_infinite_isComplexityCore_P_subset`) gives a
proper core that is not claimed to be decidable.

The statement is restricted to bit strings (`encBits`). The construction runs a decider of `A` on
every bit string and enumerates every bit string as a candidate. Under a general encoding `enc`, a
decider of `A` only answers on the range of `enc`, so the construction would need at least that the
range of `enc` be decidable on all bit strings, which a general encoding does not provide.

To eliminate duplication with polynomial-space complexity cores (`Immune.PolySpaceCore`), the
class-generic delayed-diagonalization engine is factored into `Cslib.Complexity.DelayedDiagonal`
(taking `req : ℕ → Set (List Bool)`, `memReq : ℕ → ℕ → List Bool → Bool` with `memReq_iff`, and
closure hypotheses on `C`), and instantiated below for `P`/`E` (`Cslib.Complexity.RecursiveCore`).

## The construction

Fix the description `d` of a decider of `A`, whose clocked runs
(`Turing.MultiTapeTM.Universal.runBool`) are sound and eventually complete
(`Turing.MultiTapeTM.IsComputable.exists_runBool`).

* **Requirements.** Requirement `e` (`Cslib.Complexity.RecursiveCore.requirement`) is the problem
  of the words `w` that the machine with index `e` (`Cslib.Complexity.Ladner.runIndexed`) accepts
  within `(2 |w| + 2) ^ e` steps (`Cslib.Complexity.Ladner.clock`). Every requirement is in `P`,
  and every problem in `P` is a requirement: the clock of a large enough index exceeds the time
  bound of its decider (`Cslib.Complexity.RecursiveCore.exists_requirement_eq`).
* **Stages.** Stage `n` decides whether the `n`-th word (`Cslib.Complexity.Ladner.word`) is
  selected. Everything at stage `n` is clocked by `n`. The decider of `A` is run for `n` steps,
  and membership in requirement `e` is known at stage `n` only when the clock of `e` is at most
  `n` (`Cslib.Complexity.RecursiveCore.memReq`). The *count* at stage `n` is the number of earlier
  selected words that the decider has accepted within `n` steps. Requirement `e` is *refuted* at
  stage `n` when an earlier word is known to be in requirement `e` and rejected by the decider
  within `n` steps (`Cslib.Complexity.RecursiveCore.refuted`). The `n`-th word is selected when
  every requirement below the count is refuted or is not known to contain the word
  (`Cslib.Complexity.RecursiveCore.selects_eq_true_iff`). The core is `A ∩ selected d`
  (`Cslib.Complexity.RecursiveCore.core`).

Stage `n` runs at most `n` machines on words with indices below `n` for at most `n` steps, so the
table of the first `n` stages is polynomial-time in `n` in unary, and `selected d` is in `E`
(`Cslib.Complexity.RecursiveCore.selected_mem_E`, through
`Cslib.Complexity.Ladner.setOf_index_mem_E_of_computableInPolyTime`). The core is therefore
decidable.

**The core is a core** (`Cslib.Complexity.RecursiveCore.isComplexityCore_core`). Let `B ∈ P` lie
inside `A`, and let `B` be requirement `e`. Every refutation is sound, so `e` is never refuted. If
the core is infinite, then from some stage on the count exceeds `e`, and from some length on the
clock of `e` on the `n`-th word is at most `n`. Past both, the core avoids `B`.

**The core is infinite** (`Cslib.Complexity.RecursiveCore.infinite_core`). If it were finite, the
count would stay below its size `K`. Every requirement below `K` that is not inside `A` is
eventually refuted, since the decider of `A` eventually rejects a witness. From then on, every
word of `A` outside the core lies in one of the requirements below `K` inside `A`. So `A` is a
finite union of problems in `P` and a finite set, and `A` would be in `P`.

## Main definitions

* `Cslib.Complexity.DelayedDiagonal.selected`, `Cslib.Complexity.DelayedDiagonal.core`:
  parameterized delayed-diagonalization selector and core shared with `Immune.PolySpaceCore`.
* `Cslib.Complexity.RecursiveCore.requirement`: the problems in `P`, by clocked machine index.
* `Cslib.Complexity.RecursiveCore.selected`, `Cslib.Complexity.RecursiveCore.core`: the words
  selected by the stages, and the core.

## Main results

* `Cslib.Complexity.DelayedDiagonal.computableInPolySpace_selects`,
  `Cslib.Complexity.DelayedDiagonal.isComplexityCore_core`,
  `Cslib.Complexity.DelayedDiagonal.infinite_core`: parameterized delayed-diagonalization
  polynomial-space stage certificate and class-generic core correctness theorems.
* `Cslib.Complexity.RecursiveCore.exists_requirement_eq`: every problem in `P` is a requirement.
* `Cslib.Complexity.RecursiveCore.selected_mem_E`: the selected words form a problem in `E`.
* `Cslib.Complexity.RecursiveCore.isComplexityCore_core`,
  `Cslib.Complexity.RecursiveCore.infinite_core`: the core is a complexity core for `P`, and it is
  infinite when the problem is outside `P`.
* `Cslib.Complexity.exists_infinite_isDecidable_isPolyTimeCore`: Lynch's Lemma 1 with a proper
  core, for problems on bit strings.
* `Cslib.Complexity.notMem_P_iff_exists_infinite_isDecidable_isPolyTimeCore`: a decidable problem
  is outside `P` exactly when it has an infinite decidable polynomial complexity core inside it.

## References

* [N. Lynch, *On reducibility to complex or sparse sets*][Lynch1975]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Ladner
open Cslib.ForMathlib.List (courseOfValues courseOfValues_succ courseOfValues_eq
  length_courseOfValues)

namespace RecursiveCore

/-- The decider described by `d` halts on the `m`-th word within `n` steps with answer `b`. -/
def decAt (d : Desc) (n m : ℕ) (b : Bool) : Bool :=
  decide (runBool d (word m) n = some b)

/-- The count at stage `T.length`, from the table `T` of the earlier stages: the number of earlier
selected words that the decider accepts within `T.length` steps. -/
def coreCount (d : Desc) (T : List Bool) : ℕ :=
  (List.range T.length).countP fun m => T.getD m false && decAt d T.length m true

private theorem computableInPolyTime_decAt (d : Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ × Bool => decAt d p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBool)) encBool := by
  fun_prop [decAt]

private theorem computableInPolyTime_coreCount (d : Desc) :
    ComputableInPolyTime (coreCount d) encBits encUnary := by
  have h := computableInPolyTime_decAt d
  fun_prop [coreCount]

private theorem decAt_eq_true_iff {d : Desc} {n m : ℕ} {b : Bool} :
    decAt d n m b = true ↔ runBool d (word m) n = some b :=
  decide_eq_true_iff

private theorem runBool_sound_of_complete {d : Desc} {A : Set (List Bool)}
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {w : List Bool} {t : ℕ} {b : Bool} (h : runBool d w t = some b) :
    b = indicator A w := by
  obtain ⟨T, hT⟩ := hc w
  exact Option.some.inj ((runBool_mono (le_max_left t T) h).symm.trans
    (hT (max t T) (le_max_right t T)))

private theorem decAt_sound {d : Desc} {A : Set (List Bool)}
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) {n m : ℕ}
    {b : Bool} (h : decAt d n m b = true) : b = indicator A (word m) :=
  runBool_sound_of_complete hc (decAt_eq_true_iff.mp h)

private theorem decAt_complete {d : Desc} {A : Set (List Bool)}
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) (m : ℕ) :
    ∃ T, ∀ n ≥ T, decAt d n m (indicator A (word m)) = true :=
  let ⟨T, hT⟩ := hc (word m)
  ⟨T, fun n hn => decAt_eq_true_iff.mpr (hT n hn)⟩

end RecursiveCore

/-! ### Generic delayed diagonalization -/

namespace DelayedDiagonal

section Stages

variable (memReq : ℕ → ℕ → List Bool → Bool) (d : Desc)

private def refuted (e n : ℕ) : Bool :=
  (List.range n).any fun m => memReq e n (word m) && RecursiveCore.decAt d n m false

private def stageBit (T : List Bool) : Bool :=
  (List.range (RecursiveCore.coreCount d T)).all fun e =>
    refuted memReq d e T.length || !memReq e T.length (word T.length)

private def table (n : ℕ) : List Bool := courseOfValues (stageBit memReq d) n

/-- Stage `n` selects the `n`-th word. -/
def selects (n : ℕ) : Bool := stageBit memReq d (table memReq d n)

/-- The words selected by their stage. -/
def selected : Set (List Bool) := {w | selects memReq d (index w) = true}

/-- **The core**: the selected words of `A`. -/
def core (A : Set (List Bool)) : Set (List Bool) := A ∩ selected memReq d

theorem selected_eq : selected memReq d = {w | selects memReq d (index w) = true} := by
  rw [selected]

theorem core_eq (A : Set (List Bool)) : core memReq d A = A ∩ selected memReq d := by
  rw [core]

theorem core_subset (A : Set (List Bool)) : core memReq d A ⊆ A := Set.inter_subset_left

private theorem table_succ (n : ℕ) :
    table memReq d (n + 1) = table memReq d n ++ [selects memReq d n] := by
  rw [table, courseOfValues_succ]; rfl

private theorem table_eq (n : ℕ) : table memReq d n = (List.range n).map (selects memReq d) :=
  courseOfValues_eq (stageBit memReq d) n

private theorem length_table (n : ℕ) : (table memReq d n).length = n :=
  length_courseOfValues (stageBit memReq d) n

end Stages

section Computability

private theorem computableInPolyTime_refuted {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolyTime (fun p : ℕ × ℕ => refuted memReq d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have h₁ := RecursiveCore.computableInPolyTime_decAt d
  fun_prop [refuted]

private theorem computableInPolyTime_stageBit {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolyTime (stageBit memReq d) encBits encBool := by
  have h₁ := RecursiveCore.computableInPolyTime_coreCount d
  have h₂ := computableInPolyTime_refuted hmem d
  fun_prop [stageBit]

private theorem computableInPolyTime_table {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolyTime (table memReq d) encUnary encBits :=
  .bitsCourseOfValues (computableInPolyTime_stageBit hmem d)

private theorem computableInPolyTime_selects {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolyTime (selects memReq d) encUnary encBool := by
  have h₁ := computableInPolyTime_stageBit hmem d
  have h₂ := computableInPolyTime_table hmem d
  fun_prop [selects]

private theorem computableInPolySpace_refuted {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolySpace (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolySpace (fun p : ℕ × ℕ => refuted memReq d p.1 p.2)
      (encProd encUnary encUnary) encBool := by
  have h1 : ComputableInPolySpace
      (fun q : (ℕ × ℕ) × ℕ => memReq q.1.1 q.1.2 (word q.2))
      (encProd (encProd encUnary encUnary) encUnary) encBool :=
    hmem.comp (.of_polyTime
      (f := fun q : (ℕ × ℕ) × ℕ => (q.1.1, q.1.2, word q.2)) (by fun_prop))
  have hdec := RecursiveCore.computableInPolyTime_decAt d
  have h2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => RecursiveCore.decAt d q.1.2 q.2 false)
      (encProd (encProd encUnary encUnary) encUnary) encBool := by
    fun_prop
  have hand : ComputableInPolyTime (fun b : Bool × Bool => b.1 && b.2)
      (encProd encBool encBool) encBool := by fun_prop
  exact ComputableInPolySpace.anyRange (by fun_prop)
    ((ComputableInPolySpace.of_polyTime hand).comp
      (h1.prod (ComputableInPolySpace.of_polyTime h2)))

private theorem computableInPolySpace_stageBit {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolySpace (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolySpace (stageBit memReq d) encBits encBool := by
  have hpair : ComputableInPolyTime (fun q : List Bool × ℕ => (q.2, q.1.length))
      (encProd encBits encUnary) (encProd encUnary encUnary) := by polytime
  have h1 : ComputableInPolySpace (fun q : List Bool × ℕ => refuted memReq d q.2 q.1.length)
      (encProd encBits encUnary) encBool :=
    (computableInPolySpace_refuted hmem d).comp (ComputableInPolySpace.of_polyTime hpair)
  have h2 : ComputableInPolySpace
      (fun q : List Bool × ℕ => memReq q.2 q.1.length (word q.1.length))
      (encProd encBits encUnary) encBool :=
    hmem.comp (.of_polyTime
      (f := fun q : List Bool × ℕ => (q.2, q.1.length, word q.1.length)) (by polytime))
  have hcomb : ComputableInPolyTime (fun b : Bool × Bool => b.1 || !b.2)
      (encProd encBool encBool) encBool := by polytime
  exact ComputableInPolySpace.allRange (RecursiveCore.computableInPolyTime_coreCount d)
    ((ComputableInPolySpace.of_polyTime hcomb).comp (h1.prod h2))

/-- **The stage decisions are polynomial-space** in the stage, in unary, when `memReq` is
polynomial-space. -/
theorem computableInPolySpace_selects {memReq : ℕ → ℕ → List Bool → Bool}
    (hmem : ComputableInPolySpace (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool)
    (d : Desc) :
    ComputableInPolySpace (selects memReq d) encUnary encBool :=
  (computableInPolySpace_stageBit hmem d).comp
    (.bitsCourseOfValues (computableInPolySpace_stageBit hmem d))

end Computability

section Correctness

variable {memReq : ℕ → ℕ → List Bool → Bool} {d : Desc} {A : Set (List Bool)}

private theorem coreCount_table (memReq : ℕ → ℕ → List Bool → Bool) (d : Desc) (n : ℕ) :
    RecursiveCore.coreCount d (table memReq d n) =
      ((List.range n).filter fun m =>
        selects memReq d m && RecursiveCore.decAt d n m true).length := by
  rw [RecursiveCore.coreCount, length_table, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun m hm => ?_
  rw [table_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (List.mem_range.mp hm)]
  rfl

private theorem selects_eq_true_iff {n : ℕ} : selects memReq d n = true ↔
    ∀ e < RecursiveCore.coreCount d (table memReq d n),
      refuted memReq d e n = true ∨ memReq e n (word n) = false := by
  rw [selects, stageBit, List.all_eq_true, length_table]
  simp only [List.mem_range, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]

private theorem not_subset_of_refuted {req : ℕ → Set (List Bool)}
    (hmem : ∀ {e n w}, memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ req e)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {e n : ℕ} (h : refuted memReq d e n = true) : ¬ req e ⊆ A := by
  intro hsub
  obtain ⟨m, -, hm⟩ := List.any_eq_true.mp h
  obtain ⟨hm₁, hm₂⟩ := Bool.and_eq_true_iff.mp hm
  exact indicator_eq_false_iff.mp (RecursiveCore.decAt_sound hc hm₂).symm
    (hsub (hmem.mp hm₁).2)

private theorem exists_refuted {req : ℕ → Set (List Bool)}
    (hmem : ∀ {e n w}, memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ req e)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {e : ℕ} (h : ¬ req e ⊆ A) : ∃ N, ∀ n ≥ N, refuted memReq d e n = true := by
  obtain ⟨w, hwB, hwA⟩ := Set.not_subset.mp h
  obtain ⟨T, hT⟩ := RecursiveCore.decAt_complete hc (index w)
  refine ⟨T + index w + 1 + clock e w.length, fun n hn => List.any_eq_true.mpr
    ⟨index w, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [Bool.and_eq_true, word_index, hmem]
  refine ⟨⟨by omega, hwB⟩, ?_⟩
  simpa only [word_index, indicator_eq_false_iff.mpr hwA] using hT n (by omega)

private theorem coreCount_le
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    {S : Finset ℕ} (hS : ∀ m, word m ∈ core memReq d A → m ∈ S) (n : ℕ) :
    RecursiveCore.coreCount d (table memReq d n) ≤ S.card :=
  (coreCount_table memReq d n).symm ▸ (List.nodup_range.filter _).length_le_card_of_subset
    fun m hm => by
      obtain ⟨-, h1, h2⟩ := by simpa only [List.mem_filter, Bool.and_eq_true] using hm
      exact hS m ⟨indicator_eq_true_iff.mp (RecursiveCore.decAt_sound hc h2).symm,
        by simpa [selected] using h1⟩

private theorem exists_card_le_coreCount
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) (F : Finset ℕ)
    (hF : ∀ m ∈ F, word m ∈ core memReq d A) :
    ∃ N, ∀ n ≥ N, F.card ≤ RecursiveCore.coreCount d (table memReq d n) := by
  choose T hT using RecursiveCore.decAt_complete hc
  refine ⟨F.sup fun m => T m + m + 1, fun n hn => (coreCount_table memReq d n).symm ▸
    Finset.card_le_length_of_subset fun m hm => ?_⟩
  have hle := (Finset.le_sup (f := fun m => T m + m + 1) hm).trans hn
  obtain ⟨hA, hY⟩ := hF m hm
  rw [List.mem_filter, Bool.and_eq_true, List.mem_range]
  exact ⟨by omega, by simpa [selected] using hY,
    indicator_eq_true_iff.mpr hA ▸ hT m n (by omega)⟩

/-- **The delayed-diagonalization core is a complexity core of `A` for `C`**, whenever every
member of `C` is a requirement and `memReq` agrees with `req` once `clock` is below stage `n`. -/
theorem isComplexityCore_core {C : Set (Set (List Bool))} {req : ℕ → Set (List Bool)}
    (hmem : ∀ {e n w}, memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ req e)
    (hex : ∀ B ∈ C, ∃ e, req e = B)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) :
    IsComplexityCore C A (core memReq d A) := by
  rw [isComplexityCore_iff]
  rintro B hB (hBA | hBA)
  swap
  · exact Set.finite_empty.subset fun w ⟨hwB, hwA, _⟩ => hBA hwB hwA
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨e, rfl⟩ := hex B hB
  have hcore : {m | word m ∈ core memReq d A}.Infinite := fun hfin' =>
    (hinf.mono Set.inter_subset_right) ((hfin'.image word).subset fun w hw =>
      ⟨index w, by simpa using hw, word_index w⟩)
  obtain ⟨F, hFsub, hFcard⟩ := hcore.exists_subset_card_eq (e + 1)
  obtain ⟨N, hN⟩ := exists_card_le_coreCount hc F fun m hm => hFsub hm
  have hclock : PolynomiallyBounded (clock e) := by unfold clock; fun_prop
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hclock.eventually_lt_two_pow
  refine hinf (((List.finite_length_lt Bool L).union
    ((Set.finite_lt_nat N).image word)).subset fun w ⟨hwB, hwA, hwY⟩ => ?_)
  by_contra hw
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, not_or, not_lt, not_exists,
    not_and] at hw
  have hNi : N ≤ index w := not_lt.mp fun h => hw.2 (index w) h (word_index w)
  have he : e < RecursiveCore.coreCount d (table memReq d (index w)) := by
    have := hN (index w) hNi; omega
  rcases (selects_eq_true_iff.mp hwY) e he with href | hmem'
  · exact not_subset_of_refuted hmem hc href hBA
  · have hlt := hL w.length hw.1
    have hidx' := word_index w ▸ two_pow_length_word_le (index w)
    rw [word_index, Bool.eq_false_iff, Ne, hmem] at hmem'
    exact hmem' ⟨by omega, hwB⟩

/-- **The delayed-diagonalization core is infinite when `A ∉ C`**, whenever `C` contains all
requirements, all finite sets, and is closed under binary unions. -/
theorem infinite_core {C : Set (Set (List Bool))} {req : ℕ → Set (List Bool)}
    (hmem : ∀ {e n w}, memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ req e)
    (hreq : ∀ e, req e ∈ C)
    (hfin : ∀ F : Set (List Bool), F.Finite → F ∈ C)
    (hunion : ∀ B ∈ C, ∀ B' ∈ C, B ∪ B' ∈ C)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    (hA : A ∉ C) : (core memReq d A).Infinite := by
  classical
  intro hfinA
  set S := (hfinA.preimage word_injective.injOn).toFinset
  have hS : ∀ m, word m ∈ core memReq d A → m ∈ S := fun m hm => by simpa [S] using hm
  choose! R hR using fun e (h : ¬ req e ⊆ A) => exists_refuted hmem hc h
  let N := (Finset.range S.card).sup R
  let U := ((Finset.range S.card).filter fun e => req e ⊆ A).sup req
  have hUC : U ∈ C :=
    Finset.sup_mem C (hfin ∅ Set.finite_empty) (fun _ hx _ hy => hunion _ hx _ hy) _ _
      fun e _ => hreq e
  have hUA : U ⊆ A := Finset.sup_le fun e he => (Finset.mem_filter.mp he).2
  have hfin' : (A \ U).Finite :=
    (hfinA.union ((Set.finite_lt_nat N).image word)).subset fun w ⟨hwA, hwU⟩ => by
      by_contra hw
      simp only [core, Set.mem_union, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, not_or,
        not_and, not_exists] at hw
      have hNi : N ≤ index w := not_lt.mp fun h => hw.2 (index w) h (word_index w)
      obtain ⟨e, he, hnref, hmem'⟩ : ∃ e < RecursiveCore.coreCount d (table memReq d (index w)),
          ¬ refuted memReq d e (index w) = true ∧ memReq e (index w) w = true := by
        simpa [selected, selects_eq_true_iff, word_index] using hw.1 hwA
      have heS : e < S.card := he.trans_le (coreCount_le hc hS _)
      by_cases hsub : req e ⊆ A
      · exact hwU (Finset.le_sup (f := req)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr heS, hsub⟩) (hmem.mp hmem').2)
      · exact hnref (hR e hsub (index w)
          ((Finset.le_sup (f := R) (Finset.mem_range.mpr heS)).trans hNi))
  exact hA (Set.union_sdiff_cancel hUA ▸ hunion _ hUC _ (hfin _ hfin'))

end Correctness

end DelayedDiagonal

/-! ### `P` requirements and recursive complexity cores -/

namespace RecursiveCore

/-- **Requirement `e`**: the problem of the words `w` that the machine with index `e` accepts within
`clock e |w| = (2 |w| + 2) ^ e` steps. -/
def requirement (e : ℕ) : Set (List Bool) :=
  {w | runIndexed e w (clock e w.length) = ([eBit true], true)}

/-- Membership in requirement `e`, known at stage `n`: the clock of `e` on `w` is at most `n`, and
the machine accepts within the clock. The clock is computed capped at `n + 1`, so that this is
polynomial-time in `n` in unary. -/
def memReq (e n : ℕ) (w : List Bool) : Bool :=
  decide (capPow (2 * w.length + 2) e (n + 1) ≤ n) &&
    decide (runIndexed e w (capPow (2 * w.length + 2) e (n + 1)) = ([eBit true], true))

theorem memReq_iff {e n : ℕ} {w : List Bool} :
    memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ requirement e := by
  simp only [memReq, requirement, Set.mem_ofPred_eq, capPow, clock, Bool.and_eq_true]
  by_cases hc : (2 * w.length + 2) ^ e ≤ n
  · simp [Nat.min_eq_left (Nat.le_succ_of_le hc), hc]
  · simp [hc]

/-- **Every requirement is in `P`**: its clock is a polynomial. -/
theorem requirement_mem_P (e : ℕ) : requirement e ∈ P encBits := by
  refine ⟨fun w => decide (runIndexed e w (clock e w.length) = ([eBit true], true)), ?_,
    fun w => by simp [requirement]⟩
  fun_prop [clock]

/-- **Every problem in `P` is a requirement**, with arbitrarily large indices: machines of
arbitrarily large index decide it within their clock (`Ladner.exists_index_of_mem_P`). -/
theorem exists_requirement_eq {B : Set (List Bool)} (hB : B ∈ P encBits) (N : ℕ) :
    ∃ e, N ≤ e ∧ requirement e = B := by
  obtain ⟨f, hf, e, he, hrun⟩ := exists_index_of_mem_P hB N
  refine ⟨e, he, Set.ext fun w => ?_⟩
  simp [requirement, hrun w, ← hf w, eBit.injective.eq_iff]

section Stages

variable (d : Desc)

/-- Requirement `e` is refuted at stage `n`: an earlier word is known at stage `n` to be in
requirement `e`, and the decider rejects it within `n` steps. -/
def refuted (e n : ℕ) : Bool := DelayedDiagonal.refuted memReq d e n

/-- The decision of stage `T.length`, from the table `T` of the earlier stages: every requirement
below the count is refuted or is not known to contain the word. -/
def stageBit (T : List Bool) : Bool := DelayedDiagonal.stageBit memReq d T

/-- The table of the decisions of the first `n` stages. -/
def table (n : ℕ) : List Bool := DelayedDiagonal.table memReq d n

/-- Stage `n` selects the `n`-th word. -/
def selects (n : ℕ) : Bool := DelayedDiagonal.selects memReq d n

/-- The words selected by their stage. -/
def selected : Set (List Bool) := DelayedDiagonal.selected memReq d

/-- **The core**: the selected words of `A`. -/
def core (A : Set (List Bool)) : Set (List Bool) := DelayedDiagonal.core memReq d A

private theorem computableInPolyTime_memReq :
    ComputableInPolyTime (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool := by
  fun_prop [memReq]

theorem table_succ (n : ℕ) : table d (n + 1) = table d n ++ [selects d n] :=
  DelayedDiagonal.table_succ memReq d n

theorem table_eq (n : ℕ) : table d n = (List.range n).map (selects d) :=
  DelayedDiagonal.table_eq memReq d n

@[simp]
theorem length_table (n : ℕ) : (table d n).length = n :=
  DelayedDiagonal.length_table memReq d n

/-- **The stage tables are polynomial-time** in their length, in unary. -/
theorem computableInPolyTime_table : ComputableInPolyTime (table d) encUnary encBits :=
  DelayedDiagonal.computableInPolyTime_table computableInPolyTime_memReq d

/-- **The stage decisions are polynomial-time** in the stage, in unary. -/
theorem computableInPolyTime_selects : ComputableInPolyTime (selects d) encUnary encBool :=
  DelayedDiagonal.computableInPolyTime_selects computableInPolyTime_memReq d

/-- **The selected words form a problem in `E`**: the decision at each stage is polynomial-time in
the stage (`Cslib.Complexity.Ladner.setOf_index_mem_E_of_computableInPolyTime`). -/
theorem selected_mem_E : selected d ∈ E encBits := by
  rw [selected, DelayedDiagonal.selected_eq]
  exact setOf_index_mem_E_of_computableInPolyTime (computableInPolyTime_selects d)

theorem isDecidable_selected : IsDecidable (selected d) encBits :=
  isDecidable_of_mem_E (selected_mem_E d)

/-- **The core of a decidable problem is decidable.** -/
theorem isDecidable_core {A : Set (List Bool)} (hA : IsDecidable A encBits) :
    IsDecidable (core d A) encBits := by
  rw [core, DelayedDiagonal.core_eq]
  exact hA.inter (isDecidable_selected d)

theorem core_subset (A : Set (List Bool)) : core d A ⊆ A :=
  DelayedDiagonal.core_subset memReq d A

end Stages

section Correctness

variable {d : Desc} {A : Set (List Bool)}

theorem coreCount_table (n : ℕ) : coreCount d (table d n) =
    ((List.range n).filter fun m => selects d m && decAt d n m true).length :=
  DelayedDiagonal.coreCount_table memReq d n

/-- **Stage `n` selects its word** exactly when every requirement below the count is refuted or is
not known to contain the word. -/
theorem selects_eq_true_iff {n : ℕ} : selects d n = true ↔
    ∀ e < coreCount d (table d n), refuted d e n = true ∨ memReq e n (word n) = false :=
  DelayedDiagonal.selects_eq_true_iff

/-- **The core is a complexity core of `A` for `P`.** A problem in `P` inside `A` is a requirement
`e` that is never refuted. If the core is infinite, the count eventually exceeds `e`, so past the
stages where the clock of `e` has not yet run out, the core avoids the problem. -/
theorem isComplexityCore_core (_hs : ∀ w t b, runBool d w t = some b → b = indicator A w)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) :
    IsComplexityCore (P encBits) A (core d A) :=
  DelayedDiagonal.isComplexityCore_core memReq_iff
    (fun _ hB => let ⟨e, _, he⟩ := exists_requirement_eq hB 0; ⟨e, he⟩) hc

/-- **The core is infinite when `A` is not in `P`.** If the core were finite, the count would stay
below its size. The requirements below that size that are not inside `A` are refuted from some
stage on, and from then on every word of `A` outside the core lies in one of the finitely many
requirements below that size inside `A`. Then `A` would be in `P`. -/
theorem infinite_core (_hs : ∀ w t b, runBool d w t = some b → b = indicator A w)
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    (hA : A ∉ P encBits) : (core d A).Infinite :=
  DelayedDiagonal.infinite_core memReq_iff requirement_mem_P (fun _ hF => hF.mem_P)
    (fun _ hx _ hy => union_mem_P hx hy) hc hA

end Correctness

end RecursiveCore

/-- **Decidable problems outside `P` have infinite decidable polynomial complexity cores inside
them** ([Lynch, Lemma 1][Lynch1975], strengthened to a proper core; for problems on bit strings): a
decidable problem `A` outside `P` has an infinite decidable subset on which every machine deciding
`A` runs in superpolynomial time almost everywhere. -/
theorem exists_infinite_isDecidable_isPolyTimeCore {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) (hA : A ∉ P encBits) :
    ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolyTimeCore encBits A X := by
  obtain ⟨d, hs, hc⟩ := (isDecidable_iff_isComputable_indicator.mp hdec).exists_runBool
  exact ⟨RecursiveCore.core d A, RecursiveCore.core_subset d A,
    RecursiveCore.infinite_core hs hc hA, RecursiveCore.isDecidable_core d hdec,
    (RecursiveCore.isComplexityCore_core hs hc).isPolyTimeCore⟩

/-- **A decidable problem is outside `P` exactly when it has an infinite decidable polynomial
complexity core inside it.** -/
theorem notMem_P_iff_exists_infinite_isDecidable_isPolyTimeCore {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) :
    A ∉ P encBits ↔ ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolyTimeCore encBits A X :=
  ⟨exists_infinite_isDecidable_isPolyTimeCore hdec,
    fun ⟨_, _, hX, _, h⟩ hA => hX (h.finite_of_mem_P hA)⟩

end Cslib.Complexity
