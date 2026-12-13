/-
Copyright (c) 2026 Henning Dieterichs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Henning Dieterichs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.Language
import Mathlib.Data.Fintype.Option

/-!
# Language recognition by one-dimensional cellular automata

We specialize [GrandjeanPoupet2015, §2, Definitions 1–3] to the integer line with neighborhood
`{-1, 0, 1}`. All letters of a word of length `n` are present at round zero, in cells `0` through
`n - 1`. The other cells start in a quiescent state. All cells update simultaneously, and only
the state of cell `0` at the prescribed round determines acceptance.

## Main definitions

* `Cslib.CA.Recognizer`, with initial configuration `initial`, global update `step` and
  language `accepts` at a given observation schedule.
* `Cslib.CA.languagesAt`, `Cslib.CA.realTime` and `Cslib.CA.linearTime`: language classes
  for a prescribed number of rounds, in particular `n - 1` and `2 * n`.

## Main results

* `Cslib.CA.Recognizer.lightCone`: after `t` rounds, a cell depends only on the initial
  states within distance `t`.
* `Cslib.CA.endsWith_mem_languagesAt_iff`: over a nontrivial finite alphabet, testing the
  final letter is possible exactly when the observation allows at least `n - 1` rounds.
  This is a direct check of the model, not a theorem attributed to the paper.

## References

* [A. Grandjean and V. Poupet, *Comparing 1D and 2D Real Time on Cellular Automata*,
  §2][GrandjeanPoupet2015]
-/

public section

namespace Cslib.CA

universe u

/-- A deterministic radius-one recognizer [GrandjeanPoupet2015, Definitions 1–2].
The embedding represents inclusion of the input alphabet in the finite state set.
The blank need not be distinct from the input letters. -/
structure Recognizer (α : Type u) where
  /-- States of a single cell. -/
  State : Type u
  /-- The same finite state set is used at every position and input length. -/
  [finite : Finite State]
  /-- Initial state of a cell carrying a letter. -/
  input : α ↪ State
  /-- Initial state outside the word. -/
  blank : State
  /-- New state as a function of the left, center and right states, in that order. -/
  rule : State → State → State → State
  /-- An all-blank neighborhood remains blank. -/
  quiescent : rule blank blank blank = blank
  /-- States in which the origin accepts. -/
  accept : Set State

attribute [instance] Recognizer.finite

variable {α : Type u}

namespace Recognizer

variable (A : Recognizer α)

/-- Place `w` starting at the origin, with blanks on both sides. -/
@[expose] def initial (w : List α) : ℤ → A.State
  | .ofNat i => w[i]?.elim A.blank A.input
  | .negSucc _ => A.blank

/-- One synchronous update of the entire line. -/
@[expose] def step (c : ℤ → A.State) (i : ℤ) : A.State :=
  A.rule (c (i - 1)) (c i) (c (i + 1))

/-- The language recognized by observing the origin after exactly `time w.length` updates. -/
def accepts (time : ℕ → ℕ) : Language α :=
  {w | A.step^[time w.length] (A.initial w) 0 ∈ A.accept}

/-- Membership is determined by the state at the origin, not by earlier visits to `accept`. -/
theorem mem_accepts {time : ℕ → ℕ} {w : List α} :
    w ∈ A.accepts time ↔ A.step^[time w.length] (A.initial w) 0 ∈ A.accept :=
  Iff.rfl

/-- On the empty input the whole line stays blank, regardless of the observation round. -/
@[simp] theorem nil_mem_accepts (time : ℕ → ℕ) : [] ∈ A.accepts time ↔ A.blank ∈ A.accept := by
  have empty : A.initial [] = fun _ => A.blank := by
    funext i
    cases i <;> rfl
  have fixed : A.step (fun _ => A.blank) = fun _ => A.blank := funext fun _ => A.quiescent
  rw [mem_accepts, empty, Function.iterate_fixed fixed]

/-- A signal can travel at most one cell per round. Agreement on the backward light cone's
base therefore suffices for agreement at its tip. -/
theorem lightCone {x y : ℤ → A.State} {t : ℕ} {i : ℤ}
    (agree : Set.EqOn x y (Set.Icc (i - t) (i + t))) :
    A.step^[t] x i = A.step^[t] y i := by
  induction t generalizing i with
  | zero => exact show x i = y i from agree (by simp)
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, step]
    congr 1 <;> apply ih <;> exact agree.mono (Set.Icc_subset_Icc (by omega) (by omega))

/-- If changing only the last letter changes acceptance, its position must be in the
origin's light cone. -/
theorem length_le_time_of_distinguishes_last {time : ℕ → ℕ} {w : List α} {a b : α}
    (ha : w ++ [a] ∈ A.accepts time) (hb : w ++ [b] ∉ A.accepts time) :
    w.length ≤ time (w.length + 1) := by
  by_contra! early
  have same : A.step^[time (w.length + 1)] (A.initial (w ++ [a])) 0 =
      A.step^[time (w.length + 1)] (A.initial (w ++ [b])) 0 := by
    apply A.lightCone
    rintro i ⟨_, hi⟩
    cases i with
    | negSucc => rfl
    | ofNat j =>
      rw [Int.ofNat_eq_natCast] at hi
      have hj : j < w.length := by omega
      simp only [initial, List.getElem?_append_left hj]
  apply hb
  simpa only [mem_accepts, List.length_append, List.length_singleton, same] using ha

end Recognizer

/-- Languages recognized by a single fixed machine per language, with `time n` synchronous
rounds on every input of length `n`. -/
@[expose] def languagesAt (α : Type u) (time : ℕ → ℕ) : Set (Language α) :=
  {L | ∃ A : Recognizer α, A.accepts time = L}

/-- Real time [GrandjeanPoupet2015, Definition 3]: `n - 1` rounds, zero for the empty word. -/
@[expose] def realTime (α : Type u) : Set (Language α) :=
  languagesAt α (fun n => n - 1)

/-- Linear time in the fixed `2n` convention of [GrandjeanPoupet2015, Definition 3]. -/
@[expose] def linearTime (α : Type u) : Set (Language α) :=
  languagesAt α (fun n => 2 * n)

variable [Finite α]

-- Copy the right neighbor if occupied. The last cell retains its letter indefinitely.
private def lastLetter (a : α) : Recognizer α where
  State := Option α
  input := .some
  blank := none
  rule _ center right := right.or center
  quiescent := rfl
  accept := {some a}

-- Once the signal from cell `w.length` reaches `i`, it stays there. Cells to its right
-- remain blank, which is what keeps the signal from being overwritten.
private theorem lastLetter_state (a b : α) (w : List α) (t i : ℕ) (h : w.length ≤ i + t) :
    (lastLetter a).step^[t] ((lastLetter a).initial (w ++ [b])) i =
      if i ≤ w.length then some b else none := by
  induction t generalizing i with
  | zero =>
    change (w ++ [b])[i]?.elim none some = _
    simp only [List.getElem?_append_right (show w.length ≤ i by omega), List.getElem?_singleton,
      Nat.sub_eq_zero_iff_le]
    split <;> rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Recognizer.step, ← Int.natCast_add_one,
      ih (i + 1) (by omega)]
    by_cases right : i + 1 ≤ w.length
    · rw [ite_eq_left right, ite_eq_left (show i ≤ w.length by omega)]
      rfl
    · rw [ite_eq_right right]
      exact ih i (by omega)

/-- Testing whether a word ends in `a` is possible exactly from round `n - 1` onwards.
Two distinct letters are necessary for the lower bound: on a singleton alphabet this
test only distinguishes empty from nonempty inputs. -/
theorem endsWith_mem_languagesAt_iff [Nontrivial α] (a : α) (time : ℕ → ℕ) :
    ({w | w.getLast? = some a} : Language α) ∈ languagesAt α time ↔
      ∀ n, n - 1 ≤ time n := by
  constructor
  · rintro ⟨A, hA⟩ (_ | n)
    · exact Nat.zero_le _
    · change n ≤ time (n + 1)
      obtain ⟨b, hb⟩ := exists_ne a
      let w := List.replicate n a
      have yes : w ++ [a] ∈ A.accepts time := by
        rw [hA]
        exact List.getLast?_concat
      have no : w ++ [b] ∉ A.accepts time := by
        rw [hA]
        change (w ++ [b]).getLast? ≠ some a
        simp [hb]
      simpa [w] using A.length_le_time_of_distinguishes_last yes no
  · intro enough
    refine ⟨lastLetter a, ?_⟩
    ext w
    rcases List.eq_nil_or_concat' w with rfl | ⟨u, b, rfl⟩
    · rw [Recognizer.nil_mem_accepts]
      rfl
    · rw [Recognizer.mem_accepts, ← Int.natCast_zero, lastLetter_state a b u _ 0,
        ite_eq_left (Nat.zero_le _)]
      · change some b = some a ↔ (u ++ [b]).getLast? = some a
        simp
      · simpa using enough (u ++ [b]).length

private example : ({w | w.getLast? = some true} : Language Bool) ∈
    realTime Bool ∩ linearTime Bool := by
  constructor
  · exact (endsWith_mem_languagesAt_iff true (fun n => n - 1)).mpr fun _ => le_rfl
  · exact (endsWith_mem_languagesAt_iff true (fun n => 2 * n)).mpr fun _ => by omega

private example : ({w | w.getLast? = some true} : Language Bool) ∉
    languagesAt Bool (fun n => n - 2) := by
  intro early
  exact Nat.not_succ_le_zero 0 ((endsWith_mem_languagesAt_iff true _).mp early 2)

end Cslib.CA
