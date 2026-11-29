/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.MultiStructural.Basic
import Mathlib.Data.Set.Finite.Range

/-!
# Multi-Structural Games and the Parallel Play Lemmas

Multi-structural (MS) games generalize Ehrenfeucht–Fraïssé games from a single pair of structures
to two sets of pebbled structures `(𝒜, ℬ)`. Whereas the number of rounds in an Ehrenfeucht–Fraïssé
game characterizes first-order quantifier *rank*, the number of rounds in a multi-structural game
characterizes the total *number* of quantifiers needed to separate `𝒜` from `ℬ`, and winning with a
fixed existential/universal play pattern `P` characterizes separation by a prenex formula with
quantifier prefix `P`.

## Main definitions

* `Cslib.Logics.FirstOrder.MultiStructural.Separates`: a formula holds on every board in
  `𝒜` and fails on every board in `ℬ`.
* `Cslib.Logics.FirstOrder.MultiStructural.obliviousExtend`: all one-pebble extensions of
  a set of pebbled structures (Duplicator's oblivious response).
* `Cslib.Logics.FirstOrder.MultiStructural.PatternStrategy`, `SpoilerWinsWithPattern`:
  explicit fixed-pattern Spoiler strategies against Duplicator's oblivious strategy.
* `Cslib.Logics.FirstOrder.MultiStructural.MSGameWins`: recursive winning condition for
  Spoiler in the adaptive two-player `r`-round multi-structural game.
* `Cslib.Logics.FirstOrder.MultiStructural.PatternStrategy.restrict`, `pullback`,
  `extend`, `combine`: structural operations on fixed-pattern strategies.

## Main results

* `Cslib.Logics.FirstOrder.MultiStructural.msGameWins_iff_exists_pattern`: Spoiler wins
  the adaptive `r`-round game iff Spoiler wins with some fixed pattern of length `r` against the
  oblivious Duplicator strategy.
* `Cslib.Logics.FirstOrder.MultiStructural.spoilerWinsWithPattern_discard_left`,
  `spoilerWinsWithPattern_discard_right`, `msGameWins_discard_left`, `msGameWins_discard_right`:
  boards matching no board on the opposite side can be discarded without affecting the outcome.
* `Cslib.Logics.FirstOrder.MultiStructural.spoilerWinsWithPattern_iff_exists_hasPrefix`:
  over finite relational-and-constant vocabularies, winning with pattern `P` is equivalent to
  separability by a prenex formula with quantifier prefix `P`.
* `Cslib.Logics.FirstOrder.MultiStructural.msGameWins_iff_exists_quantifierCount_le`:
  over finite relational-and-constant vocabularies, Spoiler wins the `r`-round multi-structural
  game iff there is a separating first-order formula with at most `r` quantifiers.
* `Cslib.Logics.FirstOrder.MultiStructural.parallelPlay`,
  `generalizedParallelPlay_of_extended`, `generalizedParallelPlay`, `parallelPlay_preseparated`:
  Parallel Play Lemmas combining winning strategies across partitioned board sets.

## References and Source Mapping

* Fagin, Lenchner, Regan, and Vyas, *Parallel Play Saves Quantifiers*
  (https://arxiv.org/abs/2402.10293): `parallelPlay_family` generalizes the same-pattern parallel
  play lemma to an indexed family of subgames, separating final cross-subgame boards.
-/

public section

universe u v w

open FirstOrder Language

namespace Cslib.Logics.FirstOrder.MultiStructural

variable {L : Language.{u, v}}

/-! ### Separation, oblivious responses, and fixed-pattern strategies -/

/-- A formula `φ` separates `(𝒜, ℬ)` if it holds on every board in `𝒜` and fails on every board
in `ℬ`. -/
def Separates {k : ℕ} (φ : L.BoundedFormula Empty k)
    (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : Prop :=
  (∀ A ∈ 𝒜, A.Satisfies φ) ∧ (∀ B ∈ ℬ, ¬ B.Satisfies φ)

theorem separates_iff {k : ℕ} {φ : L.BoundedFormula Empty k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    Separates φ 𝒜 ℬ ↔ (∀ A ∈ 𝒜, A.Satisfies φ) ∧ (∀ B ∈ ℬ, ¬ B.Satisfies φ) := Iff.rfl

theorem Separates.left {k : ℕ} {φ : L.BoundedFormula Empty k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (h : Separates φ 𝒜 ℬ)
    {A : PebbledStructure.{u, v, w} L k} (hA : A ∈ 𝒜) : A.Satisfies φ :=
  h.1 A hA

theorem Separates.right {k : ℕ} {φ : L.BoundedFormula Empty k}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (h : Separates φ 𝒜 ℬ)
    {B : PebbledStructure.{u, v, w} L k} (hB : B ∈ ℬ) : ¬ B.Satisfies φ :=
  h.2 B hB

/-- Duplicator's oblivious extension of a set of `k`-pebbled structures: all one-pebble extensions
of all boards in `𝒜`. -/
def obliviousExtend {k : ℕ} (𝒜 : Set (PebbledStructure.{u, v, w} L k)) :
    Set (PebbledStructure.{u, v, w} L (k + 1)) :=
  { A' | ∃ A ∈ 𝒜, ∃ a : A.carrier, A' = A.addPebble a }

theorem mem_obliviousExtend_iff {k : ℕ} {𝒜 : Set (PebbledStructure.{u, v, w} L k)}
    {A' : PebbledStructure.{u, v, w} L (k + 1)} :
    A' ∈ obliviousExtend 𝒜 ↔ ∃ A ∈ 𝒜, ∃ a : A.carrier, A' = A.addPebble a := Iff.rfl

theorem obliviousExtend_mono {k : ℕ} {𝒜₁ 𝒜₂ : Set (PebbledStructure.{u, v, w} L k)}
    (h : 𝒜₁ ⊆ 𝒜₂) : obliviousExtend 𝒜₁ ⊆ obliviousExtend 𝒜₂ := by
  rintro A' ⟨A, hA, a, rfl⟩
  exact ⟨A, h hA, a, rfl⟩

/-- An explicit Spoiler strategy for the multi-structural game with fixed quantifier pattern `P`
played against Duplicator's oblivious strategy. -/
inductive PatternStrategy (L : Language.{u, v}) :
    {k : ℕ} → List Quantifier → Set (PebbledStructure.{u, v, w} L k) →
      Set (PebbledStructure.{u, v, w} L k) → Type (max u v (w + 1))
  | nil {k : ℕ} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
      PatternStrategy L [] 𝒜 ℬ
  | ex {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      (move : ∀ A : 𝒜, A.val.carrier)
      (next : PatternStrategy L P
        { A' | ∃ A : 𝒜, A' = A.val.addPebble (move A) } (obliviousExtend ℬ)) :
      PatternStrategy L (.ex :: P) 𝒜 ℬ
  | all {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      (move : ∀ B : ℬ, B.val.carrier)
      (next : PatternStrategy L P
        (obliviousExtend 𝒜) { B' | ∃ B : ℬ, B' = B.val.addPebble (move B) }) :
      PatternStrategy L (.all :: P) 𝒜 ℬ

/-- The set of left-side boards remaining at the end of a fixed-pattern strategy `𝒮`. -/
def PatternStrategy.finalLeft : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
    PatternStrategy L P 𝒜 ℬ → Set (PebbledStructure.{u, v, w} L (k + P.length))
  | _, [], 𝒜, _, .nil => 𝒜
  | _, .ex :: _, _, _, .ex _ next =>
      PebbledStructure.castCount (by simp; omega) '' next.finalLeft
  | _, .all :: _, _, _, .all _ next =>
      PebbledStructure.castCount (by simp; omega) '' next.finalLeft

/-- The set of right-side boards remaining at the end of a fixed-pattern strategy `𝒮`. -/
def PatternStrategy.finalRight : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
    PatternStrategy L P 𝒜 ℬ → Set (PebbledStructure.{u, v, w} L (k + P.length))
  | _, [], _, ℬ, .nil => ℬ
  | _, .ex :: _, _, _, .ex _ next =>
      PebbledStructure.castCount (by simp; omega) '' next.finalRight
  | _, .all :: _, _, _, .all _ next =>
      PebbledStructure.castCount (by simp; omega) '' next.finalRight

/-- A fixed-pattern strategy `𝒮` is winning for Spoiler if no left-side final board forms a
matching pair with any right-side final board. -/
def PatternStrategy.IsWinning {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (𝒮 : PatternStrategy L P 𝒜 ℬ) : Prop :=
  ∀ A ∈ 𝒮.finalLeft, ∀ B ∈ 𝒮.finalRight, ¬ MatchingPair A B

theorem PatternStrategy.isWinning_nil_iff {k : ℕ}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    (PatternStrategy.nil (L := L) (𝒜 := 𝒜) (ℬ := ℬ)).IsWinning ↔
      ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ MatchingPair A B := Iff.rfl

theorem PatternStrategy.isWinning_ex_iff {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ A : 𝒜, A.val.carrier)
    (next : PatternStrategy L P
      { A' | ∃ A : 𝒜, A' = A.val.addPebble (move A) } (obliviousExtend ℬ)) :
    (PatternStrategy.ex move next).IsWinning ↔ next.IsWinning := by
  simp only [PatternStrategy.IsWinning, PatternStrategy.finalLeft, PatternStrategy.finalRight,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    matchingPair_castCount_iff]

theorem PatternStrategy.isWinning_all_iff {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (move : ∀ B : ℬ, B.val.carrier)
    (next : PatternStrategy L P
      (obliviousExtend 𝒜) { B' | ∃ B : ℬ, B' = B.val.addPebble (move B) }) :
    (PatternStrategy.all move next).IsWinning ↔ next.IsWinning := by
  simp only [PatternStrategy.IsWinning, PatternStrategy.finalLeft, PatternStrategy.finalRight,
    Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    matchingPair_castCount_iff]

/-- Spoiler wins the multi-structural game on `(𝒜, ℬ)` with pattern `P`. -/
def SpoilerWinsWithPattern (L : Language.{u, v}) (P : List Quantifier) {k : ℕ}
    (𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)) : Prop :=
  Nonempty { 𝒮 : PatternStrategy L P 𝒜 ℬ // 𝒮.IsWinning }

theorem spoilerWinsWithPattern_nil_iff {k : ℕ} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    SpoilerWinsWithPattern L [] 𝒜 ℬ ↔ ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ MatchingPair A B := by
  constructor
  · rintro ⟨⟨𝒮, h𝒮⟩⟩
    cases 𝒮
    exact h𝒮
  · intro h
    exact ⟨⟨.nil, h⟩⟩

theorem spoilerWinsWithPattern_ex_iff {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    SpoilerWinsWithPattern L (.ex :: P) 𝒜 ℬ ↔
      ∃ move : ∀ A : 𝒜, A.val.carrier,
        SpoilerWinsWithPattern L P
          { A' | ∃ A : 𝒜, A' = A.val.addPebble (move A) } (obliviousExtend ℬ) := by
  constructor
  · rintro ⟨⟨𝒮, h𝒮⟩⟩
    cases 𝒮 with
    | ex move next =>
      exact ⟨move, ⟨⟨next, (PatternStrategy.isWinning_ex_iff move next).1 h𝒮⟩⟩⟩
  · rintro ⟨move, ⟨⟨next, hnext⟩⟩⟩
    exact ⟨⟨.ex move next, (PatternStrategy.isWinning_ex_iff move next).2 hnext⟩⟩

theorem spoilerWinsWithPattern_all_iff {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    SpoilerWinsWithPattern L (.all :: P) 𝒜 ℬ ↔
      ∃ move : ∀ B : ℬ, B.val.carrier,
        SpoilerWinsWithPattern L P
          (obliviousExtend 𝒜) { B' | ∃ B : ℬ, B' = B.val.addPebble (move B) } := by
  constructor
  · rintro ⟨⟨𝒮, h𝒮⟩⟩
    cases 𝒮 with
    | all move next =>
      exact ⟨move, ⟨⟨next, (PatternStrategy.isWinning_all_iff move next).1 h𝒮⟩⟩⟩
  · rintro ⟨move, ⟨⟨next, hnext⟩⟩⟩
    exact ⟨⟨.all move next, (PatternStrategy.isWinning_all_iff move next).2 hnext⟩⟩

/-- Restricting a `PatternStrategy` to subsets of the initial board sets yields subsets of the
final board sets. -/
def PatternStrategy.restrict : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)},
    𝒜₁ ⊆ 𝒜₂ → ℬ₁ ⊆ ℬ₂ → PatternStrategy L P 𝒜₂ ℬ₂ → PatternStrategy L P 𝒜₁ ℬ₁
  | _, [], _, _, _, _, _, _, .nil => .nil
  | _, .ex :: _, _, _, _, _, hA, hB, .ex move next =>
      .ex (fun A => move ⟨A.val, hA A.property⟩)
        (next.restrict (by rintro A' ⟨A, rfl⟩; exact ⟨⟨A.val, hA A.property⟩, rfl⟩)
          (obliviousExtend_mono hB))
  | _, .all :: _, _, _, _, _, hA, hB, .all move next =>
      .all (fun B => move ⟨B.val, hB B.property⟩)
        (next.restrict (obliviousExtend_mono hA)
          (by rintro B' ⟨B, rfl⟩; exact ⟨⟨B.val, hB B.property⟩, rfl⟩))

theorem PatternStrategy.finalLeft_restrict_subset : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (hA : 𝒜₁ ⊆ 𝒜₂) (hB : ℬ₁ ⊆ ℬ₂) (𝒮 : PatternStrategy L P 𝒜₂ ℬ₂),
    (𝒮.restrict hA hB).finalLeft ⊆ 𝒮.finalLeft
  | _, [], _, _, _, _, hA, _, .nil => hA
  | _, .ex :: _, _, _, _, _, _, _, .ex _ next =>
      Set.image_mono (next.finalLeft_restrict_subset _ _)
  | _, .all :: _, _, _, _, _, _, _, .all _ next =>
      Set.image_mono (next.finalLeft_restrict_subset _ _)

theorem PatternStrategy.finalRight_restrict_subset : ∀ {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (hA : 𝒜₁ ⊆ 𝒜₂) (hB : ℬ₁ ⊆ ℬ₂) (𝒮 : PatternStrategy L P 𝒜₂ ℬ₂),
    (𝒮.restrict hA hB).finalRight ⊆ 𝒮.finalRight
  | _, [], _, _, _, _, _, hB, .nil => hB
  | _, .ex :: _, _, _, _, _, _, _, .ex _ next =>
      Set.image_mono (next.finalRight_restrict_subset _ _)
  | _, .all :: _, _, _, _, _, _, _, .all _ next =>
      Set.image_mono (next.finalRight_restrict_subset _ _)

/-- Monotonicity of winning strategies under shrinking either board set. -/
theorem SpoilerWinsWithPattern.mono {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (hA : 𝒜₁ ⊆ 𝒜₂) (hB : ℬ₁ ⊆ ℬ₂) (h : SpoilerWinsWithPattern L P 𝒜₂ ℬ₂) :
    SpoilerWinsWithPattern L P 𝒜₁ ℬ₁ := by
  obtain ⟨⟨𝒮, h𝒮⟩⟩ := h
  refine ⟨⟨𝒮.restrict hA hB, fun A hAm B hBm => h𝒮 _ ?_ _ ?_⟩⟩
  · exact 𝒮.finalLeft_restrict_subset hA hB hAm
  · exact 𝒮.finalRight_restrict_subset hA hB hBm

/-- Swapping the two sides dualizes the winning pattern (`∃ ↔ ∀`). -/
theorem SpoilerWinsWithPattern.swap {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (h : SpoilerWinsWithPattern L P 𝒜 ℬ) :
    SpoilerWinsWithPattern L (P.map Quantifier.dual) ℬ 𝒜 := by
  induction P generalizing k with
  | nil =>
    rw [spoilerWinsWithPattern_nil_iff] at h
    rw [List.map_nil, spoilerWinsWithPattern_nil_iff]
    exact fun B hB A hA hm => h A hA B hB hm.symm
  | cons q P ih =>
    cases q with
    | ex =>
      rw [spoilerWinsWithPattern_ex_iff] at h
      obtain ⟨move, hnext⟩ := h
      rw [List.map_cons, Quantifier.dual_ex, spoilerWinsWithPattern_all_iff]
      exact ⟨move, ih hnext⟩
    | all =>
      rw [spoilerWinsWithPattern_all_iff] at h
      obtain ⟨move, hnext⟩ := h
      rw [List.map_cons, Quantifier.dual_all, spoilerWinsWithPattern_ex_iff]
      exact ⟨move, ih hnext⟩

/-! ### Two-player multi-structural game and oblivious equivalence -/

/-- The two-player `r`-round multi-structural (MS) game on `(𝒜, ℬ)`: in each round Spoiler chooses
a side and plays a pebble on every board of that side, and Duplicator responds with any collection
of one-pebble extensions on the other side. -/
def MSGameWins (L : Language.{u, v}) :
    ℕ → ∀ {k : ℕ}, Set (PebbledStructure.{u, v, w} L k) →
      Set (PebbledStructure.{u, v, w} L k) → Prop
  | 0, _, 𝒜, ℬ => ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ MatchingPair A B
  | r + 1, _, 𝒜, ℬ =>
      (∃ move : ∀ A : 𝒜, A.val.carrier,
        ∀ ℬ' ⊆ obliviousExtend ℬ,
          MSGameWins L r { A' | ∃ A : 𝒜, A' = A.val.addPebble (move A) } ℬ') ∨
      (∃ move : ∀ B : ℬ, B.val.carrier,
        ∀ 𝒜' ⊆ obliviousExtend 𝒜,
          MSGameWins L r 𝒜' { B' | ∃ B : ℬ, B' = B.val.addPebble (move B) })

theorem MSGameWins.mono : ∀ {r k : ℕ} {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)},
    𝒜₁ ⊆ 𝒜₂ → ℬ₁ ⊆ ℬ₂ → MSGameWins L r 𝒜₂ ℬ₂ → MSGameWins L r 𝒜₁ ℬ₁
  | 0, _, _, _, _, _, hA, hB, h => fun A hAm B hBm => h A (hA hAm) B (hB hBm)
  | r + 1, _, _, _, _, _, hA, hB, h => by
    rcases h with ⟨move, hnext⟩ | ⟨move, hnext⟩
    · left
      refine ⟨fun A => move ⟨A.val, hA A.property⟩, fun ℬ' hℬ' => ?_⟩
      exact (hnext ℬ' (hℬ'.trans (obliviousExtend_mono hB))).mono
        (by rintro A' ⟨A, rfl⟩; exact ⟨⟨A.val, hA A.property⟩, rfl⟩) Set.Subset.rfl
    · right
      refine ⟨fun B => move ⟨B.val, hB B.property⟩, fun 𝒜' h𝒜' => ?_⟩
      exact (hnext 𝒜' (h𝒜'.trans (obliviousExtend_mono hA))).mono
        Set.Subset.rfl (by rintro B' ⟨B, rfl⟩; exact ⟨⟨B.val, hB B.property⟩, rfl⟩)

/-- Oblivious equivalence: Spoiler wins the two-player `r`-round multi-structural game on `(𝒜, ℬ)`
if and only if Spoiler wins against Duplicator's oblivious strategy with some fixed pattern `P` of
length `r`. -/
theorem msGameWins_iff_exists_pattern {r k : ℕ}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    MSGameWins L r 𝒜 ℬ ↔
      ∃ P : List Quantifier, P.length = r ∧ SpoilerWinsWithPattern L P 𝒜 ℬ := by
  induction r generalizing k with
  | zero =>
    constructor
    · intro h
      exact ⟨[], rfl, spoilerWinsWithPattern_nil_iff.2 h⟩
    · rintro ⟨P, hlen, hwin⟩
      cases P with
      | nil => exact spoilerWinsWithPattern_nil_iff.1 hwin
      | cons _ _ => simp at hlen
  | succ r ih =>
    constructor
    · rintro (⟨move, hnext⟩ | ⟨move, hnext⟩)
      · obtain ⟨P, hlen, hwin⟩ := ih.1 (hnext (obliviousExtend ℬ) Set.Subset.rfl)
        exact ⟨.ex :: P, by simp [hlen], spoilerWinsWithPattern_ex_iff.2 ⟨move, hwin⟩⟩
      · obtain ⟨P, hlen, hwin⟩ := ih.1 (hnext (obliviousExtend 𝒜) Set.Subset.rfl)
        exact ⟨.all :: P, by simp [hlen], spoilerWinsWithPattern_all_iff.2 ⟨move, hwin⟩⟩
    · rintro ⟨P, hlen, hwin⟩
      cases P with
      | nil => simp at hlen
      | cons q P =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases q with
        | ex =>
          obtain ⟨move, hnext⟩ := spoilerWinsWithPattern_ex_iff.1 hwin
          left
          refine ⟨move, fun ℬ' hℬ' => (ih.2 ⟨P, hlen, hnext⟩).mono Set.Subset.rfl hℬ'⟩
        | all =>
          obtain ⟨move, hnext⟩ := spoilerWinsWithPattern_all_iff.1 hwin
          right
          refine ⟨move, fun 𝒜' h𝒜' => (ih.2 ⟨P, hlen, hnext⟩).mono h𝒜' Set.Subset.rfl⟩

/-! ### Descendants and discarding non-matching boards -/

/-- `IsDescendant A A'` records that `A'` is obtained from `A` by appending `r` pebbles. -/
private def IsDescendant {k : ℕ} :
    ∀ {r : ℕ}, PebbledStructure.{u, v, w} L k → PebbledStructure.{u, v, w} L (k + r) → Prop
  | 0, A, A' => A' = A
  | r + 1, A, A' => ∃ (A₁ : PebbledStructure.{u, v, w} L (k + r)) (a : A₁.carrier),
      IsDescendant A A₁ ∧ A' = A₁.addPebble a

private theorem IsDescendant.matchingPair_of_descendant {k : ℕ} :
    ∀ {r : ℕ} {A B : PebbledStructure.{u, v, w} L k}
      {A' B' : PebbledStructure.{u, v, w} L (k + r)},
      IsDescendant A A' → IsDescendant B B' → MatchingPair A' B' → MatchingPair A B
  | 0, _, _, _, _, rfl, rfl, h => h
  | _ + 1, _, _, _, _, ⟨_, _, hA, rfl⟩, ⟨_, _, hB, rfl⟩, h =>
      IsDescendant.matchingPair_of_descendant hA hB h.of_addPebble

private theorem isDescendant_cast {k r : ℕ} (h : k + 1 + r = k + (r + 1))
    {A : PebbledStructure.{u, v, w} L k} {a : A.carrier}
    {A' : PebbledStructure.{u, v, w} L (k + 1 + r)}
    (hdesc : IsDescendant (A.addPebble a) A') :
    IsDescendant A (A'.castCount h) := by
  induction r with
  | zero =>
    obtain rfl : A' = A.addPebble a := hdesc
    rw [PebbledStructure.castCount_rfl]
    exact ⟨A, a, rfl, rfl⟩
  | succ r ih =>
    rcases hdesc with ⟨A₁, b, hA₁, rfl⟩
    have h1 : k + 1 + r = k + (r + 1) := by omega
    rw [PebbledStructure.castCount_addPebble h1 h A₁ b]
    exact ⟨A₁.castCount h1, b, ih h1 hA₁, rfl⟩

private theorem PatternStrategy.finalLeft_isDescendant :
    ∀ {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      (𝒮 : PatternStrategy L P 𝒜 ℬ) {A' : PebbledStructure.{u, v, w} L (k + P.length)},
      A' ∈ 𝒮.finalLeft → ∃ A ∈ 𝒜, IsDescendant A A'
  | _, [], _, _, .nil, A', h => ⟨A', h, rfl⟩
  | _, .ex :: _, _, _, .ex _ next, _, h => by
    rw [PatternStrategy.finalLeft] at h
    obtain ⟨A', hA', rfl⟩ := h
    obtain ⟨A₁, ⟨⟨A, hA⟩, rfl⟩, hdesc⟩ := next.finalLeft_isDescendant hA'
    exact ⟨A, hA, isDescendant_cast _ hdesc⟩
  | _, .all :: _, _, _, .all _ next, _, h => by
    rw [PatternStrategy.finalLeft] at h
    obtain ⟨A', hA', rfl⟩ := h
    obtain ⟨A₁, ⟨A, hA, _, rfl⟩, hdesc⟩ := next.finalLeft_isDescendant hA'
    exact ⟨A, hA, isDescendant_cast _ hdesc⟩

private theorem PatternStrategy.finalRight_isDescendant :
    ∀ {k : ℕ} {P : List Quantifier} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      (𝒮 : PatternStrategy L P 𝒜 ℬ) {B' : PebbledStructure.{u, v, w} L (k + P.length)},
      B' ∈ 𝒮.finalRight → ∃ B ∈ ℬ, IsDescendant B B'
  | _, [], _, _, .nil, B', h => ⟨B', h, rfl⟩
  | _, .ex :: _, _, _, .ex _ next, _, h => by
    rw [PatternStrategy.finalRight] at h
    obtain ⟨B', hB', rfl⟩ := h
    obtain ⟨B₁, ⟨B, hB, _, rfl⟩, hdesc⟩ := next.finalRight_isDescendant hB'
    exact ⟨B, hB, isDescendant_cast _ hdesc⟩
  | _, .all :: _, _, _, .all _ next, _, h => by
    rw [PatternStrategy.finalRight] at h
    obtain ⟨B', hB', rfl⟩ := h
    obtain ⟨B₁, ⟨⟨B, hB⟩, rfl⟩, hdesc⟩ := next.finalRight_isDescendant hB'
    exact ⟨B, hB, isDescendant_cast _ hdesc⟩

/-- Any strategy on `(𝒜, ℬ)` can be augmented with dummy moves on an extra left-side set `𝒜_dead`
whose boards match no board in `ℬ`. -/
theorem spoilerWinsWithPattern_union_dead_left {k : ℕ} {P : List Quantifier}
    {𝒜 𝒜_dead ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hdead : ∀ A ∈ 𝒜_dead, ∀ B ∈ ℬ, ¬ MatchingPair A B)
    (hwin : SpoilerWinsWithPattern L P 𝒜 ℬ) :
    SpoilerWinsWithPattern L P (𝒜 ∪ 𝒜_dead) ℬ := by
  induction P generalizing k with
  | nil =>
    rw [spoilerWinsWithPattern_nil_iff] at hwin ⊢
    rintro A (hA | hA) B hB
    · exact hwin A hA B hB
    · exact hdead A hA B hB
  | cons q P ih =>
    cases q with
    | ex =>
      classical
      obtain ⟨move, hnext⟩ := spoilerWinsWithPattern_ex_iff.1 hwin
      rw [spoilerWinsWithPattern_ex_iff]
      let move' : ∀ A : ↥(𝒜 ∪ 𝒜_dead), A.val.carrier := fun A =>
        if hA : A.val ∈ 𝒜 then move ⟨A.val, hA⟩ else A.val.nonempty.some
      refine ⟨move', ?_⟩
      let 𝒜' : Set (PebbledStructure L (k + 1)) := { A' | ∃ A : 𝒜, A' = A.val.addPebble (move A) }
      let 𝒜d' : Set (PebbledStructure L (k + 1)) :=
        { A' | ∃ A : 𝒜_dead, A' = A.val.addPebble A.val.nonempty.some }
      have hsub : { A' | ∃ A : ↥(𝒜 ∪ 𝒜_dead), A' = A.val.addPebble (move' A) } ⊆ 𝒜' ∪ 𝒜d' := by
        rintro A' ⟨⟨A, hA | hA⟩, rfl⟩
        · left; exact ⟨⟨A, hA⟩, by simp only [move', hA, ↓reduceDIte]⟩
        · by_cases hAm : A ∈ 𝒜
          · left; exact ⟨⟨A, hAm⟩, by simp only [move', hAm, ↓reduceDIte]⟩
          · right; exact ⟨⟨A, hA⟩, by simp only [move', hAm, ↓reduceDIte]⟩
      refine (ih (𝒜_dead := 𝒜d') ?_ hnext).mono hsub Set.Subset.rfl
      rintro A' ⟨⟨A, hA⟩, rfl⟩ B' ⟨B, hB, _, rfl⟩ hm
      exact hdead A hA B hB hm.of_addPebble
    | all =>
      obtain ⟨move, hnext⟩ := spoilerWinsWithPattern_all_iff.1 hwin
      rw [spoilerWinsWithPattern_all_iff]
      refine ⟨move, ?_⟩
      have hsub : obliviousExtend (𝒜 ∪ 𝒜_dead) ⊆ obliviousExtend 𝒜 ∪ obliviousExtend 𝒜_dead := by
        rintro A' ⟨A, hA | hA, a, rfl⟩
        · left; exact ⟨A, hA, a, rfl⟩
        · right; exact ⟨A, hA, a, rfl⟩
      refine (ih (𝒜_dead := obliviousExtend 𝒜_dead) ?_ hnext).mono hsub Set.Subset.rfl
      rintro A' ⟨A, hA, _, rfl⟩ B' ⟨⟨B, hB⟩, rfl⟩ hm
      exact hdead A hA B hB hm.of_addPebble

/-- Boards in `𝒜` that form no matching pair with any board in `ℬ` can be discarded without
changing whether Spoiler wins with pattern `P`. -/
theorem spoilerWinsWithPattern_discard_left_set {k : ℕ} {P : List Quantifier}
    {𝒜 𝒜_dead ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hdead : ∀ A ∈ 𝒜_dead, ∀ B ∈ ℬ, ¬ MatchingPair A B) :
    SpoilerWinsWithPattern L P 𝒜 ℬ ↔ SpoilerWinsWithPattern L P (𝒜 \ 𝒜_dead) ℬ := by
  constructor
  · exact fun h => h.mono Set.sdiff_subset Set.Subset.rfl
  · intro h
    refine (spoilerWinsWithPattern_union_dead_left hdead h).mono ?_ Set.Subset.rfl
    intro A hA
    by_cases hAd : A ∈ 𝒜_dead
    · exact Or.inr hAd
    · exact Or.inl ⟨hA, hAd⟩

/-- Removing a single board `A₀ ∈ 𝒜` that matches no board in `ℬ` does not affect whether Spoiler
wins with pattern `P`. -/
theorem spoilerWinsWithPattern_discard_left {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} {A₀ : PebbledStructure.{u, v, w} L k}
    (hdead : ∀ B ∈ ℬ, ¬ MatchingPair A₀ B) :
    SpoilerWinsWithPattern L P 𝒜 ℬ ↔ SpoilerWinsWithPattern L P (𝒜 \ {A₀}) ℬ :=
  spoilerWinsWithPattern_discard_left_set fun _ hA B hB => (Set.mem_singleton_iff.1 hA) ▸ hdead B hB

/-- Boards in `ℬ` that form no matching pair with any board in `𝒜` can be discarded without
changing whether Spoiler wins with pattern `P`. -/
theorem spoilerWinsWithPattern_discard_right_set {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ ℬ_dead : Set (PebbledStructure.{u, v, w} L k)}
    (hdead : ∀ A ∈ 𝒜, ∀ B ∈ ℬ_dead, ¬ MatchingPair A B) :
    SpoilerWinsWithPattern L P 𝒜 ℬ ↔ SpoilerWinsWithPattern L P 𝒜 (ℬ \ ℬ_dead) := by
  have hswap : ∀ {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k)},
      SpoilerWinsWithPattern L P 𝒜' ℬ' ↔
        SpoilerWinsWithPattern L (P.map Quantifier.dual) ℬ' 𝒜' := fun {𝒜' ℬ'} =>
    ⟨SpoilerWinsWithPattern.swap, fun h => by
      simpa only [List.map_map, Function.comp_def, Quantifier.dual_dual, List.map_id'] using h.swap⟩
  rw [hswap, hswap]
  exact spoilerWinsWithPattern_discard_left_set fun B hB A hA hm => hdead A hA B hB hm.symm

/-- Removing a single board `B₀ ∈ ℬ` that matches no board in `𝒜` does not affect whether Spoiler
wins with pattern `P`. -/
theorem spoilerWinsWithPattern_discard_right {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} {B₀ : PebbledStructure.{u, v, w} L k}
    (hdead : ∀ A ∈ 𝒜, ¬ MatchingPair A B₀) :
    SpoilerWinsWithPattern L P 𝒜 ℬ ↔ SpoilerWinsWithPattern L P 𝒜 (ℬ \ {B₀}) :=
  spoilerWinsWithPattern_discard_right_set fun A hA _ hB =>
    (Set.mem_singleton_iff.1 hB) ▸ hdead A hA

/-- Restricting `𝒜` to `𝒜' ⊆ 𝒜` preserves winning when every discarded board in `𝒜 \ 𝒜'` matches
no board in `ℬ`. -/
theorem spoilerWinsWithPattern_filter_left {k : ℕ} {P : List Quantifier}
    {𝒜 𝒜' ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hdead : ∀ A ∈ 𝒜, A ∉ 𝒜' → ∀ B ∈ ℬ, ¬ MatchingPair A B)
    (hwin : SpoilerWinsWithPattern L P 𝒜' ℬ) :
    SpoilerWinsWithPattern L P 𝒜 ℬ :=
  (spoilerWinsWithPattern_discard_left_set (𝒜_dead := 𝒜 \ 𝒜')
    (fun A hA B hB => hdead A hA.1 hA.2 B hB)).2
    (hwin.mono (fun _ ⟨hA, hnot⟩ => by_contra fun hnot' => hnot ⟨hA, hnot'⟩) Set.Subset.rfl)

/-- Restricting `ℬ` to `ℬ' ⊆ ℬ` preserves winning when every discarded board in `ℬ \ ℬ'` matches
no board in `𝒜`. -/
theorem spoilerWinsWithPattern_filter_right {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ ℬ' : Set (PebbledStructure.{u, v, w} L k)}
    (hdead : ∀ B ∈ ℬ, B ∉ ℬ' → ∀ A ∈ 𝒜, ¬ MatchingPair A B)
    (hwin : SpoilerWinsWithPattern L P 𝒜 ℬ') :
    SpoilerWinsWithPattern L P 𝒜 ℬ :=
  (spoilerWinsWithPattern_discard_right_set (ℬ_dead := ℬ \ ℬ')
    (fun A hA B hB => hdead B hB.1 hB.2 A hA)).2
    (hwin.mono Set.Subset.rfl (fun _ ⟨hB, hnot⟩ => by_contra fun hnot' => hnot ⟨hB, hnot'⟩))

/-- Discarding a non-matching left board does not affect the two-player `r`-round game. -/
theorem msGameWins_discard_left {r k : ℕ}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} {A₀ : PebbledStructure.{u, v, w} L k}
    (hdead : ∀ B ∈ ℬ, ¬ MatchingPair A₀ B) :
    MSGameWins L r 𝒜 ℬ ↔ MSGameWins L r (𝒜 \ {A₀}) ℬ := by
  simp only [msGameWins_iff_exists_pattern]
  exact exists_congr fun _ => and_congr Iff.rfl (spoilerWinsWithPattern_discard_left hdead)

/-- Discarding a non-matching right board does not affect the two-player `r`-round game. -/
theorem msGameWins_discard_right {r k : ℕ}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} {B₀ : PebbledStructure.{u, v, w} L k}
    (hdead : ∀ A ∈ 𝒜, ¬ MatchingPair A B₀) :
    MSGameWins L r 𝒜 ℬ ↔ MSGameWins L r 𝒜 (ℬ \ {B₀}) := by
  simp only [msGameWins_iff_exists_pattern]
  exact exists_congr fun _ => and_congr Iff.rfl (spoilerWinsWithPattern_discard_right hdead)

/-! ### Prefix characterization, strategy extension, and the Fundamental Theorem -/

/-- For a vocabulary with finitely many relation and constant symbols and no higher-arity function
symbols, Spoiler wins the multi-structural game on `(𝒜, ℬ)` with pattern `P` if and only if there
is a separating prenex formula with quantifier prefix `P`. -/
theorem spoilerWinsWithPattern_iff_exists_hasPrefix
    [HasNoHigherFunctions L] [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {P : List Quantifier} {k : ℕ} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    SpoilerWinsWithPattern L P 𝒜 ℬ ↔
      ∃ φ : L.BoundedFormula Empty k, HasPrefix P φ ∧ Separates φ 𝒜 ℬ := by
  induction P generalizing k with
  | nil =>
    rw [spoilerWinsWithPattern_nil_iff]
    constructor
    · intro h
      let S : Set (Set (AtomFact L k)) := Set.range fun A : 𝒜 => atomicType A.val
      have : Finite S := inferInstance
      let φ : L.BoundedFormula Empty k :=
        BoundedFormula.iSup fun T : S => atomicDiagramFormula T.val
      refine ⟨φ, .qf (isQF_iSup _ fun T => isQF_atomicDiagramFormula T.val), ?_, ?_⟩
      · intro A hA
        rw [PebbledStructure.satisfies_iSup_iff]
        refine ⟨⟨atomicType A, ⟨⟨A, hA⟩, rfl⟩⟩, ?_⟩
        exact (satisfies_atomicDiagramFormula (atomicType A) A).2 rfl
      · intro B hB hsat
        rw [PebbledStructure.satisfies_iSup_iff] at hsat
        obtain ⟨⟨T, ⟨⟨A, hA⟩, rfl⟩⟩, hT⟩ := hsat
        have heq : atomicType B = atomicType A :=
          (satisfies_atomicDiagramFormula (atomicType A) B).1 hT
        exact h A hA B hB (matchingPair_iff_atomicType_eq.2 heq.symm)
    · rintro ⟨φ, hpre, hA, hB⟩ A hAm B hBm hmatch
      cases hpre with
      | qf hqf => exact hB B hBm ((hmatch.satisfies_iff_of_isQF hqf).1 (hA A hAm))
  | cons q P ih =>
    cases q with
    | ex =>
      rw [spoilerWinsWithPattern_ex_iff]
      constructor
      · rintro ⟨move, hnext⟩
        obtain ⟨ψ, hpre, hsepA, hsepB⟩ := ih.1 hnext
        refine ⟨ψ.ex, .ex hpre, ?_, ?_⟩
        · intro A hA
          rw [PebbledStructure.satisfies_ex_iff]
          exact ⟨move ⟨A, hA⟩, hsepA _ ⟨⟨A, hA⟩, rfl⟩⟩
        · intro B hB hsat
          rw [PebbledStructure.satisfies_ex_iff] at hsat
          obtain ⟨b, hb⟩ := hsat
          exact hsepB _ ⟨B, hB, b, rfl⟩ hb
      · rintro ⟨φ, hpre, hsepA, hsepB⟩
        cases hpre with
        | @ex _ _ ψ hpre' =>
          have hchoice : ∀ A : 𝒜, ∃ a : A.val.carrier, (A.val.addPebble a).Satisfies ψ := fun A =>
            (PebbledStructure.satisfies_ex_iff A.val ψ).1 (hsepA A.val A.property)
          choose move hmove using hchoice
          refine ⟨move, ih.2 ⟨ψ, hpre', ?_, ?_⟩⟩
          · rintro A' ⟨A, rfl⟩
            exact hmove A
          · rintro B' ⟨B, hB, b, rfl⟩ hsat
            exact hsepB B hB ((PebbledStructure.satisfies_ex_iff B ψ).2 ⟨b, hsat⟩)
    | all =>
      rw [spoilerWinsWithPattern_all_iff]
      constructor
      · rintro ⟨move, hnext⟩
        obtain ⟨ψ, hpre, hsepA, hsepB⟩ := ih.1 hnext
        refine ⟨ψ.all, .all hpre, ?_, ?_⟩
        · intro A hA
          rw [PebbledStructure.satisfies_all_iff]
          exact fun a => hsepA _ ⟨A, hA, a, rfl⟩
        · intro B hB hsat
          rw [PebbledStructure.satisfies_all_iff] at hsat
          exact hsepB _ ⟨⟨B, hB⟩, rfl⟩ (hsat (move ⟨B, hB⟩))
      · rintro ⟨φ, hpre, hsepA, hsepB⟩
        cases hpre with
        | @all _ _ ψ hpre' =>
          have hchoice : ∀ B : ℬ, ∃ b : B.val.carrier, ¬ (B.val.addPebble b).Satisfies ψ := by
            intro B
            have hnot := hsepB B.val B.property
            rw [PebbledStructure.satisfies_all_iff, not_forall] at hnot
            exact hnot
          choose move hmove using hchoice
          refine ⟨move, ih.2 ⟨ψ, hpre', ?_, ?_⟩⟩
          · rintro A' ⟨A, hA, a, rfl⟩
            exact (PebbledStructure.satisfies_all_iff A ψ).1 (hsepA A hA) a
          · rintro B' ⟨B, rfl⟩
            exact hmove B

/-- Pull a fixed-pattern strategy back along a pebble-reindexing map `σ : Fin k → Fin k'`. -/
def PatternStrategy.pullback : ∀ {k k' : ℕ} {P : List Quantifier}
    (σ : Fin k → Fin k')
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')},
    (∀ A ∈ 𝒜', A.reind σ ∈ 𝒜) → (∀ B ∈ ℬ', B.reind σ ∈ ℬ) →
    PatternStrategy L P 𝒜 ℬ → PatternStrategy L P 𝒜' ℬ'
  | _, _, [], _, _, _, _, _, _, _, .nil => .nil
  | _, _, .ex :: _, σ, _, _, _, _, hA, hB, .ex move next =>
      .ex (fun A => move ⟨A.val.reind σ, hA A.val A.property⟩)
        (next.pullback (PebbledStructure.liftIndexMap σ)
          (by
            rintro _ ⟨A, rfl⟩
            exact ⟨⟨A.val.reind σ, hA A.val A.property⟩,
              PebbledStructure.reind_addPebble σ A.val (move ⟨A.val.reind σ, hA A.val A.property⟩)⟩)
          (by
            rintro _ ⟨B, hBm, b, rfl⟩
            exact ⟨B.reind σ, hB B hBm, b, PebbledStructure.reind_addPebble σ B b⟩))
  | _, _, .all :: _, σ, _, _, _, _, hA, hB, .all move next =>
      .all (fun B => move ⟨B.val.reind σ, hB B.val B.property⟩)
        (next.pullback (PebbledStructure.liftIndexMap σ)
          (by
            rintro _ ⟨A, hAm, a, rfl⟩
            exact ⟨A.reind σ, hA A hAm, a, PebbledStructure.reind_addPebble σ A a⟩)
          (by
            rintro _ ⟨B, rfl⟩
            exact ⟨⟨B.val.reind σ, hB B.val B.property⟩,
              PebbledStructure.reind_addPebble σ B.val (move ⟨B.val.reind σ,
                hB B.val B.property⟩)⟩))

private def liftIndexMapIter {k k' : ℕ} (σ : Fin k → Fin k') :
    ∀ (r : ℕ), Fin (k + r) → Fin (k' + r)
  | 0 => σ
  | r + 1 => PebbledStructure.liftIndexMap (liftIndexMapIter σ r)

private theorem liftIndexMapIter_succ {k k' : ℕ} (σ : Fin k → Fin k') (r : ℕ) :
    ∀ i : Fin (k + 1 + r),
      (liftIndexMapIter (PebbledStructure.liftIndexMap σ) r i).val =
        (liftIndexMapIter σ (r + 1) (Fin.cast (by omega) i)).val := by
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro i
    induction i using Fin.lastCases with
    | last =>
      have hcast : Fin.cast (by omega) (Fin.last (k + 1 + r)) = Fin.last (k + (r + 1)) := by
        ext; simp
      change (PebbledStructure.liftIndexMap (liftIndexMapIter (PebbledStructure.liftIndexMap σ) r)
        (Fin.last (k + 1 + r))).val =
        (PebbledStructure.liftIndexMap (liftIndexMapIter σ (r + 1))
          (Fin.cast (by omega) (Fin.last (k + 1 + r)))).val
      rw [hcast, PebbledStructure.liftIndexMap_last, PebbledStructure.liftIndexMap_last]
      simp only [Fin.val_last]
      omega
    | cast j =>
      have hcast : Fin.cast (show k + 1 + (r + 1) = k + (r + 1 + 1) by omega) (Fin.castSucc j) =
          Fin.castSucc (Fin.cast (show k + 1 + r = k + (r + 1) by omega) j) := by
        ext; simp
      change (PebbledStructure.liftIndexMap (liftIndexMapIter (PebbledStructure.liftIndexMap σ) r)
        (Fin.castSucc j)).val =
        (PebbledStructure.liftIndexMap (liftIndexMapIter σ (r + 1))
          (Fin.cast (show k + 1 + (r + 1) = k + (r + 1 + 1) by omega) (Fin.castSucc j))).val
      rw [hcast, PebbledStructure.liftIndexMap_castSucc, PebbledStructure.liftIndexMap_castSucc,
        Fin.val_castSucc, Fin.val_castSucc]
      exact ih j

private theorem castCount_reind_liftIndexMap {k k' r : ℕ} (σ : Fin k → Fin k')
    (h1 : k + 1 + r = k + (r + 1)) (h2 : k' + 1 + r = k' + (r + 1))
    (A : PebbledStructure.{u, v, w} L (k' + 1 + r)) :
    (A.castCount h2).reind (liftIndexMapIter σ (r + 1)) =
      (A.reind (liftIndexMapIter (PebbledStructure.liftIndexMap σ) r)).castCount h1 :=
  PebbledStructure.castCount_reind h1 h2 _ _ (fun i => by
    have h := liftIndexMapIter_succ σ r (Fin.cast h1.symm i)
    have hi : Fin.cast h1 (Fin.cast h1.symm i) = i := by ext; simp
    simpa only [hi] using h.symm) A

private theorem PatternStrategy.finalLeft_pullback_reind :
    ∀ {k k' : ℕ} {P : List Quantifier} (σ : Fin k → Fin k')
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')}
      (hA : ∀ A ∈ 𝒜', A.reind σ ∈ 𝒜) (hB : ∀ B ∈ ℬ', B.reind σ ∈ ℬ)
      (𝒮 : PatternStrategy L P 𝒜 ℬ)
      {A' : PebbledStructure.{u, v, w} L (k' + P.length)},
      A' ∈ (𝒮.pullback σ hA hB).finalLeft →
        A'.reind (liftIndexMapIter σ P.length) ∈ 𝒮.finalLeft
  | _, _, [], _, _, _, _, _, hA, _, .nil, _, hmem => hA _ hmem
  | _, _, .ex :: P, σ, _, _, _, _, hA, hB, .ex _ next, _, hmem => by
    change _ ∈ PebbledStructure.castCount _ '' _ at hmem
    obtain ⟨A₁, hA₁, rfl⟩ := hmem
    have hrec := next.finalLeft_pullback_reind (PebbledStructure.liftIndexMap σ) _ _ hA₁
    have hstep := castCount_reind_liftIndexMap (r := P.length) σ (by omega) (by omega) A₁
    exact ⟨_, hrec, hstep.symm⟩
  | _, _, .all :: P, σ, _, _, _, _, hA, hB, .all _ next, _, hmem => by
    change _ ∈ PebbledStructure.castCount _ '' _ at hmem
    obtain ⟨A₁, hA₁, rfl⟩ := hmem
    have hrec := next.finalLeft_pullback_reind (PebbledStructure.liftIndexMap σ) _ _ hA₁
    have hstep := castCount_reind_liftIndexMap (r := P.length) σ (by omega) (by omega) A₁
    exact ⟨_, hrec, hstep.symm⟩

private theorem PatternStrategy.finalRight_pullback_reind :
    ∀ {k k' : ℕ} {P : List Quantifier} (σ : Fin k → Fin k')
      {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
      {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')}
      (hA : ∀ A ∈ 𝒜', A.reind σ ∈ 𝒜) (hB : ∀ B ∈ ℬ', B.reind σ ∈ ℬ)
      (𝒮 : PatternStrategy L P 𝒜 ℬ)
      {B' : PebbledStructure.{u, v, w} L (k' + P.length)},
      B' ∈ (𝒮.pullback σ hA hB).finalRight →
        B'.reind (liftIndexMapIter σ P.length) ∈ 𝒮.finalRight
  | _, _, [], _, _, _, _, _, _, hB, .nil, _, hmem => hB _ hmem
  | _, _, .ex :: P, σ, _, _, _, _, hA, hB, .ex _ next, _, hmem => by
    change _ ∈ PebbledStructure.castCount _ '' _ at hmem
    obtain ⟨B₁, hB₁, rfl⟩ := hmem
    have hrec := next.finalRight_pullback_reind (PebbledStructure.liftIndexMap σ) _ _ hB₁
    have hstep := castCount_reind_liftIndexMap (r := P.length) σ (by omega) (by omega) B₁
    exact ⟨_, hrec, hstep.symm⟩
  | _, _, .all :: P, σ, _, _, _, _, hA, hB, .all _ next, _, hmem => by
    change _ ∈ PebbledStructure.castCount _ '' _ at hmem
    obtain ⟨B₁, hB₁, rfl⟩ := hmem
    have hrec := next.finalRight_pullback_reind (PebbledStructure.liftIndexMap σ) _ _ hB₁
    have hstep := castCount_reind_liftIndexMap (r := P.length) σ (by omega) (by omega) B₁
    exact ⟨_, hrec, hstep.symm⟩

/-- Pulling back a winning strategy along any pebble-reindexing map preserves winning. -/
theorem PatternStrategy.isWinning_pullback {k k' : ℕ} {P : List Quantifier} (σ : Fin k → Fin k')
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    {𝒜' ℬ' : Set (PebbledStructure.{u, v, w} L k')}
    (hA : ∀ A ∈ 𝒜', A.reind σ ∈ 𝒜) (hB : ∀ B ∈ ℬ', B.reind σ ∈ ℬ)
    {𝒮 : PatternStrategy L P 𝒜 ℬ} (h𝒮 : 𝒮.IsWinning) :
    (𝒮.pullback σ hA hB).IsWinning := fun _ hAm _ hBm hm =>
  h𝒮 _ (𝒮.finalLeft_pullback_reind σ hA hB hAm)
    _ (𝒮.finalRight_pullback_reind σ hA hB hBm) (hm.reind _)

/-- Extending a fixed-pattern strategy `𝒮` along any super-pattern `List.Sublist P₁ P` by playing
dummy moves at the inserted rounds. -/
noncomputable def PatternStrategy.extend : ∀ {k : ℕ} {P₁ P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)},
    List.Sublist P₁ P → PatternStrategy L P₁ 𝒜 ℬ → PatternStrategy L P 𝒜 ℬ
  | _, P₁, [], _, _, hsub, 𝒮 =>
    match P₁, 𝒮, hsub with
    | [], .nil, _ => .nil
    | _ :: _, _, hsub => absurd hsub (by simp)
  | _, P₁, q :: P, 𝒜, ℬ, hsub, 𝒮 =>
    let := Classical.dec (List.Sublist P₁ P)
    if h : List.Sublist P₁ P then
      match q with
      | .ex =>
        .ex (fun A => A.val.nonempty.some)
          ((𝒮.pullback Fin.castSucc
            (by rintro _ ⟨A, rfl⟩; rw [PebbledStructure.reind_castSucc_addPebble]; exact A.property)
            (by
              rintro _ ⟨B, hB, _, rfl⟩
              rw [PebbledStructure.reind_castSucc_addPebble]
              exact hB)).extend h)
      | .all =>
        .all (fun B => B.val.nonempty.some)
          ((𝒮.pullback Fin.castSucc
            (by
              rintro _ ⟨A, hA, _, rfl⟩
              rw [PebbledStructure.reind_castSucc_addPebble]
              exact hA)
            (by
              rintro _ ⟨B, rfl⟩
              rw [PebbledStructure.reind_castSucc_addPebble]
              exact B.property)).extend h)
    else
      match P₁, 𝒮, hsub, h with
      | [], _, _, h => absurd (List.nil_sublist P) h
      | .ex :: P₁', .ex move next, hsub, h =>
        match q, hsub, h with
        | .ex, hsub, h =>
          have h' : List.Sublist P₁' P := by
            cases hsub with
            | cons _ h1 => exact absurd h1 h
            | cons_cons _ h1 => exact h1
          .ex move (next.extend h')
        | .all, hsub, h =>
          absurd (by cases hsub with | cons _ h1 => exact h1) h
      | .all :: P₁', .all move next, hsub, h =>
        match q, hsub, h with
        | .all, hsub, h =>
          have h' : List.Sublist P₁' P := by
            cases hsub with
            | cons _ h1 => exact absurd h1 h
            | cons_cons _ h1 => exact h1
          .all move (next.extend h')
        | .ex, hsub, h =>
          absurd (by cases hsub with | cons _ h1 => exact h1) h

/-- Extending a winning strategy along any super-pattern `List.Sublist P₁ P` preserves winning. -/
theorem PatternStrategy.isWinning_extend : ∀ {k : ℕ} {P₁ P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hsub : List.Sublist P₁ P) {𝒮 : PatternStrategy L P₁ 𝒜 ℬ},
    𝒮.IsWinning → (𝒮.extend hsub).IsWinning
  | _, P₁, [], _, _, hsub, 𝒮, hwin => by
    cases P₁ with
    | nil => cases 𝒮; exact hwin
    | cons _ _ => exact absurd hsub (by simp)
  | _, P₁, q :: P, 𝒜, ℬ, hsub, 𝒮, hwin => by
    dsimp only [PatternStrategy.extend]
    split_ifs with h
    · cases q with
      | ex =>
        rw [PatternStrategy.isWinning_ex_iff]
        exact PatternStrategy.isWinning_extend h (𝒮.isWinning_pullback _ _ _ hwin)
      | all =>
        rw [PatternStrategy.isWinning_all_iff]
        exact PatternStrategy.isWinning_extend h (𝒮.isWinning_pullback _ _ _ hwin)
    · cases P₁ with
      | nil => exact absurd (List.nil_sublist P) h
      | cons q₁ P₁' =>
        cases 𝒮 with
        | ex move next =>
          cases q with
          | ex =>
            change (PatternStrategy.ex move (next.extend _)).IsWinning
            rw [PatternStrategy.isWinning_ex_iff]
            exact PatternStrategy.isWinning_extend _
              ((PatternStrategy.isWinning_ex_iff move next).1 hwin)
          | all => exact absurd (by cases hsub with | cons _ h1 => exact h1) h
        | all move next =>
          cases q with
          | all =>
            change (PatternStrategy.all move (next.extend _)).IsWinning
            rw [PatternStrategy.isWinning_all_iff]
            exact PatternStrategy.isWinning_extend _
              ((PatternStrategy.isWinning_all_iff move next).1 hwin)
          | ex => exact absurd (by cases hsub with | cons _ h1 => exact h1) h

/-- If Spoiler wins with pattern `P₁` and `List.Sublist P₁ P`, then Spoiler also wins with
pattern `P`. -/
theorem SpoilerWinsWithPattern.of_sublist {k : ℕ} {P₁ P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)}
    (hsub : List.Sublist P₁ P) (h : SpoilerWinsWithPattern L P₁ 𝒜 ℬ) :
    SpoilerWinsWithPattern L P 𝒜 ℬ := by
  obtain ⟨⟨𝒮, h𝒮⟩⟩ := h
  exact ⟨⟨𝒮.extend hsub, 𝒮.isWinning_extend hsub h𝒮⟩⟩

/-- **Fundamental Theorem of Multi-Structural Games**: for a vocabulary with finitely many relation
and constant symbols and no higher-arity function symbols, Spoiler has a winning strategy in the
`r`-round multi-structural game on `(𝒜, ℬ)` if and only if there is a first-order formula with at
most `r` quantifiers separating `𝒜` and `ℬ`. -/
theorem msGameWins_iff_exists_quantifierCount_le
    [HasNoHigherFunctions L] [Finite (Σ l, L.Relations l)] [Finite L.Constants]
    {r k : ℕ} {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    MSGameWins L r 𝒜 ℬ ↔
      ∃ φ : L.BoundedFormula Empty k, quantifierCount φ ≤ r ∧ Separates φ 𝒜 ℬ := by
  rw [msGameWins_iff_exists_pattern]
  constructor
  · rintro ⟨P, hlen, hwin⟩
    obtain ⟨φ, hpre, hsep⟩ := spoilerWinsWithPattern_iff_exists_hasPrefix.1 hwin
    exact ⟨φ, by rw [hpre.quantifierCount_eq, hlen], hsep⟩
  · rintro ⟨φ, hcnt, hsep⟩
    obtain ⟨P₁, hpre, hlen₁⟩ := exists_hasPrefix_toPrenex φ
    have hsep' : Separates φ.toPrenex 𝒜 ℬ := by
      refine ⟨fun A hA => (A.satisfies_toPrenex_iff φ).2 (hsep.1 A hA),
        fun B hB h => hsep.2 B hB ((B.satisfies_toPrenex_iff φ).1 h)⟩
    have hwin₁ : SpoilerWinsWithPattern L P₁ 𝒜 ℬ :=
      spoilerWinsWithPattern_iff_exists_hasPrefix.2 ⟨φ.toPrenex, hpre, hsep'⟩
    let P : List Quantifier := P₁ ++ List.replicate (r - P₁.length) .ex
    have hsub : List.Sublist P₁ P := List.sublist_append_left P₁ _
    refine ⟨P, ?_, hwin₁.of_sublist hsub⟩
    simp only [P, List.length_append, List.length_replicate]
    omega

/-! ### Parallel Play Lemmas -/

private def PatternStrategy.exMove {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    PatternStrategy L (.ex :: P) 𝒜 ℬ → ∀ A : 𝒜, A.val.carrier
  | .ex m _ => m

private def PatternStrategy.exNext {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    (𝒮 : PatternStrategy L (.ex :: P) 𝒜 ℬ) →
      PatternStrategy L P { A' | ∃ A : 𝒜, A' = A.val.addPebble (𝒮.exMove A) } (obliviousExtend ℬ)
  | .ex _ n => n

private def PatternStrategy.allMove {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    PatternStrategy L (.all :: P) 𝒜 ℬ → ∀ B : ℬ, B.val.carrier
  | .all m _ => m

private def PatternStrategy.allNext {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} :
    (𝒮 : PatternStrategy L (.all :: P) 𝒜 ℬ) →
      PatternStrategy L P (obliviousExtend 𝒜) { B' | ∃ B : ℬ, B' = B.val.addPebble (𝒮.allMove B) }
  | .all _ n => n

private theorem PatternStrategy.finalLeft_exNext {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (𝒮 : PatternStrategy L (.ex :: P) 𝒜 ℬ) :
    𝒮.finalLeft = PebbledStructure.castCount (by simp; omega) '' 𝒮.exNext.finalLeft := by
  cases 𝒮; rfl

private theorem PatternStrategy.finalLeft_allNext {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (𝒮 : PatternStrategy L (.all :: P) 𝒜 ℬ) :
    𝒮.finalLeft = PebbledStructure.castCount (by simp; omega) '' 𝒮.allNext.finalLeft := by
  cases 𝒮; rfl

private theorem PatternStrategy.finalRight_exNext {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (𝒮 : PatternStrategy L (.ex :: P) 𝒜 ℬ) :
    𝒮.finalRight = PebbledStructure.castCount (by simp; omega) '' 𝒮.exNext.finalRight := by
  cases 𝒮; rfl

private theorem PatternStrategy.finalRight_allNext {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : Set (PebbledStructure.{u, v, w} L k)} (𝒮 : PatternStrategy L (.all :: P) 𝒜 ℬ) :
    𝒮.finalRight = PebbledStructure.castCount (by simp; omega) '' 𝒮.allNext.finalRight := by
  cases 𝒮; rfl

/-- Combine a family of fixed-pattern strategies having the same pattern `P` on partitions
`𝒜 = ⋃ i, 𝒜 i` and `ℬ = ⋃ i, ℬ i` into a single strategy on `(⋃ i, 𝒜 i, ⋃ i, ℬ i)`. -/
noncomputable def PatternStrategy.combine {ι : Type*} :
    ∀ {k : ℕ} {P : List Quantifier}
      {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)},
      (∀ i, PatternStrategy L P (𝒜 i) (ℬ i)) →
      PatternStrategy L P (⋃ i, 𝒜 i) (⋃ i, ℬ i)
  | _, [], _, _, _ => .nil
  | _, .ex :: _, 𝒜, ℬ, 𝒮 =>
    let move : ∀ A : ↥(⋃ i, 𝒜 i), A.val.carrier := fun A =>
      let i := (Set.mem_iUnion.1 A.property).choose
      have hAi : A.val ∈ 𝒜 i := (Set.mem_iUnion.1 A.property).choose_spec
      (𝒮 i).exMove ⟨A.val, hAi⟩
    have hAsub : { A' | ∃ A : ↥(⋃ i, 𝒜 i), A' = A.val.addPebble (move A) } ⊆
        ⋃ i, { A' | ∃ A : 𝒜 i, A' = A.val.addPebble ((𝒮 i).exMove A) } := by
      rintro A' ⟨A, rfl⟩
      let i := (Set.mem_iUnion.1 A.property).choose
      have hAi : A.val ∈ 𝒜 i := (Set.mem_iUnion.1 A.property).choose_spec
      exact Set.mem_iUnion.2 ⟨i, ⟨A.val, hAi⟩, rfl⟩
    have hBsub : obliviousExtend (⋃ i, ℬ i) ⊆ ⋃ i, obliviousExtend (ℬ i) := by
      rintro B' ⟨B, hB, b, rfl⟩
      obtain ⟨i, hBi⟩ := Set.mem_iUnion.1 hB
      exact Set.mem_iUnion.2 ⟨i, B, hBi, b, rfl⟩
    .ex move ((PatternStrategy.combine fun i => (𝒮 i).exNext).restrict hAsub hBsub)
  | _, .all :: _, 𝒜, ℬ, 𝒮 =>
    let move : ∀ B : ↥(⋃ i, ℬ i), B.val.carrier := fun B =>
      let i := (Set.mem_iUnion.1 B.property).choose
      have hBi : B.val ∈ ℬ i := (Set.mem_iUnion.1 B.property).choose_spec
      (𝒮 i).allMove ⟨B.val, hBi⟩
    have hAsub : obliviousExtend (⋃ i, 𝒜 i) ⊆ ⋃ i, obliviousExtend (𝒜 i) := by
      rintro A' ⟨A, hA, a, rfl⟩
      obtain ⟨i, hAi⟩ := Set.mem_iUnion.1 hA
      exact Set.mem_iUnion.2 ⟨i, A, hAi, a, rfl⟩
    have hBsub : { B' | ∃ B : ↥(⋃ i, ℬ i), B' = B.val.addPebble (move B) } ⊆
        ⋃ i, { B' | ∃ B : ℬ i, B' = B.val.addPebble ((𝒮 i).allMove B) } := by
      rintro B' ⟨B, rfl⟩
      let i := (Set.mem_iUnion.1 B.property).choose
      have hBi : B.val ∈ ℬ i := (Set.mem_iUnion.1 B.property).choose_spec
      exact Set.mem_iUnion.2 ⟨i, ⟨B.val, hBi⟩, rfl⟩
    .all move ((PatternStrategy.combine fun i => (𝒮 i).allNext).restrict hAsub hBsub)

private theorem PatternStrategy.finalLeft_combine_subset {ι : Type*} :
    ∀ {k : ℕ} {P : List Quantifier}
      {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)}
      (𝒮 : ∀ i, PatternStrategy L P (𝒜 i) (ℬ i)),
      (PatternStrategy.combine 𝒮).finalLeft ⊆ ⋃ i, (𝒮 i).finalLeft
  | _, [], _, _, 𝒮 => by
    intro A hA
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hA
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    cases 𝒮 i
    exact hi
  | _, .ex :: _, _, _, 𝒮 => by
    intro A' hA'
    change A' ∈ PebbledStructure.castCount _ '' _ at hA'
    obtain ⟨A₁, hA₁, rfl⟩ := hA'
    have hsub := PatternStrategy.finalLeft_restrict_subset _ _ _ hA₁
    have hrec := PatternStrategy.finalLeft_combine_subset (fun i => (𝒮 i).exNext) hsub
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hrec
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    rw [(𝒮 i).finalLeft_exNext]
    exact ⟨A₁, hi, rfl⟩
  | _, .all :: _, _, _, 𝒮 => by
    intro A' hA'
    change A' ∈ PebbledStructure.castCount _ '' _ at hA'
    obtain ⟨A₁, hA₁, rfl⟩ := hA'
    have hsub := PatternStrategy.finalLeft_restrict_subset _ _ _ hA₁
    have hrec := PatternStrategy.finalLeft_combine_subset (fun i => (𝒮 i).allNext) hsub
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hrec
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    rw [(𝒮 i).finalLeft_allNext]
    exact ⟨A₁, hi, rfl⟩

private theorem PatternStrategy.finalRight_combine_subset {ι : Type*} :
    ∀ {k : ℕ} {P : List Quantifier}
      {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)}
      (𝒮 : ∀ i, PatternStrategy L P (𝒜 i) (ℬ i)),
      (PatternStrategy.combine 𝒮).finalRight ⊆ ⋃ i, (𝒮 i).finalRight
  | _, [], _, _, 𝒮 => by
    intro B hB
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hB
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    cases 𝒮 i
    exact hi
  | _, .ex :: _, _, _, 𝒮 => by
    intro B' hB'
    change B' ∈ PebbledStructure.castCount _ '' _ at hB'
    obtain ⟨B₁, hB₁, rfl⟩ := hB'
    have hsub := PatternStrategy.finalRight_restrict_subset _ _ _ hB₁
    have hrec := PatternStrategy.finalRight_combine_subset (fun i => (𝒮 i).exNext) hsub
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hrec
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    rw [(𝒮 i).finalRight_exNext]
    exact ⟨B₁, hi, rfl⟩
  | _, .all :: _, _, _, 𝒮 => by
    intro B' hB'
    change B' ∈ PebbledStructure.castCount _ '' _ at hB'
    obtain ⟨B₁, hB₁, rfl⟩ := hB'
    have hsub := PatternStrategy.finalRight_restrict_subset _ _ _ hB₁
    have hrec := PatternStrategy.finalRight_combine_subset (fun i => (𝒮 i).allNext) hsub
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hrec
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    rw [(𝒮 i).finalRight_allNext]
    exact ⟨B₁, hi, rfl⟩

/-- Combining a family of winning same-pattern strategies wins whenever no cross-subgame final
boards form a matching pair. -/
theorem parallelPlay_family {ι : Type*} {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)}
    (𝒮 : ∀ i, PatternStrategy L P (𝒜 i) (ℬ i))
    (hwin : ∀ i, (𝒮 i).IsWinning)
    (hcross : ∀ i j, i ≠ j →
      ∀ A ∈ (𝒮 i).finalLeft, ∀ B ∈ (𝒮 j).finalRight, ¬ MatchingPair A B) :
    SpoilerWinsWithPattern L P (⋃ i, 𝒜 i) (⋃ i, ℬ i) := by
  refine ⟨⟨PatternStrategy.combine 𝒮, fun A hA B hB => ?_⟩⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (PatternStrategy.finalLeft_combine_subset 𝒮 hA)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (PatternStrategy.finalRight_combine_subset 𝒮 hB)
  by_cases hij : i = j
  · subst hij
    exact hwin i A hi B hj
  · exact hcross i j hij A hi B hj

/-- **Parallel Play Lemma**: if `𝒜 = 𝒜₁ ∪ 𝒜₂` and `ℬ = ℬ₁ ∪ ℬ₂` and Spoiler has winning strategies
`𝒮₁`, `𝒮₂` for `(𝒜₁, ℬ₁)` and `(𝒜₂, ℬ₂)` with the same pattern `P` such that at the end of the
sub-games no board from `𝒜₁` matches one from `ℬ₂` and no board from `𝒜₂` matches one from `ℬ₁`,
then Spoiler wins `(𝒜, ℬ)` with pattern `P`. -/
theorem parallelPlay {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (𝒮₁ : PatternStrategy L P 𝒜₁ ℬ₁) (𝒮₂ : PatternStrategy L P 𝒜₂ ℬ₂)
    (hwin₁ : 𝒮₁.IsWinning) (hwin₂ : 𝒮₂.IsWinning)
    (hcross₁₂ : ∀ A ∈ 𝒮₁.finalLeft, ∀ B ∈ 𝒮₂.finalRight, ¬ MatchingPair A B)
    (hcross₂₁ : ∀ A ∈ 𝒮₂.finalLeft, ∀ B ∈ 𝒮₁.finalRight, ¬ MatchingPair A B) :
    SpoilerWinsWithPattern L P (𝒜₁ ∪ 𝒜₂) (ℬ₁ ∪ ℬ₂) := by
  let 𝒜 : Bool → Set (PebbledStructure L k) := fun b => if b then 𝒜₁ else 𝒜₂
  let ℬ : Bool → Set (PebbledStructure L k) := fun b => if b then ℬ₁ else ℬ₂
  let 𝒮 : ∀ b : Bool, PatternStrategy L P (𝒜 b) (ℬ b) := fun b =>
    match b with | true => 𝒮₁ | false => 𝒮₂
  have hAeq : 𝒜₁ ∪ 𝒜₂ = ⋃ b, 𝒜 b := by
    ext x; simp [𝒜, or_comm]
  have hBeq : ℬ₁ ∪ ℬ₂ = ⋃ b, ℬ b := by
    ext x; simp [ℬ, or_comm]
  rw [hAeq, hBeq]
  refine parallelPlay_family 𝒮 (fun b => by cases b <;> assumption) ?_
  rintro (_ | _) (_ | _) hne
  · exact absurd rfl hne
  · exact hcross₂₁
  · exact hcross₁₂
  · exact absurd rfl hne

/-- **Generalized Parallel Play Lemma (extended-strategy form)**: combining `ι`-indexed sub-games
whose patterns `Pᵢ` are subsequences of `P`, assuming no cross-pair matches at the end of the
`P`-extended sub-games. -/
theorem generalizedParallelPlay_of_extended {ι : Type*} {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)}
    {Pᵢ : ι → List Quantifier}
    (hsub : ∀ i, List.Sublist (Pᵢ i) P)
    (𝒮 : ∀ i, PatternStrategy L (Pᵢ i) (𝒜 i) (ℬ i))
    (hwin : ∀ i, (𝒮 i).IsWinning)
    (hcross : ∀ i j, i ≠ j →
      ∀ A ∈ ((𝒮 i).extend (hsub i)).finalLeft,
      ∀ B ∈ ((𝒮 j).extend (hsub j)).finalRight, ¬ MatchingPair A B) :
    SpoilerWinsWithPattern L P (⋃ i, 𝒜 i) (⋃ i, ℬ i) :=
  parallelPlay_family (fun i => (𝒮 i).extend (hsub i))
    (fun i => (𝒮 i).isWinning_extend (hsub i) (hwin i)) hcross

/-- **Generalized Parallel Play Lemma (pre-separated form)**: when boards from `𝒜 i` and `ℬ j`
(`i ≠ j`) already fail to form a matching pair before the sub-games begin, any winning strategies
with patterns `List.Sublist Pᵢ P` combine into a winning strategy on `(⋃ i, 𝒜 i, ⋃ i, ℬ i)` with
pattern `P`. -/
theorem generalizedParallelPlay {ι : Type*} {k : ℕ} {P : List Quantifier}
    {𝒜 ℬ : ι → Set (PebbledStructure.{u, v, w} L k)}
    (hsub : ∀ i, ∃ Pᵢ : List Quantifier,
      List.Sublist Pᵢ P ∧ SpoilerWinsWithPattern L Pᵢ (𝒜 i) (ℬ i))
    (hcross : ∀ i j, i ≠ j → ∀ A ∈ 𝒜 i, ∀ B ∈ ℬ j, ¬ MatchingPair A B) :
    SpoilerWinsWithPattern L P (⋃ i, 𝒜 i) (⋃ i, ℬ i) := by
  choose Pᵢ hPsub hwin using hsub
  have h𝒮 : ∀ i, ∃ 𝒮 : PatternStrategy L (Pᵢ i) (𝒜 i) (ℬ i), 𝒮.IsWinning := fun i =>
    let ⟨⟨𝒮, h⟩⟩ := hwin i; ⟨𝒮, h⟩
  choose 𝒮 h𝒮win using h𝒮
  refine generalizedParallelPlay_of_extended hPsub 𝒮 h𝒮win fun i j hij A' hA' B' hB' hm => ?_
  obtain ⟨A, hA, hdescA⟩ := ((𝒮 i).extend (hPsub i)).finalLeft_isDescendant hA'
  obtain ⟨B, hB, hdescB⟩ := ((𝒮 j).extend (hPsub j)).finalRight_isDescendant hB'
  exact hcross i j hij A hA B hB (hdescA.matchingPair_of_descendant hdescB hm)

/-- Two-way pre-separated parallel play with a common pattern `P`: if `(𝒜₁, ℬ₁)` and `(𝒜₂, ℬ₂)`
are cross-non-matching and both winnable with pattern `P`, then `(𝒜₁ ∪ 𝒜₂, ℬ₁ ∪ ℬ₂)` is winnable
with pattern `P`. -/
theorem parallelPlay_preseparated {k : ℕ} {P : List Quantifier}
    {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : Set (PebbledStructure.{u, v, w} L k)}
    (hwin₁ : SpoilerWinsWithPattern L P 𝒜₁ ℬ₁)
    (hwin₂ : SpoilerWinsWithPattern L P 𝒜₂ ℬ₂)
    (h12 : ∀ A ∈ 𝒜₁, ∀ B ∈ ℬ₂, ¬ MatchingPair A B)
    (h21 : ∀ A ∈ 𝒜₂, ∀ B ∈ ℬ₁, ¬ MatchingPair A B) :
    SpoilerWinsWithPattern L P (𝒜₁ ∪ 𝒜₂) (ℬ₁ ∪ ℬ₂) := by
  let 𝒜f : Bool → Set (PebbledStructure L k) := fun b => cond b 𝒜₁ 𝒜₂
  let ℬf : Bool → Set (PebbledStructure L k) := fun b => cond b ℬ₁ ℬ₂
  have hA : 𝒜₁ ∪ 𝒜₂ ⊆ ⋃ i, 𝒜f i := by
    rintro A (h | h)
    · exact Set.mem_iUnion.2 ⟨true, h⟩
    · exact Set.mem_iUnion.2 ⟨false, h⟩
  have hB : ℬ₁ ∪ ℬ₂ ⊆ ⋃ i, ℬf i := by
    rintro B (h | h)
    · exact Set.mem_iUnion.2 ⟨true, h⟩
    · exact Set.mem_iUnion.2 ⟨false, h⟩
  refine (generalizedParallelPlay (𝒜 := 𝒜f) (ℬ := ℬf) (P := P)
    (fun i => by cases i with | true => exact ⟨P, List.Sublist.refl _, hwin₁⟩
                              | false => exact ⟨P, List.Sublist.refl _, hwin₂⟩)
    (fun i j hij A hA' B hB' => by
      cases i <;> cases j
      · exact (hij rfl).elim
      · exact h21 A hA' B hB'
      · exact h12 A hA' B hB'
      · exact (hij rfl).elim)).mono hA hB

end Cslib.Logics.FirstOrder.MultiStructural
