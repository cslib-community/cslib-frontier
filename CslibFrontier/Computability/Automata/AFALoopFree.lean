/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.AFA
public import CslibFrontier.Computability.Languages.StarFree
import CslibFrontier.Computability.Automata.AFAEquations

/-!
# Loop-free AFA

An AFA is *loop-free* if there is a total order on its states such that no state depends on
itself or on a smaller state [Yu1997, §3.4, p. 79]. Yu's Theorem 3.5, citing [110], states that a
regular language is star-free iff it is accepted by a loop-free AFA.

The "if" direction holds (`AFA.IsLoopFree.isStarFree_accepts`): the words on which a state
computes `true` are, apart from the empty word, of the form `a v` where `v` lies in a Boolean
combination of the languages of larger states, so by induction from the largest state downwards
they are star-free.

The "only if" direction fails for the AFA of [Yu1997, §2.3.1]. A state reads the first letter of
the remaining input and combines the results of the states on the rest. In a loop-free AFA the
largest state therefore sees only the first letter, the next state only the first two letters,
and so on: whether a loop-free AFA with `n` states accepts a word depends only on the first `n`
letters of the word (`AFA.IsLoopFree.mem_accepts_iff_of_take_eq`). The words containing a given
letter `a` form a star-free language. For any second letter `b`, a loop-free AFA with `n` states
would have to distinguish `bⁿ a` from `bⁿ⁺¹`, despite their identical first `n` letters
(`AFA.not_isLoopFree_accepts_eq_setOf_mem`).

## Main definitions

* `AFA.DependsOnly`: the functions of a state depend only on the results of a set of states.
* `AFA.IsLoopFree`: the states can be ranked injectively so that each state depends only on
  states of larger rank.

## Main results

* `AFA.IsLoopFree.isStarFree_accepts`: a loop-free AFA with finitely many states over a finite
  alphabet accepts a star-free language [Yu1997, Theorem 3.5, "if" part].
* `AFA.IsLoopFree.mem_accepts_iff_of_take_eq`: acceptance by a loop-free AFA with `n` states
  depends only on the first `n` letters.
* `AFA.not_isLoopFree_accepts_eq_setOf_mem`, `Cslib.Language.IsStarFree.setOf_mem`: the "only if"
  part of [Yu1997, Theorem 3.5] fails over any alphabet with two letters.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace AFA

open Cslib.Language

variable {α σ : Type*} (A : AFA α σ)

/-- The functions `g q a` of the state `q` depend only on the results of the states in `S`. -/
def DependsOnly (q : σ) (S : Set σ) : Prop :=
  ∀ a u v, (∀ i ∈ S, i ∈ u ↔ i ∈ v) → (A.g q a u ↔ A.g q a v)

/-- A *loop-free* AFA [Yu1997, §3.4, p. 79]: there is a total order on the states, given by an
injective rank, such that no state depends on itself or on a smaller state. -/
def IsLoopFree : Prop :=
  ∃ r : σ → ℕ, Function.Injective r ∧ ∀ j, A.DependsOnly j {i | r j < r i}

namespace IsLoopFree

variable {A}

/-- The states of larger rank than `j`. -/
private def above (r : σ → ℕ) (j : σ) : Set σ := {i | r j < r i}

private theorem ncard_above_lt [Finite σ] (r : σ → ℕ) {i j : σ} (h : r j < r i) :
    (above r i).ncard < (above r j).ncard :=
  Set.ncard_lt_ncard ⟨fun _ hk => lt_trans h hk, fun hsub => (lt_irrefl (r i)) (hsub h)⟩

/-- A state `j` with fewer than `m` larger states computes the same result on two words with the
same first `m` letters. -/
private theorem mem_evalVec_iff_of_take_eq [Finite σ] {r : σ → ℕ}
    (hr : ∀ j, A.DependsOnly j {i | r j < r i}) (m : ℕ) :
    ∀ j, (above r j).ncard < m → ∀ w w' : List α, w.take m = w'.take m →
      (j ∈ A.evalVec w A.accept ↔ j ∈ A.evalVec w' A.accept) := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj w w' hww'
    rcases w with _ | ⟨a, v⟩ <;> rcases w' with _ | ⟨a', v'⟩
    · rfl
    · simp at hww'
    · simp at hww'
    · simp only [List.take_succ_cons, List.cons.injEq] at hww'
      obtain ⟨rfl, hvv'⟩ := hww'
      simp only [mem_evalVec_cons]
      refine hr j a _ _ fun i hi => ih i ?_ v v' hvv'
      exact (ncard_above_lt r hi).trans_le (by omega)

/-- Whether a loop-free AFA with `n` states accepts a word depends only on the first `n` letters
of the word. -/
theorem mem_accepts_iff_of_take_eq [Finite σ] (hA : A.IsLoopFree) {w w' : List α}
    (h : w.take (Nat.card σ) = w'.take (Nat.card σ)) : w ∈ A.accepts ↔ w' ∈ A.accepts := by
  obtain ⟨r, -, hr⟩ := hA
  refine mem_evalVec_iff_of_take_eq hr _ A.start ?_ w w' h
  rw [← Set.ncard_univ]
  exact Set.ncard_lt_ncard ⟨Set.subset_univ _, fun hsub =>
    lt_irrefl (r A.start) (hsub (Set.mem_univ A.start))⟩

private theorem isStarFree_stateLang [Finite α] [Finite σ] {r : σ → ℕ}
    (hr : ∀ j, A.DependsOnly j {i | r j < r i}) (m : ℕ) :
    ∀ j, (above r j).ncard < m → IsStarFree (A.stateLang j) := by
  classical
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
  intro j hj
  have hi : ∀ i, r j < r i → IsStarFree (A.stateLang i) := fun i hi =>
    ih i ((ncard_above_lt r hi).trans_le (by omega))
  -- the words `v` with `g j a (A.evalVec v A.accept)`
  let K : α → _root_.Language α := fun a =>
    ⨆ S : {S : Set σ // S ⊆ above r j ∧ A.g j a S},
      ⨅ i : above r j, if i.val ∈ S.val then A.stateLang i else (A.stateLang i)ᶜ
  have hK : ∀ a, IsStarFree (K a) := fun a =>
    IsStarFree.iSup fun S => IsStarFree.iInf fun i => by
      split_ifs
      · exact hi i i.property
      · exact (hi i i.property).compl
  have hite : ∀ (P : Prop) [Decidable P] (X : _root_.Language α) (v : List α),
      v ∈ (if P then X else Xᶜ) ↔ (P ↔ v ∈ X) := by
    intro P _ X v
    split_ifs with h
    · exact ⟨fun hv => iff_of_true h hv, fun e => e.mp h⟩
    · exact ⟨fun hv => iff_of_false h hv, fun e hv => h (e.mpr hv)⟩
  have hmemK : ∀ a v, v ∈ K a ↔ A.g j a (A.evalVec v A.accept) := by
    intro a v
    simp only [K, _root_.Language.mem_iSup]
    constructor
    · rintro ⟨⟨S, hS, hg⟩, hv⟩
      exact (hr j a _ _ fun i hi' => (hite _ _ _).mp (Set.mem_iInter.mp hv ⟨i, hi'⟩)).mp hg
    · intro hg
      refine ⟨⟨A.evalVec v A.accept ∩ above r j, Set.inter_subset_right,
        (hr j a _ (A.evalVec v A.accept ∩ above r j) fun i hi' =>
          ⟨fun h => ⟨h, hi'⟩, fun h => h.1⟩).mp hg⟩, Set.mem_iInter.mpr fun i => ?_⟩
      exact (@hite _ (Classical.propDecidable _) (A.stateLang i) v).mpr
        ⟨fun h => h.1, fun h => ⟨h, i.property⟩⟩
  have heq : A.stateLang j = (if j ∈ A.accept then 1 else 0) + ⨆ a, {[a]} * K a := by
    ext w
    rw [_root_.Language.mem_add, _root_.Language.mem_iSup]
    rcases w with _ | ⟨a, v⟩
    · change j ∈ A.accept ↔ _
      split_ifs with hj
      · exact iff_of_true hj (Or.inl rfl)
      · refine iff_of_false hj ?_
        rintro (h | ⟨a, ⟨_, rfl, _, _, h⟩⟩)
        · exact h
        · simp at h
    · constructor
      · exact fun h => Or.inr ⟨a, _root_.Language.mem_mul.mpr ⟨[a], rfl, v, (hmemK a v).mpr h, rfl⟩⟩
      · rintro (h | ⟨b, h⟩)
        · split_ifs at h
          · exact absurd h (by simp [_root_.Language.mem_one])
          · exact h.elim
        · obtain ⟨_, rfl, v', hv', h⟩ := _root_.Language.mem_mul.mp h
          simp only [List.singleton_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact (hmemK _ _).mp hv'
  rw [heq]
  refine IsStarFree.add ?_ (IsStarFree.iSup fun a => (IsStarFree.char a).mul (hK a))
  split_ifs
  exacts [IsStarFree.one, IsStarFree.zero]

/-- **Loop-free AFA accept star-free languages** [Yu1997, §3.4, Theorem 3.5, "if" part]: a
loop-free AFA with finitely many states over a finite alphabet accepts a star-free language. -/
theorem isStarFree_accepts [Finite α] [Finite σ] (hA : A.IsLoopFree) : IsStarFree A.accepts := by
  obtain ⟨r, -, hr⟩ := hA
  exact isStarFree_stateLang hr _ A.start (Nat.lt_succ_self _)

end IsLoopFree

/-- The "only if" part of [Yu1997, §3.4, Theorem 3.5] fails: over an alphabet with two letters
`a ≠ b`, no loop-free AFA with finitely many states accepts the star-free language of words
containing `a` (`Cslib.Language.IsStarFree.setOf_mem`). -/
theorem not_isLoopFree_accepts_eq_setOf_mem [Finite σ] {a b : α} (hab : a ≠ b) {A : AFA α σ}
    (hA : A.IsLoopFree) : A.accepts ≠ {w | a ∈ w} := by
  intro h
  have key := hA.mem_accepts_iff_of_take_eq
    (w := List.replicate (Nat.card σ) b ++ [a]) (w' := List.replicate (Nat.card σ + 1) b)
    (by rw [List.take_left' (by simp), List.take_replicate, min_eq_left (by omega)])
  have h1 : List.replicate (Nat.card σ) b ++ [a] ∈ A.accepts := by
    rw [h]
    exact List.mem_append_right _ (List.mem_singleton_self a)
  have h2 := key.mp h1
  rw [h] at h2
  exact hab (List.eq_of_mem_replicate h2)

end AFA
