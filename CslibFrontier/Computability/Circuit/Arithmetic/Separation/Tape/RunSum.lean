/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ClauseSum
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Tape.Run
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ListProd
import Mathlib.Tactic.DeriveFintype

/-!
# Run certificates as a finite-domain clause sum

Encodes matched-run certificates `Tape.Good` as assignments `Tape.RunAssignment` on a finite domain
`Tape.RunVar` with weighted step clauses (`Tape.RunStep`) and forbidding consistency clauses
(`Tape.RunRule`), bounds the cardinalities of variables, values, and clauses (`Tape.RunVar.card_le`,
`Tape.RunStep.card_le`, `Tape.RunRule.card_le`), and proves that at the code of an input the
domain clause sum equals the automaton value (`Tape.runVal_eq_domainClauseSum`).

## Main definitions

* `Tape.RunVar`, `Tape.RunVar.Dom`, `Tape.RunAssignment`, `Tape.RunBit`: finite-domain certificate
  variables and one-hot bits.
* `Tape.RunStep`, `Tape.RunRule`, `Tape.stepLits`, `Tape.ruleLits`, `Tape.RunRule.InForce`,
  `Tape.RespectsRules`, `Tape.runLits`, `Tape.runWeights`: step and consistency clauses.

## Main results

* `Tape.respectsRules_iff_good`, `Tape.prod_stepLits`, `Tape.prod_ruleLits`: equivalence with
  `Tape.Good` and clause-product evaluations.
* `Tape.Ch.card`, `Tape.card_letter_le`, `Tape.RunVar.card_le`, `Tape.card_sigma_dom_le`,
  `Tape.RunStep.card_le`, `Tape.RunRule.card_le`, `Tape.length_wordOf_ofFn`: cardinality bounds.
* `Tape.existsUnique_good`, `Tape.runVal_eq_domainClauseSum`: uniqueness of certificates and
  automaton value as a domain clause sum.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  modules `Nc.RunSum`, `Nc.RunCount`, and `Nc.RunVal`
-/

/-! ## Run certificates as a finite-domain assignment -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

open Finset

variable {F : Type*} [CommSemiring F] {Γ S Q : Type} [DecidableEq Γ] [DecidableEq S]
  [DecidableEq Q]
  {n t M N : ℕ}

/-- The hidden variables of a certificate: a letter for every step, a state for every time, a place
for every channel and time, and a content for every tape cell. -/
inductive RunVar (S : Type) (n t M : ℕ) where
  /-- the letter of step `τ` -/
  | letter (τ : Fin t)
  /-- the state at time `τ` -/
  | state (τ : Fin (t + 1))
  /-- the place of channel `z` at time `τ` -/
  | place (z : Ch S (Fin n)) (τ : Fin (t + 1))
  /-- the content of cell `p` of tape `s` -/
  | content (s : S) (p : Fin M)
  deriving DecidableEq, Fintype

/-- `RunVar` as a sum. -/
@[expose] def RunVar.equivSum (S : Type) (n t M : ℕ) :
    RunVar S n t M ≃ Fin t ⊕ Fin (t + 1) ⊕ (Ch S (Fin n) × Fin (t + 1)) ⊕ (S × Fin M) where
  toFun
    | .letter τ => .inl τ
    | .state τ => .inr (.inl τ)
    | .place z τ => .inr (.inr (.inl (z, τ)))
    | .content s p => .inr (.inr (.inr (s, p)))
  invFun
    | .inl τ => .letter τ
    | .inr (.inl τ) => .state τ
    | .inr (.inr (.inl (z, τ))) => .place z τ
    | .inr (.inr (.inr (s, p))) => .content s p
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

omit [DecidableEq S] in
theorem RunVar.card [Fintype S] : Fintype.card (RunVar S n t M) =
    t + (t + 1) + (2 * Fintype.card S + n) * (t + 1) + Fintype.card S * M := by
  rw [Fintype.card_congr (RunVar.equivSum S n t M)]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_congr (chSumEquiv S (Fin n))]
  ring

/-- The values of the variables: letters, states, places and contents. -/
@[reducible, expose] def RunVar.Dom (Γ Q : Type) : RunVar S n t M → Type
  | .letter _ => Letter S (Fin n) Γ
  | .state _ => Q
  | .place _ _ => Fin M
  | .content _ _ => Option Γ

instance [Fintype Γ] [Fintype S] [Fintype Q] : ∀ d : RunVar S n t M, Fintype (d.Dom Γ Q)
  | .letter _ => inferInstanceAs (Fintype (Letter S (Fin n) Γ))
  | .state _ => inferInstanceAs (Fintype Q)
  | .place _ _ => inferInstanceAs (Fintype (Fin M))
  | .content _ _ => inferInstanceAs (Fintype (Option Γ))

instance : ∀ d : RunVar S n t M, DecidableEq (d.Dom Γ Q)
  | .letter _ => inferInstanceAs (DecidableEq (Letter S (Fin n) Γ))
  | .state _ => inferInstanceAs (DecidableEq Q)
  | .place _ _ => inferInstanceAs (DecidableEq (Fin M))
  | .content _ _ => inferInstanceAs (DecidableEq (Option Γ))

/-- An assignment of the hidden variables. -/
abbrev RunAssignment (Γ S Q : Type) (n t M : ℕ) : Type := ∀ d : RunVar S n t M, d.Dom Γ Q

namespace RunAssignment

variable (g : RunAssignment Γ S Q n t M)

/-- The letters. -/
@[expose] def letter (τ : Fin t) : Letter S (Fin n) Γ := g (.letter τ)
/-- The states. -/
@[expose] def state (τ : Fin (t + 1)) : Q := g (.state τ)
/-- The places. -/
@[expose] def place (z : Ch S (Fin n)) (τ : Fin (t + 1)) : Fin M := g (.place z τ)
/-- The contents. -/
@[expose] def content (s : S) (p : Fin M) : Option Γ := g (.content s p)

end RunAssignment

/-- The bits of the clause sum: the code bits of the input, and the one-hot bits of the hidden
variables. -/
abbrev RunBit (Γ S Q : Type) (n t M N : ℕ) : Type :=
  (Fin N × Option Γ) ⊕ Σ d : RunVar S n t M, d.Dom Γ Q

namespace RunBit

/-- The bit "the letter of step `τ` is `a`". -/
@[expose] def letter (τ : Fin t) (a : Letter S (Fin n) Γ) : RunBit Γ S Q n t M N :=
  .inr ⟨.letter τ, a⟩
/-- The bit "the state at time `τ` is `q`". -/
@[expose] def state (τ : Fin (t + 1)) (q : Q) : RunBit Γ S Q n t M N := .inr ⟨.state τ, q⟩
/-- The bit "the place of `z` at time `τ` is `m`". -/
@[expose] def place (z : Ch S (Fin n)) (τ : Fin (t + 1)) (m : Fin M) : RunBit Γ S Q n t M N :=
  .inr ⟨.place z τ, m⟩
/-- The bit "cell `p` of tape `s` holds `y`". -/
@[expose] def content (s : S) (p : Fin M) (y : Option Γ) : RunBit Γ S Q n t M N :=
  .inr ⟨.content s p, y⟩

variable (x : Fin N × Option Γ → Bool) (g : RunAssignment Γ S Q n t M)

@[simp] theorem elim_letter (τ : Fin t) (a : Letter S (Fin n) Γ) :
    Sum.elim x (Pi.oneHot g) (letter τ a) = decide (g.letter τ = a) := rfl
@[simp] theorem elim_state (τ : Fin (t + 1)) (q : Q) :
    Sum.elim x (Pi.oneHot g) (state τ q) = decide (g.state τ = q) := rfl
@[simp] theorem elim_place (z : Ch S (Fin n)) (τ : Fin (t + 1)) (m : Fin M) :
    Sum.elim x (Pi.oneHot g) (place z τ m) = decide (g.place z τ = m) := rfl
@[simp] theorem elim_content (s : S) (p : Fin M) (y : Option Γ) :
    Sum.elim x (Pi.oneHot g) (content s p y) = decide (g.content s p = y) := rfl

end RunBit

/-- The weighted clauses: one for every step, letter and pair of states. -/
structure RunStep (Γ S Q : Type) (n t : ℕ) where
  /-- the step -/
  time : Fin t
  /-- the letter read and written -/
  letter : Letter S (Fin n) Γ
  /-- the state before the step -/
  src : Q
  /-- the state after the step -/
  dst : Q
  deriving DecidableEq, Fintype

/-- `RunStep` as a product. -/
@[expose] def RunStep.equivProd (Γ S Q : Type) (n t : ℕ) :
    RunStep Γ S Q n t ≃ Fin t × Letter S (Fin n) Γ × Q × Q where
  toFun r := (r.time, r.letter, r.src, r.dst)
  invFun := fun (time, letter, src, dst) => ⟨time, letter, src, dst⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq Γ] [DecidableEq S] [DecidableEq Q] in
theorem RunStep.card [Fintype Γ] [Fintype S] [Fintype Q] : Fintype.card (RunStep Γ S Q n t) =
    t * (Fintype.card (Letter S (Fin n) Γ) * (Fintype.card Q * Fintype.card Q)) := by
  rw [Fintype.card_congr (RunStep.equivProd Γ S Q n t)]
  simp [Fintype.card_prod]

/-- The literals of a weighted clause: the letter of the step and the two states. -/
@[expose] def stepLits (r : RunStep Γ S Q n t) : List (RunBit Γ S Q n t M N × Bool) :=
  [(.letter r.time r.letter, true), (.state r.time.castSucc r.src, true),
    (.state r.time.succ r.dst, true)]

/-- The forbidding clauses. -/
inductive RunRule (Γ S : Type) (n t M : ℕ) where
  /-- the first state is the initial one -/
  | initState
  /-- the last state is the final one -/
  | finalState
  /-- a starting channel begins at place `0` -/
  | startPlace (z : Ch S (Fin n))
  /-- the place of `z` advances by what step `τ` emits on `z` -/
  | move (z : Ch S (Fin n)) (τ : Fin t) (m : Fin M) (a : Letter S (Fin n) Γ)
  /-- input `j'` starts one place after the end of input `j` -/
  | nextInput (j j' : Fin n) (m : Fin M)
  /-- a tape write agrees with the content -/
  | readTape (s : S) (b : Bool) (τ : Fin t) (γ : Γ) (m : Fin M)
  /-- the cells beyond the last place of a tape side are blank -/
  | blankTape (s : S) (b : Bool) (m p : Fin M)
  /-- an input read agrees with the code -/
  | readInput (j : Fin n) (τ : Fin t) (γ : Γ) (m : Fin M)
  /-- an input ends with the separator -/
  | endInput (j : Fin n) (m : Fin M)
  deriving DecidableEq

/-- `RunRule` as a sum. -/
@[expose] def RunRule.equivSum (Γ S : Type) (n t M : ℕ) :
    RunRule Γ S n t M ≃ Bool ⊕ Ch S (Fin n) ⊕ (Ch S (Fin n) × Fin t × Fin M × Letter S (Fin n) Γ) ⊕
      (Fin n × Fin n × Fin M) ⊕ (S × Bool × Fin t × Γ × Fin M) ⊕ (S × Bool × Fin M × Fin M) ⊕
      (Fin n × Fin t × Γ × Fin M) ⊕ (Fin n × Fin M) where
  toFun
    | .initState => .inl false
    | .finalState => .inl true
    | .startPlace z => .inr (.inl z)
    | .move z τ m a => .inr (.inr (.inl (z, τ, m, a)))
    | .nextInput j j' m => .inr (.inr (.inr (.inl (j, j', m))))
    | .readTape s b τ γ m => .inr (.inr (.inr (.inr (.inl (s, b, τ, γ, m)))))
    | .blankTape s b m p => .inr (.inr (.inr (.inr (.inr (.inl (s, b, m, p))))))
    | .readInput j τ γ m => .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, τ, γ, m)))))))
    | .endInput j m => .inr (.inr (.inr (.inr (.inr (.inr (.inr (j, m)))))))
  invFun
    | .inl false => .initState
    | .inl true => .finalState
    | .inr (.inl z) => .startPlace z
    | .inr (.inr (.inl (z, τ, m, a))) => .move z τ m a
    | .inr (.inr (.inr (.inl (j, j', m)))) => .nextInput j j' m
    | .inr (.inr (.inr (.inr (.inl (s, b, τ, γ, m))))) => .readTape s b τ γ m
    | .inr (.inr (.inr (.inr (.inr (.inl (s, b, m, p)))))) => .blankTape s b m p
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, τ, γ, m))))))) => .readInput j τ γ m
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (j, m))))))) => .endInput j m
  left_inv r := by cases r <;> rfl
  right_inv r := by
    rcases r with (_ | _) | _ | ⟨_, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ |
      ⟨_, _, _, _⟩ | ⟨_, _⟩ <;> rfl

/-- `deriving Fintype` does not see through `Letter`, so the instance comes from `equivSum`. -/
instance [Fintype Γ] [Fintype S] : Fintype (RunRule Γ S n t M) :=
  Fintype.ofEquiv _ (RunRule.equivSum Γ S n t M).symm

omit [DecidableEq Γ] [DecidableEq S] in
theorem RunRule.card [Fintype Γ] [Fintype S] : Fintype.card (RunRule Γ S n t M) =
    2 + (2 * Fintype.card S + n) + (2 * Fintype.card S + n) * (t * (M * Fintype.card
      (Letter S (Fin n) Γ))) + n * (n * M) + Fintype.card S * (2 * (t * (Fintype.card Γ * M))) +
      Fintype.card S * (2 * (M * M)) + n * (t * (Fintype.card Γ * M)) + n * M := by
  rw [Fintype.card_congr (RunRule.equivSum Γ S n t M)]
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_congr (chSumEquiv S (Fin n))]
  ring

/-- The literals of a forbidding clause, for the initial state `i` and the final state `e`. -/
@[expose] def ruleLits (i e : Q) : RunRule Γ S n t M → List (RunBit Γ S Q n t M N × Bool)
  | .initState => [(.state 0 i, false)]
  | .finalState => [(.state (Fin.last t) e, false)]
  | .startPlace z => if h : 0 < M then [(.place z 0 ⟨0, h⟩, false)] else []
  | .move z τ m a => (.place z τ.castSucc m, true) :: (.letter τ a, true) ::
      if h : m.val + (emit [a] z).length < M then [(.place z τ.succ ⟨_, h⟩, false)] else []
  | .nextInput j j' m => (.place (.inp j) (Fin.last t) m, true) ::
      if h : m.val + 1 < M then [(.place (.inp j') 0 ⟨_, h⟩, false)] else []
  | .readTape s b τ γ m =>
      [(.letter τ (some (.tp s b, γ)), true), (.place (.tp s b) τ.castSucc m, true),
        (.content s m (some γ), false)]
  | .blankTape s b m p => [(.place (.tp s b) (Fin.last t) m, true), (.content s p none, false)]
  | .readInput j τ γ m => (.letter τ (some (.inp j, γ)), true) ::
      (.place (.inp j) τ.castSucc m, true) ::
        if h : m.val < N then [(.inl (⟨_, h⟩, some γ), false)] else []
  | .endInput j m => (.place (.inp j) (Fin.last t) m, true) ::
      if h : m.val < N then [(.inl (⟨_, h⟩, none), false)] else []

/-- The forbidding clauses that are in force; the others have weight `1`. -/
@[expose] def RunRule.InForce : RunRule Γ S n t M → Prop
  | .startPlace z => z.start = true
  | .nextInput j j' _ => j'.val = j.val + 1
  | .blankTape _ _ m p => m ≤ p
  | _ => True

instance : DecidablePred (RunRule.InForce (Γ := Γ) (S := S) (n := n) (t := t) (M := M)) := by
  intro r
  cases r <;> unfold RunRule.InForce <;> infer_instance

section Rules

variable (i e : Q) (x : Fin N × Option Γ → Bool) (g : RunAssignment Γ S Q n t M)

/-- No forbidding clause in force has all its literals true. -/
@[expose] def RespectsRules : Prop :=
  ∀ r : RunRule Γ S n t M, r.InForce →
    ¬ ∀ l ∈ ruleLits (N := N) i e r, Sum.elim x (Pi.oneHot g) l.1 = l.2

private theorem good_of_respectsRules (h : RespectsRules i e x g) :
    Good i e x g.letter g.state g.place g.content := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ruleLits, RunRule.InForce] using h .initState trivial
  · simpa [ruleLits, RunRule.InForce] using h .finalState trivial
  · intro z hz
    have hM : 0 < M := (Nat.zero_le _).trans_lt (g.place z 0).isLt
    simpa [ruleLits, hM, Fin.ext_iff] using h (.startPlace z) hz
  · intro z τ
    have := h (.move z τ (g.place z τ.castSucc) (g.letter τ)) trivial
    by_cases hM : (g.place z τ.castSucc).val + (emit [g.letter τ] z).length < M
    · simpa [ruleLits, hM, Fin.ext_iff] using this
    · simp [ruleLits, hM] at this
  · intro j j' hj
    have := h (.nextInput j j' (g.place (.inp j) (Fin.last t))) hj
    by_cases hM : (g.place (.inp j) (Fin.last t)).val + 1 < M
    · simpa [ruleLits, hM, Fin.ext_iff] using this
    · simp [ruleLits, hM] at this
  · intro s b τ γ ho
    simpa [ruleLits, ho] using h (.readTape s b τ γ (g.place (.tp s b) τ.castSucc)) trivial
  · intro s b p hp
    simpa [ruleLits] using h (.blankTape s b (g.place (.tp s b) (Fin.last t)) p) hp
  · intro j τ γ ho
    have := h (.readInput j τ γ (g.place (.inp j) τ.castSucc)) trivial
    by_cases hN : (g.place (.inp j) τ.castSucc).val < N
    · exact ⟨hN, by simpa [ruleLits, ho, hN] using this⟩
    · simp [ruleLits, ho, hN] at this
  · intro j
    have := h (.endInput j (g.place (.inp j) (Fin.last t))) trivial
    by_cases hN : (g.place (.inp j) (Fin.last t)).val < N
    · exact ⟨hN, by simpa [ruleLits, hN] using this⟩
    · simp [ruleLits, hN] at this

private theorem respectsRules_of_good (h : Good i e x g.letter g.state g.place g.content) :
    RespectsRules i e x g := by
  rintro (_ | _ | z | ⟨z, τ, m, a⟩ | ⟨j, j', m⟩ | ⟨s, b, τ, γ, m⟩ | ⟨s, b, m, p⟩ | ⟨j, τ, γ, m⟩ |
    ⟨j, m⟩) hr hl
  · simp [ruleLits, h.first] at hl
  · simp [ruleLits, h.last] at hl
  · have hM : 0 < M := (Nat.zero_le _).trans_lt (g.place z 0).isLt
    exact (by simpa [ruleLits, hM] using hl : _ ≠ _) (Fin.ext (h.zero z hr))
  · simp only [ruleLits, List.forall_mem_cons, RunBit.elim_place, RunBit.elim_letter,
      decide_eq_true_eq] at hl
    obtain ⟨rfl, rfl, hl⟩ := hl
    have hs := h.step z τ
    rw [dite_eq_left (hs ▸ (g.place z τ.succ).isLt)] at hl
    exact (by simpa using hl : _ ≠ _) (Fin.ext hs)
  · simp only [ruleLits, List.forall_mem_cons, RunBit.elim_place, decide_eq_true_eq] at hl
    obtain ⟨rfl, hl⟩ := hl
    have hs := h.link j j' hr
    rw [dite_eq_left (hs ▸ (g.place (.inp j') 0).isLt)] at hl
    exact (by simpa using hl : _ ≠ _) (Fin.ext hs)
  · simp only [ruleLits, List.forall_mem_cons, RunBit.elim_place, RunBit.elim_letter,
      RunBit.elim_content, decide_eq_true_eq, decide_eq_false_iff_not] at hl
    obtain ⟨ho, rfl, hl, -⟩ := hl
    exact hl (h.write s b τ γ ho)
  · simp only [ruleLits, List.forall_mem_cons, RunBit.elim_place, RunBit.elim_content,
      decide_eq_true_eq, decide_eq_false_iff_not] at hl
    obtain ⟨rfl, hl, -⟩ := hl
    exact hl (h.blank s b p hr)
  · simp only [ruleLits, List.forall_mem_cons, RunBit.elim_place, RunBit.elim_letter,
      decide_eq_true_eq] at hl
    obtain ⟨ho, rfl, hl⟩ := hl
    obtain ⟨hN, hx⟩ := h.read j τ γ ho
    simp [dite_eq_left hN, hx] at hl
  · simp only [ruleLits, List.forall_mem_cons, RunBit.elim_place, decide_eq_true_eq] at hl
    obtain ⟨rfl, hl⟩ := hl
    obtain ⟨hN, hx⟩ := h.sep j
    simp [dite_eq_left hN, hx] at hl

/-- **The forbidding clauses check certificates**: an assignment respects the rules in force
exactly when it is a certificate of a run from `i` to `e` on the input with code `x`. -/
theorem respectsRules_iff_good :
    RespectsRules i e x g ↔ Good i e x g.letter g.state g.place g.content :=
  ⟨good_of_respectsRules i e x g, respectsRules_of_good i e x g⟩

end Rules

/-- The literals of all clauses. -/
@[expose] def runLits (i e : Q) :
    RunStep Γ S Q n t ⊕ RunRule Γ S n t M → List (RunBit Γ S Q n t M N × Bool) :=
  Sum.elim stepLits (ruleLits i e)

/-- The weights of all clauses: the matrix entry of a step, and `0` for a rule in force. -/
@[expose] def runWeights (mu : Letter S (Fin n) Γ → Matrix Q Q F) :
    RunStep Γ S Q n t ⊕ RunRule Γ S n t M → F :=
  Sum.elim (fun r => mu r.letter r.src r.dst) fun r => if r.InForce then 0 else 1

/-- **The weighted clauses carry the matrix entries** of the run of the assignment. -/
theorem prod_stepLits [Fintype Γ] [Fintype S] [Fintype Q] (mu : Letter S (Fin n) Γ → Matrix Q Q F)
    (x : Fin N × Option Γ → Bool) (g : RunAssignment Γ S Q n t M) :
    (∏ r : RunStep Γ S Q n t, if ∀ l ∈ stepLits (M := M) (N := N) r,
        Sum.elim x (Pi.oneHot g) l.1 = l.2 then mu r.letter r.src r.dst else 1) =
      ∏ τ, mu (g.letter τ) (g.state τ.castSucc) (g.state τ.succ) := by
  rw [← (RunStep.equivProd Γ S Q n t).symm.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun τ _ => ?_
  rw [prod_eq_single (g.letter τ, g.state τ.castSucc, g.state τ.succ)]
  · exact ite_eq_left (by simp [stepLits, RunStep.equivProd])
  · rintro ⟨a, q, q'⟩ _ hne
    refine ite_eq_right fun h => hne ?_
    simp only [stepLits, RunStep.equivProd, Equiv.coe_fn_symm_mk, List.forall_mem_cons,
      RunBit.elim_letter, RunBit.elim_state, decide_eq_true_eq] at h
    rw [h.1, h.2.1, h.2.2.1]
  · exact fun h => absurd (mem_univ _) h

open scoped Classical in
/-- **The forbidding clauses select the certificates**: their product is `1` on a certificate and
`0` otherwise. -/
theorem prod_ruleLits [Fintype Γ] [Fintype S] (i e : Q) (x : Fin N × Option Γ → Bool)
    (g : RunAssignment Γ S Q n t M) :
    (∏ r : RunRule Γ S n t M, if ∀ l ∈ ruleLits i e r, Sum.elim x (Pi.oneHot g) l.1 = l.2 then
      (if r.InForce then (0 : F) else 1) else 1) =
        if Good i e x g.letter g.state g.place g.content then 1 else 0 := by
  split_ifs with hg
  · refine prod_eq_one fun r _ => ?_
    by_cases hr : r.InForce
    · exact ite_eq_right ((respectsRules_iff_good i e x g).2 hg r hr)
    · simp [hr]
  · have hh : ¬ RespectsRules i e x g := mt (respectsRules_iff_good i e x g).1 hg
    unfold RespectsRules at hh
    push Not at hh
    obtain ⟨r, hr, hl⟩ := hh
    exact prod_eq_zero (mem_univ r) (by rw [ite_eq_left hl, ite_eq_left hr])

end Cslib.Circuits.Arithmetic.Separation.Tape

end

/-! ## Cardinality bounds on variables and clauses -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

open Finset

theorem Ch.card (S : Type) [Fintype S] (n : ℕ) :
    Fintype.card (Ch S (Fin n)) = 2 * Fintype.card S + n := by
  rw [Fintype.card_congr (chSumEquiv S (Fin n)), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  ring

variable {Γ S Q : Type} [Fintype Γ] [Fintype S] [Fintype Q] {n t M B : ℕ}

theorem card_letter_le (hΓ : Fintype.card Γ ≤ B) (hS : Fintype.card S ≤ B) (hn : n ≤ B)
    (hB : 1 ≤ B) : Fintype.card (Letter S (Fin n) Γ) ≤ 4 * B ^ 2 := by
  rw [Fintype.card_option, Fintype.card_prod, Ch.card]
  calc (2 * Fintype.card S + n) * Fintype.card Γ + 1 ≤ (2 * B + B) * B + 1 * 1 := by gcongr
    _ ≤ (2 * B + B) * B + B * B := by gcongr
    _ = 4 * B ^ 2 := by ring

theorem RunVar.card_le (hS : Fintype.card S ≤ B) (hn : n ≤ B) (ht : t + 1 ≤ B)
    (hM : M ≤ B) : Fintype.card (RunVar S n t M) ≤ 6 * B ^ 2 := by
  have : 1 ≤ B := by omega
  rw [RunVar.card]
  calc t + (t + 1) + (2 * Fintype.card S + n) * (t + 1) + Fintype.card S * M
      ≤ B * 1 + B * 1 + (2 * B + B) * B + B * B := by gcongr <;> omega
    _ ≤ B * B + B * B + (2 * B + B) * B + B * B := by gcongr
    _ = 6 * B ^ 2 := by ring

/-- The one-hot bits as a sum of products. -/
private def RunVar.equivSigma (Γ S Q : Type) (n t M : ℕ) :
    (Σ d : RunVar S n t M, d.Dom Γ Q) ≃ (Fin t × Letter S (Fin n) Γ) ⊕ (Fin (t + 1) × Q) ⊕
      ((Ch S (Fin n) × Fin (t + 1)) × Fin M) ⊕ ((S × Fin M) × Option Γ) where
  toFun
    | ⟨.letter τ, a⟩ => .inl (τ, a)
    | ⟨.state τ, q⟩ => .inr (.inl (τ, q))
    | ⟨.place z τ, m⟩ => .inr (.inr (.inl ((z, τ), m)))
    | ⟨.content s p, y⟩ => .inr (.inr (.inr ((s, p), y)))
  invFun
    | .inl (τ, a) => ⟨.letter τ, a⟩
    | .inr (.inl (τ, q)) => ⟨.state τ, q⟩
    | .inr (.inr (.inl ((z, τ), m))) => ⟨.place z τ, m⟩
    | .inr (.inr (.inr ((s, p), y))) => ⟨.content s p, y⟩
  left_inv := by rintro ⟨_ | _ | _ | _, _⟩ <;> rfl
  right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) <;> rfl

theorem card_sigma_dom_le
    (hΓ : Fintype.card Γ + 1 ≤ B) (hS : Fintype.card S ≤ B) (hQ : Fintype.card Q ≤ B)
    (hn : n ≤ B) (ht : t + 1 ≤ B) (hM : M ≤ B) :
    Fintype.card (Σ d : RunVar S n t M, d.Dom Γ Q) ≤ 9 * B ^ 3 := by
  have hB : 1 ≤ B := by omega
  have hL := card_letter_le (Γ := Γ) (S := S) (n := n) (by omega) hS hn (by omega)
  have h : Fintype.card (Σ d : RunVar S n t M, d.Dom Γ Q) =
      t * Fintype.card (Letter S (Fin n) Γ) + ((t + 1) * Fintype.card Q +
        (((2 * Fintype.card S + n) * (t + 1)) * M +
          (Fintype.card S * M) * (Fintype.card Γ + 1))) := by
    rw [Fintype.card_congr (RunVar.equivSigma Γ S Q n t M)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Ch.card]
  rw [h]
  calc _ ≤ B * (4 * B ^ 2) + (B * B * 1 + (((2 * B + B) * B) * B + (B * B) * B)) := by
        rw [mul_one]
        gcongr
        omega
    _ ≤ B * (4 * B ^ 2) + (B * B * B + (((2 * B + B) * B) * B + (B * B) * B)) := by gcongr
    _ = 9 * B ^ 3 := by ring

theorem RunStep.card_le (hΓ : Fintype.card Γ + 1 ≤ B) (hS : Fintype.card S ≤ B)
    (hQ : Fintype.card Q ≤ B) (hn : n ≤ B) (ht : t ≤ B) :
    Fintype.card (RunStep Γ S Q n t) ≤ 4 * B ^ 5 := by
  have hL := card_letter_le (Γ := Γ) (S := S) (n := n) (by omega) hS hn (by omega)
  rw [RunStep.card]
  calc _ ≤ B * (4 * B ^ 2 * (B * B)) := by gcongr
    _ = 4 * B ^ 5 := by ring

theorem RunRule.card_le (hΓ : Fintype.card Γ + 1 ≤ B) (hS : Fintype.card S ≤ B) (hn : n ≤ B)
    (ht : t ≤ B) (hM : M ≤ B) : Fintype.card (RunRule Γ S n t M) ≤ 25 * B ^ 5 := by
  have hB : 1 ≤ B := by omega
  have hL := card_letter_le (Γ := Γ) (S := S) (n := n) (by omega) hS hn (by omega)
  have hΓ' : Fintype.card Γ ≤ B := by omega
  have h (k : ℕ) (hk : k ≤ 5 := by decide) : B ^ k ≤ B ^ 5 := Nat.pow_le_pow_right hB hk
  rw [RunRule.card]
  calc _ ≤ 2 + (2 * B + B) + (2 * B + B) * (B * (B * (4 * B ^ 2))) + B * (B * B) +
        B * (2 * (B * (B * B))) + B * (2 * (B * B)) + B * (B * (B * B)) + B * B := by gcongr
    _ = 2 * B ^ 0 + 3 * B ^ 1 + 12 * B ^ 5 + 3 * B ^ 3 + 3 * B ^ 4 + B ^ 2 := by ring
    _ ≤ 25 * B ^ 5 := by
      have : B ^ 0 ≤ B ^ 5 ∧ B ^ 1 ≤ B ^ 5 ∧ B ^ 2 ≤ B ^ 5 ∧ B ^ 3 ≤ B ^ 5 ∧ B ^ 4 ≤ B ^ 5 :=
        ⟨h 0, h 1, h 2, h 3, h 4⟩
      omega

omit [Fintype Γ] in
/-- The total length of the words with their separators. -/
theorem length_wordOf_ofFn (u : Fin n → List Γ) :
    (wordOf (List.ofFn u)).length = (∑ j, (u j).length) + n := by
  rw [length_wordOf, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
  rfl

end Cslib.Circuits.Arithmetic.Separation.Tape

end

/-! ## Automaton value as a domain clause sum -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

open Finset

variable {F : Type*} [CommRing F] {Γ S Q : Type} [DecidableEq Γ] [DecidableEq S] {n t M N : ℕ}

/-- The assignment of the hidden variables made of letters `o`, states `q`, places `P` and
contents `c`. -/
private def RunAssignment.mk (o : Fin t → Letter S (Fin n) Γ) (q : Fin (t + 1) → Q)
    (P : Ch S (Fin n) → Fin (t + 1) → Fin M) (c : S → Fin M → Option Γ) :
    RunAssignment Γ S Q n t M
  | .letter τ => o τ
  | .state τ => q τ
  | .place z τ => P z τ
  | .content s p => c s p

/-- **The certificates of a matched run.** For a matched run `o` with states `q` from `i` to `e`
there is exactly one certificate with these letters and states, and every certificate comes from
such a run. -/
theorem existsUnique_good (i e : Q) (u : Fin n → List Γ) (hM : N + t < M)
    (hN : (wordOf (List.ofFn u)).length ≤ N) (o : Fin t → Letter S (Fin n) Γ)
    (q : Fin (t + 1) → Q) :
    ((Matched (List.ofFn o) u ∧ q 0 = i ∧ q (Fin.last t) = e) →
      ∃! g : RunAssignment Γ S Q n t M, (g.letter = o ∧ g.state = q) ∧
        Good i e (code N u) g.letter g.state g.place g.content) ∧
    ∀ g : RunAssignment Γ S Q n t M, g.letter = o → g.state = q →
      Good i e (code N u) g.letter g.state g.place g.content →
        Matched (List.ofFn o) u ∧ q 0 = i ∧ q (Fin.last t) = e := by
  refine ⟨fun ⟨h, hi, he⟩ => ?_, fun g h1 h2 hg =>
    h1 ▸ h2 ▸ ⟨hg.matched (by omega), hg.first, hg.last⟩⟩
  obtain ⟨P, c, hg⟩ := exists_good hM hN h hi he
  refine existsUnique_of_exists_of_unique ⟨RunAssignment.mk o q P c, ⟨rfl, rfl⟩, hg⟩ ?_
  rintro g g' ⟨⟨a1, a2⟩, hg⟩ ⟨⟨a1', a2'⟩, hg'⟩
  have h1 := a1.trans a1'.symm
  have h2 := a2.trans a2'.symm
  funext d
  rcases d with τ | τ | ⟨z, τ⟩ | ⟨s, p⟩
  · exact congrFun h1 τ
  · exact congrFun h2 τ
  · apply Fin.ext
    change (g.place z τ : ℕ) = g'.place z τ
    rw [hg.place z τ, hg'.place z τ, hg.place_zero, hg'.place_zero, h1]
  · change g.content s p = g'.content s p
    rw [hg.contents s false p, hg'.contents s false p, h1]

open scoped Classical in
/-- **The value of an automaton is a clause sum**: at the code of the input `u`, the clause sum
of the run clauses with the matrix entries of `mu` as weights is the value of `mu` on `u`. -/
theorem runVal_eq_domainClauseSum [Fintype Γ] [Fintype S] [Fintype Q] [DecidableEq Q]
    (mu : Letter S (Fin n) Γ → Matrix Q Q F) (i e : Q) (u : Fin n → List Γ) (hM : N + t < M)
    (hN : (wordOf (List.ofFn u)).length ≤ N) :
    domainClauseSum (runLits (Γ := Γ) (S := S) (n := n) (t := t) (M := M) (N := N) i e)
      (runWeights mu) (code N u) = runVal mu i e t u := by
  have hl : domainClauseSum (runLits (Γ := Γ) (S := S) (n := n) (t := t) (M := M) (N := N) i e)
      (runWeights mu) (code N u) = ∑ g : RunAssignment Γ S Q n t M,
        if Good i e (code N u) g.letter g.state g.place g.content then
          ∏ τ, mu (g.letter τ) (g.state τ.castSucc) (g.state τ.succ) else 0 := by
    unfold domainClauseSum
    refine sum_congr rfl fun (g : RunAssignment Γ S Q n t M) _ => ?_
    rw [Fintype.prod_sum_type, ← mul_boole]
    exact congrArg₂ (· * ·)
      ((prod_congr rfl fun _ _ => by congr).trans (prod_stepLits mu (code N u) g))
      ((prod_congr rfl fun _ _ => by congr).trans (prod_ruleLits (F := F) i e (code N u) g))
  have hr : runVal mu i e t u = ∑ y : (Fin t → Letter S (Fin n) Γ) × (Fin (t + 1) → Q),
      if Matched (List.ofFn y.1) u ∧ y.2 0 = i ∧ y.2 (Fin.last t) = e then
        ∏ τ, mu (y.1 τ) (y.2 τ.castSucc) (y.2 τ.succ) else 0 := by
    unfold runVal
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun o _ => ?_
    by_cases ho : Matched (List.ofFn o) u
    · rw [ite_eq_left ho, List.map_ofFn, Matrix.list_prod_ofFn_apply]
      exact sum_congr rfl fun _ _ => by simp [ho]
    · simp [ho]
  rw [hl, hr, ← sum_filter, ← sum_filter]
  refine sum_bij (fun g _ => (g.letter, g.state)) ?_ ?_ ?_ fun _ _ => rfl
  · exact fun g hg => mem_filter.mpr
      ⟨mem_univ _, (existsUnique_good i e u hM hN _ _).2 g rfl rfl (mem_filter.mp hg).2⟩
  · intro g hg g' hg' heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact ((existsUnique_good i e u hM hN _ _).1
      ((existsUnique_good i e u hM hN _ _).2 g' rfl rfl (mem_filter.mp hg').2)).unique
      ⟨⟨h1, h2⟩, (mem_filter.mp hg).2⟩ ⟨⟨rfl, rfl⟩, (mem_filter.mp hg').2⟩
  · rintro ⟨o, q⟩ hy
    obtain ⟨g, ⟨⟨h1, h2⟩, hg⟩, -⟩ := (existsUnique_good i e u hM hN o q).1 (mem_filter.mp hy).2
    exact ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩, Prod.ext h1 h2⟩

end Cslib.Circuits.Arithmetic.Separation.Tape

end
