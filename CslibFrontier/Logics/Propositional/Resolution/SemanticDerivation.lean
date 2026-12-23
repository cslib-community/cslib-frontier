/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Computability.Communication.Announce

/-!
# Resolution refutations as semantic refutations

Reversing a propositional resolution refutation (`Cslib.Logic.PL.CNF.IsProof`) and mapping each
clause to its set of satisfying assignments yields a semantic refutation
(`Cslib.Logic.PL.CNF.IsProof.isSemanticRefutation`) of the same length in the sense of
[Krajíček, Definition 4.1][Krajicek1997].

Over `n` shared variables, the set of satisfying assignments of a clause has communication
complexity, and monotone communication complexity, at most `⌈log₂ n⌉ + 2`
(`Cslib.Logic.PL.Clause.monotoneCommComplexity_setOf_eval_le`). This is the estimate in the first
proof of Krajíček's interpolation theorem for resolution [Krajíček, Theorem 6.1][Krajicek1997]:
with it, his interpolation theorem for semantic derivations
(`Cslib.Logic.PL.IsSemanticRefutation.exists_circuit_of_commComplexity_le`) turns a refutation with
`k` lines into an interpolant with `k · n ^ O(1)` gates. The direct construction
`Cslib.Logic.PL.CNF.IsProof.exists_interpolant` gives the sharper bound `4 k`.

## Main results

* `Cslib.Logic.PL.CNF.IsProof.isSemanticRefutation`: resolution refutations induce semantic
  refutations of the same length.
* `Cslib.Logic.PL.Clause.monotoneCommComplexity_setOf_eval_le`: the communication complexity of a
  clause [Krajíček, proof of Theorem 6.1][Krajicek1997].

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [J. A. Robinson, *A machine-oriented logic based on the resolution principle*][Robinson1965]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Communication SemanticDerivation

section Refutation

variable {V : Type*} [DecidableEq V]

/-- **Resolution refutations are semantic refutations** [Krajíček, Section 4][Krajicek1997]:
reading a resolution refutation from its first line and sending each clause to its satisfying
assignments gives a semantic refutation with the same number of lines. -/
theorem CNF.IsProof.isSemanticRefutation {φ : CNF V} {ls : List (Clause V)}
    {init : Set (Set (V → Bool))} (h : φ.IsProof ls)
    (hφ : ∀ c ∈ φ, {σ | c.eval σ = true} ∈ init) (hnil : [] ∈ ls) :
    IsSemanticRefutation init fun j : Fin ls.reverse.length => {σ | ls.reverse[j].eval σ = true} :=
  (CNF.isProof_iff_lineProof.1 h).toSemanticRefutation hφ
    (fun _ hr => CNF.resolutionRules_premises_length_le hr)
    (fun _ hr _ hp => CNF.resolutionRules_sound hr hp) hnil (by simp)

end Refutation

/-! ### The communication complexity of a clause -/

variable {X Y Z : Type*}

/-- An assignment satisfies a clause when the clause has a literal true under it on a shared
variable, on a private variable of Alice or on a private variable of Bob. -/
private theorem eval_sumElim_eq_true_iff (c : Clause (X ⊕ (Y ⊕ Z))) (w : X → Bool) (q : Y → Bool)
    (r : Z → Bool) : c.eval (Sum.elim w (Sum.elim q r)) = true ↔
      (∃ i, (Sum.inl i, w i) ∈ c) ∨ (∃ j, (Sum.inr (Sum.inl j), q j) ∈ c) ∨
        ∃ k, (Sum.inr (Sum.inr k), r k) ∈ c := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨⟨v, b⟩, hl, h⟩
    obtain rfl : Sum.elim w (Sum.elim q r) v = b := h
    rcases v with i | j | k
    exacts [Or.inl ⟨i, hl⟩, Or.inr (Or.inl ⟨j, hl⟩), Or.inr (Or.inr ⟨k, hl⟩)]
  · rintro (⟨i, h⟩ | ⟨j, h⟩ | ⟨k, h⟩) <;> exact ⟨_, h, rfl⟩

open Classical in
/-- If `(v, q, r)` falsifies a clause and `u` makes none of its positive shared literals true, then
raising `u` on the shared variables negated in the clause falsifies it with `(q, r)` as well. -/
private theorem eval_raise_eq_false {c : Clause (X ⊕ (Y ⊕ Z))} {u v : X → Bool} {q : Y → Bool}
    {r : Z → Bool} (hv : ¬ c.eval (Sum.elim v (Sum.elim q r)) = true)
    (hu : ∀ i, u i = true → (Sum.inl i, true) ∉ c) :
    ¬ c.eval (Sum.elim (fun i => u i || decide ((Sum.inl i, false) ∈ c)) (Sum.elim q r)) =
      true := by
  rw [eval_sumElim_eq_true_iff, not_or] at hv ⊢
  refine ⟨fun ⟨i, hi⟩ => ?_, hv.2⟩
  by_cases hneg : (Sum.inl i, false) ∈ c
  · simp only [hneg, decide_true, Bool.or_true] at hi
    refine hv.1 ⟨i, ?_⟩
    cases v i
    exacts [hneg, hi]
  · simp only [hneg, decide_false, Bool.or_false] at hi
    cases h : u i <;> rw [h] at hi
    exacts [hneg hi, hu i h hi]

/-- A disjunction of a property of Alice's input and one of Bob's is decided with two bits. -/
private theorem ecomplexity_decides_le_two {α β : Type*} {M : α → β → Prop} (P : α → Prop)
    (Q : β → Prop) (h : ∀ a b, M a b ↔ P a ∨ Q b) :
    Protocol.ecomplexity (Decides M) Set.univ Set.univ ≤ 2 := by
  classical
  refine (Protocol.ecomplexity_le_depth (p := .alice (fun a => decide (P a))
    (.bob (fun b => decide (Q b)) (.output false) (.output true)) (.output true))
    fun a _ b _ => ?_).trans (by simp)
  by_cases hP : P a <;> by_cases hQ : Q b <;> simp [Decides, h, hP, hQ]

private theorem ecomplexity_task3_clause_le [Fintype X] (c : Clause (X ⊕ (Y ⊕ Z))) :
    Protocol.ecomplexity (fun (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool))
      (o : Option X) =>
        ¬ (MemLeft {σ | c.eval σ = true} a b ↔ MemRight {σ | c.eval σ = true} a b) →
        ∃ i, o = some i ∧ a.1 i ≠ b.1 i) Set.univ Set.univ ≤
      (Nat.clog 2 (Fintype.card X) + 2 : ℕ) := by
  classical
  let SX (w : X → Bool) : Prop := ∃ i, (Sum.inl i, w i) ∈ c
  have hL (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool)) :
      MemLeft {σ | c.eval σ = true} a b ↔ SX a.1 ∨ (∃ j, (Sum.inr (Sum.inl j), a.2 j) ∈ c) ∨
        (∃ k, (Sum.inr (Sum.inr k), b.2 k) ∈ c) :=
    eval_sumElim_eq_true_iff _ _ _ _
  have hR (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool)) :
      MemRight {σ | c.eval σ = true} a b ↔ SX b.1 ∨ (∃ j, (Sum.inr (Sum.inl j), a.2 j) ∈ c) ∨
        (∃ k, (Sum.inr (Sum.inr k), b.2 k) ∈ c) :=
    eval_sumElim_eq_true_iff _ _ _ _
  by_cases hX : Nonempty X
  · obtain ⟨pa, hpa, hrunA⟩ := Protocol.exists_run_eq_left (Y := (X → Bool) × (Z → Bool))
      fun a : (X → Bool) × (Y → Bool) => Classical.epsilon fun i => (Sum.inl i, a.1 i) ∈ c
    obtain ⟨pb, hpb, hrunB⟩ := Protocol.exists_run_eq_right (X := (X → Bool) × (Y → Bool))
      fun b : (X → Bool) × (Z → Bool) => Classical.epsilon fun i => (Sum.inl i, b.1 i) ∈ c
    refine (Protocol.ecomplexity_le_depth
      (p := (Protocol.alice (fun a => decide (SX a.1)) pb pa).map some) ?_).trans
      (Nat.cast_le.2 ?_)
    · intro a _ b _ h
      rw [hL, hR] at h
      by_cases hu : SX a.1
      · simp only [Protocol.run_map, Protocol.run_alice, hu, decide_true, Bool.cond_true, hrunA]
        refine ⟨_, rfl, fun he => ?_⟩
        have hi := Classical.epsilon_spec hu
        rw [he] at hi
        exact h (iff_of_true (Or.inl hu) (Or.inl ⟨_, hi⟩))
      · simp only [Protocol.run_map, Protocol.run_alice, hu, decide_false, Bool.cond_false, hrunB]
        have hv : SX b.1 := by_contra fun hv => h (by simp only [hu, hv])
        refine ⟨_, rfl, fun he => ?_⟩
        have hi := Classical.epsilon_spec hv
        rw [← he] at hi
        exact hu ⟨_, hi⟩
    · rw [Protocol.depth_map, Protocol.depth_alice]
      omega
  · have : IsEmpty X := not_nonempty_iff.1 hX
    refine (Protocol.ecomplexity_le_depth (p := .output (none : Option X)) ?_).trans
      (Nat.cast_le.2 (by simp))
    intro a _ b _ h
    refine absurd ?_ h
    rw [hL, hR]
    simp [SX]

/-- **The communication complexity of a clause** [Krajíček, proof of Theorem 6.1][Krajicek1997].
Over `n` shared variables, the set of satisfying assignments of a clause has monotone
communication complexity `MCC_U` at most `⌈log₂ n⌉ + 2`, and hence also communication complexity
`CC` at most `⌈log₂ n⌉ + 2` (`SemanticDerivation.commComplexity_le_monotoneCommComplexity`). -/
theorem Clause.monotoneCommComplexity_setOf_eval_le [Fintype X]
    (c : Clause (X ⊕ (Y ⊕ Z))) :
    monotoneCommComplexity {σ | c.eval σ = true} ≤ (Nat.clog 2 (Fintype.card X) + 2 : ℕ) := by
  classical
  let SX (w : X → Bool) : Prop := ∃ i, (Sum.inl i, w i) ∈ c
  let SY (q : Y → Bool) : Prop := ∃ j, (Sum.inr (Sum.inl j), q j) ∈ c
  let SZ (r : Z → Bool) : Prop := ∃ k, (Sum.inr (Sum.inr k), r k) ∈ c
  have hL (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool)) :
      MemLeft {σ | c.eval σ = true} a b ↔ SX a.1 ∨ SY a.2 ∨ SZ b.2 :=
    eval_sumElim_eq_true_iff _ _ _ _
  have hR (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool)) :
      MemRight {σ | c.eval σ = true} a b ↔ SX b.1 ∨ SY a.2 ∨ SZ b.2 :=
    eval_sumElim_eq_true_iff _ _ _ _
  have h2 : (2 : ℕ∞) ≤ (Nat.clog 2 (Fintype.card X) + 2 : ℕ) := by
    exact_mod_cast Nat.le_add_left 2 _
  refine max_le (max_le (max_le ?_ ?_) (ecomplexity_task3_clause_le c)) ?_
  · exact (ecomplexity_decides_le_two (fun a => SX a.1 ∨ SY a.2) (fun b => SZ b.2)
      fun a b => (hL a b).trans or_assoc.symm).trans h2
  · exact (ecomplexity_decides_le_two (fun a => SY a.2) (fun b => SX b.1 ∨ SZ b.2)
      fun a b => (hR a b).trans or_left_comm).trans h2
  · -- Task 4: Alice names a positive shared literal true under `u`, if there is one.
    obtain ⟨p, hp, hrun⟩ := Protocol.exists_run_eq_left (Y := (X → Bool) × (Z → Bool))
      fun a : (X → Bool) × (Y → Bool) =>
        if h : ∃ i, a.1 i = true ∧ (Sum.inl i, true) ∈ c then some h.choose else none
    have hlog : Nat.clog 2 (Fintype.card (Option X)) ≤ Nat.clog 2 (Fintype.card X) + 2 := by
      rw [Fintype.card_option, Nat.clog_le_iff_le_pow one_lt_two, pow_succ, pow_succ]
      have := Nat.le_pow_clog one_lt_two (Fintype.card X)
      have := Nat.one_le_two_pow (n := Nat.clog 2 (Fintype.card X))
      omega
    refine (Protocol.ecomplexity_le_depth (p := p) ?_).trans (Nat.cast_le.2 (hp.trans hlog))
    intro a _ b _ _ h₂
    rw [hrun]
    split_ifs with h
    · refine ⟨h.choose_spec.1,
        Bool.eq_false_iff.2 fun hb => h₂ ((hR a b).2 (Or.inl ⟨h.choose, ?_⟩))⟩
      rw [hb]
      exact h.choose_spec.2
    · refine ⟨_, ?_, eval_raise_eq_false h₂ fun i hi hc => h ⟨i, hi, hc⟩⟩
      exact fun _ => Bool.left_le_or _ _

end Cslib.Logic.PL
