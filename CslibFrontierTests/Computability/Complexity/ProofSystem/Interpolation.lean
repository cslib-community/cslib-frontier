/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation

/-!
# Tests for feasible interpolation, restriction closure, and weak automatability

Boundary witnesses exercising `SplitCNFInstance.SharedBounded` (positive and negative), binary
`encSplitCNF` encoding length on sparse indices `2 ^ m`, `SplitCNFInstance.toCNF` satisfiability,
`PartitionedCNF` on sparse-index and arbitrary-layout (interleaved, `{4 * v + 1}`) formulas, and
the `PartitionedCNF.IsInterpolant` shared-variable dependence boundary.
-/

namespace CslibFrontierTests.ProofSystemInterpolation

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)], [(.inr 0, false)]]
       right := [[(.inl 0, false)]] } : SplitCNFInstance).SharedBounded := by
  simp [SplitCNFInstance.SharedBounded]

example :
    ¬ ({ shared := 0
         left := [[(.inl 0, true)]]
         right := [] } : SplitCNFInstance).SharedBounded := by
  rintro ⟨hleft, -⟩
  exact Nat.not_lt_zero 0 (hleft [(.inl 0, true)] List.mem_cons_self 0 true List.mem_cons_self)

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)], [(.inr 0, false)]]
       right := [[(.inl 0, false)]] } : SplitCNFInstance).toCNF ∈ UNSAT := by
  intro hsat
  obtain ⟨σ, hσ⟩ := (SplitCNFInstance.toCNF_mem_SAT_iff _).1 hsat
  simp only [CNF.appendShared, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at hσ
  cases hx : σ (.inl 0) <;> cases hy : σ (.inr (.inl 0)) <;>
    simp [CNF.eval, Clause.eval, Literal.eval, hx, hy] at hσ

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)]]
       right := [[(.inl 0, false), (.inr 0, true)]] } : SplitCNFInstance).toCNF ∈ SAT := by
  refine (SplitCNFInstance.toCNF_mem_SAT_iff _).2 ⟨fun _ => true, ?_⟩
  simp only [CNF.appendShared, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true]
  exact ⟨by decide, by decide⟩

/-- Parametric sparse-index witness for binary `encSplitCNF`: for every `m : ℕ`, the instance with
shared variable `2 ^ m` and exclusive bound `shared = 2 ^ m + 1` satisfies `SharedBounded` (while
`shared = 2 ^ m` fails it) and has binary `encSplitCNF` bit length linear in `m` (eliminating the
`Ω(2 ^ m)` unary padding blowup). -/
example (m : ℕ) :
    let sparse : SplitCNFInstance :=
      ⟨2 ^ m + 1, [[(.inl (2 ^ m), true)]], [[(.inl (2 ^ m), false)]]⟩
    let badSparse : SplitCNFInstance :=
      ⟨2 ^ m, [[(.inl (2 ^ m), true)]], [[(.inl (2 ^ m), false)]]⟩
    sparse.SharedBounded ∧
    ¬ badSparse.SharedBounded ∧
    (encSplitCNF sparse).length ≤ 64 * m + 128 := by
  intro sparse badSparse
  refine ⟨by simp [sparse, SplitCNFInstance.SharedBounded], ?_, ?_⟩
  · rintro ⟨hleft, -⟩
    exact Nat.lt_irrefl (2 ^ m)
      (hleft [(.inl (2 ^ m), true)] List.mem_cons_self (2 ^ m) true List.mem_cons_self)
  · have h1 : (encNat (2 ^ m)).length ≤ m + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
    have h2 : (encNat (2 ^ m + 1)).length ≤ m + 2 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ, pow_succ]
      omega
    simp only [sparse, encSplitCNF_apply, encSplitCNFFields, encSplitHalfCNF, encCNFOver,
      encClause, encProd_apply, encList_cons, encList_nil, encSum_inl, encBool_apply,
      List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega

/-- Parametric sparse-index `PartitionedCNF` witness: for every `m : ℕ`,
`P = ⟨[([(2 ^ m, true)], true), ([(2 ^ m, false)], false)]⟩` has 1-element shared variable list
`[2 ^ m]` (width `1`, independent of `2 ^ m`), linear encoding length `O(m)` bounded by
`5 * |encCNF P.toCNF|`, and `P.toCNF ∈ UNSAT`. -/
example (m : ℕ) :
    let P : PartitionedCNF :=
      ⟨[([(2 ^ m, true)], true), ([(2 ^ m, false)], false)]⟩
    P.sharedVars = [2 ^ m] ∧
    P.sharedVars.Nodup ∧
    (encPartitionedCNF P).length ≤ 5 * (encCNF P.toCNF).length ∧
    (encCNF P.toCNF).length ≤ 16 * m + 64 ∧
    P.toCNF ∈ UNSAT := by
  intro P
  have hsh : P.sharedVars = [2 ^ m] := by
    simp [P, PartitionedCNF.sharedVars, PartitionedCNF.left, PartitionedCNF.right,
      CNF.distinctVars, CNF.vars, Cslib.Complexity.selectDistinct]
  refine ⟨hsh, P.nodup_sharedVars, P.length_encPartitionedCNF_le, ?_, ?_⟩
  · have h1 : (encNat (2 ^ m)).length ≤ m + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
    simp only [P, PartitionedCNF.toCNF, encCNF, List.map_cons,
      List.map_nil, encList_cons, encList_nil, encProd_apply, encBool_apply, List.length_append,
      length_delimit, List.length_cons, List.length_nil]
    omega
  · intro hsat
    obtain ⟨σ, hL, hR⟩ := P.toCNF_mem_SAT_iff.1 hsat
    simp only [P, PartitionedCNF.left, PartitionedCNF.right, List.filter_cons, List.filter_nil,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk,
      Bool.or_false, Bool.and_true] at hL hR
    cases h : σ (2 ^ m) <;> simp [h] at hL hR

/-- Arbitrary-layout `PartitionedCNF` witness exercising interleaved `B, A, B, A` clauses whose
variables `{1, 5, 9}` all satisfy `v ≡ 1 (mod 4)`: no `SplitCNFInstance` with a nonempty `right`
clause can represent `P.toCNF` via `splitVarToNat`, yet `P` cleanly classifies `5` as shared
(`.inl 0`), `1` as left-private (`.inr (.inl 1)`), and `9` as right-private (`.inr (.inr 9)`). -/
example :
    let P : PartitionedCNF :=
      ⟨[([(5, false), (9, true)], false),
        ([(1, true), (5, true)], true),
        ([(9, false)], false),
        ([(1, false)], true)]⟩
    P.sharedVars = [5] ∧
    P.classifyVar 5 = .inl 0 ∧
    P.classifyVar 1 = .inr (.inl 1) ∧
    P.classifyVar 9 = .inr (.inr 9) ∧
    (∀ I : SplitCNFInstance, I.toCNF = P.toCNF → ∀ d ∈ I.right, d = []) ∧
    P.toCNF ∈ UNSAT := by
  intro P
  refine ⟨by decide, by decide, by decide, by decide, fun I hI d hd => ?_, ?_⟩
  · by_contra hne
    obtain ⟨⟨v, b⟩, hl⟩ := List.exists_mem_of_ne_nil d hne
    have hd_mem : d.relabel (SplitCNFInstance.splitVarToNat ∘ Sum.map id Sum.inr) ∈ P.toCNF := by
      rw [← hI, SplitCNFInstance.toCNF, CNF.appendShared, CNF.relabel, List.map_append]
      refine List.mem_append_right _ (List.mem_map.2 ⟨d.relabel (Sum.map id Sum.inr),
        List.mem_map_of_mem hd, ?_⟩)
      simp [Clause.relabel, List.map_map, Function.comp_def]
    have hlit : (SplitCNFInstance.splitVarToNat (Sum.map id Sum.inr v), b) ∈
        d.relabel (SplitCNFInstance.splitVarToNat ∘ Sum.map id Sum.inr) :=
      List.mem_map.2 ⟨(v, b), hl, rfl⟩
    have hmod : ∀ c ∈ P.toCNF, ∀ l ∈ c, l.1 % 4 = 1 := by decide
    have h1 := hmod _ hd_mem _ hlit
    cases v with
    | inl i =>
      simp only [Sum.map_inl, id_eq, SplitCNFInstance.splitVarToNat] at h1
      omega
    | inr k =>
      simp only [Sum.map_inr, SplitCNFInstance.splitVarToNat] at h1
      omega
  · intro hsat
    obtain ⟨σ, hL, hR⟩ := P.toCNF_mem_SAT_iff.1 hsat
    cases h1 : σ 1 <;> cases h5 : σ 5 <;> cases h9 : σ 9 <;>
      simp [P, PartitionedCNF.left, PartitionedCNF.right, CNF.eval, Clause.eval, Literal.eval,
        h1, h5, h9] at hL hR

/-- Shared-variable dependence boundary for `PartitionedCNF.IsInterpolant`: on the unsatisfiable
partition `P = ((y ∨ x) ∧ ¬y, ¬x)` with left-private `y = 0` and shared `x = 1`
(`P.sharedVars = [1]`), `fun a => a ⟨0, _⟩` is a valid interpolant (while constant functions are
not), and no function on `Fin P.sharedVars.length → Bool` can represent `P.left.eval` (which reads
the `P.left`-private variable `0`). Likewise, on `Q = (y, z)` with `Q.sharedVars = []`, models of
`Q.left` and `Q.right` agreeing on `Q.sharedVars` (even when disagreeing on private variables)
preclude any `PartitionedCNF.IsInterpolant`. -/
example :
    let P : PartitionedCNF :=
      ⟨[([(0, true), (1, true)], true), ([(0, false)], true), ([(1, false)], false)]⟩
    let Q : PartitionedCNF :=
      ⟨[([(0, true)], true), ([(1, true)], false)]⟩
    P.sharedVars = [1] ∧
    P.toCNF ∈ UNSAT ∧
    (∀ h : 0 < P.sharedVars.length, P.IsInterpolant (fun a => a ⟨0, h⟩)) ∧
    ¬ P.IsInterpolant (fun _ => true) ∧
    ¬ P.IsInterpolant (fun _ => false) ∧
    (¬ ∃ f : (Fin P.sharedVars.length → Bool) → Bool,
      ∀ σ, f (fun i => σ P.sharedVars[i]) = P.left.eval σ) ∧
    ¬ ∃ f, Q.IsInterpolant f := by
  intro P Q
  have hshP : P.sharedVars = [1] := by decide
  have hshQ : Q.sharedVars = [] := by decide
  have hidx (h : 0 < P.sharedVars.length) : P.sharedVars[0]'h = 1 :=
    (List.getElem_eq_iff h).2 (by simp [hshP])
  refine ⟨hshP, ?_, fun h => ⟨fun σ hL => ?_, fun σ hR => ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro hsat
    obtain ⟨σ, hL, hR⟩ := P.toCNF_mem_SAT_iff.1 hsat
    cases h0 : σ 0 <;> cases h1 : σ 1 <;>
      simp [P, PartitionedCNF.left, PartitionedCNF.right, CNF.eval, Clause.eval, Literal.eval,
        h0, h1] at hL hR
  · dsimp only
    rw [Fin.getElem_fin, hidx h]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;>
      simp [P, PartitionedCNF.left, CNF.eval, Clause.eval, Literal.eval, h0, h1] at hL ⊢
  · dsimp only
    rw [Fin.getElem_fin, hidx h]
    cases h1 : σ 1 <;>
      simp [P, PartitionedCNF.right, CNF.eval, Clause.eval, Literal.eval, h1] at hR ⊢
  · intro h
    exact Bool.noConfusion (h.2 (fun _ => false) (by decide))
  · intro h
    exact Bool.noConfusion (h.1 (fun v => decide (v = 1)) (by decide))
  · rintro ⟨f, hf⟩
    let σ₁ : ℕ → Bool := fun _ => true
    let σ₂ : ℕ → Bool := fun v => decide (v = 1)
    have hagree : (fun i : Fin P.sharedVars.length => σ₁ P.sharedVars[i]) =
        fun i => σ₂ P.sharedVars[i] := by
      funext ⟨i, hi⟩
      have hi0 : i = 0 := by
        have : i < 1 := by simpa [hshP] using hi
        omega
      subst hi0
      simp [hidx hi, σ₁, σ₂]
    have heq := (hf σ₁).symm.trans ((congrArg f hagree).trans (hf σ₂))
    have h1 : P.left.eval σ₁ = false := by decide
    have h2 : P.left.eval σ₂ = true := by decide
    exact Bool.noConfusion (h1.symm.trans (heq.trans h2))
  · rintro ⟨f, hf⟩
    let τ₁ : ℕ → Bool := fun v => decide (v = 0)
    let τ₂ : ℕ → Bool := fun v => decide (v = 1)
    have hagree : (fun i : Fin Q.sharedVars.length => τ₁ Q.sharedVars[i]) =
        fun i => τ₂ Q.sharedVars[i] := by
      funext ⟨i, hi⟩
      simp [hshQ] at hi
    have h1 : f (fun i => τ₁ Q.sharedVars[i]) = true := hf.1 τ₁ (by decide)
    have h2 : f (fun i => τ₂ Q.sharedVars[i]) = false := hf.2 τ₂ (by decide)
    exact Bool.noConfusion (h1.symm.trans ((congrArg f hagree).trans h2))

end CslibFrontierTests.ProofSystemInterpolation
