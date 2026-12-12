/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Zero-`Real` Tseitin Extended Resolution (`ER`)

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of Tseitin's Extended Resolution (`ER`) [Tseitin1983],
establishing soundness, factor-`1` inclusion `Resolution ≤ ER`, and refutational completeness.

## Main definitions

* `Cslib.Logic.PL.ER.ExtDef`: Tseitin conjunction extension definition over `V ⊕ ℕ`.
* `Cslib.Logic.PL.ER.ExtDef.clauses`: the three CNF defining clauses of a Tseitin extension.
* `Cslib.Logic.PL.ER.ValidExtSeq`: reverse-chronological freshness predicate for `ER` extensions.
* `Cslib.Logic.PL.ER.RefutableInSize`: size-bounded Extended Resolution refutability.

## Main results

* `Cslib.Logic.PL.ER.refutableInSize_sound_and_complete`: soundness, factor-`1` inclusion
  `Resolution ≤ ER`, and refutational completeness of Extended Resolution.

## References

* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

variable {V : Type*}

namespace ER

/-- Tseitin extension definition introducing fresh atom `Sum.inr idx ↔ (lhs ∧ rhs)` over `V ⊕ ℕ`. -/
structure ExtDef (V : Type*) where
  /-- Fresh extension index in the `ℕ` summand of `V ⊕ ℕ`. -/
  idx : ℕ
  /-- Left input literal of the conjunction. -/
  lhs : Literal (V ⊕ ℕ)
  /-- Right input literal of the conjunction. -/
  rhs : Literal (V ⊕ ℕ)

/-- The three defining clauses of `Sum.inr d.idx ↔ (d.lhs ∧ d.rhs)`. -/
@[expose] def ExtDef.clauses (d : ExtDef V) : CNF (V ⊕ ℕ) :=
  [[(.inr d.idx, false), d.lhs],
   [(.inr d.idx, false), d.rhs],
   [(.inr d.idx, true), d.lhs.negate, d.rhs.negate]]

/-- Reverse-chronological freshness predicate on a list of Tseitin extensions. -/
inductive ValidExtSeq : List (ExtDef V) → Prop where
  /-- Empty extension sequence. -/
  | nil : ValidExtSeq []
  /-- Extend `ds` with fresh `Sum.inr d.idx` absent from `d.lhs`, `d.rhs`, and all of `ds`. -/
  | cons {d : ExtDef V} {ds : List (ExtDef V)} (hds : ValidExtSeq ds)
      (hl : d.lhs.1 ≠ .inr d.idx) (hr : d.rhs.1 ≠ .inr d.idx)
      (hprev : ∀ e ∈ ds, e.idx ≠ d.idx ∧ e.lhs.1 ≠ .inr d.idx ∧ e.rhs.1 ≠ .inr d.idx) :
      ValidExtSeq (d :: ds)

/-- `φ : CNF V` has an Extended Resolution refutation of size `ds.length + ls.length ≤ s`. -/
@[expose] def RefutableInSize [DecidableEq V] (φ : CNF V) (s : ℕ) : Prop :=
  ∃ (ds : List (ExtDef V)) (ls : List (Clause (V ⊕ ℕ))),
    ValidExtSeq ds ∧
      (φ.relabel (Sum.inl : V → V ⊕ ℕ) ++ ds.flatMap ExtDef.clauses).IsProof ls ∧
      [] ∈ ls ∧ ds.length + ls.length ≤ s

private theorem eval_extDef_clauses_update [DecidableEq V] (d : ExtDef V) (σ : V ⊕ ℕ → Bool)
    (hl : d.lhs.1 ≠ .inr d.idx) (hr : d.rhs.1 ≠ .inr d.idx) :
    d.clauses.eval (Function.update σ (.inr d.idx) (d.lhs.eval σ && d.rhs.eval σ)) = true := by
  set τ := Function.update σ (.inr d.idx) (d.lhs.eval σ && d.rhs.eval σ)
  have hτl : d.lhs.eval τ = d.lhs.eval σ := by
    simp only [Literal.eval, τ, Function.update_of_ne hl]
  have hτr : d.rhs.eval τ = d.rhs.eval σ := by
    simp only [Literal.eval, τ, Function.update_of_ne hr]
  have hτi : τ (.inr d.idx) = (d.lhs.eval σ && d.rhs.eval σ) := by
    simp only [τ, Function.update_self]
  simp only [ExtDef.clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Literal.eval_negate, hτl, hτr, hτi]
  cases d.lhs.eval σ <;> cases d.rhs.eval σ <;> rfl

private theorem eval_extDef_clauses_congr (d : ExtDef V) {σ τ : V ⊕ ℕ → Bool}
    (hi : σ (.inr d.idx) = τ (.inr d.idx)) (hl : σ d.lhs.1 = τ d.lhs.1)
    (hr : σ d.rhs.1 = τ d.rhs.1) : d.clauses.eval σ = d.clauses.eval τ := by
  have hle : d.lhs.eval σ = d.lhs.eval τ := by simp only [Literal.eval, hl]
  have hre : d.rhs.eval σ = d.rhs.eval τ := by simp only [Literal.eval, hr]
  simp only [ExtDef.clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Literal.eval_negate, hi, hle, hre]

private theorem exists_eval_validExtSeq {ds : List (ExtDef V)}
    (hds : ValidExtSeq ds) (σ : V → Bool) :
    ∃ τ : V ⊕ ℕ → Bool, (∀ v : V, τ (.inl v) = σ v) ∧
      CNF.eval τ (ds.flatMap ExtDef.clauses) = true := by
  classical
  induction hds with
  | nil =>
    exact ⟨Sum.elim σ (fun _ => false), fun _ => rfl, rfl⟩
  | @cons d ds _ hl hr hprev ih =>
    obtain ⟨τ, hagree, hsat⟩ := ih
    let τ' := Function.update τ (.inr d.idx) (d.lhs.eval τ && d.rhs.eval τ)
    refine ⟨τ', fun v => ?_, ?_⟩
    · simp only [τ', Function.update_of_ne (Sum.inl_ne_inr), hagree v]
    · rw [List.flatMap_cons, CNF.eval_append, Bool.and_eq_true]
      refine ⟨eval_extDef_clauses_update d τ hl hr, ?_⟩
      rw [CNF.eval_flatMap_eq_true_iff] at hsat ⊢
      intro e he
      obtain ⟨hidx, hel, her⟩ := hprev e he
      have hcongr := eval_extDef_clauses_congr e (σ := τ') (τ := τ)
        (Function.update_of_ne (fun h => hidx (Sum.inr.inj h)) _ _)
        (Function.update_of_ne hel _ _)
        (Function.update_of_ne her _ _)
      rw [hcongr]
      exact hsat e he

private theorem isProof_relabel_inl [DecidableEq V] {φ : CNF V} {ls : List (Clause V)}
    (h : φ.IsProof ls) :
    (φ.relabel (Sum.inl : V → V ⊕ ℕ)).IsProof (ls.map (Clause.relabel Sum.inl)) := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih =>
    exact ih.mem (List.mem_map_of_mem hc)
  | @resolvent ls c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    rw [List.map_cons, Clause.relabel_resolvent Sum.inl_injective]
    exact ih.resolvent (.inl v) (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (List.mem_map.2 ⟨(v, true), hv₁, rfl⟩) (List.mem_map.2 ⟨(v, false), hv₂, rfl⟩)

/-- Soundness, factor-`1` inclusion `Resolution ≤ ER`, and refutational completeness of `ER`. -/
theorem refutableInSize_sound_and_complete [DecidableEq V] {φ : CNF V} :
    (∀ s : ℕ, RefutableInSize φ s → ¬ φ.Satisfiable) ∧
      (∀ s : ℕ, φ.RefutableInSize s → RefutableInSize φ s) ∧
      ((∃ s : ℕ, RefutableInSize φ s) ↔ ¬ φ.Satisfiable) := by
  have hsound : ∀ s : ℕ, RefutableInSize φ s → ¬ φ.Satisfiable := by
    rintro s ⟨ds, ls, hds, hls, hnil, -⟩ ⟨σ, hσ⟩
    obtain ⟨τ, hagree, hsat⟩ := exists_eval_validExtSeq hds σ
    have hcomp : τ ∘ Sum.inl = σ := funext hagree
    have hsatφ : (φ.relabel Sum.inl).eval τ = true := by
      rw [CNF.eval_relabel, hcomp]
      exact hσ
    have hsatall : (φ.relabel Sum.inl ++ ds.flatMap ExtDef.clauses).eval τ = true := by
      rw [CNF.eval_append, hsatφ, hsat]
      rfl
    exact (hls.derives hnil).not_satisfiable ⟨τ, hsatall⟩
  have hofRes : ∀ s : ℕ, φ.RefutableInSize s → RefutableInSize φ s := by
    rintro s ⟨ls, hls, hnil, hlen⟩
    refine ⟨[], ls.map (Clause.relabel Sum.inl), .nil, ?_, ?_, ?_⟩
    · simpa only [List.flatMap_nil, List.append_nil] using isProof_relabel_inl hls
    · exact List.mem_map.2 ⟨[], hnil, rfl⟩
    · simpa only [List.length_nil, Nat.zero_add, List.length_map] using hlen
  refine ⟨hsound, hofRes, ⟨fun ⟨s, hs⟩ => hsound s hs, fun hunsat => ?_⟩⟩
  obtain ⟨s, hs⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hunsat
  exact ⟨s, hofRes s hs⟩

end ER

end Cslib.Logic.PL
