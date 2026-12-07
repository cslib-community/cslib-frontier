/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.Frege.Resolution
public import CslibFrontier.Logics.Propositional.Resolution
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-`Real` Tseitin Extended Resolution, Circuit Frege, and Three-Way `EF ↔ CF ↔ ER` Equivalence

Strictly zero-`Real`, zero-`Complex`, zero-`noncomputable` (`assert_not_exists Real`,
`assert_not_exists Complex`) formalization of Tseitin's Extended Resolution (`ER`) [Tseitin1983]
and extension-free DAG Circuit Frege (`CF`) [Krajicek1995, Jerabek2004], establishing soundness,
completeness, and the complete width-independent quantitative simulation cycle
`EF ≤_p CF ≤_p ER ≤_p EF` (`80 (s + 1)²`, `100 (s + 1)²`, `10^7 (s + 1)^4`) [CookReckhow1979].

## Main definitions

* `Cslib.Logic.PL.ER.ExtDef`: Tseitin conjunction extension definition over `V ⊕ ℕ`.
* `Cslib.Logic.PL.ER.ExtDef.clauses`: the three CNF defining clauses of a Tseitin extension.
* `Cslib.Logic.PL.ER.ValidExtSeq`: reverse-chronological freshness predicate for `ER` extensions.
* `Cslib.Logic.PL.ER.RefutableInSize`: size-bounded Extended Resolution refutability.
* `Cslib.Logic.PL.CF.PropGate`: gate of an acyclic propositional formula circuit.
* `Cslib.Logic.PL.CF.PropCircuit`: acyclic propositional formula DAG.
* `Cslib.Logic.PL.CF.PropCircuit.gateCount`: total number of gates in a propositional circuit.
* `Cslib.Logic.PL.CF.PropCircuit.wireFormula`: syntactic formula unfolding of a circuit wire.
* `Cslib.Logic.PL.CF.PropCircuit.toFormula`: output formula represented by a propositional circuit.
* `Cslib.Logic.PL.CF.dagSize`: total DAG gate count across a Circuit Frege derivation.
* `Cslib.Logic.PL.CF.IsProof`: extension-free DAG Circuit Frege derivations.
* `Cslib.Logic.PL.CF.RefutableInSize`: DAG-size-bounded Circuit Frege refutability.

## Main results

* `Cslib.Logic.PL.ER.refutableInSize_sound_and_complete`: soundness, factor-`1` inclusion
  `Resolution ≤ ER`, and refutational completeness of Extended Resolution.
* `Cslib.Logic.PL.CF.refutableInSize_sound_and_of_frege`: soundness of Circuit Frege and
  factor-`1` inclusion from `Frege.proofSize`-measured Frege derivations.
* `Cslib.Logic.PL.EF.RefutableInSize.toCF`: quadratic simulation `EF → CF`
  (`80 * (s + 1) ^ 2`).
* `Cslib.Logic.PL.CF.RefutableInSize.toER`: quadratic simulation `CF → ER`
  (`100 * (s + 1) ^ 2`).
* `Cslib.Logic.PL.ER.RefutableInSize.toEF`: width-free quartic simulation `ER → EF`
  (`10 ^ 7 * (s + 1) ^ 4`).

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [E. Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Section 2.1][Jerabek2004]
* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Section 5.3][Krajicek1995]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

variable {V : Type*}

/-! ### 1. Tseitin's Extended Resolution (`ER`) -/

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
    · simpa only [List.length_nil, zero_add, List.length_map] using hlen
  refine ⟨hsound, hofRes, ⟨fun ⟨s, hs⟩ => hsound s hs, fun hunsat => ?_⟩⟩
  obtain ⟨s, hs⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hunsat
  exact ⟨s, hofRes s hs⟩

end ER

/-! ### 2. Extension-Free DAG Circuit Frege (`CF`) -/

namespace CF

/-- Gate of an acyclic propositional formula circuit over `{⊥, ∧, ∨, →}` at wire index `k`. -/
inductive PropGate (V : Type*) (k : ℕ) where
  /-- Constant falsity gate `⊥`. -/
  | falsum : PropGate V k
  /-- Input atom gate `v : V`. -/
  | atom (v : V) : PropGate V k
  /-- Conjunction gate over earlier wires `i, j : Fin k`. -/
  | and (i j : Fin k) : PropGate V k
  /-- Disjunction gate over earlier wires `i, j : Fin k`. -/
  | or (i j : Fin k) : PropGate V k
  /-- Implication gate over earlier wires `i, j : Fin k`. -/
  | imp (i j : Fin k) : PropGate V k

/-- Acyclic propositional formula DAG with `lastIdx + 1` gates evaluated at `Fin.last lastIdx`. -/
structure PropCircuit (V : Type*) where
  /-- Index of the output gate (`gateCount = lastIdx + 1`). -/
  lastIdx : ℕ
  /-- Topological gate assignment at each wire `k : Fin (lastIdx + 1)`. -/
  gate : (k : Fin (lastIdx + 1)) → PropGate V k.val

/-- Total number of gates in `C : PropCircuit V`. -/
@[expose] def PropCircuit.gateCount (C : PropCircuit V) : ℕ := C.lastIdx + 1

/-- Syntactic formula unfolding of wire `k` of `C`. -/
@[expose] def PropCircuit.wireFormula (C : PropCircuit V) (k : Fin (C.lastIdx + 1)) :
    Frege.Formula V :=
  match C.gate k with
  | .falsum => ⊥
  | .atom v => .atom v
  | .and i j => .and
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .or i j => .or
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .imp i j => .imp
      (C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

/-- Output formula represented by `C : PropCircuit V`. -/
@[expose] def PropCircuit.toFormula (C : PropCircuit V) : Frege.Formula V :=
  C.wireFormula (Fin.last C.lastIdx)

/-- Total DAG gate count across a `Circuit Frege` derivation. -/
@[expose] def dagSize (cs : List (PropCircuit V)) : ℕ :=
  (cs.map PropCircuit.gateCount).sum

/-- Extension-free `Circuit Frege` derivations from `Γ` over unextended variables `V`. -/
inductive IsProof (Γ : List (Frege.Formula V)) : List (PropCircuit V) → Prop where
  /-- Empty derivation. -/
  | nil : IsProof Γ []
  /-- Introduce a circuit unfolding to a hypothesis in `Γ`. -/
  | hyp {cs : List (PropCircuit V)} {C : PropCircuit V}
      (h : IsProof Γ cs) (hC : C.toFormula ∈ Γ) : IsProof Γ (C :: cs)
  /-- Introduce a circuit unfolding to an instance of `Frege.IsAxiom`. -/
  | ax {cs : List (PropCircuit V)} {C : PropCircuit V}
      (h : IsProof Γ cs) (hC : Frege.IsAxiom C.toFormula) : IsProof Γ (C :: cs)
  /-- Modus ponens from earlier circuits `A` and `B` with `B.toFormula = (A → C)`. -/
  | mp {cs : List (PropCircuit V)} {A B C : PropCircuit V}
      (h : IsProof Γ cs) (hA : A ∈ cs) (hB : B ∈ cs)
      (himp : B.toFormula = Frege.Formula.imp A.toFormula C.toFormula) :
      IsProof Γ (C :: cs)

/-- `Γ` has a `Circuit Frege` refutation of total DAG gate size at most `s`. -/
@[expose] def RefutableInSize (Γ : List (Frege.Formula V)) (s : ℕ) : Prop :=
  ∃ cs : List (PropCircuit V),
    IsProof Γ cs ∧ (∃ C ∈ cs, C.toFormula = ⊥) ∧ dagSize cs ≤ s

private theorem IsProof.toFrege {Γ : List (Frege.Formula V)} {cs : List (PropCircuit V)}
    (h : IsProof Γ cs) : Frege.IsProof Γ (cs.map PropCircuit.toFormula) := by
  induction h with
  | nil => exact .nil
  | hyp _ hC ih => exact ih.hyp hC
  | ax _ hC ih => exact ih.ax hC
  | mp _ hA hB himp ih =>
    exact ih.mp (List.mem_map_of_mem hA) (himp ▸ List.mem_map_of_mem hB)

/-! #### Internal DAG builder shared by `CF` inclusion and `EF → CF` -/

private abbrev PropDag (V : Type*) (n : ℕ) := (k : Fin n) → PropGate V k.val

private def dagWireFormula {n : ℕ} (D : PropDag V n) (k : Fin n) : Frege.Formula V :=
  match D k with
  | .falsum => ⊥
  | .atom v => .atom v
  | .and i j => .and
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .or i j => .or
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .imp i j => .imp
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

private theorem dagWireFormula_congr {n₁ n₂ : ℕ} {D₁ : PropDag V n₁} {D₂ : PropDag V n₂}
    (hle : n₁ ≤ n₂) (hpre : ∀ k : Fin n₁, D₂ (Fin.castLE hle k) = D₁ k) :
    ∀ k : Fin n₁, dagWireFormula D₂ (Fin.castLE hle k) = dagWireFormula D₁ k := by
  have haux : ∀ m : ℕ, ∀ (k : Fin n₁), k.val = m →
      dagWireFormula D₂ (Fin.castLE hle k) = dagWireFormula D₁ k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk
      subst hk
      rw [dagWireFormula.eq_def, dagWireFormula.eq_def, hpre k]
      cases D₁ k <;>
        first
        | rfl
        | exact congrArg₂ _ (ih _ (Fin.isLt _) ⟨_, Nat.lt_trans (Fin.isLt _) k.isLt⟩ rfl)
            (ih _ (Fin.isLt _) ⟨_, Nat.lt_trans (Fin.isLt _) k.isLt⟩ rfl)
  intro k
  exact haux k.val k rfl

private theorem propCircuit_wireFormula_eq_dagWireFormula (C : PropCircuit V)
    (k : Fin (C.lastIdx + 1)) :
    C.wireFormula k = dagWireFormula C.gate k := by
  have haux : ∀ m : ℕ, ∀ (k : Fin (C.lastIdx + 1)), k.val = m →
      C.wireFormula k = dagWireFormula C.gate k := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hk
      subst hk
      rw [PropCircuit.wireFormula.eq_def, dagWireFormula.eq_def]
      cases C.gate k <;>
        first
        | rfl
        | exact congrArg₂ _ (ih _ (Fin.isLt _) ⟨_, Nat.lt_trans (Fin.isLt _) k.isLt⟩ rfl)
            (ih _ (Fin.isLt _) ⟨_, Nat.lt_trans (Fin.isLt _) k.isLt⟩ rfl)
  exact haux k.val k rfl

private def dagToCircuit {n : ℕ} (D : PropDag V n) (w : Fin n) : PropCircuit V where
  lastIdx := w.val
  gate k := D ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt w.isLt)⟩

private theorem dagToCircuit_gateCount {n : ℕ} (D : PropDag V n) (w : Fin n) :
    (dagToCircuit D w).gateCount = w.val + 1 := rfl

private theorem dagToCircuit_gateCount_le {n : ℕ} (D : PropDag V n) (w : Fin n) :
    (dagToCircuit D w).gateCount ≤ n := w.isLt

private def emptyDag : PropDag V 0 := fun k => k.elim0

private theorem dagToCircuit_wireFormula {n : ℕ} (D : PropDag V n) (w : Fin n)
    (k : Fin ((dagToCircuit D w).lastIdx + 1)) :
    (dagToCircuit D w).wireFormula k =
      dagWireFormula D ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt w.isLt)⟩ := by
  rw [propCircuit_wireFormula_eq_dagWireFormula]
  exact (dagWireFormula_congr (D₁ := (dagToCircuit D w).gate) (D₂ := D)
    (Nat.succ_le_of_lt w.isLt) (fun _ => rfl) k).symm

private theorem dagToCircuit_toFormula {n : ℕ} (D : PropDag V n) (w : Fin n) :
    (dagToCircuit D w).toFormula = dagWireFormula D w := by
  exact dagToCircuit_wireFormula D w (Fin.last (dagToCircuit D w).lastIdx)

private def dagSnoc {n : ℕ} (D : PropDag V n) (g : PropGate V n) : PropDag V (n + 1) :=
  Fin.lastCases (motive := fun k => PropGate V k.val) g D

private theorem dagSnoc_castSucc {n : ℕ} (D : PropDag V n) (g : PropGate V n) (k : Fin n) :
    dagSnoc D g k.castSucc = D k := by
  simp only [dagSnoc, Fin.lastCases_castSucc]

private theorem dagSnoc_last {n : ℕ} (D : PropDag V n) (g : PropGate V n) :
    dagSnoc D g (Fin.last n) = g := by
  simp only [dagSnoc, Fin.lastCases_last]

private theorem dagWireFormula_snoc_castSucc {n : ℕ} (D : PropDag V n) (g : PropGate V n)
    (k : Fin n) :
    dagWireFormula (dagSnoc D g) k.castSucc = dagWireFormula D k :=
  dagWireFormula_congr (Nat.le_succ n) (dagSnoc_castSucc D g) k

private theorem dagWireFormula_snoc_falsum {n : ℕ} (D : PropDag V n) :
    dagWireFormula (dagSnoc D .falsum) (Fin.last n) = ⊥ := by
  rw [dagWireFormula.eq_def, dagSnoc_last]

private theorem dagWireFormula_snoc_atom {n : ℕ} (D : PropDag V n) (v : V) :
    dagWireFormula (dagSnoc D (.atom v)) (Fin.last n) = .atom v := by
  rw [dagWireFormula.eq_def, dagSnoc_last]

private theorem dagWireFormula_snoc_and {n : ℕ} (D : PropDag V n) (i j : Fin n) :
    dagWireFormula (dagSnoc D (.and i j)) (Fin.last n) =
      .and (dagWireFormula D i) (dagWireFormula D j) := by
  rw [dagWireFormula.eq_def, dagSnoc_last]
  exact congrArg₂ Proposition.and
    (dagWireFormula_snoc_castSucc D (.and i j) i)
    (dagWireFormula_snoc_castSucc D (.and i j) j)

private theorem dagWireFormula_snoc_or {n : ℕ} (D : PropDag V n) (i j : Fin n) :
    dagWireFormula (dagSnoc D (.or i j)) (Fin.last n) =
      .or (dagWireFormula D i) (dagWireFormula D j) := by
  rw [dagWireFormula.eq_def, dagSnoc_last]
  exact congrArg₂ Proposition.or
    (dagWireFormula_snoc_castSucc D (.or i j) i)
    (dagWireFormula_snoc_castSucc D (.or i j) j)

private theorem dagWireFormula_snoc_imp {n : ℕ} (D : PropDag V n) (i j : Fin n) :
    dagWireFormula (dagSnoc D (.imp i j)) (Fin.last n) =
      .imp (dagWireFormula D i) (dagWireFormula D j) := by
  rw [dagWireFormula.eq_def, dagSnoc_last]
  exact congrArg₂ Proposition.imp
    (dagWireFormula_snoc_castSucc D (.imp i j) i)
    (dagWireFormula_snoc_castSucc D (.imp i j) j)

private structure DagCompiled (V : Type*) (n : ℕ) where
  size : ℕ
  le : n ≤ size
  dag : PropDag V size
  out : Fin size

private def compileDag {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) :
    Frege.Formula W → DagCompiled V n
  | .falsum => ⟨n + 1, Nat.le_succ n, dagSnoc D .falsum, Fin.last n⟩
  | .atom w =>
      match env w with
      | some i => ⟨n, le_rfl, D, i⟩
      | none =>
          match base w with
          | some u => ⟨n + 1, Nat.le_succ n, dagSnoc D (.atom u), Fin.last n⟩
          | none => ⟨n + 1, Nat.le_succ n, dagSnoc D .falsum, Fin.last n⟩
  | .and A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (fun w => (env w).map (Fin.castLE rA.le)) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.and (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩
  | .or A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (fun w => (env w).map (Fin.castLE rA.le)) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.or (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩
  | .imp A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (fun w => (env w).map (Fin.castLE rA.le)) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.imp (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩

private theorem compileDag_size_le {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) :
    (compileDag D env base φ).size ≤ n + φ.size := by
  induction φ generalizing n with
  | falsum => simp only [compileDag, Proposition.size]; omega
  | atom w =>
    simp only [compileDag, Proposition.size]
    cases env w with
    | some i => simp only []; omega
    | none =>
      cases base w with
      | some u => simp only []; omega
      | none => simp only []; omega
  | and A B ihA ihB =>
    simp only [compileDag, Proposition.size]
    have hA := ihA D env
    have hB := ihB (compileDag D env base A).dag
      (fun w => (env w).map (Fin.castLE (compileDag D env base A).le))
    omega
  | or A B ihA ihB =>
    simp only [compileDag, Proposition.size]
    have hA := ihA D env
    have hB := ihB (compileDag D env base A).dag
      (fun w => (env w).map (Fin.castLE (compileDag D env base A).le))
    omega
  | imp A B ihA ihB =>
    simp only [compileDag, Proposition.size]
    have hA := ihA D env
    have hB := ihB (compileDag D env base A).dag
      (fun w => (env w).map (Fin.castLE (compileDag D env base A).le))
    omega

private theorem compileDag_prefix {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W)
    (k : Fin n) :
    (compileDag D env base φ).dag (Fin.castLE (compileDag D env base φ).le k) = D k := by
  induction φ generalizing n with
  | falsum => exact dagSnoc_castSucc D .falsum k
  | atom w =>
    cases h : env w with
    | some i =>
      have hstep : compileDag D env base (.atom w) = ⟨n, le_rfl, D, i⟩ := by
        simp only [compileDag, h]
      rw [hstep]
      rfl
    | none =>
      cases hb : base w with
      | some u =>
        have hstep : compileDag D env base (.atom w) =
            ⟨n + 1, Nat.le_succ n, dagSnoc D (.atom u), Fin.last n⟩ := by
          simp only [compileDag, h, hb]
        rw [hstep]
        exact dagSnoc_castSucc D (.atom u) k
      | none =>
        have hstep : compileDag D env base (.atom w) =
            ⟨n + 1, Nat.le_succ n, dagSnoc D .falsum, Fin.last n⟩ := by
          simp only [compileDag, h, hb]
        rw [hstep]
        exact dagSnoc_castSucc D .falsum k
  | and A B ihA ihB =>
    let rA := compileDag D env base A
    let rB := compileDag rA.dag (fun w => (env w).map (Fin.castLE rA.le)) base B
    change dagSnoc rB.dag (.and (Fin.castLE rB.le rA.out) rB.out)
      (Fin.castLE rB.le (Fin.castLE rA.le k)).castSucc = D k
    rw [dagSnoc_castSucc]
    exact (ihB rA.dag (fun w => (env w).map (Fin.castLE rA.le)) (Fin.castLE rA.le k)).trans
      (ihA D env k)
  | or A B ihA ihB =>
    let rA := compileDag D env base A
    let rB := compileDag rA.dag (fun w => (env w).map (Fin.castLE rA.le)) base B
    change dagSnoc rB.dag (.or (Fin.castLE rB.le rA.out) rB.out)
      (Fin.castLE rB.le (Fin.castLE rA.le k)).castSucc = D k
    rw [dagSnoc_castSucc]
    exact (ihB rA.dag (fun w => (env w).map (Fin.castLE rA.le)) (Fin.castLE rA.le k)).trans
      (ihA D env k)
  | imp A B ihA ihB =>
    let rA := compileDag D env base A
    let rB := compileDag rA.dag (fun w => (env w).map (Fin.castLE rA.le)) base B
    change dagSnoc rB.dag (.imp (Fin.castLE rB.le rA.out) rB.out)
      (Fin.castLE rB.le (Fin.castLE rA.le k)).castSucc = D k
    rw [dagSnoc_castSucc]
    exact (ihB rA.dag (fun w => (env w).map (Fin.castLE rA.le)) (Fin.castLE rA.le k)).trans
      (ihA D env k)

private def envSubst {W : Type*} {n : ℕ} (D : PropDag V n) (env : W → Option (Fin n))
    (base : W → Option V) (w : W) : Frege.Formula V :=
  match env w with
  | some i => dagWireFormula D i
  | none =>
      match base w with
      | some u => .atom u
      | none => ⊥

private theorem compileDag_wireFormula {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) :
    dagWireFormula (compileDag D env base φ).dag (compileDag D env base φ).out =
      φ.subst (envSubst D env base) := by
  have hbin {m : ℕ} (D₀ : PropDag V m) (env₀ : W → Option (Fin m)) (A B : Frege.Formula W)
      (ihA : dagWireFormula (compileDag D₀ env₀ base A).dag (compileDag D₀ env₀ base A).out =
        A.subst (envSubst D₀ env₀ base))
      (ihB : ∀ {k} (D₁ : PropDag V k) (env₁ : W → Option (Fin k)),
        dagWireFormula (compileDag D₁ env₁ base B).dag (compileDag D₁ env₁ base B).out =
          B.subst (envSubst D₁ env₁ base)) :
      let rA := compileDag D₀ env₀ base A
      let envA := fun w => (env₀ w).map (Fin.castLE rA.le)
      let rB := compileDag rA.dag envA base B
      dagWireFormula rB.dag (Fin.castLE rB.le rA.out) = A.subst (envSubst D₀ env₀ base) ∧
        dagWireFormula rB.dag rB.out = B.subst (envSubst D₀ env₀ base) := by
    intro rA envA rB
    have hpreA := compileDag_prefix D₀ env₀ base A
    have hpreB := compileDag_prefix rA.dag envA base B
    refine ⟨(dagWireFormula_congr rB.le hpreB rA.out).trans ihA, ?_⟩
    rw [ihB rA.dag envA]
    congr 1
    funext w
    simp only [envSubst, envA]
    cases env₀ w with
    | none => rfl
    | some i => exact dagWireFormula_congr rA.le hpreA i
  induction φ generalizing n with
  | falsum => exact dagWireFormula_snoc_falsum D
  | atom w =>
    simp only [compileDag, Proposition.subst, envSubst]
    cases hw : env w with
    | some i => rfl
    | none =>
      cases hb : base w with
      | some u => exact dagWireFormula_snoc_atom D u
      | none => exact dagWireFormula_snoc_falsum D
  | and A B ihA ihB =>
    obtain ⟨hA, hB⟩ := hbin D env A B (ihA D env) ihB
    exact (dagWireFormula_snoc_and ..).trans (congrArg₂ Proposition.and hA hB)
  | or A B ihA ihB =>
    obtain ⟨hA, hB⟩ := hbin D env A B (ihA D env) ihB
    exact (dagWireFormula_snoc_or ..).trans (congrArg₂ Proposition.or hA hB)
  | imp A B ihA ihB =>
    obtain ⟨hA, hB⟩ := hbin D env A B (ihA D env) ihB
    exact (dagWireFormula_snoc_imp ..).trans (congrArg₂ Proposition.imp hA hB)

private theorem subst_atom (φ : Frege.Formula V) : φ.subst Proposition.atom = φ := by
  induction φ with
  | atom v => rfl
  | falsum => rfl
  | and A B ihA ihB => exact congrArg₂ Proposition.and ihA ihB
  | or A B ihA ihB => exact congrArg₂ Proposition.or ihA ihB
  | imp A B ihA ihB => exact congrArg₂ Proposition.imp ihA ihB

private def circuitOfFormula (φ : Frege.Formula V) : PropCircuit V :=
  let r := compileDag (emptyDag : PropDag V 0) (fun _ => none) some φ
  dagToCircuit r.dag r.out

private theorem circuitOfFormula_toFormula (φ : Frege.Formula V) :
    (circuitOfFormula φ).toFormula = φ := by
  unfold circuitOfFormula
  rw [dagToCircuit_toFormula, compileDag_wireFormula]
  exact subst_atom φ

private theorem circuitOfFormula_gateCount_le (φ : Frege.Formula V) :
    (circuitOfFormula φ).gateCount ≤ φ.size := by
  unfold circuitOfFormula
  dsimp only
  have h1 := dagToCircuit_gateCount_le
    (compileDag (emptyDag : PropDag V 0) (fun _ => none) some φ).dag
    (compileDag (emptyDag : PropDag V 0) (fun _ => none) some φ).out
  have h2 := compileDag_size_le (emptyDag : PropDag V 0) (fun _ => none) some φ
  omega

private theorem isProof_map_circuitOfFormula {Γ L : List (Frege.Formula V)}
    (h : Frege.IsProof Γ L) : IsProof Γ (L.map circuitOfFormula) := by
  induction h with
  | nil => exact .nil
  | hyp _ hφ ih =>
    exact ih.hyp (by rw [circuitOfFormula_toFormula]; exact hφ)
  | ax _ hφ ih =>
    exact ih.ax (by rw [circuitOfFormula_toFormula]; exact hφ)
  | mp _ h₁ h₂ ih =>
    exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
      (by simp only [circuitOfFormula_toFormula])

private theorem dagSize_map_circuitOfFormula_le (L : List (Frege.Formula V)) :
    dagSize (L.map circuitOfFormula) ≤ Frege.proofSize L := by
  induction L with
  | nil => exact le_rfl
  | cons φ L ih =>
    simp only [dagSize, List.map_cons, List.sum_cons, Frege.proofSize_cons] at ih ⊢
    exact Nat.add_le_add (circuitOfFormula_gateCount_le φ) ih

/-- Soundness of `Circuit Frege` and factor-`1` inclusion from `Frege.proofSize`-measured
`Frege`. -/
theorem refutableInSize_sound_and_of_frege {Γ : List (Frege.Formula V)} {s : ℕ} :
    (RefutableInSize Γ s → ¬ ∃ σ : V → Bool, ∀ γ ∈ Γ, γ.eval σ = true) ∧
      ((∃ L : List (Frege.Formula V), Frege.IsProof Γ L ∧ (⊥ : Frege.Formula V) ∈ L ∧
        Frege.proofSize L ≤ s) → RefutableInSize Γ s) := by
  constructor
  · rintro ⟨cs, hcs, ⟨C, hC, hbot⟩, -⟩ ⟨σ, hσ⟩
    have hmem : (⊥ : Frege.Formula V) ∈ cs.map PropCircuit.toFormula :=
      List.mem_map.2 ⟨C, hC, hbot⟩
    have heval := hcs.toFrege.eval hσ _ hmem
    simp only [Proposition.eval_bot_bool, Bool.false_eq_true] at heval
  · rintro ⟨L, hL, hbot, hs⟩
    refine ⟨L.map circuitOfFormula, isProof_map_circuitOfFormula hL,
      ⟨circuitOfFormula ⊥, List.mem_map_of_mem hbot, circuitOfFormula_toFormula ⊥⟩,
      (dagSize_map_circuitOfFormula_le L).trans hs⟩

end CF

/-! ### 3. Complete Three-Way Equivalence Triangle `EF ≤_p CF ≤_p ER ≤_p EF` -/

/-! #### 3a. Quadratic simulation `EF → CF` -/

private theorem subst_congr {W : Type*} {ρ₁ ρ₂ : W → Frege.Formula V} {φ : Frege.Formula W}
    (h : ∀ w ∈ φ.atoms, ρ₁ w = ρ₂ w) : φ.subst ρ₁ = φ.subst ρ₂ := by
  induction φ with
  | atom w => exact h w List.mem_cons_self
  | falsum => rfl
  | and A B ihA ihB =>
    exact congrArg₂ Proposition.and
      (ihA fun w hw => h w (List.mem_append_left _ hw))
      (ihB fun w hw => h w (List.mem_append_right _ hw))
  | or A B ihA ihB =>
    exact congrArg₂ Proposition.or
      (ihA fun w hw => h w (List.mem_append_left _ hw))
      (ihB fun w hw => h w (List.mem_append_right _ hw))
  | imp A B ihA ihB =>
    exact congrArg₂ Proposition.imp
      (ihA fun w hw => h w (List.mem_append_left _ hw))
      (ihB fun w hw => h w (List.mem_append_right _ hw))

private theorem isAxiom_subst {W : Type*} (ρ : W → Frege.Formula V) {φ : Frege.Formula W}
    (h : Frege.IsAxiom φ) : Frege.IsAxiom (φ.subst ρ) := by
  cases h with
  | k A B => exact .k (A.subst ρ) (B.subst ρ)
  | s A B C => exact .s (A.subst ρ) (B.subst ρ) (C.subst ρ)
  | dne A => exact .dne (A.subst ρ)
  | andElimL A B => exact .andElimL (A.subst ρ) (B.subst ρ)
  | andElimR A B => exact .andElimR (A.subst ρ) (B.subst ρ)
  | andIntro A B => exact .andIntro (A.subst ρ) (B.subst ρ)
  | orIntroL A B => exact .orIntroL (A.subst ρ) (B.subst ρ)
  | orIntroR A B => exact .orIntroR (A.subst ρ) (B.subst ρ)
  | orElim A B C => exact .orElim (A.subst ρ) (B.subst ρ) (C.subst ρ)

private theorem subst_imps {W : Type*} (ρ : W → Frege.Formula V) (Δ : List (Frege.Formula W))
    (φ : Frege.Formula W) :
    (Frege.Formula.imps Δ φ).subst ρ =
      Frege.Formula.imps (Δ.map (Proposition.subst ρ)) (φ.subst ρ) := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih => exact congrArg (Proposition.imp (a.subst ρ)) ih

private theorem subst_relabel_toFormula [DecidableEq V] (c : Clause V) :
    ((c.relabel (Sum.inl : V → V ⊕ ℕ)).toFormula).subst
      (Sum.elim Proposition.atom (fun _ => ⊥)) = c.toFormula := by
  have hinj : Function.Injective (Prod.map (Sum.inl : V → V ⊕ ℕ) (id : Bool → Bool)) :=
    fun ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h => by
      simp only [Prod.map, id, Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2
  simp only [Clause.toFormula, Clause.relabel, List.dedup_map_of_injective hinj, subst_imps,
    List.map_map]
  change Frege.Formula.imps _ ⊥ = Frege.Formula.imps _ ⊥
  congr 1
  refine List.map_congr_left fun ⟨v, b⟩ _ => ?_
  cases b <;> rfl

private theorem cf_derive_iff_self {Γ : List (Frege.Formula V)} {cs : List (CF.PropCircuit V)}
    (hcs : CF.IsProof Γ cs) {n : ℕ} (D : CF.PropDag V n) (w : Fin n) :
    ∃ cs', CF.IsProof Γ (cs' ++ cs) ∧
      (∃ C ∈ cs', C.toFormula = Frege.Formula.iff (CF.dagWireFormula D w) (CF.dagWireFormula D w)) ∧
      CF.dagSize cs' ≤ 8 * n + 28 := by
  let D1 := CF.dagSnoc D (.imp w w)
  let w01 : Fin (n + 1) := w.castSucc
  let w11 : Fin (n + 1) := Fin.last n
  let D2 := CF.dagSnoc D1 (.imp w11 w01)
  let D3 := CF.dagSnoc D2 (.imp w01.castSucc (Fin.last (n + 1)))
  let D4 := CF.dagSnoc D3 (.imp w01.castSucc.castSucc w11.castSucc.castSucc)
  let D5 := CF.dagSnoc D4 (.imp (Fin.last (n + 3)) w11.castSucc.castSucc.castSucc)
  let D6 := CF.dagSnoc D5 (.imp (Fin.last (n + 2)).castSucc.castSucc (Fin.last (n + 4)))
  let E2 := CF.dagSnoc D1 (.and w11 w11)
  let E3 := CF.dagSnoc E2 (.imp w11.castSucc (Fin.last (n + 1)))
  let E4 := CF.dagSnoc E3 (.imp w11.castSucc.castSucc (Fin.last (n + 2)))
  set A := CF.dagWireFormula D w
  let c1 := CF.dagToCircuit D3 (Fin.last (n + 2))
  let c2 := CF.dagToCircuit D6 (Fin.last (n + 5))
  let c3 := CF.dagToCircuit D5 (Fin.last (n + 4))
  let c4 := CF.dagToCircuit D4 (Fin.last (n + 3))
  let c5 := CF.dagToCircuit D1 w11
  let c6 := CF.dagToCircuit E4 (Fin.last (n + 3))
  let c7 := CF.dagToCircuit E3 (Fin.last (n + 2))
  let c8 := CF.dagToCircuit E2 (Fin.last (n + 1))
  have hf1 : c1.toFormula = .imp A (.imp (.imp A A) A) := by
    simp only [c1, D3, D2, D1, w01, w11, CF.dagToCircuit_toFormula,
      CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc, A]
  have hf2 : c2.toFormula =
      .imp (.imp A (.imp (.imp A A) A)) (.imp (.imp A (.imp A A)) (.imp A A)) := by
    simp only [c2, D6, D5, D4, D3, D2, D1, w01, w11, CF.dagToCircuit_toFormula,
      CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc, A]
  have hf3 : c3.toFormula = .imp (.imp A (.imp A A)) (.imp A A) := by
    simp only [c3, D5, D4, D3, D2, D1, w01, w11, CF.dagToCircuit_toFormula,
      CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc, A]
  have hf4 : c4.toFormula = .imp A (.imp A A) := by
    simp only [c4, D4, D3, D2, D1, w01, w11, CF.dagToCircuit_toFormula,
      CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_castSucc, A]
  have hf5 : c5.toFormula = .imp A A := by
    simp only [c5, D1, w11, CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_imp, A]
  have hf6 : c6.toFormula = .imp (.imp A A) (.imp (.imp A A) (.and (.imp A A) (.imp A A))) := by
    simp only [c6, E4, E3, E2, D1, w11, CF.dagToCircuit_toFormula,
      CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_and, CF.dagWireFormula_snoc_castSucc, A]
  have hf7 : c7.toFormula = .imp (.imp A A) (.and (.imp A A) (.imp A A)) := by
    simp only [c7, E3, E2, D1, w11, CF.dagToCircuit_toFormula,
      CF.dagWireFormula_snoc_imp, CF.dagWireFormula_snoc_and, CF.dagWireFormula_snoc_castSucc, A]
  have hf8 : c8.toFormula = Frege.Formula.iff A A := by
    simp only [c8, E2, D1, w11, CF.dagToCircuit_toFormula, CF.dagWireFormula_snoc_and,
      CF.dagWireFormula_snoc_imp, Frege.Formula.iff, A]
  have hp1 := hcs.ax (hf1 ▸ Frege.IsAxiom.k A (.imp A A))
  have hp2 := hp1.ax (hf2 ▸ Frege.IsAxiom.s A (.imp A A) A)
  have hp3 := hp2.mp (C := c3) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (by rw [hf2, hf1, hf3])
  have hp4 := hp3.ax (hf4 ▸ Frege.IsAxiom.k A A)
  have hp5 := hp4.mp (C := c5) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (by rw [hf3, hf4, hf5])
  have hp6 := hp5.ax (hf6 ▸ Frege.IsAxiom.andIntro (.imp A A) (.imp A A))
  have hp7 := hp6.mp (C := c7) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (by rw [hf6, hf5, hf7])
  have hp8 := hp7.mp (C := c8) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    List.mem_cons_self (by rw [hf7, hf5, hf8]; rfl)
  refine ⟨[c8, c7, c6, c5, c4, c3, c2, c1], hp8, ⟨c8, List.mem_cons_self, hf8⟩, ?_⟩
  simp only [CF.dagSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    c1, c2, c3, c4, c5, c6, c7, c8, CF.dagToCircuit_gateCount, w11, Fin.val_last]
  omega

private theorem prop_size_pos {W : Type*} (φ : Frege.Formula W) : 0 < φ.size := by
  cases φ <;> simp only [Proposition.size] <;> omega

private theorem length_le_proofSize {W : Type*} (L : List (Frege.Formula W)) :
    L.length ≤ Frege.proofSize L := by
  induction L with
  | nil => exact le_rfl
  | cons φ L ih =>
    have hφ := prop_size_pos φ
    simp only [List.length_cons, Frege.proofSize_cons]
    omega

/-- **Krajíček (1995) / Jeřábek (2004, Lem. 2.3) Quadratic Simulation `EF → CF`.** -/
theorem EF.RefutableInSize.toCF [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula) s) :
    CF.RefutableInSize (φ.map Clause.toFormula) (80 * (s + 1) ^ 2) := by
  obtain ⟨L, hL, hbot, hs⟩ := h
  set Γ₀ := (φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula
  set Γ := φ.map Clause.toFormula
  set base : V ⊕ ℕ → Option V := Sum.elim some (fun _ => none)
  let Inv (L' : List (Frege.Formula (V ⊕ ℕ))) : Prop :=
    ∃ (n : ℕ) (D : CF.PropDag V n) (env : V ⊕ ℕ → Option (Fin n)) (cs : List (CF.PropCircuit V)),
      n ≤ Frege.proofSize L' ∧ (∀ γ ∈ Γ₀, γ.subst (CF.envSubst D env base) ∈ Γ) ∧
      CF.IsProof Γ cs ∧ (∀ χ ∈ L', ∃ C ∈ cs, C.toFormula = χ.subst (CF.envSubst D env base)) ∧
      CF.dagSize cs ≤ (8 * Frege.proofSize L' + 28) * L'.length + Frege.proofSize L'
  have hmain : ∀ {L' : List (Frege.Formula (V ⊕ ℕ))}, EF.IsProof Γ₀ ⊥ L' → Inv L' := by
    intro L' hL'
    have hstep : ∀ {L' : List (Frege.Formula (V ⊕ ℕ))} {n : ℕ} {D : CF.PropDag V n}
        {env : V ⊕ ℕ → Option (Fin n)} {cs : List (CF.PropCircuit V)} {ψ : Frege.Formula (V ⊕ ℕ)},
        n ≤ Frege.proofSize L' → (∀ γ ∈ Γ₀, γ.subst (CF.envSubst D env base) ∈ Γ) →
        (∀ χ ∈ L', ∃ C ∈ cs, C.toFormula = χ.subst (CF.envSubst D env base)) →
        CF.dagSize cs ≤ (8 * Frege.proofSize L' + 28) * L'.length + Frege.proofSize L' →
        (∀ C : CF.PropCircuit V, C.toFormula = ψ.subst (CF.envSubst D env base) →
          CF.IsProof Γ (C :: cs)) → Inv (ψ :: L') := by
      intro L' n D env cs ψ hn hΓ hmem hsz hpf
      let r := CF.compileDag D env base ψ
      let C := CF.dagToCircuit r.dag r.out
      have hCform : C.toFormula = ψ.subst (CF.envSubst D env base) := by
        rw [CF.dagToCircuit_toFormula, CF.compileDag_wireFormula]
      have hCsz : C.gateCount ≤ n + ψ.size :=
        (CF.dagToCircuit_gateCount_le r.dag r.out).trans (CF.compileDag_size_le D env base ψ)
      refine ⟨n, D, env, C :: cs, hn.trans (Nat.le_add_left _ _), hΓ, hpf C hCform,
        fun χ hχ => (List.mem_cons.1 hχ).elim (fun h => ⟨C, List.mem_cons_self, h ▸ hCform⟩)
          fun h => let ⟨C', hC'm, hC'f⟩ := hmem χ h; ⟨C', List.mem_cons_of_mem _ hC'm, hC'f⟩, ?_⟩
      simp only [CF.dagSize, List.map_cons, List.sum_cons, Frege.proofSize_cons,
        List.length_cons] at hsz ⊢
      nlinarith [prop_size_pos ψ]
    induction hL' with
    | nil =>
      refine ⟨0, CF.emptyDag, fun _ => none, [], le_rfl, fun γ hγ => ?_, .nil,
        fun _ h => absurd h List.not_mem_nil, le_rfl⟩
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hγ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      have hsub : CF.envSubst (CF.emptyDag : CF.PropDag V 0) (fun _ => none) base =
          Sum.elim Proposition.atom (fun _ => ⊥) := funext fun w => by cases w <;> rfl
      rw [hsub, subst_relabel_toFormula]
      exact List.mem_map_of_mem hc
    | @hyp L' ψ _ hψ ih =>
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      exact hstep hn hΓ hmem hsz fun C hC => hcs.hyp (hC ▸ hΓ ψ hψ)
    | @ax L' ψ _ hax ih =>
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      exact hstep hn hΓ hmem hsz fun C hC => hcs.ax (hC ▸ isAxiom_subst _ hax)
    | @mp L' ψ χ _ h₁ h₂ ih =>
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      obtain ⟨C₁, hC₁m, hC₁f⟩ := hmem ψ h₁
      obtain ⟨C₂, hC₂m, hC₂f⟩ := hmem (.imp ψ χ) h₂
      exact hstep hn hΓ hmem hsz fun C hC => hcs.mp hC₁m hC₂m (by rw [hC₂f, hC₁f, hC]; rfl)
    | @ext L' v ψ _ hvψ hvΓ _ hvL ih =>
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      let r := CF.compileDag D env base ψ
      let env' : V ⊕ ℕ → Option (Fin r.size) :=
        Function.update (fun w => (env w).map (Fin.castLE r.le)) v (some r.out)
      have hpre := CF.compileDag_prefix D env base ψ
      have hrsize : r.size ≤ n + ψ.size := CF.compileDag_size_le D env base ψ
      have hsub_ne (w : V ⊕ ℕ) (hw : w ≠ v) :
          CF.envSubst r.dag env' base w = CF.envSubst D env base w := by
        simp only [CF.envSubst, env', Function.update_of_ne hw]
        cases env w with | none => rfl | some i => exact CF.dagWireFormula_congr r.le hpre i
      have hsub_v : CF.envSubst r.dag env' base v = ψ.subst (CF.envSubst D env base) := by
        simp only [CF.envSubst, env', Function.update_self]
        exact CF.compileDag_wireFormula D env base ψ
      have hsub_ψ : ψ.subst (CF.envSubst r.dag env' base) = ψ.subst (CF.envSubst D env base) :=
        subst_congr fun w hw => hsub_ne w (fun h => hvψ (h ▸ hw))
      obtain ⟨cs', hcs', ⟨Ciff, hCiffm, hCifff⟩, hcs'sz⟩ := cf_derive_iff_self hcs r.dag r.out
      have hCifff' : Ciff.toFormula =
          (Frege.Formula.iff (.atom v) ψ).subst (CF.envSubst r.dag env' base) := by
        rw [hCifff, CF.compileDag_wireFormula]
        simp only [Frege.Formula.iff, Proposition.subst, hsub_v, hsub_ψ]
        rfl
      have hn' : r.size ≤ Frege.proofSize (Frege.Formula.iff (.atom v) ψ :: L') := by
        simp only [Frege.proofSize_cons, Frege.Formula.size_iff, Proposition.size]; omega
      refine ⟨r.size, r.dag, env', cs' ++ cs, hn',
        fun γ hγ => (subst_congr fun w hw => hsub_ne w (fun h => hvΓ γ hγ (h ▸ hw))).symm ▸
          hΓ γ hγ, hcs', fun χ hχ => ?_, ?_⟩
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · exact ⟨Ciff, List.mem_append_left _ hCiffm, hCifff'⟩
        · obtain ⟨C', hC'm, hC'f⟩ := hmem χ hχ
          exact ⟨C', List.mem_append_right _ hC'm,
            hC'f.trans (subst_congr fun w hw => hsub_ne w (fun h => hvL χ hχ (h ▸ hw))).symm⟩
      · have hda : CF.dagSize (cs' ++ cs) = CF.dagSize cs' + CF.dagSize cs := by
          simp only [CF.dagSize, List.map_append, List.sum_append]
        rw [hda]
        simp only [Frege.proofSize_cons, Frege.Formula.size_iff, Proposition.size,
          List.length_cons] at hn' hsz ⊢
        nlinarith
  obtain ⟨_, _, _, cs, -, -, hcs, hmem, hsz⟩ := hmain hL
  obtain ⟨Cbot, hCbotm, hCbotf⟩ := hmem ⊥ hbot
  have hlen : L.length ≤ s := (length_le_proofSize L).trans hs
  exact ⟨cs, hcs, ⟨Cbot, hCbotm, hCbotf⟩, by nlinarith⟩

/-! #### 3b. Quadratic simulation `CF → ER` -/

section CFToER

private def HasSubclause {W : Type*} (ls : List (Clause W)) (S : List (Literal W)) : Prop :=
  ∃ c ∈ ls, ∀ l ∈ c, l ∈ S

private theorem hasSubclause_mono {W : Type*} {ls : List (Clause W)} {S S' : List (Literal W)}
    (h : HasSubclause ls S) (hsub : ∀ l ∈ S, l ∈ S') : HasSubclause ls S' :=
  let ⟨c, hc, hcs⟩ := h
  ⟨c, hc, fun l hl => hsub l (hcs l hl)⟩

private theorem hasSubclause_of_mem {W : Type*} {ls : List (Clause W)} {c : Clause W}
    (hc : c ∈ ls) : HasSubclause ls c :=
  ⟨c, hc, fun _ hl => hl⟩

private theorem nil_mem_of_hasSubclause_nil {W : Type*} {ls : List (Clause W)}
    (h : HasSubclause ls []) : [] ∈ ls := by
  obtain ⟨c, hc, hsub⟩ := h
  have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
    List.not_mem_nil (hsub l hl)
  exact hnil ▸ hc

private def ResGrows {W : Type*} [DecidableEq W] (ψ : CNF W)
    (ls ls' : List (Clause W)) (n : ℕ) : Prop :=
  ∃ m, ls' = m ++ ls ∧ ψ.IsProof ls' ∧ m.length ≤ n

private theorem ResGrows.refl {W : Type*} [DecidableEq W] {ψ : CNF W} {ls : List (Clause W)}
    (h : ψ.IsProof ls) : ResGrows ψ ls ls 0 :=
  ⟨[], rfl, h, le_rfl⟩

private theorem ResGrows.proof {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls ls' : List (Clause W)} {n : ℕ} (h : ResGrows ψ ls ls' n) : ψ.IsProof ls' :=
  let ⟨_, _, hp, _⟩ := h
  hp

private theorem ResGrows.mono {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls ls' : List (Clause W)} {m n : ℕ} (h : ResGrows ψ ls ls' m) (hmn : m ≤ n) :
    ResGrows ψ ls ls' n :=
  let ⟨k, e, hp, hk⟩ := h
  ⟨k, e, hp, hk.trans hmn⟩

private theorem ResGrows.trans {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls₁ ls₂ ls₃ : List (Clause W)} {m n : ℕ}
    (h₁ : ResGrows ψ ls₁ ls₂ m) (h₂ : ResGrows ψ ls₂ ls₃ n) :
    ResGrows ψ ls₁ ls₃ (m + n) := by
  obtain ⟨k₁, rfl, -, hk₁⟩ := h₁
  obtain ⟨k₂, rfl, hp, hk₂⟩ := h₂
  refine ⟨k₂ ++ k₁, by rw [List.append_assoc], hp, ?_⟩
  rw [List.length_append]
  omega

private theorem ResGrows.subset {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls ls' : List (Clause W)} {n : ℕ} (h : ResGrows ψ ls ls' n) : ls ⊆ ls' :=
  let ⟨_, e, _, _⟩ := h
  e ▸ List.subset_append_right _ _

private theorem ResGrows.hasSubclause {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls ls' : List (Clause W)} {n : ℕ} (h : ResGrows ψ ls ls' n) {S : List (Literal W)}
    (hs : HasSubclause ls S) : HasSubclause ls' S :=
  let ⟨c, hc, hsub⟩ := hs
  ⟨c, h.subset hc, hsub⟩

private theorem ResGrows.length_le {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls ls' : List (Clause W)} {n : ℕ} (h : ResGrows ψ ls ls' n) :
    ls'.length ≤ ls.length + n := by
  obtain ⟨m, rfl, -, hm⟩ := h
  rw [List.length_append]
  omega

private theorem resGrows_mem {W : Type*} [DecidableEq W] {ψ : CNF W} {ls : List (Clause W)}
    (h : ψ.IsProof ls) {c : Clause W} (hc : c ∈ ψ) :
    ResGrows ψ ls (c :: ls) 1 :=
  ⟨[c], rfl, h.mem hc, le_rfl⟩

private theorem resGrows_load {W : Type*} [DecidableEq W] {ψ : CNF W} (cs : List (Clause W))
    (hcs : ∀ c ∈ cs, c ∈ ψ) {ls : List (Clause W)} (h : ψ.IsProof ls) :
    ∃ ls', ResGrows ψ ls ls' cs.length ∧ ∀ c ∈ cs, c ∈ ls' := by
  induction cs with
  | nil =>
    exact ⟨ls, ResGrows.refl h, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  | cons c cs ih =>
    obtain ⟨ls₁, g₁, h₁⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    have g₂ := resGrows_mem g₁.proof (hcs c List.mem_cons_self)
    refine ⟨c :: ls₁, (g₁.trans g₂).mono (by simp only [List.length_cons]; omega), ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h₁ x hx)

private theorem resGrows_cut {W : Type*} [DecidableEq W] {ψ : CNF W} {ls : List (Clause W)}
    (h : ψ.IsProof ls) {a : Literal W} {S : List (Literal W)}
    (h₁ : HasSubclause ls (a :: S)) (h₂ : HasSubclause ls (a.negate :: S)) :
    ∃ ls', ResGrows ψ ls ls' 1 ∧ HasSubclause ls' S := by
  obtain ⟨c₁, hc₁, hsub₁⟩ := h₁
  obtain ⟨c₂, hc₂, hsub₂⟩ := h₂
  by_cases ha₁ : a ∈ c₁
  · by_cases ha₂ : a.negate ∈ c₂
    · rcases a with ⟨v, b⟩
      cases b with
      | true =>
        refine ⟨c₁.resolvent c₂ v :: ls, ⟨[c₁.resolvent c₂ v], rfl,
          h.resolvent v hc₁ hc₂ ha₁ ha₂, le_rfl⟩, ⟨c₁.resolvent c₂ v, List.mem_cons_self, ?_⟩⟩
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl₁, hne⟩ | ⟨hl₂, hne⟩
        · exact (List.mem_cons.1 (hsub₁ l hl₁)).resolve_left hne
        · exact (List.mem_cons.1 (hsub₂ l hl₂)).resolve_left hne
      | false =>
        refine ⟨c₂.resolvent c₁ v :: ls, ⟨[c₂.resolvent c₁ v], rfl,
          h.resolvent v hc₂ hc₁ ha₂ ha₁, le_rfl⟩, ⟨c₂.resolvent c₁ v, List.mem_cons_self, ?_⟩⟩
        intro l hl
        rcases Clause.mem_resolvent.1 hl with ⟨hl₂, hne⟩ | ⟨hl₁, hne⟩
        · exact (List.mem_cons.1 (hsub₂ l hl₂)).resolve_left hne
        · exact (List.mem_cons.1 (hsub₁ l hl₁)).resolve_left hne
    · refine ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 1), ⟨c₂, hc₂, fun l hl => ?_⟩⟩
      exact (List.mem_cons.1 (hsub₂ l hl)).resolve_left fun heq => ha₂ (heq ▸ hl)
  · refine ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 1), ⟨c₁, hc₁, fun l hl => ?_⟩⟩
    exact (List.mem_cons.1 (hsub₁ l hl)).resolve_left fun heq => ha₁ (heq ▸ hl)

private def EquivAvail {W : Type*} (ls : List (Clause W)) (a b : Literal W) : Prop :=
  a = b ∨ HasSubclause ls [a.negate, b]

private theorem EquivAvail.of_grows {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls ls' : List (Clause W)} {n : ℕ} (g : ResGrows ψ ls ls' n) {a b : Literal W}
    (h : EquivAvail ls a b) : EquivAvail ls' a b :=
  h.imp_right fun hs => g.hasSubclause hs

private theorem resGrows_rewrite {W : Type*} [DecidableEq W] {ψ : CNF W} {ls : List (Clause W)}
    (h : ψ.IsProof ls) {a b : Literal W} {S : List (Literal W)}
    (heq : EquivAvail ls a b) (hS : HasSubclause ls (a :: S)) :
    ∃ ls', ResGrows ψ ls ls' 1 ∧ HasSubclause ls' (b :: S) := by
  rcases heq with rfl | hcl
  · exact ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 1), hS⟩
  · refine resGrows_cut h
      (hasSubclause_mono hS fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
      (hasSubclause_mono hcl fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact List.mem_cons_self
        · rcases List.mem_singleton.1 hl with rfl
          exact List.mem_cons_of_mem _ List.mem_cons_self)

/-! ##### Gate inversion lemmas for `CF.PropCircuit.wireFormula` -/

private theorem wireFormula_eq_bot {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    (h : C.wireFormula k = ⊥) : C.gate k = .falsum := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | falsum => rfl
  | atom _ | and _ _ | or _ _ | imp _ _ =>
    rw [hg] at h
    cases h

private theorem wireFormula_eq_atom {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)} {v : V}
    (h : C.wireFormula k = .atom v) : C.gate k = .atom v := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | atom u =>
    rw [hg] at h
    injection h with huv
    rw [huv]
  | falsum | and _ _ | or _ _ | imp _ _ =>
    rw [hg] at h
    cases h

private theorem wireFormula_eq_and {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .and A B) :
    ∃ i j : Fin k.val, C.gate k = .and i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | and i j =>
    rw [hg] at h
    injection h with hA hB
    exact ⟨i, j, rfl, hA, hB⟩
  | falsum | atom _ | or _ _ | imp _ _ =>
    rw [hg] at h
    cases h

private theorem wireFormula_eq_or {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .or A B) :
    ∃ i j : Fin k.val, C.gate k = .or i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | or i j =>
    rw [hg] at h
    injection h with hA hB
    exact ⟨i, j, rfl, hA, hB⟩
  | falsum | atom _ | and _ _ | imp _ _ =>
    rw [hg] at h
    cases h

private theorem wireFormula_eq_imp {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .imp A B) :
    ∃ i j : Fin k.val, C.gate k = .imp i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k with
  | imp i j =>
    rw [hg] at h
    injection h with hA hB
    exact ⟨i, j, rfl, hA, hB⟩
  | falsum | atom _ | and _ _ | or _ _ =>
    rw [hg] at h
    cases h

/-! ##### Wire indexing and `ValidExtSeq` construction for `CF → ER` -/

private abbrev WireAddr (cs : List (CF.PropCircuit V)) :=
  Sigma fun i : Fin cs.length => Fin (cs[i].lastIdx + 1)

private def prefixGates (cs : List (CF.PropCircuit V)) (i : ℕ) : ℕ :=
  ((cs.take i).map CF.PropCircuit.gateCount).sum

private theorem prefixGates_succ {cs : List (CF.PropCircuit V)} (i : Fin cs.length) :
    prefixGates cs (i.val + 1) = prefixGates cs i.val + cs[i].gateCount := by
  simp only [prefixGates, List.take_succ_eq_append_getElem i.isLt, List.map_append,
    List.map_singleton, List.sum_append, List.sum_singleton]
  rfl

private theorem prefixGates_mono {cs : List (CF.PropCircuit V)} {i j : ℕ} (h : i ≤ j) :
    prefixGates cs i ≤ prefixGates cs j := by
  induction h with
  | refl => exact le_rfl
  | @step m hle ih =>
    by_cases hm : m < cs.length
    · have h1 : prefixGates cs (m + 1) = prefixGates cs m + cs[m].gateCount :=
        prefixGates_succ (cs := cs) ⟨m, hm⟩
      change prefixGates cs i ≤ prefixGates cs (m + 1)
      omega
    · have htake : cs.take (m + 1) = cs.take m := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      change prefixGates cs i ≤ prefixGates cs (m + 1)
      simp only [prefixGates, htake] at ih ⊢
      exact ih

private def wireIdx {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : ℕ :=
  2 + prefixGates cs w.1.val + w.2.val

private def litOfGate (idx : ℕ) {k : ℕ} : CF.PropGate V k → Literal (V ⊕ ℕ)
  | .falsum => (.inr 1, true)
  | .atom v => (.inl v, true)
  | .and _ _ => (.inr idx, true)
  | .or _ _ => (.inr idx, false)
  | .imp _ _ => (.inr idx, false)

private def wireLit {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : Literal (V ⊕ ℕ) :=
  litOfGate (wireIdx w) (cs[w.1].gate w.2)

private def wireFormulaOf {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : Frege.Formula V :=
  cs[w.1].wireFormula w.2

private def LitIdxLt (l : Literal (V ⊕ ℕ)) (N : ℕ) : Prop :=
  ∀ k : ℕ, l.1 = .inr k → k < N

private theorem litIdxLt_negate {l : Literal (V ⊕ ℕ)} {N : ℕ} (h : LitIdxLt l N) :
    LitIdxLt l.negate N := by
  intro k hk
  rcases l with ⟨v, b⟩
  exact h k hk

private theorem wireLit_idxLt {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    LitIdxLt (wireLit w) (wireIdx w + 1) := by
  intro k hk
  unfold wireLit at hk
  cases hg : cs[w.1].gate w.2 with
  | falsum =>
    rw [hg] at hk
    simp only [litOfGate] at hk
    injection hk with hk'
    unfold wireIdx
    omega
  | atom v =>
    rw [hg] at hk
    simp only [litOfGate] at hk
    cases hk
  | and _ _ =>
    rw [hg] at hk
    simp only [litOfGate] at hk
    injection hk with hk'
    omega
  | or _ _ =>
    rw [hg] at hk
    simp only [litOfGate] at hk
    injection hk with hk'
    omega
  | imp _ _ =>
    rw [hg] at hk
    simp only [litOfGate] at hk
    injection hk with hk'
    omega

private theorem wireLit_child_idxLt {cs : List (CF.PropCircuit V)} {i : Fin cs.length}
    {k : Fin (cs[i].lastIdx + 1)} (a : Fin k.val) :
    LitIdxLt (wireLit (cs := cs) ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩)
      (wireIdx (cs := cs) ⟨i, k⟩) := by
  intro m hm
  have h1 := wireLit_idxLt (cs := cs) ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩ m hm
  simp only [wireIdx] at h1 ⊢
  have ha : a.val < k.val := a.isLt
  omega

private def extDefOfGate {cs : List (CF.PropCircuit V)} (i : Fin cs.length)
    (k : Fin (cs[i].lastIdx + 1)) (idx : ℕ) : CF.PropGate V k.val → Option (ER.ExtDef V)
  | .falsum => none
  | .atom _ => none
  | .and a b =>
      some ⟨idx,
        wireLit (cs := cs) ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩,
        wireLit (cs := cs) ⟨i, ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩⟩⟩
  | .or a b =>
      some ⟨idx,
        (wireLit (cs := cs) ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩).negate,
        (wireLit (cs := cs) ⟨i, ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩⟩).negate⟩
  | .imp a b =>
      some ⟨idx,
        wireLit (cs := cs) ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩,
        (wireLit (cs := cs) ⟨i, ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩⟩).negate⟩

private def gateExtDef? {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    Option (ER.ExtDef V) :=
  extDefOfGate w.1 w.2 (wireIdx w) (cs[w.1].gate w.2)

private def allWires (cs : List (CF.PropCircuit V)) : List (WireAddr cs) :=
  (List.finRange cs.length).flatMap fun i =>
    (List.finRange (cs[i].lastIdx + 1)).map fun k => ⟨i, k⟩

private theorem mem_allWires {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    w ∈ allWires cs := by
  simp only [allWires, List.mem_flatMap, List.mem_map]
  exact ⟨w.1, List.mem_finRange w.1, w.2, List.mem_finRange w.2, rfl⟩

private theorem length_allWires (cs : List (CF.PropCircuit V)) :
    (allWires cs).length = CF.dagSize cs := by
  simp only [allWires, CF.dagSize, List.length_flatMap, List.length_map, List.length_finRange]
  have hmap : (List.finRange cs.length).map (fun i : Fin cs.length => cs[i].lastIdx + 1) =
      cs.map CF.PropCircuit.gateCount := by
    refine List.ext_getElem ?_ ?_
    · simp only [List.length_map, List.length_finRange]
    · intro n h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
  rw [hmap]

private theorem pairwise_wireIdx_allWires (cs : List (CF.PropCircuit V)) :
    (allWires cs).Pairwise (fun u v => wireIdx u < wireIdx v) := by
  have hfin : ∀ n : ℕ, (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
    intro n
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  rw [allWires, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (hfin (cs[i].lastIdx + 1)).imp fun {a b} hab => ?_
    simp only [wireIdx]
    omega
  · refine (hfin cs.length).imp fun {i j} hij => ?_
    intro u hu v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hu
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv
    have hsucc := prefixGates_succ (cs := cs) i
    have hmono : prefixGates cs (i.val + 1) ≤ prefixGates cs j.val :=
      prefixGates_mono (cs := cs) (Nat.succ_le_of_lt hij)
    have ha : a.val < cs[i].gateCount := a.isLt
    change 2 + prefixGates cs i.val + a.val < 2 + prefixGates cs j.val + b.val
    omega

private def botExtDef (V : Type*) : ER.ExtDef V :=
  ⟨1, (.inr 0, true), (.inr 0, false)⟩

private def csExtDefs (cs : List (CF.PropCircuit V)) : List (ER.ExtDef V) :=
  ((allWires cs).filterMap gateExtDef?).reverse ++ [botExtDef V]

private theorem length_csExtDefs_le (cs : List (CF.PropCircuit V)) :
    (csExtDefs cs).length ≤ CF.dagSize cs + 1 := by
  simp only [csExtDefs, List.length_append, List.length_reverse, List.length_singleton]
  have h1 : ((allWires cs).filterMap gateExtDef?).length ≤ (allWires cs).length :=
    List.length_filterMap_le _ _
  rw [length_allWires] at h1
  omega

private theorem validExtSeq_of_desc {ds : List (ER.ExtDef V)}
    (hself : ∀ d ∈ ds, LitIdxLt d.lhs d.idx ∧ LitIdxLt d.rhs d.idx)
    (hdesc : ds.Pairwise (fun d e => e.idx < d.idx)) :
    ER.ValidExtSeq ds := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    rw [List.pairwise_cons] at hdesc
    have hd := hself d List.mem_cons_self
    refine .cons (ih (fun e he => hself e (List.mem_cons_of_mem _ he)) hdesc.2)
      (fun h => Nat.lt_irrefl d.idx (hd.1 d.idx h))
      (fun h => Nat.lt_irrefl d.idx (hd.2 d.idx h)) ?_
    intro e he
    have hed : e.idx < d.idx := hdesc.1 e he
    have heself := hself e (List.mem_cons_of_mem _ he)
    exact ⟨Nat.ne_of_lt hed,
      fun h => Nat.lt_irrefl d.idx (Nat.lt_trans (heself.1 d.idx h) hed),
      fun h => Nat.lt_irrefl d.idx (Nat.lt_trans (heself.2 d.idx h) hed)⟩

private theorem validExtSeq_csExtDefs (cs : List (CF.PropCircuit V)) :
    ER.ValidExtSeq (csExtDefs cs) := by
  have hgate_idx : ∀ w : WireAddr cs, ∀ d : ER.ExtDef V, gateExtDef? w = some d →
      d.idx = wireIdx w ∧ 2 ≤ d.idx ∧ LitIdxLt d.lhs d.idx ∧ LitIdxLt d.rhs d.idx := by
    intro w d hd
    unfold gateExtDef? at hd
    cases hg : cs[w.1].gate w.2 with
    | falsum => rw [hg] at hd; simp only [extDefOfGate] at hd; cases hd
    | atom _ => rw [hg] at hd; simp only [extDefOfGate] at hd; cases hd
    | and a b =>
      rw [hg] at hd; simp only [extDefOfGate] at hd
      injection hd with hd
      subst hd
      exact ⟨rfl, by simp only [wireIdx]; omega, wireLit_child_idxLt a, wireLit_child_idxLt b⟩
    | or a b =>
      rw [hg] at hd; simp only [extDefOfGate] at hd
      injection hd with hd
      subst hd
      exact ⟨rfl, by simp only [wireIdx]; omega,
        litIdxLt_negate (wireLit_child_idxLt a), litIdxLt_negate (wireLit_child_idxLt b)⟩
    | imp a b =>
      rw [hg] at hd; simp only [extDefOfGate] at hd
      injection hd with hd
      subst hd
      exact ⟨rfl, by simp only [wireIdx]; omega,
        wireLit_child_idxLt a, litIdxLt_negate (wireLit_child_idxLt b)⟩
  have hself : ∀ d ∈ csExtDefs cs, LitIdxLt d.lhs d.idx ∧ LitIdxLt d.rhs d.idx := by
    intro d hd
    simp only [csExtDefs, List.mem_append, List.mem_reverse, List.mem_filterMap,
      List.mem_singleton] at hd
    rcases hd with ⟨w, -, hdw⟩ | rfl
    · exact ⟨(hgate_idx w d hdw).2.2.1, (hgate_idx w d hdw).2.2.2⟩
    · refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;>
      · simp only [botExtDef] at hk ⊢
        injection hk with hk'
        omega
  have hfm_aux : ∀ ws : List (WireAddr cs),
      ws.Pairwise (fun u v => wireIdx u < wireIdx v) →
      (ws.filterMap gateExtDef?).Pairwise (fun d e => d.idx < e.idx) := by
    intro ws hp
    induction ws with
    | nil => exact .nil
    | cons w ws ih =>
      rw [List.pairwise_cons] at hp
      cases hd : gateExtDef? w with
      | none =>
        simp only [List.filterMap_cons, hd]
        exact ih hp.2
      | some d =>
        simp only [List.filterMap_cons, hd, List.pairwise_cons]
        refine ⟨fun e he => ?_, ih hp.2⟩
        obtain ⟨u, hu, heu⟩ := List.mem_filterMap.1 he
        rw [(hgate_idx w d hd).1, (hgate_idx u e heu).1]
        exact hp.1 u hu
  have hfm := hfm_aux (allWires cs) (pairwise_wireIdx_allWires cs)
  have hdesc : (csExtDefs cs).Pairwise (fun d e => e.idx < d.idx) := by
    rw [csExtDefs, List.pairwise_append]
    refine ⟨List.pairwise_reverse.2 hfm, List.pairwise_singleton _ _, ?_⟩
    intro d hd e he
    rw [List.mem_singleton.1 he]
    obtain ⟨w, -, hdw⟩ := List.mem_filterMap.1 (List.mem_reverse.1 hd)
    have h2 := (hgate_idx w d hdw).2.1
    simp only [botExtDef]
    omega
  exact validExtSeq_of_desc hself hdesc

private theorem gateExtDef?_mem_csExtDefs {cs : List (CF.PropCircuit V)} (w : WireAddr cs)
    {d : ER.ExtDef V} (hd : gateExtDef? w = some d) : d ∈ csExtDefs cs := by
  simp only [csExtDefs, List.mem_append, List.mem_reverse, List.mem_filterMap]
  exact Or.inl ⟨w, mem_allWires w, hd⟩

private theorem botExtDef_mem_csExtDefs (cs : List (CF.PropCircuit V)) :
    botExtDef V ∈ csExtDefs cs := by
  simp only [csExtDefs, List.mem_append, List.mem_singleton, or_true]

/-! ##### Gate defining clauses available in `ls` -/

private structure GateClausesAvail {cs : List (CF.PropCircuit V)} (ls : List (Clause (V ⊕ ℕ))) :
    Prop where
  botNeg : HasSubclause ls [(.inr 1, false)]
  memExt : ∀ d ∈ csExtDefs cs, ∀ c ∈ d.clauses, c ∈ ls

private theorem GateClausesAvail.of_grows [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls ls' : List (Clause (V ⊕ ℕ))} {n : ℕ}
    (g : ResGrows ψ ls ls' n) (h : GateClausesAvail (cs := cs) ls) :
    GateClausesAvail (cs := cs) ls' :=
  ⟨g.hasSubclause h.botNeg, fun d hd c hc => g.subset (h.memExt d hd c hc)⟩

private theorem GateClausesAvail.extTriple {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    (w : WireAddr cs) {lhs rhs : Literal (V ⊕ ℕ)}
    (hdw : gateExtDef? w = some ⟨wireIdx w, lhs, rhs⟩) :
    HasSubclause ls [(.inr (wireIdx w), false), lhs] ∧
      HasSubclause ls [(.inr (wireIdx w), false), rhs] ∧
      HasSubclause ls [(.inr (wireIdx w), true), lhs.negate, rhs.negate] := by
  let d : ER.ExtDef V := ⟨wireIdx w, lhs, rhs⟩
  have hd : d ∈ csExtDefs cs := gateExtDef?_mem_csExtDefs w hdw
  exact ⟨hasSubclause_of_mem (h.memExt d hd _ List.mem_cons_self),
    hasSubclause_of_mem (h.memExt d hd _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    hasSubclause_of_mem (h.memExt d hd _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

private theorem GateClausesAvail.andClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .and a b) :
    let u := wireLit (cs := cs) ⟨i, k⟩
    let la := wireLit (cs := cs) ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩
    let lb := wireLit (cs := cs) ⟨i, ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩⟩
    HasSubclause ls [u.negate, la] ∧ HasSubclause ls [u.negate, lb] ∧
      HasSubclause ls [u, la.negate, lb.negate] := by
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), true) := by
    unfold wireLit; dsimp only; rw [hg]; rfl
  obtain ⟨h1, h2, h3⟩ := h.extTriple ⟨i, k⟩ (by unfold gateExtDef?; dsimp only; rw [hg]; rfl)
  dsimp only
  rw [hu]
  exact ⟨h1, h2, h3⟩

private theorem GateClausesAvail.orClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .or a b) :
    let u := wireLit (cs := cs) ⟨i, k⟩
    let la := wireLit (cs := cs) ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩
    let lb := wireLit (cs := cs) ⟨i, ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩⟩
    HasSubclause ls [u, la.negate] ∧ HasSubclause ls [u, lb.negate] ∧
      HasSubclause ls [u.negate, la, lb] := by
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), false) := by
    unfold wireLit; dsimp only; rw [hg]; rfl
  obtain ⟨h1, h2, h3⟩ := h.extTriple ⟨i, k⟩ (by unfold gateExtDef?; dsimp only; rw [hg]; rfl)
  rw [negate_negate, negate_negate] at h3
  dsimp only
  rw [hu]
  exact ⟨h1, h2, h3⟩

private theorem GateClausesAvail.impClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .imp a b) :
    let u := wireLit (cs := cs) ⟨i, k⟩
    let la := wireLit (cs := cs) ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩
    let lb := wireLit (cs := cs) ⟨i, ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩⟩
    HasSubclause ls [u, la] ∧ HasSubclause ls [u, lb.negate] ∧
      HasSubclause ls [u.negate, la.negate, lb] := by
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), false) := by
    unfold wireLit; dsimp only; rw [hg]; rfl
  obtain ⟨h1, h2, h3⟩ := h.extTriple ⟨i, k⟩ (by unfold gateExtDef?; dsimp only; rw [hg]; rfl)
  rw [negate_negate] at h3
  dsimp only
  rw [hu]
  exact ⟨h1, h2, h3⟩

/-! ##### Phase 1: Pairwise equivalence clauses `[ū, v]` for equal-formula wires -/

private theorem resGrows_equiv_disj [DecidableEq V] {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))}
    (h : ψ.IsProof ls) {u v a₁ a₂ b₁ b₂ : Literal (V ⊕ ℕ)}
    (heqa : EquivAvail ls a₁ a₂) (heqb : EquivAvail ls b₁ b₂)
    (hu3 : HasSubclause ls [u.negate, a₁, b₁])
    (hv1 : HasSubclause ls [v, a₂.negate]) (hv2 : HasSubclause ls [v, b₂.negate]) :
    ∃ ls', ResGrows ψ ls ls' 4 ∧ EquivAvail ls' u v := by
  obtain ⟨ls1, g1, h1⟩ := resGrows_rewrite (a := a₁) (b := a₂) (S := [u.negate, b₁]) h heqa
    (hasSubclause_mono hu3 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls2, g2, h2⟩ := resGrows_rewrite (a := b₁) (b := b₂) (S := [u.negate, a₂]) g1.proof
    (heqb.of_grows g1) (hasSubclause_mono h1 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := a₂) (S := [u.negate, v, b₂]) g2.proof
    (hasSubclause_mono h2 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono ((g1.trans g2).hasSubclause hv1) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls4, g4, h4⟩ := resGrows_cut (a := b₂) (S := [u.negate, v]) g3.proof
    (hasSubclause_mono h3 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (((g1.trans g2).trans g3).hasSubclause hv2)
      (by simp only [List.mem_cons]; tauto))
  exact ⟨ls4, (((g1.trans g2).trans g3).trans g4).mono (by omega), Or.inr h4⟩

private theorem EquivAvail.negate {W : Type*} {ls : List (Clause W)} {a b : Literal W}
    (h : EquivAvail ls b a) : EquivAvail ls a.negate b.negate := by
  rcases h with rfl | hcl
  · exact Or.inl rfl
  · refine Or.inr (hasSubclause_mono hcl fun l hl => ?_)
    simp only [List.mem_cons, negate_negate] at hl ⊢
    tauto

private theorem resGrows_equiv_pair [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls) (u v : WireAddr cs)
    (hform : wireFormulaOf u = wireFormulaOf v)
    (hprev : ∀ u' v' : WireAddr cs, wireFormulaOf u' = wireFormulaOf v' →
      (wireFormulaOf u').size < (wireFormulaOf u).size →
      EquivAvail ls (wireLit u') (wireLit v')) :
    ∃ ls', ResGrows ψ ls ls' 4 ∧ EquivAvail ls' (wireLit u) (wireLit v) := by
  rcases u with ⟨i₁, k₁⟩
  rcases v with ⟨i₂, k₂⟩
  cases hg₁ : cs[i₁].gate k₁ with
  | falsum =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = ⊥ := by
      simp only [wireFormulaOf]
      rw [CF.PropCircuit.wireFormula.eq_def, hg₁]
    have hg₂ : cs[i₂].gate k₂ = .falsum := wireFormula_eq_bot (hform.symm.trans hf₁)
    exact ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 4),
      Or.inl (by dsimp only [wireLit]; rw [hg₁, hg₂]; rfl)⟩
  | atom x =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = .atom x := by
      simp only [wireFormulaOf]
      rw [CF.PropCircuit.wireFormula.eq_def, hg₁]
    have hg₂ : cs[i₂].gate k₂ = .atom x := wireFormula_eq_atom (hform.symm.trans hf₁)
    exact ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 4),
      Or.inl (by dsimp only [wireLit]; rw [hg₁, hg₂]; rfl)⟩
  | and a₁ b₁ =>
    let wa₁ : WireAddr cs := ⟨i₁, ⟨a₁.val, Nat.lt_trans a₁.isLt k₁.isLt⟩⟩
    let wb₁ : WireAddr cs := ⟨i₁, ⟨b₁.val, Nat.lt_trans b₁.isLt k₁.isLt⟩⟩
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = .and (wireFormulaOf wa₁) (wireFormulaOf wb₁) := by
      simp only [wireFormulaOf, wa₁, wb₁]
      rw [CF.PropCircuit.wireFormula.eq_def, hg₁]
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_and (hform.symm.trans hf₁)
    let wa₂ : WireAddr cs := ⟨i₂, ⟨a₂.val, Nat.lt_trans a₂.isLt k₂.isLt⟩⟩
    let wb₂ : WireAddr cs := ⟨i₂, ⟨b₂.val, Nat.lt_trans b₂.isLt k₂.isLt⟩⟩
    have hlt_a : (wireFormulaOf wa₁).size < (wireFormulaOf ⟨i₁, k₁⟩).size :=
      hf₁ ▸ (by simp only [Proposition.size]; omega)
    have hlt_b : (wireFormulaOf wb₁).size < (wireFormulaOf ⟨i₁, k₁⟩).size :=
      hf₁ ▸ (by simp only [Proposition.size]; omega)
    obtain ⟨hu1, hu2, -⟩ := hg.andClauses hg₁
    obtain ⟨-, -, hv3⟩ := hg.andClauses hg₂
    obtain ⟨ls', g', heq'⟩ := resGrows_equiv_disj
      (u := (wireLit (cs := cs) ⟨i₂, k₂⟩).negate) (v := (wireLit (cs := cs) ⟨i₁, k₁⟩).negate) h
      (hprev wa₁ wa₂ ha₂.symm hlt_a).negate (hprev wb₁ wb₂ hb₂.symm hlt_b).negate
      (by simpa only [negate_negate] using hv3) (by simpa only [negate_negate] using hu1)
      (by simpa only [negate_negate] using hu2)
    exact ⟨ls', g', by simpa only [negate_negate] using heq'.negate⟩
  | or a₁ b₁ =>
    let wa₁ : WireAddr cs := ⟨i₁, ⟨a₁.val, Nat.lt_trans a₁.isLt k₁.isLt⟩⟩
    let wb₁ : WireAddr cs := ⟨i₁, ⟨b₁.val, Nat.lt_trans b₁.isLt k₁.isLt⟩⟩
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = .or (wireFormulaOf wa₁) (wireFormulaOf wb₁) := by
      simp only [wireFormulaOf, wa₁, wb₁]
      rw [CF.PropCircuit.wireFormula.eq_def, hg₁]
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_or (hform.symm.trans hf₁)
    let wa₂ : WireAddr cs := ⟨i₂, ⟨a₂.val, Nat.lt_trans a₂.isLt k₂.isLt⟩⟩
    let wb₂ : WireAddr cs := ⟨i₂, ⟨b₂.val, Nat.lt_trans b₂.isLt k₂.isLt⟩⟩
    have hlt_a : (wireFormulaOf wa₁).size < (wireFormulaOf ⟨i₁, k₁⟩).size :=
      hf₁ ▸ (by simp only [Proposition.size]; omega)
    have hlt_b : (wireFormulaOf wb₁).size < (wireFormulaOf ⟨i₁, k₁⟩).size :=
      hf₁ ▸ (by simp only [Proposition.size]; omega)
    obtain ⟨-, -, hu3⟩ := hg.orClauses hg₁
    obtain ⟨hv1, hv2, -⟩ := hg.orClauses hg₂
    exact resGrows_equiv_disj h (hprev wa₁ wa₂ ha₂.symm hlt_a) (hprev wb₁ wb₂ hb₂.symm hlt_b)
      hu3 hv1 hv2
  | imp a₁ b₁ =>
    let wa₁ : WireAddr cs := ⟨i₁, ⟨a₁.val, Nat.lt_trans a₁.isLt k₁.isLt⟩⟩
    let wb₁ : WireAddr cs := ⟨i₁, ⟨b₁.val, Nat.lt_trans b₁.isLt k₁.isLt⟩⟩
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = .imp (wireFormulaOf wa₁) (wireFormulaOf wb₁) := by
      simp only [wireFormulaOf, wa₁, wb₁]
      rw [CF.PropCircuit.wireFormula.eq_def, hg₁]
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_imp (hform.symm.trans hf₁)
    let wa₂ : WireAddr cs := ⟨i₂, ⟨a₂.val, Nat.lt_trans a₂.isLt k₂.isLt⟩⟩
    let wb₂ : WireAddr cs := ⟨i₂, ⟨b₂.val, Nat.lt_trans b₂.isLt k₂.isLt⟩⟩
    have hlt_a : (wireFormulaOf wa₂).size < (wireFormulaOf ⟨i₁, k₁⟩).size := by
      change (cs[i₂].wireFormula ⟨a₂.val, Nat.lt_trans a₂.isLt k₂.isLt⟩).size < _
      rw [ha₂, hf₁]
      simp only [Proposition.size]
      omega
    have hlt_b : (wireFormulaOf wb₁).size < (wireFormulaOf ⟨i₁, k₁⟩).size :=
      hf₁ ▸ (by simp only [Proposition.size]; omega)
    obtain ⟨-, -, hu3⟩ := hg.impClauses hg₁
    obtain ⟨hv1, hv2, -⟩ := hg.impClauses hg₂
    exact resGrows_equiv_disj h (hprev wa₂ wa₁ ha₂ hlt_a).negate (hprev wb₁ wb₂ hb₂.symm hlt_b)
      hu3 (by simpa only [negate_negate] using hv1) hv2

private theorem resGrows_equiv_all [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls) :
    ∃ ls', ResGrows ψ ls ls' (4 * CF.dagSize cs ^ 2) ∧
      ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
        EquivAvail ls' (wireLit u) (wireLit v) := by
  let allPairs : List (WireAddr cs × WireAddr cs) :=
    (allWires cs).flatMap fun u => (allWires cs).map fun v => (u, v)
  have hmem_pairs (u v : WireAddr cs) : (u, v) ∈ allPairs :=
    List.mem_flatMap.2 ⟨u, mem_allWires u, List.mem_map.2 ⟨v, mem_allWires v, rfl⟩⟩
  have hlen_pairs : allPairs.length = CF.dagSize cs ^ 2 := by
    simp [allPairs, length_allWires, sq]
  have hstep_list (M : ℕ) (ps : List (WireAddr cs × WireAddr cs)) :
      ∀ (ls0 : List (Clause (V ⊕ ℕ))), ψ.IsProof ls0 → GateClausesAvail (cs := cs) ls0 →
        (∀ u' v' : WireAddr cs, wireFormulaOf u' = wireFormulaOf v' →
          (wireFormulaOf u').size < M → EquivAvail ls0 (wireLit u') (wireLit v')) →
        ∃ ls1, ResGrows ψ ls0 ls1
            (4 * ps.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
              (wireFormulaOf p.1).size = M))) ∧
          ∀ p ∈ ps, wireFormulaOf p.1 = wireFormulaOf p.2 → (wireFormulaOf p.1).size = M →
            EquivAvail ls1 (wireLit p.1) (wireLit p.2) := by
    induction ps with
    | nil => intro ls0 h0 _ _; exact ⟨ls0, ResGrows.refl h0, fun _ h => absurd h List.not_mem_nil⟩
    | cons p ps ih =>
      intro ls0 h0 hg0 hprev
      obtain ⟨ls1, g1, h1⟩ := ih ls0 h0 hg0 hprev
      by_cases hp : wireFormulaOf p.1 = wireFormulaOf p.2 ∧ (wireFormulaOf p.1).size = M
      · obtain ⟨ls2, g2, h2⟩ := resGrows_equiv_pair g1.proof (hg0.of_grows g1) p.1 p.2 hp.1
          fun u' v' hf hlt => (hprev u' v' hf (hp.2 ▸ hlt)).of_grows g1
        refine ⟨ls2, (g1.trans g2).mono ?_, fun q hq hqf hqsz => (List.mem_cons.1 hq).elim
          (fun h => h ▸ h2) fun h => (h1 q h hqf hqsz).of_grows g2⟩
        rw [List.countP_cons_of_pos (by simp only [decide_eq_true_eq]; exact hp)]
        omega
      · refine ⟨ls1, g1.mono ?_, fun q hq hqf hqsz => (List.mem_cons.1 hq).elim
          (fun h => absurd ⟨h ▸ hqf, h ▸ hqsz⟩ hp) fun h => h1 q h hqf hqsz⟩
        rw [List.countP_cons_of_neg (by simpa only [decide_eq_true_eq] using hp)]
  have hcnt_aux (M : ℕ) (ps : List (WireAddr cs × WireAddr cs)) :
      ps.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
          (wireFormulaOf p.1).size < M)) +
        ps.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
          (wireFormulaOf p.1).size = M)) =
        ps.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
          (wireFormulaOf p.1).size < M + 1)) := by
    induction ps with
    | nil => rfl
    | cons p ps ihp =>
      by_cases hf : wireFormulaOf p.1 = wireFormulaOf p.2
      · simp only [List.countP_cons, hf, true_and, decide_eq_true_eq]
        split_ifs <;> omega
      · simp only [List.countP_cons, hf, false_and, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega
  have hbyM : ∀ M : ℕ, ∃ ls1, ResGrows ψ ls ls1
      (4 * allPairs.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
        (wireFormulaOf p.1).size < M))) ∧
      ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v → (wireFormulaOf u).size < M →
        EquivAvail ls1 (wireLit u) (wireLit v) := by
    intro M
    induction M with
    | zero => exact ⟨ls, (ResGrows.refl h).mono (Nat.zero_le _), fun _ _ _ hlt => by omega⟩
    | succ M ih =>
      obtain ⟨ls1, g1, h1⟩ := ih
      obtain ⟨ls2, g2, h2⟩ := hstep_list M allPairs ls1 g1.proof (hg.of_grows g1) h1
      have hcnt := hcnt_aux M allPairs
      refine ⟨ls2, (g1.trans g2).mono (by omega), fun u v hform hlt => ?_⟩
      by_cases hltM : (wireFormulaOf u).size < M
      · exact (h1 u v hform hltM).of_grows g2
      · exact h2 (u, v) (hmem_pairs u v) hform (by dsimp only; omega)
  let Mmax := 1 + ((allWires cs).map (fun w => (wireFormulaOf w).size)).foldr max 0
  have hfold : ∀ (xs : List (WireAddr cs)) (w : WireAddr cs), w ∈ xs →
      (wireFormulaOf w).size ≤ (xs.map (fun u => (wireFormulaOf u).size)).foldr max 0 := by
    intro xs w
    induction xs with
    | nil => intro hw; exact absurd hw List.not_mem_nil
    | cons x xs ih =>
      intro hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact le_max_left _ _
      · exact (ih hw).trans (le_max_right _ _)
  obtain ⟨ls', g', h'⟩ := hbyM Mmax
  have hle : allPairs.countP (fun p => decide (wireFormulaOf p.1 = wireFormulaOf p.2 ∧
      (wireFormulaOf p.1).size < Mmax)) ≤ CF.dagSize cs ^ 2 := hlen_pairs ▸ List.countP_le_length
  exact ⟨ls', g'.mono (by omega),
    fun u v hf => h' u v hf (Nat.lt_one_add_iff.2 (hfold (allWires cs) u (mem_allWires u)))⟩

/-! ##### Phase 2: Replaying hypotheses, the 9 Frege axioms, and modus ponens in `ER` -/

private theorem resGrows_hyp_imps [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {i : Fin cs.length} (Δ : List (Literal V)) :
    ∀ {k : Fin (cs[i].lastIdx + 1)} {S : List (Literal (V ⊕ ℕ))} {ls : List (Clause (V ⊕ ℕ))},
      ψ.IsProof ls → GateClausesAvail (cs := cs) ls →
      cs[i].wireFormula k = Frege.Formula.imps (Δ.map Literal.negFormula) ⊥ →
      HasSubclause ls (Δ.map (Prod.map Sum.inl id) ++ S) →
      ∃ ls', ResGrows ψ ls ls' (4 * Δ.length) ∧
        HasSubclause ls' (wireLit (cs := cs) ⟨i, k⟩ :: S) := by
  induction Δ with
  | nil =>
    intro k S ls h _ _ hS
    exact ⟨ls, ResGrows.refl h, hasSubclause_mono hS fun _ hl => List.mem_cons_of_mem _ hl⟩
  | cons l Δ ih =>
    intro k S ls h hg hk hS
    simp only [List.map_cons, Frege.Formula.imps_cons] at hk
    obtain ⟨a, b, hab, ha, hb⟩ := wireFormula_eq_imp hk
    let wa : WireAddr cs := ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩
    let wb : WireAddr cs := ⟨i, ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩⟩
    let w : WireAddr cs := ⟨i, k⟩
    obtain ⟨hw1, hw2, -⟩ := hg.impClauses hab
    rcases l with ⟨v, pol⟩
    cases pol with
    | false =>
      have hwa : wireLit wa = (.inl v, true) := by
        dsimp only [wireLit, wa]; rw [wireFormula_eq_atom ha]; rfl
      have hS' : HasSubclause ls
          (Std.Sat.Literal.negate (.inl v, true) ::
            (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S))) :=
        hasSubclause_mono hS fun x hx => by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
          tauto
      have hw1'' : HasSubclause ls
          ((.inl v, true) :: (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S))) :=
        hasSubclause_mono (hwa ▸ hw1) fun x hx => by
          simp only [List.mem_cons, List.mem_append] at hx ⊢
          tauto
      obtain ⟨ls1, g1, h1⟩ := resGrows_cut h hw1'' hS'
      obtain ⟨ls2, g2, h2⟩ := ih g1.proof (hg.of_grows g1) hb h1
      have hw2' : HasSubclause ls2 ((wireLit wb).negate :: (wireLit w :: S)) :=
        hasSubclause_mono ((g1.trans g2).hasSubclause hw2) fun x hx => by
          simp only [List.mem_cons] at hx ⊢
          tauto
      obtain ⟨ls3, g3, h3⟩ := resGrows_cut g2.proof h2 hw2'
      refine ⟨ls3, ((g1.trans g2).trans g3).mono ?_, h3⟩
      simp only [List.length_cons]
      omega
    | true =>
      obtain ⟨a1, a2, ha12, ha1, ha2⟩ := wireFormula_eq_imp ha
      let wa1 : WireAddr cs := ⟨i, ⟨a1.val, Nat.lt_trans a1.isLt (Nat.lt_trans a.isLt k.isLt)⟩⟩
      let wa2 : WireAddr cs := ⟨i, ⟨a2.val, Nat.lt_trans a2.isLt (Nat.lt_trans a.isLt k.isLt)⟩⟩
      have hlit1 : wireLit wa1 = (.inl v, true) := by
        dsimp only [wireLit, wa1]; rw [wireFormula_eq_atom ha1]; rfl
      have hlit2 : wireLit wa2 = (.inr 1, true) := by
        dsimp only [wireLit, wa2]; rw [wireFormula_eq_bot ha2]; rfl
      obtain ⟨-, -, ha3⟩ := hg.impClauses ha12
      have ha3' : HasSubclause ls [(.inr 1, true), (wireLit wa).negate, (.inl v, false)] := by
        have h' : HasSubclause ls [(wireLit wa).negate, (wireLit wa1).negate, wireLit wa2] := ha3
        rw [hlit1, hlit2] at h'
        exact hasSubclause_mono h' fun x hx => by simp only [List.mem_cons] at hx ⊢; tauto
      have hbot' : HasSubclause ls
          [Std.Sat.Literal.negate (.inr 1, true), (wireLit wa).negate, (.inl v, false)] :=
        hasSubclause_mono hg.botNeg fun x hx => by simp only [List.mem_cons] at hx ⊢; tauto
      obtain ⟨ls1, g1, h1⟩ := resGrows_cut h ha3' hbot'
      obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit wa) (S := [wireLit w, (.inl v, false)])
        g1.proof
        (hasSubclause_mono (g1.hasSubclause hw1) fun x hx => by
          simp only [List.mem_cons] at hx ⊢; tauto)
        (hasSubclause_mono h1 fun x hx => by simp only [List.mem_cons] at hx ⊢; tauto)
      have h2' : HasSubclause ls2
          (Std.Sat.Literal.negate (.inl v, true) ::
            (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S))) :=
        hasSubclause_mono h2 fun x hx => by
          simp only [List.mem_cons, List.mem_append] at hx ⊢
          rcases hx with rfl | rfl | hx
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact absurd hx List.not_mem_nil
      have hS' : HasSubclause ls2
          ((.inl v, true) :: (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S))) :=
        hasSubclause_mono ((g1.trans g2).hasSubclause hS) fun x hx => by
          simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
          tauto
      obtain ⟨ls3, g3, h3⟩ := resGrows_cut g2.proof hS' h2'
      obtain ⟨ls4, g4, h4⟩ := ih g3.proof (hg.of_grows ((g1.trans g2).trans g3)) hb h3
      have hw2' : HasSubclause ls4 ((wireLit wb).negate :: (wireLit w :: S)) :=
        hasSubclause_mono ((((g1.trans g2).trans g3).trans g4).hasSubclause hw2) fun x hx => by
          simp only [List.mem_cons] at hx ⊢
          tauto
      obtain ⟨ls5, g5, h5⟩ := resGrows_cut g4.proof h4 hw2'
      refine ⟨ls5, ((((g1.trans g2).trans g3).trans g4).trans g5).mono ?_, h5⟩
      simp only [List.length_cons]
      omega

/-! ##### Splitting the 9 Frege axiom schemes into small bounded-heartbeat helpers -/

private theorem resGrows_ax_k [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp A (Frege.Formula.imp B A)) :
    ∃ ls', ResGrows ψ ls ls' 3 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  let w : WireAddr cs := ⟨i, Fin.last cs[i].lastIdx⟩
  let lw := wireLit w
  obtain ⟨a1, w1, hgw, ha1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨b, a2, hgw1, -, ha2⟩ := wireFormula_eq_imp hw1
  let wa1 : WireAddr cs := ⟨i, ⟨a1.val, Nat.lt_trans a1.isLt (Fin.last _).isLt⟩⟩
  let ww1 : WireAddr cs := ⟨i, ⟨w1.val, Nat.lt_trans w1.isLt (Fin.last _).isLt⟩⟩
  let wa2 : WireAddr cs := ⟨i, ⟨a2.val, Nat.lt_trans a2.isLt ww1.2.isLt⟩⟩
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, hw1I2, -⟩ := hg.impClauses hgw1
  have h1_in : HasSubclause ls [wireLit wa1, lw] :=
    hasSubclause_mono hwI1 (by simp only [List.mem_cons]; tauto)
  obtain ⟨ls1, g1, h1⟩ := resGrows_rewrite h (heq wa1 wa2 (ha1.trans ha2.symm)) h1_in
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit wa2) (S := [lw, wireLit ww1]) g1.proof
    (hasSubclause_mono h1 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g1.hasSubclause hw1I2) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := wireLit ww1) (S := [lw]) g2.proof
    (hasSubclause_mono h2 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono ((g1.trans g2).hasSubclause hwI2) (by simp only [List.mem_cons]; tauto))
  exact ⟨ls3, ((g1.trans g2).trans g3).mono (by omega), h3⟩

/-- Shared 4-step outer implication unpacking for nested `X → (Y → (Z → W))` axioms (`S` and
`orElim`). -/
private theorem resGrows_imp_chain4 {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls : List (Clause W)} (h : ψ.IsProof ls) {lw lw2 lw21 lw22 lx ly : Literal W}
    (hwI2 : HasSubclause ls [lw, lw2.negate])
    (hw2I1 : HasSubclause ls [lw2, lw21]) (hw2I2 : HasSubclause ls [lw2, lw22.negate])
    (hw22I1 : HasSubclause ls [lw22, lx]) (hw22I2 : HasSubclause ls [lw22, ly.negate]) :
    ∃ ls4, ResGrows ψ ls ls4 4 ∧ HasSubclause ls4 [lw, lw21] ∧
      HasSubclause ls4 [lw, lx] ∧ HasSubclause ls4 [lw, ly.negate] := by
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := lw2) (S := [lw, lw21]) h
    (hasSubclause_mono hw2I1 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono hwI2 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := lw2) (S := [lw, lw22.negate]) g1.proof
    (hasSubclause_mono (g1.hasSubclause hw2I2) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g1.hasSubclause hwI2) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := lw22) (S := [lw, lx]) g2.proof
    (hasSubclause_mono ((g1.trans g2).hasSubclause hw22I1) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h2 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls4, g4, h4⟩ := resGrows_cut (a := lw22) (S := [lw, ly.negate]) g3.proof
    (hasSubclause_mono (((g1.trans g2).trans g3).hasSubclause hw22I2)
      (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g3.hasSubclause h2) (by simp only [List.mem_cons]; tauto))
  exact ⟨ls4, ((g1.trans g2).trans g3).trans g4,
    ((g2.trans g3).trans g4).hasSubclause h1, g4.hasSubclause h3, h4⟩

private theorem resGrows_ax_s [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B C : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Frege.Formula.imp A (Frege.Formula.imp B C))
      (Frege.Formula.imp (Frege.Formula.imp A B) (Frege.Formula.imp A C))) :
    ∃ ls', ResGrows ψ ls ls' 15 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨w1, w2, hgw, hw1, hw2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, w11, hgw1, ha1, hw11⟩ := wireFormula_eq_imp hw1
  obtain ⟨b1, c1, hgw11, hb1, hc1⟩ := wireFormula_eq_imp hw11
  obtain ⟨w21, w22, hgw2, hw21, hw22⟩ := wireFormula_eq_imp hw2
  obtain ⟨a2, b2, hgw21, ha2, hb2⟩ := wireFormula_eq_imp hw21
  obtain ⟨a3, c2, hgw22, ha3, hc2⟩ := wireFormula_eq_imp hw22
  let ww1 : WireAddr cs := ⟨i, ⟨w1.val, Nat.lt_trans w1.isLt (Fin.last _).isLt⟩⟩
  let ww2 : WireAddr cs := ⟨i, ⟨w2.val, Nat.lt_trans w2.isLt (Fin.last _).isLt⟩⟩
  let wa1 : WireAddr cs := ⟨i, ⟨a1.val, Nat.lt_trans a1.isLt ww1.2.isLt⟩⟩
  let ww11 : WireAddr cs := ⟨i, ⟨w11.val, Nat.lt_trans w11.isLt ww1.2.isLt⟩⟩
  let wb1 : WireAddr cs := ⟨i, ⟨b1.val, Nat.lt_trans b1.isLt ww11.2.isLt⟩⟩
  let wc1 : WireAddr cs := ⟨i, ⟨c1.val, Nat.lt_trans c1.isLt ww11.2.isLt⟩⟩
  let ww21 : WireAddr cs := ⟨i, ⟨w21.val, Nat.lt_trans w21.isLt ww2.2.isLt⟩⟩
  let ww22 : WireAddr cs := ⟨i, ⟨w22.val, Nat.lt_trans w22.isLt ww2.2.isLt⟩⟩
  let wa2 : WireAddr cs := ⟨i, ⟨a2.val, Nat.lt_trans a2.isLt ww21.2.isLt⟩⟩
  let wb2 : WireAddr cs := ⟨i, ⟨b2.val, Nat.lt_trans b2.isLt ww21.2.isLt⟩⟩
  let wa3 : WireAddr cs := ⟨i, ⟨a3.val, Nat.lt_trans a3.isLt ww22.2.isLt⟩⟩
  let wc2 : WireAddr cs := ⟨i, ⟨c2.val, Nat.lt_trans c2.isLt ww22.2.isLt⟩⟩
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨-, -, hw11I3⟩ := hg.impClauses hgw11
  obtain ⟨hw2I1, hw2I2, -⟩ := hg.impClauses hgw2
  obtain ⟨-, -, hw21I3⟩ := hg.impClauses hgw21
  obtain ⟨hw22I1, hw22I2, -⟩ := hg.impClauses hgw22
  have heq32 := heq wa3 wa2 (ha3.trans ha2.symm)
  have heq31 := heq wa3 wa1 (ha3.trans ha1.symm)
  have heqb := heq wb2 wb1 (hb2.trans hb1.symm)
  have heqc := heq wc1 wc2 (hc1.trans hc2.symm)
  generalize wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩ = lw at hwI1 hwI2 ⊢
  generalize wireLit ww1 = lw1 at hwI1 hw1I3
  generalize wireLit ww2 = lw2 at hwI2 hw2I1 hw2I2
  generalize wireLit wa1 = la1 at hw1I3 heq31
  generalize wireLit ww11 = lw11 at hw1I3 hw11I3
  generalize wireLit wb1 = lb1 at hw11I3 heqb
  generalize wireLit wc1 = lc1 at hw11I3 heqc
  generalize wireLit ww21 = lw21 at hw2I1 hw21I3
  generalize wireLit ww22 = lw22 at hw2I2 hw22I1 hw22I2
  generalize wireLit wa2 = la2 at hw21I3 heq32
  generalize wireLit wb2 = lb2 at hw21I3 heqb
  generalize wireLit wa3 = la3 at hw22I1 heq32 heq31
  generalize wireLit wc2 = lc2 at hw22I2 heqc
  obtain ⟨ls4, g04, h1, h3, h4⟩ := resGrows_imp_chain4 h hwI2 hw2I1 hw2I2 hw22I1 hw22I2
  obtain ⟨ls5, g5, h5⟩ := resGrows_rewrite (a := la3) (b := la2) (S := [lw]) g04.proof
    (heq32.of_grows g04) (hasSubclause_mono h3 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls6, g6, h6⟩ := resGrows_rewrite (a := la3) (b := la1) (S := [lw]) g5.proof
    (heq31.of_grows (g04.trans g5))
    (hasSubclause_mono (g5.hasSubclause h3) (by simp only [List.mem_cons]; tauto))
  have g06 := (g04.trans g5).trans g6
  obtain ⟨ls7, g7, h7⟩ := resGrows_cut (a := lw21) (S := [lw, la2.negate, lb2]) g6.proof
    (hasSubclause_mono ((g5.trans g6).hasSubclause h1) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g06.hasSubclause hw21I3) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls8, g8, h8⟩ := resGrows_cut (a := la2) (S := [lw, lb2]) g7.proof
    (hasSubclause_mono ((g6.trans g7).hasSubclause h5) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h7 (by simp only [List.mem_cons]; tauto))
  have g08 := (g06.trans g7).trans g8
  obtain ⟨ls9, g9, h9⟩ := resGrows_rewrite (a := lb2) (b := lb1) (S := [lw]) g8.proof
    (heqb.of_grows g08) (hasSubclause_mono h8 (by simp only [List.mem_cons]; tauto))
  have g09 := g08.trans g9
  obtain ⟨ls10, g10, h10⟩ := resGrows_cut (a := lw1) (S := [lw, la1.negate, lw11]) g9.proof
    (hasSubclause_mono (g09.hasSubclause hwI1) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g09.hasSubclause hw1I3) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls11, g11, h11⟩ := resGrows_cut (a := la1) (S := [lw, lw11]) g10.proof
    (hasSubclause_mono ((((g7.trans g8).trans g9).trans g10).hasSubclause h6)
      (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h10 (by simp only [List.mem_cons]; tauto))
  have g011 := (g09.trans g10).trans g11
  obtain ⟨ls12, g12, h12⟩ := resGrows_cut (a := lw11) (S := [lw, lb1.negate, lc1]) g11.proof
    (hasSubclause_mono h11 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g011.hasSubclause hw11I3) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls13, g13, h13⟩ := resGrows_cut (a := lb1) (S := [lw, lc1]) g12.proof
    (hasSubclause_mono (((g10.trans g11).trans g12).hasSubclause h9)
      (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h12 (by simp only [List.mem_cons]; tauto))
  have g013 := (g011.trans g12).trans g13
  obtain ⟨ls14, g14, h14⟩ := resGrows_rewrite (a := lc1) (b := lc2) (S := [lw]) g13.proof
    (heqc.of_grows g013) (hasSubclause_mono h13 (by simp only [List.mem_cons]; tauto))
  have g414 := (((((((((g5.trans g6).trans g7).trans g8).trans g9).trans g10).trans g11).trans
    g12).trans g13).trans g14)
  obtain ⟨ls15, g15, h15⟩ := resGrows_cut (a := lc2) (S := [lw]) g14.proof
    (hasSubclause_mono h14 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g414.hasSubclause h4) (by simp only [List.mem_cons]; tauto))
  exact ⟨ls15, ((g013.trans g14).trans g15).mono (by omega), h15⟩

private theorem resGrows_ax_dne [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Proposition.neg (Proposition.neg A)) A) :
    ∃ ls', ResGrows ψ ls ls' 5 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  let w : WireAddr cs := ⟨i, Fin.last cs[i].lastIdx⟩
  let lw := wireLit w
  obtain ⟨w1, a2, hgw, hw1, ha2⟩ := wireFormula_eq_imp hform
  obtain ⟨w2, f1, hgw1, hw2, hf1⟩ := wireFormula_eq_imp hw1
  obtain ⟨a1, f2, hgw2, ha1, -⟩ := wireFormula_eq_imp hw2
  let ww1 : WireAddr cs := ⟨i, ⟨w1.val, Nat.lt_trans w1.isLt (Fin.last _).isLt⟩⟩
  let wa2 : WireAddr cs := ⟨i, ⟨a2.val, Nat.lt_trans a2.isLt (Fin.last _).isLt⟩⟩
  let ww2 : WireAddr cs := ⟨i, ⟨w2.val, Nat.lt_trans w2.isLt ww1.2.isLt⟩⟩
  let wf1 : WireAddr cs := ⟨i, ⟨f1.val, Nat.lt_trans f1.isLt ww1.2.isLt⟩⟩
  let wa1 : WireAddr cs := ⟨i, ⟨a1.val, Nat.lt_trans a1.isLt ww2.2.isLt⟩⟩
  have hgf1 : cs[i].gate wf1.2 = .falsum := wireFormula_eq_bot hf1
  have hlitf1 : wireLit wf1 = (.inr 1, true) := by unfold wireLit; dsimp only [wf1]; rw [hgf1]; rfl
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨hw2I1, -, -⟩ := hg.impClauses hgw2
  have hw1I3' : HasSubclause ls [(.inr 1, true), (wireLit ww1).negate, (wireLit ww2).negate] := by
    have h' : HasSubclause ls [(wireLit ww1).negate, (wireLit ww2).negate, wireLit wf1] := hw1I3
    rw [hlitf1] at h'
    exact hasSubclause_mono h' (by simp only [List.mem_cons]; tauto)
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := (.inr 1, true))
    (S := [(wireLit ww1).negate, (wireLit ww2).negate]) h hw1I3'
    (hasSubclause_mono hg.botNeg (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit ww1) (S := [lw, (wireLit ww2).negate]) g1.proof
    (hasSubclause_mono (g1.hasSubclause hwI1) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h1 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := wireLit ww2) (S := [lw, wireLit wa1]) g2.proof
    (hasSubclause_mono ((g1.trans g2).hasSubclause hw2I1) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h2 (by simp only [List.mem_cons]; tauto))
  have g03 := (g1.trans g2).trans g3
  obtain ⟨ls4, g4, h4⟩ := resGrows_rewrite (a := wireLit wa1) (b := wireLit wa2) (S := [lw])
    g3.proof ((heq wa1 wa2 (ha1.trans ha2.symm)).of_grows g03)
    (hasSubclause_mono h3 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls5, g5, h5⟩ := resGrows_cut (a := wireLit wa2) (S := [lw]) g4.proof h4
    (hasSubclause_mono ((g03.trans g4).hasSubclause hwI2) (by simp only [List.mem_cons]; tauto))
  exact ⟨ls5, ((g03.trans g4).trans g5).mono (by omega), h5⟩

private theorem resGrows_ax_andElim [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B X : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (.and A B) X) (hX : X = A ∨ X = B) :
    ∃ ls', ResGrows ψ ls ls' 3 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  let w : WireAddr cs := ⟨i, Fin.last cs[i].lastIdx⟩
  let lw := wireLit w
  obtain ⟨w1, x2, hgw, hw1, hx2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, b1, hgw1, ha1, hb1⟩ := wireFormula_eq_and hw1
  let ww1 : WireAddr cs := ⟨i, ⟨w1.val, Nat.lt_trans w1.isLt (Fin.last _).isLt⟩⟩
  let wx2 : WireAddr cs := ⟨i, ⟨x2.val, Nat.lt_trans x2.isLt (Fin.last _).isLt⟩⟩
  let wa1 : WireAddr cs := ⟨i, ⟨a1.val, Nat.lt_trans a1.isLt ww1.2.isLt⟩⟩
  let wb1 : WireAddr cs := ⟨i, ⟨b1.val, Nat.lt_trans b1.isLt ww1.2.isLt⟩⟩
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1A1, hw1A2, -⟩ := hg.andClauses hgw1
  have hbranch : ∃ u : WireAddr cs, wireFormulaOf u = wireFormulaOf wx2 ∧
      HasSubclause ls [(wireLit ww1).negate, wireLit u] := by
    rcases hX with rfl | rfl
    · exact ⟨wa1, ha1.trans hx2.symm, hw1A1⟩
    · exact ⟨wb1, hb1.trans hx2.symm, hw1A2⟩
  obtain ⟨u, huf, hucl⟩ := hbranch
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := wireLit ww1) (S := [lw, wireLit u]) h
    (hasSubclause_mono hwI1 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono hucl (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls2, g2, h2⟩ := resGrows_rewrite (a := wireLit u) (b := wireLit wx2) (S := [lw])
    g1.proof ((heq u wx2 huf).of_grows g1)
    (hasSubclause_mono h1 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := wireLit wx2) (S := [lw]) g2.proof h2
    (hasSubclause_mono ((g1.trans g2).hasSubclause hwI2) (by simp only [List.mem_cons]; tauto))
  exact ⟨ls3, ((g1.trans g2).trans g3).mono (by omega), h3⟩

private theorem resGrows_ax_andIntro [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp A (Frege.Formula.imp B (.and A B))) :
    ∃ ls', ResGrows ψ ls ls' 7 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  let w : WireAddr cs := ⟨i, Fin.last cs[i].lastIdx⟩
  let lw := wireLit w
  obtain ⟨a1, w1, hgw, ha1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨b1, w2, hgw1, hb1, hw2⟩ := wireFormula_eq_imp hw1
  obtain ⟨a2, b2, hgw2, ha2, hb2⟩ := wireFormula_eq_and hw2
  let wa1 : WireAddr cs := ⟨i, ⟨a1.val, Nat.lt_trans a1.isLt (Fin.last _).isLt⟩⟩
  let ww1 : WireAddr cs := ⟨i, ⟨w1.val, Nat.lt_trans w1.isLt (Fin.last _).isLt⟩⟩
  let wb1 : WireAddr cs := ⟨i, ⟨b1.val, Nat.lt_trans b1.isLt ww1.2.isLt⟩⟩
  let ww2 : WireAddr cs := ⟨i, ⟨w2.val, Nat.lt_trans w2.isLt ww1.2.isLt⟩⟩
  let wa2 : WireAddr cs := ⟨i, ⟨a2.val, Nat.lt_trans a2.isLt ww2.2.isLt⟩⟩
  let wb2 : WireAddr cs := ⟨i, ⟨b2.val, Nat.lt_trans b2.isLt ww2.2.isLt⟩⟩
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1I1, hw1I2, -⟩ := hg.impClauses hgw1
  obtain ⟨-, -, hw2A3⟩ := hg.andClauses hgw2
  obtain ⟨ls1, g1, h1⟩ := resGrows_cut (a := wireLit ww1) (S := [lw, wireLit wb1]) h
    (hasSubclause_mono hw1I1 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono hwI2 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit ww1) (S := [lw, (wireLit ww2).negate]) g1.proof
    (hasSubclause_mono (g1.hasSubclause hw1I2) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g1.hasSubclause hwI2) (by simp only [List.mem_cons]; tauto))
  have g02 := g1.trans g2
  obtain ⟨ls3, g3, h3⟩ := resGrows_rewrite (a := wireLit wa1) (b := wireLit wa2) (S := [lw])
    g2.proof ((heq wa1 wa2 (ha1.trans ha2.symm)).of_grows g02)
    (hasSubclause_mono (g02.hasSubclause hwI1) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls4, g4, h4⟩ := resGrows_rewrite (a := wireLit wb1) (b := wireLit wb2) (S := [lw])
    g3.proof ((heq wb1 wb2 (hb1.trans hb2.symm)).of_grows (g02.trans g3))
    (hasSubclause_mono ((g2.trans g3).hasSubclause h1) (by simp only [List.mem_cons]; tauto))
  have g04 := (g02.trans g3).trans g4
  obtain ⟨ls5, g5, h5⟩ := resGrows_cut (a := wireLit ww2)
    (S := [lw, (wireLit wa2).negate, (wireLit wb2).negate]) g4.proof
    (hasSubclause_mono (g04.hasSubclause hw2A3) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono ((g3.trans g4).hasSubclause h2) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls6, g6, h6⟩ := resGrows_cut (a := wireLit wa2) (S := [lw, (wireLit wb2).negate]) g5.proof
    (hasSubclause_mono ((g4.trans g5).hasSubclause h3) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h5 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls7, g7, h7⟩ := resGrows_cut (a := wireLit wb2) (S := [lw]) g6.proof
    (hasSubclause_mono ((g5.trans g6).hasSubclause h4) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h6 (by simp only [List.mem_cons]; tauto))
  exact ⟨ls7, (((g04.trans g5).trans g6).trans g7).mono (by omega), h7⟩

private theorem resGrows_ax_orIntro [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B X : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp X (.or A B)) (hX : X = A ∨ X = B) :
    ∃ ls', ResGrows ψ ls ls' 3 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  let w : WireAddr cs := ⟨i, Fin.last cs[i].lastIdx⟩
  let lw := wireLit w
  obtain ⟨x1, w1, hgw, hx1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨a2, b2, hgw1, ha2, hb2⟩ := wireFormula_eq_or hw1
  let wx1 : WireAddr cs := ⟨i, ⟨x1.val, Nat.lt_trans x1.isLt (Fin.last _).isLt⟩⟩
  let ww1 : WireAddr cs := ⟨i, ⟨w1.val, Nat.lt_trans w1.isLt (Fin.last _).isLt⟩⟩
  let wa2 : WireAddr cs := ⟨i, ⟨a2.val, Nat.lt_trans a2.isLt ww1.2.isLt⟩⟩
  let wb2 : WireAddr cs := ⟨i, ⟨b2.val, Nat.lt_trans b2.isLt ww1.2.isLt⟩⟩
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1O1, hw1O2, -⟩ := hg.orClauses hgw1
  have hbranch : ∃ u : WireAddr cs, wireFormulaOf wx1 = wireFormulaOf u ∧
      HasSubclause ls [wireLit ww1, (wireLit u).negate] := by
    rcases hX with rfl | rfl
    · exact ⟨wa2, hx1.trans ha2.symm, hw1O1⟩
    · exact ⟨wb2, hx1.trans hb2.symm, hw1O2⟩
  obtain ⟨u, huf, hucl⟩ := hbranch
  obtain ⟨ls1, g1, h1⟩ := resGrows_rewrite (a := wireLit wx1) (b := wireLit u) (S := [lw])
    h (heq wx1 u huf) (hasSubclause_mono hwI1 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls2, g2, h2⟩ := resGrows_cut (a := wireLit ww1) (S := [lw, (wireLit u).negate]) g1.proof
    (hasSubclause_mono (g1.hasSubclause hucl) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g1.hasSubclause hwI2) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := wireLit u) (S := [lw]) g2.proof
    (g2.hasSubclause h1) (hasSubclause_mono h2 (by simp only [List.mem_cons]; tauto))
  exact ⟨ls3, ((g1.trans g2).trans g3).mono (by omega), h3⟩

private theorem resGrows_ax_orElim [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B C : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Frege.Formula.imp A C)
      (Frege.Formula.imp (Frege.Formula.imp B C) (Frege.Formula.imp (.or A B) C))) :
    ∃ ls', ResGrows ψ ls ls' 15 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨w1, w2, hgw, hw1, hw2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, c1, hgw1, ha1, hc1⟩ := wireFormula_eq_imp hw1
  obtain ⟨w21, w22, hgw2, hw21, hw22⟩ := wireFormula_eq_imp hw2
  obtain ⟨b1, c2, hgw21, hb1, hc2⟩ := wireFormula_eq_imp hw21
  obtain ⟨w3, c3, hgw22, hw3, hc3⟩ := wireFormula_eq_imp hw22
  obtain ⟨a2, b2, hgw3, ha2, hb2⟩ := wireFormula_eq_or hw3
  let ww1 : WireAddr cs := ⟨i, ⟨w1.val, Nat.lt_trans w1.isLt (Fin.last _).isLt⟩⟩
  let ww2 : WireAddr cs := ⟨i, ⟨w2.val, Nat.lt_trans w2.isLt (Fin.last _).isLt⟩⟩
  let wa1 : WireAddr cs := ⟨i, ⟨a1.val, Nat.lt_trans a1.isLt ww1.2.isLt⟩⟩
  let wc1 : WireAddr cs := ⟨i, ⟨c1.val, Nat.lt_trans c1.isLt ww1.2.isLt⟩⟩
  let ww21 : WireAddr cs := ⟨i, ⟨w21.val, Nat.lt_trans w21.isLt ww2.2.isLt⟩⟩
  let ww22 : WireAddr cs := ⟨i, ⟨w22.val, Nat.lt_trans w22.isLt ww2.2.isLt⟩⟩
  let wb1 : WireAddr cs := ⟨i, ⟨b1.val, Nat.lt_trans b1.isLt ww21.2.isLt⟩⟩
  let wc2 : WireAddr cs := ⟨i, ⟨c2.val, Nat.lt_trans c2.isLt ww21.2.isLt⟩⟩
  let ww3 : WireAddr cs := ⟨i, ⟨w3.val, Nat.lt_trans w3.isLt ww22.2.isLt⟩⟩
  let wc3 : WireAddr cs := ⟨i, ⟨c3.val, Nat.lt_trans c3.isLt ww22.2.isLt⟩⟩
  let wa2 : WireAddr cs := ⟨i, ⟨a2.val, Nat.lt_trans a2.isLt ww3.2.isLt⟩⟩
  let wb2 : WireAddr cs := ⟨i, ⟨b2.val, Nat.lt_trans b2.isLt ww3.2.isLt⟩⟩
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨hw2I1, hw2I2, -⟩ := hg.impClauses hgw2
  obtain ⟨-, -, hw21I3⟩ := hg.impClauses hgw21
  obtain ⟨hw22I1, hw22I2, -⟩ := hg.impClauses hgw22
  obtain ⟨-, -, hw3O3⟩ := hg.orClauses hgw3
  have heqa := heq wa2 wa1 (ha2.trans ha1.symm)
  have heqb := heq wb2 wb1 (hb2.trans hb1.symm)
  have heqc1 := heq wc1 wc3 (hc1.trans hc3.symm)
  have heqc2 := heq wc2 wc3 (hc2.trans hc3.symm)
  generalize wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩ = lw at hwI1 hwI2 ⊢
  generalize wireLit ww1 = lw1 at hwI1 hw1I3
  generalize wireLit ww2 = lw2 at hwI2 hw2I1 hw2I2
  generalize wireLit wa1 = la1 at hw1I3 heqa
  generalize wireLit wc1 = lc1 at hw1I3 heqc1
  generalize wireLit ww21 = lw21 at hw2I1 hw21I3
  generalize wireLit ww22 = lw22 at hw2I2 hw22I1 hw22I2
  generalize wireLit wb1 = lb1 at hw21I3 heqb
  generalize wireLit wc2 = lc2 at hw21I3 heqc2
  generalize wireLit ww3 = lw3 at hw22I1 hw3O3
  generalize wireLit wc3 = lc3 at hw22I2 heqc1 heqc2
  generalize wireLit wa2 = la2 at hw3O3 heqa
  generalize wireLit wb2 = lb2 at hw3O3 heqb
  clear hw1 hw2 ha1 hc1 hw21 hw22 hb1 hc2 hw3 hc3 ha2 hb2 hgw hgw1 hgw2 hgw21 hgw22 hgw3
    ww1 ww2 wa1 wc1 ww21 ww22 wb1 wc2 ww3 wc3 wa2 wb2 heq hg hform w1 w2 a1 c1 w21 w22
    b1 c2 w3 c3 a2 b2
  obtain ⟨ls4, g04, h1, h3, h4⟩ := resGrows_imp_chain4 h hwI2 hw2I1 hw2I2 hw22I1 hw22I2
  obtain ⟨ls5, g5, h5⟩ := resGrows_cut (a := lw3) (S := [lw, la2, lb2]) g04.proof
    (hasSubclause_mono h3 (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g04.hasSubclause hw3O3) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls6, g6, h6⟩ := resGrows_rewrite (a := la2) (b := la1) (S := [lw, lb2]) g5.proof
    (heqa.of_grows (g04.trans g5)) (hasSubclause_mono h5 (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls7, g7, h7⟩ := resGrows_rewrite (a := lb2) (b := lb1) (S := [lw, la1]) g6.proof
    (heqb.of_grows ((g04.trans g5).trans g6))
    (hasSubclause_mono h6 (by simp only [List.mem_cons]; tauto))
  have g07 := ((g04.trans g5).trans g6).trans g7
  obtain ⟨ls8, g8, h8⟩ := resGrows_cut (a := lw1) (S := [lw, la1.negate, lc1]) g7.proof
    (hasSubclause_mono (g07.hasSubclause hwI1) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g07.hasSubclause hw1I3) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls9, g9, h9⟩ := resGrows_cut (a := la1) (S := [lw, lb1, lc1]) g8.proof
    (hasSubclause_mono (g8.hasSubclause h7) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h8 (by simp only [List.mem_cons]; tauto))
  have g09 := (g07.trans g8).trans g9
  obtain ⟨ls10, g10, h10⟩ := resGrows_rewrite (a := lc1) (b := lc3) (S := [lw, lb1]) g9.proof
    (heqc1.of_grows g09) (hasSubclause_mono h9 (by simp only [List.mem_cons]; tauto))
  have g410 := (((((g5.trans g6).trans g7).trans g8).trans g9).trans g10)
  obtain ⟨ls11, g11, h11⟩ := resGrows_cut (a := lc3) (S := [lw, lb1]) g10.proof h10
    (hasSubclause_mono (g410.hasSubclause h4) (by simp only [List.mem_cons]; tauto))
  have g011 := (g09.trans g10).trans g11
  obtain ⟨ls12, g12, h12⟩ := resGrows_cut (a := lw21) (S := [lw, lb1.negate, lc2]) g11.proof
    (hasSubclause_mono ((g410.trans g11).hasSubclause h1) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (g011.hasSubclause hw21I3) (by simp only [List.mem_cons]; tauto))
  obtain ⟨ls13, g13, h13⟩ := resGrows_cut (a := lb1) (S := [lw, lc2]) g12.proof
    (hasSubclause_mono (g12.hasSubclause h11) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono h12 (by simp only [List.mem_cons]; tauto))
  have g013 := (g011.trans g12).trans g13
  obtain ⟨ls14, g14, h14⟩ := resGrows_rewrite (a := lc2) (b := lc3) (S := [lw]) g13.proof
    (heqc2.of_grows g013) (hasSubclause_mono h13 (by simp only [List.mem_cons]; tauto))
  have g414 := ((((g410.trans g11).trans g12).trans g13).trans g14)
  obtain ⟨ls15, g15, h15⟩ := resGrows_cut (a := lc3) (S := [lw]) g14.proof h14
    (hasSubclause_mono (g414.hasSubclause h4) (by simp only [List.mem_cons]; tauto))
  exact ⟨ls15, ((g013.trans g14).trans g15).mono (by omega), h15⟩

private theorem resGrows_axiom [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) (hax : Frege.IsAxiom cs[i].toFormula) :
    ∃ ls', ResGrows ψ ls ls' 15 ∧
      HasSubclause ls' [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  generalize hform : cs[i].toFormula = F at hax
  cases hax with
  | k A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_k h hg heq i hform
    exact ⟨ls', g.mono (by omega), hs⟩
  | s A B C =>
    exact resGrows_ax_s h hg heq i hform
  | dne A =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_dne h hg heq i hform
    exact ⟨ls', g.mono (by omega), hs⟩
  | andElimL A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_andElim h hg heq i hform (Or.inl rfl)
    exact ⟨ls', g.mono (by omega), hs⟩
  | andElimR A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_andElim h hg heq i hform (Or.inr rfl)
    exact ⟨ls', g.mono (by omega), hs⟩
  | andIntro A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_andIntro h hg heq i hform
    exact ⟨ls', g.mono (by omega), hs⟩
  | orIntroL A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_orIntro h hg heq i hform (Or.inl rfl)
    exact ⟨ls', g.mono (by omega), hs⟩
  | orIntroR A B =>
    obtain ⟨ls', g, hs⟩ := resGrows_ax_orIntro h hg heq i hform (Or.inr rfl)
    exact ⟨ls', g.mono (by omega), hs⟩
  | orElim A B C =>
    exact resGrows_ax_orElim h hg heq i hform

private theorem resGrows_replay_cf [DecidableEq V] {φ : CNF V} {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} (hφ : ∀ c ∈ φ, c.relabel Sum.inl ∈ ψ)
    {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls) (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    {cs0 : List (CF.PropCircuit V)} (hcs0 : CF.IsProof (φ.map Clause.toFormula) cs0)
    (idxOf : Fin cs0.length → Fin cs.length) (hidx : ∀ j : Fin cs0.length, cs[idxOf j] = cs0[j]) :
    ∃ ls', ResGrows ψ ls ls' (15 * CF.dagSize cs0) ∧
      ∀ j : Fin cs0.length, HasSubclause ls' [wireLit (cs := cs) ⟨idxOf j, Fin.last _⟩] := by
  induction hcs0 with
  | nil => exact ⟨ls, ResGrows.refl h, fun j => j.elim0⟩
  | @hyp cs1 C _ hC ih =>
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    let j0 : Fin cs.length := idxOf ⟨0, Nat.succ_pos _⟩
    have hj0 : cs[j0] = C := hidx ⟨0, Nat.succ_pos _⟩
    obtain ⟨c, hc, hcf⟩ := List.mem_map.1 hC
    have hcf' : cs[j0].toFormula = Frege.Formula.imps (c.dedup.map Literal.negFormula) ⊥ :=
      hj0 ▸ hcf.symm
    have g2 := resGrows_mem g1.proof (hφ c hc)
    have hS : HasSubclause (c.relabel Sum.inl :: ls1) (c.dedup.map (Prod.map Sum.inl id) ++ []) :=
      ⟨c.relabel Sum.inl, List.mem_cons_self, fun _ hl => by
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
        exact List.append_nil _ ▸ List.mem_map.2 ⟨l0, List.mem_dedup.2 hl0, rfl⟩⟩
    obtain ⟨ls3, g3, h3⟩ := resGrows_hyp_imps (cs := cs) (i := j0) c.dedup g2.proof
      (hg.of_grows (g1.trans g2)) hcf' hS
    have hlen : ∀ (Δ : List (Literal V)) (k : Fin (cs[j0].lastIdx + 1)),
        cs[j0].wireFormula k = Frege.Formula.imps (Δ.map Literal.negFormula) ⊥ →
          Δ.length ≤ k.val := by
      intro Δ
      induction Δ with
      | nil => intro _ _; exact Nat.zero_le _
      | cons _ Δ ihΔ =>
        intro k hk
        obtain ⟨_, b, -, -, hb⟩ := wireFormula_eq_imp (by simpa [Frege.Formula.imps_cons] using hk)
        have hsub := ihΔ ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩ hb
        have hb_lt : b.val < k.val := b.isLt
        dsimp only at hsub
        simp only [List.length_cons]
        omega
    have hdedup_le : c.dedup.length ≤ cs[j0].lastIdx := hlen c.dedup (Fin.last cs[j0].lastIdx) hcf'
    have hgate : cs[j0].lastIdx = C.lastIdx := congrArg CF.PropCircuit.lastIdx hj0
    refine ⟨ls3, ((g1.trans g2).trans g3).mono (by
      simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]; omega),
      Fin.cases h3 fun j => (g2.trans g3).hasSubclause (h1 j)⟩
  | @ax cs1 C _ hax ih =>
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    let j0 : Fin cs.length := idxOf ⟨0, Nat.succ_pos _⟩
    obtain ⟨ls2, g2, h2⟩ := resGrows_axiom g1.proof (hg.of_grows g1)
      (fun u v hf => (heq u v hf).of_grows g1) j0 (hidx ⟨0, Nat.succ_pos _⟩ ▸ hax)
    refine ⟨ls2, (g1.trans g2).mono (by
      simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]; omega),
      Fin.cases h2 fun j => g2.hasSubclause (h1 j)⟩
  | @mp cs1 A B C _ hA hB himp ih =>
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    let j0 : Fin cs.length := idxOf ⟨0, Nat.succ_pos _⟩
    obtain ⟨mA, hmA, hAeq⟩ := List.mem_iff_getElem.1 hA
    obtain ⟨mB, hmB, hBeq⟩ := List.mem_iff_getElem.1 hB
    let jA : Fin cs.length := idxOf (⟨mA, hmA⟩ : Fin cs1.length).succ
    let jB : Fin cs.length := idxOf (⟨mB, hmB⟩ : Fin cs1.length).succ
    have himp' : cs[jB].toFormula = Frege.Formula.imp cs[jA].toFormula cs[j0].toFormula := by
      rw [(hidx (⟨mB, hmB⟩ : Fin cs1.length).succ).trans hBeq,
        (hidx (⟨mA, hmA⟩ : Fin cs1.length).succ).trans hAeq, hidx ⟨0, Nat.succ_pos _⟩, himp]
      rfl
    obtain ⟨a, b, hgb, ha, hb⟩ := wireFormula_eq_imp himp'
    let wA : WireAddr cs := ⟨jA, Fin.last cs[jA].lastIdx⟩
    let wB : WireAddr cs := ⟨jB, Fin.last cs[jB].lastIdx⟩
    let wC : WireAddr cs := ⟨j0, Fin.last cs[j0].lastIdx⟩
    let wa : WireAddr cs := ⟨jB, ⟨a.val, Nat.lt_trans a.isLt (Fin.last _).isLt⟩⟩
    let wb : WireAddr cs := ⟨jB, ⟨b.val, Nat.lt_trans b.isLt (Fin.last _).isLt⟩⟩
    obtain ⟨-, -, hBI3⟩ := (hg.of_grows g1).impClauses hgb
    obtain ⟨ls2, g2, h2⟩ := resGrows_rewrite g1.proof
      ((heq wA wa ha.symm).of_grows g1) (h1 ⟨mA, hmA⟩)
    obtain ⟨ls3, g3, h3⟩ := resGrows_cut (a := wireLit wB) (S := [(wireLit wa).negate, wireLit wb])
      g2.proof
      (hasSubclause_mono (g2.hasSubclause (h1 ⟨mB, hmB⟩)) (by simp only [List.mem_cons]; tauto))
      (hasSubclause_mono (g2.hasSubclause hBI3) (by simp only [List.mem_cons]; tauto))
    obtain ⟨ls4, g4, h4⟩ := resGrows_cut (a := wireLit wa) (S := [wireLit wb]) g3.proof
      (hasSubclause_mono (g3.hasSubclause h2) (by simp only [List.mem_cons]; tauto)) h3
    obtain ⟨ls5, g5, h5⟩ := resGrows_rewrite g4.proof
      ((heq wb wC hb).of_grows (((g1.trans g2).trans g3).trans g4)) h4
    refine ⟨ls5, ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by
      simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]; omega),
      Fin.cases h5 fun j => (((g2.trans g3).trans g4).trans g5).hasSubclause (h1 j)⟩

end CFToER

/-- **Tseitin (1968) / Jeřábek (2004) Quadratic Simulation `CF → ER`.** -/
theorem CF.RefutableInSize.toER [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : CF.RefutableInSize (φ.map Clause.toFormula) s) :
    ER.RefutableInSize φ (100 * (s + 1) ^ 2) := by
  obtain ⟨cs, hcs, ⟨Cbot, hCbotm, hCbotf⟩, hsz⟩ := h
  let ds := csExtDefs cs
  let ψ : CNF (V ⊕ ℕ) := φ.relabel Sum.inl ++ ds.flatMap ER.ExtDef.clauses
  -- Phase 0: load all extension defining clauses and derive `[(.inr 1, false)]`
  obtain ⟨ls0, g0, hmem0⟩ := resGrows_load (ψ := ψ) (ds.flatMap ER.ExtDef.clauses)
    (fun c hc => List.mem_append_right _ hc) .nil
  have hbot_mem : botExtDef V ∈ ds := botExtDef_mem_csExtDefs cs
  have hbot1 : [(.inr 1, false), (.inr 0, true)] ∈ ls0 :=
    hmem0 _ (List.mem_flatMap.2 ⟨botExtDef V, hbot_mem, by simp only [ER.ExtDef.clauses,
      botExtDef, List.mem_cons, true_or]⟩)
  have hbot2 : [(.inr 1, false), (.inr 0, false)] ∈ ls0 :=
    hmem0 _ (List.mem_flatMap.2 ⟨botExtDef V, hbot_mem, by simp only [ER.ExtDef.clauses,
      botExtDef, List.mem_cons, true_or, or_true]⟩)
  obtain ⟨ls1, g1, hbotNeg⟩ := resGrows_cut (a := (.inr 0, true)) (S := [(.inr 1, false)]) g0.proof
    (hasSubclause_mono (hasSubclause_of_mem hbot1) (by simp only [List.mem_cons]; tauto))
    (hasSubclause_mono (hasSubclause_of_mem hbot2) (by simp only [List.mem_cons]; tauto))
  have hg1 : GateClausesAvail (cs := cs) ls1 :=
    ⟨hbotNeg, fun d hd c hc => g1.subset (hmem0 c (List.mem_flatMap.2 ⟨d, hd, hc⟩))⟩
  -- Phase 1: pairwise equivalences for equal-formula wires
  obtain ⟨ls2, g2, heq2⟩ := resGrows_equiv_all g1.proof hg1
  -- Phase 2: replay `CF.IsProof`
  obtain ⟨ls3, g3, h3⟩ := resGrows_replay_cf (cs := cs) (φ := φ)
    (fun c hc => List.mem_append_left _ (List.mem_map_of_mem hc))
    g2.proof (hg1.of_grows g2) heq2 hcs id (fun _ => rfl)
  -- Phase 3: derive `[]` from `Cbot`
  obtain ⟨mB, hmB, hBeq⟩ := List.mem_iff_getElem.1 hCbotm
  let jB : Fin cs.length := ⟨mB, hmB⟩
  have hsubB : HasSubclause ls3 [wireLit (cs := cs) ⟨jB, Fin.last cs[jB].lastIdx⟩] := h3 jB
  have hbot_gate : cs[jB].gate (Fin.last cs[jB].lastIdx) = .falsum :=
    wireFormula_eq_bot (by change cs[mB].toFormula = ⊥; rw [hBeq]; exact hCbotf)
  have hbot_lit : wireLit (cs := cs) ⟨jB, Fin.last cs[jB].lastIdx⟩ = (.inr 1, true) := by
    unfold wireLit; dsimp only; rw [hbot_gate]; rfl
  rw [hbot_lit] at hsubB
  obtain ⟨ls4, g4, hnilSub⟩ := resGrows_cut (a := (.inr 1, true)) (S := []) g3.proof hsubB
    ((g2.trans g3).hasSubclause hbotNeg)
  have hgall := (((g0.trans g1).trans g2).trans g3).trans g4
  have hlen_ext : (ds.flatMap ER.ExtDef.clauses).length = 3 * ds.length := by
    clear hgall g0 g1 g2 g3 g4 hmem0 hbot1 hbot2 hbotNeg hg1 heq2 h3 hsubB hnilSub
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.flatMap_cons, List.length_append, ER.ExtDef.clauses, List.length_cons,
        List.length_nil]
      omega
  have hds_le : ds.length ≤ s + 1 := (length_csExtDefs_le cs).trans (Nat.add_le_add_right hsz 1)
  have hls4_le := hgall.length_le
  simp only [List.length_nil, zero_add] at hls4_le
  refine ⟨ds, ls4, validExtSeq_csExtDefs cs, hgall.proof,
    nil_mem_of_hasSubclause_nil hnilSub, ?_⟩
  nlinarith

/-! #### 3c. Width-free quartic simulation `ER → EF` -/

section ERToEF

private theorem size_imps {W : Type*} (Δ : List (Frege.Formula W)) (φ : Frege.Formula W) :
    (Frege.Formula.imps Δ φ).size = (Δ.map (fun δ => δ.size + 1)).sum + φ.size := by
  induction Δ with
  | nil => simp only [Frege.Formula.imps_nil, List.map_nil, List.sum_nil, zero_add]
  | cons a Δ ih =>
    simp only [Frege.Formula.imps_cons, Proposition.size, List.map_cons, List.sum_cons, ih]
    omega

private theorem size_negFormula_le {W : Type*} (l : Literal W) : l.negFormula.size ≤ 3 := by
  unfold Literal.negFormula
  cases l.2 <;> simp only [Proposition.neg, Proposition.size, Bot.bot, Bool.false_eq_true,
    ↓reduceIte] <;> omega

private theorem size_toFormula_le {W : Type*} [DecidableEq W] (c : Clause W) :
    c.toFormula.size ≤ 4 * c.width + 1 := by
  rw [Clause.toFormula, size_imps]
  have hsum : ∀ (ls : List (Literal W)),
      ((ls.map Literal.negFormula).map (fun δ => δ.size + 1)).sum ≤ 4 * ls.length := by
    intro ls
    induction ls with
    | nil => exact le_rfl
    | cons l ls ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hl := size_negFormula_le l
      omega
  have h1 := hsum c.dedup
  have h2 : c.dedup.length = c.width := by
    rw [Clause.width, List.card_toFinset]
  change ((c.dedup.map Literal.negFormula).map (fun δ => δ.size + 1)).sum +
    (⊥ : Frege.Formula W).size ≤ 4 * c.width + 1
  simp only [Proposition.size]
  omega

private def FregeBounded {W : Type*} (Γ : List (Frege.Formula W)) (φ : Frege.Formula W)
    (n B : ℕ) : Prop :=
  ∃ L, Frege.IsProof Γ L ∧ φ ∈ L ∧ L.length ≤ n ∧ ∀ ψ ∈ L, ψ.size ≤ B

private theorem FregeBounded.mono {W : Type*} {Γ : List (Frege.Formula W)} {φ : Frege.Formula W}
    {n n' B B' : ℕ} (h : FregeBounded Γ φ n B) (hn : n ≤ n') (hB : B ≤ B') :
    FregeBounded Γ φ n' B' :=
  let ⟨L, hL, hφ, hlen, hsz⟩ := h
  ⟨L, hL, hφ, hlen.trans hn, fun ψ hψ => (hsz ψ hψ).trans hB⟩

private theorem FregeBounded.ax {W : Type*} {Γ : List (Frege.Formula W)} {φ : Frege.Formula W}
    (h : Frege.IsAxiom φ) : FregeBounded Γ φ 1 φ.size :=
  ⟨[φ], Frege.IsProof.nil.ax h, List.mem_cons_self, le_rfl,
    fun _ hψ => (List.mem_singleton.1 hψ) ▸ le_rfl⟩

private theorem FregeBounded.mp {W : Type*} {Γ : List (Frege.Formula W)} {φ ψ : Frege.Formula W}
    {n₁ n₂ B₁ B₂ : ℕ} (h₁ : FregeBounded Γ (.imp φ ψ) n₁ B₁) (h₂ : FregeBounded Γ φ n₂ B₂) :
    FregeBounded Γ ψ (n₁ + n₂ + 1) (max B₁ B₂) := by
  obtain ⟨L₁, hL₁, hφψ, hl₁, hB₁⟩ := h₁
  obtain ⟨L₂, hL₂, hφ, hl₂, hB₂⟩ := h₂
  have hψle : ψ.size ≤ B₁ := by
    have h1 := hB₁ (.imp φ ψ) hφψ
    simp only [Proposition.size] at h1
    omega
  refine ⟨ψ :: (L₂ ++ L₁), (hL₁.append hL₂).mp (List.mem_append_left _ hφ)
    (List.mem_append_right _ hφψ), List.mem_cons_self,
    (by simp only [List.length_cons, List.length_append]; omega), fun χ hχ => ?_⟩
  rcases List.mem_cons.1 hχ with rfl | hχ
  · exact hψle.trans (le_max_left _ _)
  · rcases List.mem_append.1 hχ with hχ | hχ
    · exact (hB₂ χ hχ).trans (le_max_right _ _)
    · exact (hB₁ χ hχ).trans (le_max_left _ _)

private theorem FregeBounded.id {W : Type*} {Γ : List (Frege.Formula W)} (φ : Frege.Formula W) :
    FregeBounded Γ (.imp φ φ) 5 (9 * φ.size + 8) := by
  have hS := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.s φ (.imp φ φ) φ)
  have hK1 := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.k φ (.imp φ φ))
  have hK2 := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.k φ φ)
  refine ((hS.mp hK1).mp hK2).mono (by omega) ?_
  simp only [Proposition.size, max_le_iff]
  omega

private theorem FregeBounded.lift {W : Type*} {Γ : List (Frege.Formula W)} {φ : Frege.Formula W}
    {n B : ℕ} (a : Frege.Formula W) (h : FregeBounded Γ φ n B) :
    FregeBounded Γ (.imp a φ) (n + 2) (max B (2 * φ.size + a.size + 2)) := by
  have hK := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.k φ a)
  refine (hK.mp h).mono (by omega) ?_
  simp only [Proposition.size, max_le_iff]
  refine ⟨?_, le_max_left _ _⟩
  exact le_trans (by omega) (le_max_right _ _)

private theorem FregeBounded.trans {W : Type*} {Γ : List (Frege.Formula W)}
    {P Q R : Frege.Formula W} {n₁ n₂ B₁ B₂ : ℕ}
    (h₁ : FregeBounded Γ (.imp P Q) n₁ B₁) (h₂ : FregeBounded Γ (.imp Q R) n₂ B₂) :
    FregeBounded Γ (.imp P R) (n₁ + n₂ + 5)
      (max (max B₁ B₂) (3 * P.size + 2 * Q.size + 2 * R.size + 6)) := by
  have hS := FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.s P Q R)
  refine ((hS.mp (h₂.lift P)).mp h₁).mono (by omega) ?_
  simp only [Proposition.size, max_le_iff]
  refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
  · exact le_trans (by omega) (le_max_right _ _)
  · exact (le_max_right B₁ B₂).trans (le_max_left _ _)
  · exact le_trans (by omega) (le_max_right _ _)
  · exact (le_max_left B₁ B₂).trans (le_max_left _ _)

private theorem FregeBounded.imp_imps_self {W : Type*} {Γ : List (Frege.Formula W)}
    (a : Frege.Formula W) (Δ : List (Frege.Formula W)) :
    FregeBounded Γ (.imp a (Frege.Formula.imps Δ a)) (5 + 6 * Δ.length)
      (6 * (Δ.map (fun δ => δ.size + 1)).sum + 9 * a.size + 8) := by
  induction Δ with
  | nil =>
    simpa only [Frege.Formula.imps_nil, List.length_nil, List.map_nil, List.sum_nil, mul_zero,
      add_zero, zero_add] using FregeBounded.id (Γ := Γ) a
  | cons b Δ ih =>
    have hK := (FregeBounded.ax (Γ := Γ) (Frege.IsAxiom.k (Frege.Formula.imps Δ a) b)).lift a
    have hS := FregeBounded.ax (Γ := Γ)
      (Frege.IsAxiom.s a (Frege.Formula.imps Δ a) (.imp b (Frege.Formula.imps Δ a)))
    refine ((hS.mp hK).mp ih).mono (by simp only [List.length_cons]; omega) ?_
    simp only [Proposition.size, size_imps, List.map_cons, List.sum_cons, max_le_iff]
    omega

private theorem FregeBounded.imps_mem {W : Type*} {Γ : List (Frege.Formula W)}
    {a : Frege.Formula W} {Δ : List (Frege.Formula W)} (h : a ∈ Δ) :
    FregeBounded Γ (Frege.Formula.imps Δ a) (5 + 8 * Δ.length)
      (15 * (Δ.map (fun δ => δ.size + 1)).sum + 8) := by
  induction Δ with
  | nil => exact absurd h List.not_mem_nil
  | cons b Δ ih =>
    by_cases hab : a = b
    · subst hab
      refine (imp_imps_self (Γ := Γ) a Δ).mono (by simp only [List.length_cons]; omega) ?_
      simp only [List.map_cons, List.sum_cons]
      omega
    · have ha : a ∈ Δ := (List.mem_cons.1 h).resolve_left hab
      have hasz : a.size + 1 ≤ (Δ.map (fun δ => δ.size + 1)).sum := by
        clear ih hab h
        induction Δ with
        | nil => exact absurd ha List.not_mem_nil
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 ha with rfl | ha
          · omega
          · have := ihx ha; omega
      refine ((ih ha).lift b).mono (by simp only [List.length_cons]; omega) ?_
      simp only [size_imps, List.map_cons, List.sum_cons, max_le_iff]
      omega

private theorem FregeBounded.imps_dist {W : Type*} {Γ : List (Frege.Formula W)}
    (Δ : List (Frege.Formula W)) {φ ψ : Frege.Formula W} {B₀ : ℕ}
    (hφ : φ.size ≤ B₀) (hψ : ψ.size ≤ B₀) :
    FregeBounded Γ
      (.imp (Frege.Formula.imps Δ (.imp φ ψ))
        (.imp (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ)))
      (5 + 10 * Δ.length)
      (18 * (Δ.map (fun δ => δ.size + 1)).sum + 18 * B₀ + 25) := by
  induction Δ with
  | nil =>
    refine (FregeBounded.id (Γ := Γ) (.imp φ ψ)).mono (by simp only [List.length_nil]; omega) ?_
    simp only [Proposition.size, List.map_nil, List.sum_nil]
    omega
  | cons a Δ ih =>
    have h1 := ((FregeBounded.ax (Γ := Γ)
      (Frege.IsAxiom.s a (Frege.Formula.imps Δ (.imp φ ψ))
        (.imp (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ)))).mp (ih.lift a)).trans
      (FregeBounded.ax (Γ := Γ)
        (Frege.IsAxiom.s a (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ)))
    refine h1.mono (by simp only [List.length_cons]; omega) ?_
    simp only [Proposition.size, size_imps, List.map_cons, List.sum_cons, max_le_iff]
    omega

private theorem frege_imps_of_mem_bounded {W : Type*} {Γ L : List (Frege.Formula W)}
    (hL : Frege.IsProof Γ L) {φ : Frege.Formula W} (hφ : φ ∈ L) (Δ : List (Frege.Formula W))
    {B : ℕ} (hB : ∀ χ ∈ L, χ.size ≤ B)
    (hD : 3 * (Δ.map (fun δ => δ.size + 1)).sum + 2 * φ.size + 2 ≤ B) :
    ∃ L', Frege.IsProof Γ (L' ++ L) ∧ Frege.Formula.imps Δ φ ∈ L' ++ L ∧
      L'.length ≤ 2 * Δ.length ∧ ∀ χ ∈ L' ++ L, χ.size ≤ B := by
  induction Δ with
  | nil => exact ⟨[], hL, hφ, le_rfl, hB⟩
  | cons a Δ ih =>
    have hD' : 3 * (Δ.map (fun δ => δ.size + 1)).sum + 2 * φ.size + 2 ≤ B := by
      simp only [List.map_cons, List.sum_cons] at hD; omega
    obtain ⟨L', hL', hmem, hlen, hsz⟩ := ih hD'
    let kline := Frege.Formula.imp (Frege.Formula.imps Δ φ)
      (.imp a (Frege.Formula.imps Δ φ))
    let mline := Frege.Formula.imp a (Frege.Formula.imps Δ φ)
    have hp1 : Frege.IsProof Γ (kline :: (L' ++ L)) :=
      hL'.ax (Frege.IsAxiom.k (Frege.Formula.imps Δ φ) a)
    have hp2 : Frege.IsProof Γ (mline :: kline :: (L' ++ L)) :=
      hp1.mp (List.mem_cons_of_mem _ hmem) List.mem_cons_self
    refine ⟨mline :: kline :: L', hp2, List.mem_cons_self,
      by simp only [List.length_cons]; omega, fun χ hχ => ?_⟩
    rcases List.mem_cons.1 hχ with rfl | hχ
    · simp only [mline, Proposition.size, size_imps, List.map_cons, List.sum_cons] at hD ⊢
      omega
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [kline, Proposition.size, size_imps, List.map_cons, List.sum_cons] at hD ⊢
        omega
      · exact hsz χ hχ

private theorem frege_deduction_bounded {W : Type*} {Γ Δ M : List (Frege.Formula W)}
    (hM : Frege.IsProof (Γ ++ Δ) M) {B₀ : ℕ} (hB₀ : ∀ φ ∈ M, φ.size ≤ B₀) :
    ∃ L, Frege.IsProof Γ L ∧ (∀ φ ∈ M, Frege.Formula.imps Δ φ ∈ L) ∧
      L.length ≤ (10 * Δ.length + 10) * M.length ∧
      ∀ χ ∈ L, χ.size ≤ 18 * (Δ.map (fun δ => δ.size + 1)).sum + 18 * B₀ + 25 := by
  set D := (Δ.map (fun δ => δ.size + 1)).sum
  set B := 18 * D + 18 * B₀ + 25
  have hlift : ∀ {M₀ L : List (Frege.Formula W)} {φ : Frege.Formula W},
      Frege.IsProof Γ (φ :: L) → φ.size ≤ B₀ →
      (∀ χ ∈ M₀, Frege.Formula.imps Δ χ ∈ L) → L.length ≤ (10 * Δ.length + 10) * M₀.length →
      (∀ χ ∈ L, χ.size ≤ B) →
      ∃ L', Frege.IsProof Γ L' ∧ (∀ χ ∈ φ :: M₀, Frege.Formula.imps Δ χ ∈ L') ∧
        L'.length ≤ (10 * Δ.length + 10) * (φ :: M₀).length ∧ ∀ χ ∈ L', χ.size ≤ B := by
    intro M₀ L φ hL1 hφsz hmem hlen hsz
    have hsz1 : ∀ χ ∈ φ :: L, χ.size ≤ B := fun χ hχ => by
      rcases List.mem_cons.1 hχ with rfl | hχ
      · omega
      · exact hsz χ hχ
    obtain ⟨L', hL', hmem', hlen', hsz'⟩ := frege_imps_of_mem_bounded hL1 List.mem_cons_self Δ
      hsz1 (by omega)
    refine ⟨L' ++ (φ :: L), hL', fun χ hχ => ?_, ?_, hsz'⟩
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · exact hmem'
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hmem χ hχ))
    · simp only [List.length_append, List.length_cons] at hlen ⊢
      nlinarith
  induction hM with
  | nil =>
    exact ⟨[], .nil, by simp only [List.not_mem_nil, false_implies, implies_true],
      Nat.zero_le _, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  | @hyp M φ _ hφ ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    rcases List.mem_append.1 hφ with hΓ | hΔ
    · exact hlift (hL.hyp hΓ) hφsz hmem hlen hsz
    · obtain ⟨K, hK, hKmem, hKlen, hKsz⟩ := FregeBounded.imps_mem (Γ := Γ) hΔ
      refine ⟨K ++ L, hL.append hK, fun χ hχ => ?_, ?_, fun χ hχ => ?_⟩
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · exact List.mem_append_left _ hKmem
        · exact List.mem_append_right _ (hmem χ hχ)
      · simp only [List.length_append, List.length_cons] at hlen ⊢
        nlinarith
      · rcases List.mem_append.1 hχ with hχ | hχ
        · exact (hKsz χ hχ).trans (by omega)
        · exact hsz χ hχ
  | @ax M φ _ hax ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    exact hlift (hL.ax hax) hφsz hmem hlen hsz
  | @mp M φ ψ _ h₁ h₂ ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ (List.mem_cons_of_mem _ h₁)
    have hψsz : ψ.size ≤ B₀ := hB₀ ψ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    obtain ⟨K, hK, hKmem, hKlen, hKsz⟩ := FregeBounded.imps_dist (Γ := Γ) Δ hφsz hψsz
    have hKL : Frege.IsProof Γ (K ++ L) := hL.append hK
    have hp1 : Frege.IsProof Γ
        (.imp (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ) :: (K ++ L)) :=
      hKL.mp (List.mem_append_right _ (hmem _ h₂)) (List.mem_append_left _ hKmem)
    have hp2 : Frege.IsProof Γ
        (Frege.Formula.imps Δ ψ ::
          .imp (Frege.Formula.imps Δ φ) (Frege.Formula.imps Δ ψ) :: (K ++ L)) :=
      hp1.mp (List.mem_cons_of_mem _ (List.mem_append_right _ (hmem _ h₁))) List.mem_cons_self
    refine ⟨_, hp2, fun χ hχ => ?_, ?_, fun χ hχ => ?_⟩
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hmem χ hχ)))
    · simp only [List.length_cons, List.length_append] at hlen ⊢
      nlinarith
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [size_imps]; omega
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · simp only [Proposition.size, size_imps]; omega
        · rcases List.mem_append.1 hχ with hχ | hχ
          · exact hKsz χ hχ
          · exact hsz χ hχ

private theorem frege_deduction_one {W : Type*} {Γ M : List (Frege.Formula W)}
    {a : Frege.Formula W} (hM : Frege.IsProof (Γ ++ [a]) M) {B₀ : ℕ}
    (hB₀ : ∀ φ ∈ M, φ.size ≤ B₀) :
    ∃ L, Frege.IsProof Γ L ∧ (∀ φ ∈ M, Frege.Formula.imp a φ ∈ L) ∧
      L.length ≤ 5 * M.length ∧ ∀ χ ∈ L, χ.size ≤ 4 * B₀ + 9 * a.size + 15 := by
  set B := 4 * B₀ + 9 * a.size + 15
  have hlift : ∀ {M₀ L : List (Frege.Formula W)} {φ : Frege.Formula W},
      Frege.IsProof Γ (φ :: L) → φ.size ≤ B₀ →
      (∀ χ ∈ M₀, Frege.Formula.imp a χ ∈ L) → L.length ≤ 5 * M₀.length →
      (∀ χ ∈ L, χ.size ≤ B) →
      ∃ L', Frege.IsProof Γ L' ∧ (∀ χ ∈ φ :: M₀, Frege.Formula.imp a χ ∈ L') ∧
        L'.length ≤ 5 * (φ :: M₀).length ∧ ∀ χ ∈ L', χ.size ≤ B := by
    intro M₀ L φ hp1 hφsz hmem hlen hsz
    have hp2 : Frege.IsProof Γ (.imp φ (.imp a φ) :: φ :: L) := hp1.ax (.k φ a)
    have hp3 : Frege.IsProof Γ (.imp a φ :: .imp φ (.imp a φ) :: φ :: L) :=
      hp2.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    refine ⟨_, hp3, fun χ hχ => ?_, by simp only [List.length_cons]; omega, fun χ hχ => ?_⟩
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem χ hχ)))
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [Proposition.size]; omega
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · simp only [Proposition.size]; omega
        · rcases List.mem_cons.1 hχ with rfl | hχ
          · omega
          · exact hsz χ hχ
  induction hM with
  | nil =>
    exact ⟨[], .nil, by simp only [List.not_mem_nil, false_implies, implies_true],
      Nat.zero_le _, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  | @hyp M φ _ hφ ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    rcases List.mem_append.1 hφ with hΓ | ha
    · exact hlift (hL.hyp hΓ) hφsz hmem hlen hsz
    · obtain hφa := List.mem_singleton.1 ha
      subst hφa
      obtain ⟨K, hK, hKmem, hKlen, hKsz⟩ := FregeBounded.id (Γ := Γ) φ
      refine ⟨K ++ L, hL.append hK, fun χ hχ => ?_,
        by simp only [List.length_append, List.length_cons]; omega, fun χ hχ => ?_⟩
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · exact List.mem_append_left _ hKmem
        · exact List.mem_append_right _ (hmem χ hχ)
      · rcases List.mem_append.1 hχ with hχ | hχ
        · exact (hKsz χ hχ).trans (by omega)
        · exact hsz χ hχ
  | @ax M φ _ hax ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    exact hlift (hL.ax hax) hφsz hmem hlen hsz
  | @mp M φ ψ _ h₁ h₂ ih =>
    have hφsz : φ.size ≤ B₀ := hB₀ φ (List.mem_cons_of_mem _ h₁)
    have hψsz : ψ.size ≤ B₀ := hB₀ ψ List.mem_cons_self
    obtain ⟨L, hL, hmem, hlen, hsz⟩ := ih (fun χ hχ => hB₀ χ (List.mem_cons_of_mem _ hχ))
    have hp1 : Frege.IsProof Γ (.imp (.imp a (.imp φ ψ)) (.imp (.imp a φ) (.imp a ψ)) :: L) :=
      hL.ax (.s a φ ψ)
    have hp2 : Frege.IsProof Γ (.imp (.imp a φ) (.imp a ψ) ::
        .imp (.imp a (.imp φ ψ)) (.imp (.imp a φ) (.imp a ψ)) :: L) :=
      hp1.mp (List.mem_cons_of_mem _ (hmem _ h₂)) List.mem_cons_self
    have hp3 : Frege.IsProof Γ (.imp a ψ :: .imp (.imp a φ) (.imp a ψ) ::
        .imp (.imp a (.imp φ ψ)) (.imp (.imp a φ) (.imp a ψ)) :: L) :=
      hp2.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem _ h₁))) List.mem_cons_self
    refine ⟨_, hp3, fun χ hχ => ?_, by simp only [List.length_cons]; omega, fun χ hχ => ?_⟩
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmem χ hχ)))
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [Proposition.size]; omega
      · rcases List.mem_cons.1 hχ with rfl | hχ
        · simp only [Proposition.size]; omega
        · rcases List.mem_cons.1 hχ with rfl | hχ
          · simp only [Proposition.size]; omega
          · exact hsz χ hχ

private theorem frege_bot_of_clause_bounded {W : Type*} [DecidableEq W]
    {Γ L : List (Frege.Formula W)} (hL : Frege.IsProof Γ L) (c : Clause W)
    (hc : c.toFormula ∈ Γ ∨ c.toFormula ∈ L)
    (hl : ∀ l ∈ c, l.negFormula ∈ Γ ∨ l.negFormula ∈ L)
    {B : ℕ} (hBL : ∀ χ ∈ L, χ.size ≤ B) (hBc : 4 * c.width + 1 ≤ B) :
    ∃ M, Frege.IsProof Γ (M ++ L) ∧ (⊥ : Frege.Formula W) ∈ M ++ L ∧
      M.length ≤ 2 * c.width + 1 ∧ ∀ χ ∈ M ++ L, χ.size ≤ B := by
  have hcollect : ∀ (Δ : List (Frege.Formula W)) (L0 : List (Frege.Formula W)),
      Frege.IsProof Γ L0 → (∀ δ ∈ Δ, δ ∈ Γ ∨ δ ∈ L0) →
      (∀ χ ∈ L0, χ.size ≤ B) → (∀ δ ∈ Δ, δ.size ≤ B) →
      ∃ M0, Frege.IsProof Γ (M0 ++ L0) ∧ (∀ δ ∈ Δ, δ ∈ M0 ++ L0) ∧
        M0.length ≤ Δ.length ∧ ∀ χ ∈ M0 ++ L0, χ.size ≤ B := by
    intro Δ
    induction Δ with
    | nil =>
      intro L0 hL0 _ hsz _
      exact ⟨[], hL0, by simp only [List.not_mem_nil, false_implies, implies_true], le_rfl, hsz⟩
    | cons δ Δ ih =>
      intro L0 hL0 hmem hsz hδsz
      obtain ⟨M0, hM0, hmem0, hlen0, hsz0⟩ := ih L0 hL0
        (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hsz
        (fun x hx => hδsz x (List.mem_cons_of_mem _ hx))
      rcases hmem δ List.mem_cons_self with hΓ | hL0m
      · refine ⟨δ :: M0, hM0.hyp hΓ, fun x hx => ?_,
          by simp only [List.length_cons]; omega, fun χ hχ => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem0 x hx)
        · rcases List.mem_cons.1 hχ with rfl | hχ
          · exact hδsz χ List.mem_cons_self
          · exact hsz0 χ hχ
      · refine ⟨M0, hM0, fun x hx => ?_,
          by simp only [List.length_cons]; omega, hsz0⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_append_right _ hL0m
        · exact hmem0 x hx
  have helim : ∀ (Δ : List (Frege.Formula W)) (L0 : List (Frege.Formula W)),
      Frege.IsProof Γ L0 → Frege.Formula.imps Δ ⊥ ∈ L0 → (∀ δ ∈ Δ, δ ∈ L0) →
      (∀ χ ∈ L0, χ.size ≤ B) →
      ∃ M0, Frege.IsProof Γ (M0 ++ L0) ∧ (⊥ : Frege.Formula W) ∈ M0 ++ L0 ∧
        M0.length ≤ Δ.length ∧ ∀ χ ∈ M0 ++ L0, χ.size ≤ B := by
    intro Δ
    induction Δ with
    | nil =>
      intro L0 hL0 hbot _ hsz
      exact ⟨[], hL0, hbot, le_rfl, hsz⟩
    | cons δ Δ ih =>
      intro L0 hL0 hmem hΔ hsz
      have hsz_imp := hsz _ hmem
      have hsz_rest : (Frege.Formula.imps Δ ⊥).size ≤ B := by
        simp only [Frege.Formula.imps_cons, Proposition.size] at hsz_imp
        omega
      have hp1 : Frege.IsProof Γ (Frege.Formula.imps Δ ⊥ :: L0) :=
        hL0.mp (hΔ δ List.mem_cons_self) hmem
      have hsz1 : ∀ χ ∈ Frege.Formula.imps Δ ⊥ :: L0, χ.size ≤ B := fun χ hχ => by
        rcases List.mem_cons.1 hχ with rfl | hχ
        · exact hsz_rest
        · exact hsz χ hχ
      obtain ⟨M0, hM0, hbot, hlen0, hsz0⟩ := ih (Frege.Formula.imps Δ ⊥ :: L0) hp1
        List.mem_cons_self (fun x hx => List.mem_cons_of_mem _ (hΔ x (List.mem_cons_of_mem _ hx)))
        hsz1
      have happ : (M0 ++ [Frege.Formula.imps Δ ⊥]) ++ L0 =
          M0 ++ (Frege.Formula.imps Δ ⊥ :: L0) := by
        rw [List.append_assoc]; rfl
      refine ⟨M0 ++ [Frege.Formula.imps Δ ⊥], happ ▸ hM0, happ ▸ hbot,
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
        happ ▸ hsz0⟩
  let Δ := c.toFormula :: c.dedup.map Literal.negFormula
  obtain ⟨M1, hM1, hmem1, hlen1, hsz1⟩ := hcollect Δ L hL
    (fun δ hδ => by
      rcases List.mem_cons.1 hδ with rfl | hδ
      · exact hc
      · obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 hδ
        exact hl l (List.mem_dedup.1 hlm))
    hBL
    (fun δ hδ => by
      rcases List.mem_cons.1 hδ with rfl | hδ
      · exact (size_toFormula_le c).trans hBc
      · obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 hδ
        have hpos : 0 < c.width := Finset.card_pos.2 ⟨l, List.mem_toFinset.2 (List.mem_dedup.1 hlm)⟩
        have := size_negFormula_le l
        omega)
  obtain ⟨M2, hM2, hbot2, hlen2, hsz2⟩ := helim (c.dedup.map Literal.negFormula) (M1 ++ L) hM1
    (hmem1 _ List.mem_cons_self)
    (fun δ hδ => hmem1 δ (List.mem_cons_of_mem _ hδ)) hsz1
  have hlen_dedup : (c.dedup.map Literal.negFormula).length = c.width := by
    rw [List.length_map, Clause.width, List.card_toFinset]
  refine ⟨M2 ++ M1, by simpa only [List.append_assoc] using hM2,
    by simpa only [List.append_assoc] using hbot2, ?_,
    by simpa only [List.append_assoc] using hsz2⟩
  simp only [List.length_append, Δ, List.length_cons, hlen_dedup] at hlen1 hlen2 ⊢
  omega

private theorem frege_resolvent_symbolSize [DecidableEq V] {w : ℕ} {c₁ c₂ : Clause (V ⊕ ℕ)}
    (hw₁ : c₁.width ≤ w) (hw₂ : c₂.width ≤ w) (v : V ⊕ ℕ) :
    ∃ L, Frege.IsProof [c₁.toFormula, c₂.toFormula] L ∧
      (c₁.resolvent c₂ v).toFormula ∈ L ∧
      Frege.proofSize L ≤ (240 * w ^ 2 + 280 * w + 80) * (432 * w + 853) := by
  set Γ₀ : List (Frege.Formula (V ⊕ ℕ)) := [c₁.toFormula, c₂.toFormula]
  set Δ : List (Frege.Formula (V ⊕ ℕ)) :=
    ((c₁.resolvent c₂ v).dedup).map Literal.negFormula
  set nv : Frege.Formula (V ⊕ ℕ) := Proposition.neg (.atom v)
  have hΔlen : Δ.length ≤ 2 * w := by
    have h1 : Δ.length = (c₁.resolvent c₂ v).toFinset.card := by
      rw [List.length_map, List.card_toFinset]
    have hsub : (c₁.resolvent c₂ v).toFinset ⊆ c₁.toFinset ∪ c₂.toFinset := fun l hl => by
      simp only [List.mem_toFinset, Clause.mem_resolvent, Finset.mem_union] at hl ⊢
      tauto
    have h1' : c₁.toFinset.card ≤ w := hw₁
    have h2' : c₂.toFinset.card ≤ w := hw₂
    rw [h1]
    finset_card
  have hD : (Δ.map (fun δ => δ.size + 1)).sum ≤ 8 * w := by
    have hsum : ∀ (ls : List (Literal (V ⊕ ℕ))),
        ((ls.map Literal.negFormula).map (fun δ => δ.size + 1)).sum ≤ 4 * ls.length := by
      intro ls
      induction ls with
      | nil => exact le_rfl
      | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := size_negFormula_le l
        omega
    have h1 := hsum (c₁.resolvent c₂ v).dedup
    have h2 : (c₁.resolvent c₂ v).dedup.length = Δ.length := (List.length_map _).symm
    change (((c₁.resolvent c₂ v).dedup.map Literal.negFormula).map (fun δ => δ.size + 1)).sum ≤ _
    omega
  have hΔ₁ : ∀ l ∈ c₁, l ≠ (v, true) → l.negFormula ∈ Δ := fun l hl hne =>
    List.mem_map.2 ⟨l, List.mem_dedup.2 (Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩)), rfl⟩
  have hΔ₂ : ∀ l ∈ c₂, l ≠ (v, false) → l.negFormula ∈ Δ := fun l hl hne =>
    List.mem_map.2 ⟨l, List.mem_dedup.2 (Clause.mem_resolvent.2 (Or.inr ⟨hl, hne⟩)), rfl⟩
  -- Step 1: from `Γ₀ ++ Δ ++ [nv]`, derive `⊥`
  obtain ⟨M₁, hM₁, hbot₁, hM₁len, hM₁sz⟩ := frege_bot_of_clause_bounded (Γ := (Γ₀ ++ Δ) ++ [nv])
    (L := []) (B := 4 * w + 1) .nil c₁
    (Or.inl (by simp only [Γ₀, List.mem_append, List.mem_cons, true_or]))
    (fun l hl => Or.inl <| by
      by_cases hlv : l = (v, true)
      · subst hlv
        simp only [nv, Literal.negFormula, List.mem_append, List.mem_singleton, ↓reduceIte, or_true]
      · exact List.mem_append_left _ (List.mem_append_right _ (hΔ₁ l hl hlv)))
    (by simp only [List.not_mem_nil, false_implies, implies_true]) (by omega)
  -- Step 2: discharge `nv` via `frege_deduction_one`
  obtain ⟨L₁, hL₁, hL₁mem, hL₁len, hL₁sz⟩ := frege_deduction_one hM₁ (B₀ := 4 * w + 1)
    (by simpa only [List.append_nil] using hM₁sz)
  have hnvsz : nv.size = 3 := rfl
  -- Step 3: apply `dne (var v)` to obtain `var v`
  have hdne : Frege.IsProof (Γ₀ ++ Δ) (.imp (Proposition.neg nv) (.atom v) :: L₁) :=
    hL₁.ax (.dne (.atom v))
  have hvproof : Frege.IsProof (Γ₀ ++ Δ)
      (.atom v :: .imp (Proposition.neg nv) (.atom v) :: L₁) :=
    hdne.mp (List.mem_cons_of_mem _ (hL₁mem ⊥ (by simpa only [List.append_nil] using hbot₁)))
      List.mem_cons_self
  have hvsz : ∀ χ ∈ (.atom v :: .imp (Proposition.neg nv) (.atom v) :: L₁),
      χ.size ≤ 16 * w + 46 := fun χ hχ => by
    rcases List.mem_cons.1 hχ with rfl | hχ
    · simp only [Proposition.size]; omega
    · rcases List.mem_cons.1 hχ with rfl | hχ
      · simp only [nv, Proposition.size]; omega
      · have := hL₁sz χ hχ; omega
  -- Step 4: from `Γ₀ ++ Δ` and `var v`, derive `⊥` from `c₂`
  obtain ⟨M₂', hM₂, hbot₂, hM₂'len, hM₂sz⟩ := frege_bot_of_clause_bounded hvproof c₂
    (Or.inl (by simp only [Γ₀, List.mem_append, List.mem_cons, true_or, or_true]))
    (fun l hl => by
      by_cases hlv : l = (v, false)
      · subst hlv
        exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_append_right _ (hΔ₂ l hl hlv)))
    hvsz (by omega)
  -- Step 5: discharge `Δ` via `frege_deduction_bounded`
  obtain ⟨L₃, hL₃, hL₃mem, hL₃len, hL₃sz⟩ := frege_deduction_bounded hM₂ hM₂sz
  refine ⟨L₃, hL₃, hL₃mem ⊥ hbot₂, (Frege.proofSize_le_mul hL₃sz).trans ?_⟩
  have hM₂len : (M₂' ++ (.atom v :: .imp (Proposition.neg nv) (.atom v) :: L₁)).length ≤
      12 * w + 8 := by
    simp only [List.length_append, List.length_cons, List.length_nil] at hM₁len hL₁len hM₂'len ⊢
    omega
  have hL₃len' : L₃.length ≤ 240 * w ^ 2 + 280 * w + 80 := by
    have h1 : 10 * Δ.length + 10 ≤ 20 * w + 10 := by omega
    have h2 := Nat.mul_le_mul h1 hM₂len
    nlinarith
  have hB₃ : 18 * (Δ.map (fun δ => δ.size + 1)).sum + 18 * (16 * w + 46) + 25 ≤
      432 * w + 853 := by omega
  exact Nat.mul_le_mul hL₃len' hB₃

/-! ##### Pruning a resolution proof to pivot-only clauses (width `≤ 2 * ls.length`) -/

private theorem exists_pivots_prune {W : Type*} [DecidableEq W] {ψ : CNF W} {ls : List (Clause W)}
    (h : ψ.IsProof ls) :
    ∃ (pivs : List W), pivs.length ≤ ls.length ∧
      ∀ (S : List W), (∀ v ∈ pivs, v ∈ S) →
        ∃ ls', ψ.IsProof ls' ∧ ls'.length ≤ ls.length ∧
          (∀ c ∈ ls, (∀ l ∈ c, l.1 ∈ S) → c ∈ ls') ∧
          (∀ c ∈ ls', ∀ l ∈ c, l.1 ∈ S) := by
  induction h with
  | nil =>
    exact ⟨[], le_rfl, fun _ _ => ⟨[], .nil, le_rfl,
      by simp only [List.not_mem_nil, false_implies, implies_true],
      by simp only [List.not_mem_nil, false_implies, implies_true]⟩⟩
  | @mem ls c _ hc ih =>
    obtain ⟨pivs, hpivs, hpr⟩ := ih
    refine ⟨pivs, hpivs.trans (Nat.le_succ _), fun S hS => ?_⟩
    obtain ⟨ls', hls', hlen', hkeep, hall⟩ := hpr S hS
    by_cases hcS : ∀ l ∈ c, l.1 ∈ S
    · refine ⟨c :: ls', hls'.mem hc, Nat.succ_le_succ hlen', fun d hd hdS => ?_, fun d hd => ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hkeep d hd hdS)
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hcS
        · exact hall d hd
    · refine ⟨ls', hls', hlen'.trans (Nat.le_succ _), fun d hd hdS => ?_, hall⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hdS hcS
      · exact hkeep d hd hdS
  | @resolvent ls c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨pivs, hpivs, hpr⟩ := ih
    refine ⟨v :: pivs, Nat.succ_le_succ hpivs, fun S hS => ?_⟩
    have hvS : v ∈ S := hS v List.mem_cons_self
    obtain ⟨ls', hls', hlen', hkeep, hall⟩ :=
      hpr S (fun u hu => hS u (List.mem_cons_of_mem _ hu))
    by_cases hrS : ∀ l ∈ c₁.resolvent c₂ v, l.1 ∈ S
    · have hc₁S : ∀ l ∈ c₁, l.1 ∈ S := fun l hl => by
        by_cases hlv : l = (v, true)
        · rw [hlv]; exact hvS
        · exact hrS l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩))
      have hc₂S : ∀ l ∈ c₂, l.1 ∈ S := fun l hl => by
        by_cases hlv : l = (v, false)
        · rw [hlv]; exact hvS
        · exact hrS l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩))
      refine ⟨c₁.resolvent c₂ v :: ls',
        hls'.resolvent v (hkeep c₁ h₁ hc₁S) (hkeep c₂ h₂ hc₂S) hv₁ hv₂,
        Nat.succ_le_succ hlen', fun d hd hdS => ?_, fun d hd => ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hkeep d hd hdS)
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact hrS
        · exact hall d hd
    · refine ⟨ls', hls', hlen'.trans (Nat.le_succ _), fun d hd hdS => ?_, hall⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hdS hrS
      · exact hkeep d hd hdS

private theorem prune_refutation_width {W : Type*} [DecidableEq W] {ψ : CNF W}
    {ls : List (Clause W)} (h : ψ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ ls', ψ.IsProof ls' ∧ [] ∈ ls' ∧ ls'.length ≤ ls.length ∧
      ∀ c ∈ ls', c.width ≤ 2 * ls.length := by
  obtain ⟨pivs, hpivs, hpr⟩ := exists_pivots_prune h
  obtain ⟨ls', hls', hlen', hkeep, hall⟩ := hpr pivs (fun _ hv => hv)
  refine ⟨ls', hls', hkeep [] hnil (by simp only [List.not_mem_nil, false_implies, implies_true]),
    hlen', fun c hc => ?_⟩
  have hsub : c.toFinset ⊆
      pivs.toFinset.image (·, true) ∪ pivs.toFinset.image (·, false) := by
    rintro ⟨u, b⟩ hl
    have hu : u ∈ pivs.toFinset := List.mem_toFinset.2 (hall c hc (u, b) (List.mem_toFinset.1 hl))
    cases b <;> simp only [Finset.mem_union, Finset.mem_image]
    · exact Or.inr ⟨u, hu, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
  calc c.width ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 * pivs.toFinset.card := by
      rw [Nat.two_mul]
      exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 2 * pivs.length := Nat.mul_le_mul_left 2 (List.toFinset_card_le pivs)
    _ ≤ 2 * ls.length := Nat.mul_le_mul_left 2 hpivs

/-! ##### Emitting `ValidExtSeq` in `EF` and deriving the 3 defining clauses per `ExtDef` -/

private def litPosFormula (l : Literal (V ⊕ ℕ)) : Frege.Formula (V ⊕ ℕ) :=
  if l.2 then .atom l.1 else Proposition.neg (.atom l.1)

private theorem atoms_litPosFormula (l : Literal (V ⊕ ℕ)) :
    (litPosFormula l).atoms = [l.1] := by
  unfold litPosFormula
  cases l.2 <;> simp only [Proposition.neg, Bot.bot, Proposition.atoms, List.append_nil,
    Bool.false_eq_true, ↓reduceIte]

private theorem size_litPosFormula_le (l : Literal (V ⊕ ℕ)) :
    (litPosFormula l).size ≤ 3 := by
  unfold litPosFormula
  cases l.2 <;> simp only [Proposition.neg, Bot.bot, Proposition.size, Bool.false_eq_true,
    ↓reduceIte] <;> omega

private theorem negFormula_negate_eq_litPosFormula (l : Literal (V ⊕ ℕ)) :
    Literal.negFormula l.negate = litPosFormula l := by
  rcases l with ⟨v, b⟩
  cases b <;> rfl

private def extDefFormula (d : ER.ExtDef V) : Frege.Formula (V ⊕ ℕ) :=
  Frege.Formula.iff (.atom (.inr d.idx)) (.and (litPosFormula d.lhs) (litPosFormula d.rhs))

private theorem size_extDefFormula_le (d : ER.ExtDef V) :
    (extDefFormula d).size ≤ 19 := by
  simp only [extDefFormula, Frege.Formula.size_iff, Proposition.size]
  have h1 := size_litPosFormula_le d.lhs
  have h2 := size_litPosFormula_le d.rhs
  omega

private theorem mem_atoms_extDefFormula {d : ER.ExtDef V} {u : V ⊕ ℕ}
    (hu : u ∈ (extDefFormula d).atoms) : u = .inr d.idx ∨ u = d.lhs.1 ∨ u = d.rhs.1 := by
  simp only [extDefFormula, Frege.Formula.iff, Proposition.atoms, List.mem_append,
    List.mem_singleton, atoms_litPosFormula] at hu
  tauto

private theorem mem_atoms_relabel_toFormula [DecidableEq V] {c : Clause V} {u : V ⊕ ℕ}
    (hu : u ∈ (c.relabel (Sum.inl : V → V ⊕ ℕ)).toFormula.atoms) : ∃ v : V, u = .inl v := by
  have himps : ∀ (Δ : List (Frege.Formula (V ⊕ ℕ))) (w : V ⊕ ℕ),
      w ∈ (Frege.Formula.imps Δ ⊥).atoms → ∃ δ ∈ Δ, w ∈ δ.atoms := by
    intro Δ w hw
    induction Δ with
    | nil =>
      exact absurd hw List.not_mem_nil
    | cons a Δ ih =>
      rw [Frege.Formula.imps_cons, Proposition.atoms] at hw
      rcases List.mem_append.1 hw with ha | hΔ
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨δ, hδ, hwδ⟩ := ih hΔ
        exact ⟨δ, List.mem_cons_of_mem _ hδ, hwδ⟩
  obtain ⟨δ, hδ, huδ⟩ := himps _ u hu
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hδ
  have hl' : l ∈ c.relabel Sum.inl := List.mem_dedup.1 hl
  obtain ⟨⟨v, b⟩, -, rfl⟩ := List.mem_map.1 hl'
  cases b with
  | false =>
    change u ∈ (Proposition.atom (Sum.inl v)).atoms at huδ
    rw [Proposition.atoms, List.mem_singleton] at huδ
    exact ⟨v, huδ⟩
  | true =>
    change u ∈ (Proposition.neg (Proposition.atom (Sum.inl v))).atoms at huδ
    simp only [Proposition.atoms, List.append_nil, List.mem_singleton] at huδ
    exact ⟨v, huδ⟩

private theorem isProof_extLines [DecidableEq V] (φ : CNF V) {ds : List (ER.ExtDef V)}
    (hds : ER.ValidExtSeq ds) :
    EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ (ds.map extDefFormula) := by
  induction hds with
  | nil => exact .nil
  | @cons d ds _ hl hr hprev ih =>
    refine ih.ext ?_ ?_ ?_ ?_
    · intro hmem
      simp only [Proposition.atoms, List.mem_append, atoms_litPosFormula,
        List.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hl h.symm
      · exact hr h.symm
    · intro γ hγ hmem
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hγ
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨v, hv⟩ := mem_atoms_relabel_toFormula hmem
      cases hv
    · exact List.not_mem_nil
    · intro χ hχ hmem
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hχ
      obtain ⟨hidx, hel, her⟩ := hprev e he
      rcases mem_atoms_extDefFormula hmem with h | h | h
      · exact hidx (Sum.inr.inj h).symm
      · exact hel h.symm
      · exact her h.symm

private theorem frege_extClause_proj [DecidableEq V] (d : ER.ExtDef V) (isLeft : Bool)
    (hfresh : (if isLeft then d.lhs else d.rhs).1 ≠ .inr d.idx) :
    ∃ L, Frege.IsProof [extDefFormula d] L ∧
      Clause.toFormula [(.inr d.idx, false), if isLeft then d.lhs else d.rhs] ∈ L ∧
      Frege.proofSize L ≤ 200000 := by
  let lit := if isLeft then d.lhs else d.rhs
  have hne : ((.inr d.idx, false) : Literal (V ⊕ ℕ)) ≠ lit := fun h =>
    hfresh (congrArg Prod.fst h).symm
  have hdedup : ([(.inr d.idx, false), lit] : Clause (V ⊕ ℕ)).dedup =
      [(.inr d.idx, false), lit] := by
    rw [List.dedup_cons_of_notMem (by simp only [List.mem_singleton]; exact hne),
      List.dedup_cons_of_notMem List.not_mem_nil, List.dedup_nil]
  have hgoal : Clause.toFormula [(.inr d.idx, false), lit] =
      Frege.Formula.imp (.atom (.inr d.idx)) (.imp lit.negFormula ⊥) := by
    rw [Clause.toFormula, hdedup]
    rfl
  change ∃ L, Frege.IsProof [extDefFormula d] L ∧ Clause.toFormula [(.inr d.idx, false), lit] ∈ L ∧
    Frege.proofSize L ≤ 200000
  rw [hgoal]
  let E := extDefFormula d
  let x : Frege.Formula (V ⊕ ℕ) := .atom (.inr d.idx)
  let A := litPosFormula d.lhs
  let B := litPosFormula d.rhs
  let P := litPosFormula lit
  let Γ2 : List (Frege.Formula (V ⊕ ℕ)) := ([E] ++ [x]) ++ [lit.negFormula]
  have hE : E ∈ Γ2 := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have hx : x ∈ Γ2 := List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hnl : lit.negFormula ∈ Γ2 := List.mem_append_right _ List.mem_cons_self
  have hp1 : Frege.IsProof Γ2 [E] := Frege.IsProof.nil.hyp hE
  have hp2 : Frege.IsProof Γ2 (.imp E (.imp x (.and A B)) :: [E]) := hp1.ax (.andElimL _ _)
  have hp3 : Frege.IsProof Γ2 (.imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E]) :=
    hp2.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have hp4 : Frege.IsProof Γ2 (x :: .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E]) :=
    hp3.hyp hx
  have hp5 : Frege.IsProof Γ2 (.and A B :: x :: .imp x (.and A B) ::
      .imp E (.imp x (.and A B)) :: [E]) :=
    hp4.mp List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have haxP : Frege.IsAxiom (.imp (.and A B) P) := by
    cases isLeft with
    | true => exact .andElimL A B
    | false => exact .andElimR A B
  have hp6 : Frege.IsProof Γ2 (.imp (.and A B) P :: .and A B :: x :: .imp x (.and A B) ::
      .imp E (.imp x (.and A B)) :: [E]) := hp5.ax haxP
  have hp7 : Frege.IsProof Γ2 (P :: .imp (.and A B) P :: .and A B :: x :: .imp x (.and A B) ::
      .imp E (.imp x (.and A B)) :: [E]) :=
    hp6.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  have hp8 : Frege.IsProof Γ2 (lit.negFormula :: P :: .imp (.and A B) P :: .and A B :: x ::
      .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E]) := hp7.hyp hnl
  have hbotM : ∃ M, Frege.IsProof Γ2 M ∧ (⊥ : Frege.Formula (V ⊕ ℕ)) ∈ M ∧
      M.length ≤ 9 ∧ ∀ χ ∈ M, χ.size ≤ 30 := by
    have hEsz : E.size ≤ 19 := size_extDefFormula_le d
    have hAsz : A.size ≤ 3 := size_litPosFormula_le d.lhs
    have hBsz : B.size ≤ 3 := size_litPosFormula_le d.rhs
    have hPsz : P.size ≤ 3 := size_litPosFormula_le lit
    have hnsz : lit.negFormula.size ≤ 3 := size_negFormula_le lit
    rcases hlit : lit with ⟨u, pol⟩
    cases pol with
    | true =>
      have hPeq : P = .atom u := by simp only [P, litPosFormula, hlit, ↓reduceIte]
      have hneq : lit.negFormula = .imp P ⊥ := by
        simp only [Literal.negFormula, Proposition.neg, hlit, hPeq, ↓reduceIte]
      have hmem_imp : Frege.Formula.imp P ⊥ ∈
          lit.negFormula :: P :: .imp (.and A B) P :: .and A B :: x ::
          .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E] := by
        rw [← hneq]; exact List.mem_cons_self
      have hp9 := hp8.mp (List.mem_cons_of_mem _ List.mem_cons_self) hmem_imp
      refine ⟨_, hp9, List.mem_cons_self, by simp only [List.length_cons, List.length_nil]; omega,
        fun χ hχ => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [E, x, A, B, P, Proposition.size] at hEsz hAsz hBsz hPsz hnsz ⊢ <;> omega
    | false =>
      have hPeq : P = .imp lit.negFormula ⊥ := by
        simp only [P, litPosFormula, Literal.negFormula, Proposition.neg, hlit, Bool.false_eq_true,
          ↓reduceIte]
      have hmem_imp : Frege.Formula.imp lit.negFormula ⊥ ∈
          lit.negFormula :: P :: .imp (.and A B) P :: .and A B :: x ::
          .imp x (.and A B) :: .imp E (.imp x (.and A B)) :: [E] := by
        rw [← hPeq]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hp9 := hp8.mp List.mem_cons_self hmem_imp
      refine ⟨_, hp9, List.mem_cons_self, by simp only [List.length_cons, List.length_nil]; omega,
        fun χ hχ => ?_⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hχ
      rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [E, x, A, B, P, Proposition.size] at hEsz hAsz hBsz hPsz hnsz ⊢ <;> omega
  obtain ⟨M, hM, hbot, hMlen, hMsz⟩ := hbotM
  obtain ⟨L1, hL1, hL1mem, hL1len, hL1sz⟩ := frege_deduction_one hM hMsz
  obtain ⟨L2, hL2, hL2mem, hL2len, hL2sz⟩ := frege_deduction_one hL1 hL1sz
  have hnsz : lit.negFormula.size ≤ 3 := size_negFormula_le lit
  have hxsz : x.size = 1 := rfl
  refine ⟨L2, hL2, hL2mem _ (hL1mem ⊥ hbot), (Frege.proofSize_le_mul hL2sz).trans ?_⟩
  have hL2len' : L2.length ≤ 225 := by omega
  have hB2 : 4 * (4 * 30 + 9 * lit.negFormula.size + 15) + 9 * x.size + 15 ≤ 700 := by omega
  exact (Nat.mul_le_mul hL2len' hB2).trans (by decide)

private theorem frege_extClause_both [DecidableEq V] (d : ER.ExtDef V)
    (hl : d.lhs.1 ≠ .inr d.idx) (hr : d.rhs.1 ≠ .inr d.idx) :
    ∃ L, Frege.IsProof [extDefFormula d] L ∧
      Clause.toFormula [(.inr d.idx, true), d.lhs.negate, d.rhs.negate] ∈ L ∧
      Frege.proofSize L ≤ 4000000 := by
  let E := extDefFormula d
  let x : Frege.Formula (V ⊕ ℕ) := .atom (.inr d.idx)
  let nx : Frege.Formula (V ⊕ ℕ) := Proposition.neg x
  let A := litPosFormula d.lhs
  let B := litPosFormula d.rhs
  have hEsz : E.size ≤ 19 := size_extDefFormula_le d
  have hAsz : A.size ≤ 3 := size_litPosFormula_le d.lhs
  have hBsz : B.size ≤ 3 := size_litPosFormula_le d.rhs
  have hnxsz : nx.size = 3 := rfl
  have hnotmem : ((.inr d.idx, true) : Literal (V ⊕ ℕ)) ∉ [d.lhs.negate, d.rhs.negate] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or]
    exact ⟨fun h => hl (congrArg Prod.fst h).symm, fun h => hr (congrArg Prod.fst h).symm⟩
  have hbuild (Γ3 : List (Frege.Formula (V ⊕ ℕ))) (hE : E ∈ Γ3) (hnx : nx ∈ Γ3)
      (hA : A ∈ Γ3) (hB : B ∈ Γ3) :
      ∃ M, Frege.IsProof Γ3 M ∧ (⊥ : Frege.Formula (V ⊕ ℕ)) ∈ M ∧
        M.length ≤ 11 ∧ ∀ χ ∈ M, χ.size ≤ 30 := by
    have p1 : Frege.IsProof Γ3 [E] := Frege.IsProof.nil.hyp hE
    have p2 : Frege.IsProof Γ3 (.imp E (.imp (.and A B) x) :: [E]) := p1.ax (.andElimR _ _)
    have p3 := p2.mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have p6 := ((p3.hyp hA).hyp hB).ax (.andIntro A B)
    have p7 := p6.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
    have p8 := p7.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      List.mem_cons_self
    have p9 := p8.mp List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    have p11 := (p9.hyp hnx).mp (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    refine ⟨_, p11, List.mem_cons_self, by simp only [List.length_cons, List.length_nil]; omega,
      fun χ hχ => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hχ
    rcases hχ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [E, x, nx, A, B, Proposition.size] at hEsz hAsz hBsz ⊢ <;> omega
  by_cases hlr : d.lhs = d.rhs
  · have hgoal : Clause.toFormula [(.inr d.idx, true), d.lhs.negate, d.rhs.negate] =
        Frege.Formula.imp nx (.imp B ⊥) := by
      rw [Clause.toFormula, List.dedup_cons_of_notMem hnotmem,
        List.dedup_cons_of_mem (by rw [hlr]; exact List.mem_singleton_self _),
        List.dedup_cons_of_notMem List.not_mem_nil, List.dedup_nil]
      simp only [List.map_cons, List.map_nil, Frege.Formula.imps_cons, Frege.Formula.imps_nil,
        negFormula_negate_eq_litPosFormula]
      rfl
    rw [hgoal]
    have hAB : A = B := by simp only [A, B, hlr]
    obtain ⟨M, hM, hbot, hMlen, hMsz⟩ := hbuild (([E] ++ [nx]) ++ [B])
      (by simp) (by simp) (hAB ▸ by simp) (by simp)
    obtain ⟨L1, hL1, hL1mem, hL1len, hL1sz⟩ := frege_deduction_one hM hMsz
    obtain ⟨L2, hL2, hL2mem, hL2len, hL2sz⟩ := frege_deduction_one hL1 hL1sz
    exact ⟨L2, hL2, hL2mem _ (hL1mem ⊥ hbot), (Frege.proofSize_le_mul hL2sz).trans (by nlinarith)⟩
  · have hneq_neg : d.lhs.negate ≠ d.rhs.negate := fun h =>
      hlr (by simpa only [negate_negate] using congrArg Std.Sat.Literal.negate h)
    have hgoal : Clause.toFormula [(.inr d.idx, true), d.lhs.negate, d.rhs.negate] =
        Frege.Formula.imp nx (.imp A (.imp B ⊥)) := by
      rw [Clause.toFormula, List.dedup_cons_of_notMem hnotmem,
        List.dedup_cons_of_notMem (by simp only [List.mem_singleton]; exact hneq_neg),
        List.dedup_cons_of_notMem List.not_mem_nil, List.dedup_nil]
      simp only [List.map_cons, List.map_nil, Frege.Formula.imps_cons, Frege.Formula.imps_nil,
        negFormula_negate_eq_litPosFormula]
      rfl
    rw [hgoal]
    obtain ⟨M, hM, hbot, hMlen, hMsz⟩ := hbuild ((([E] ++ [nx]) ++ [A]) ++ [B])
      (by simp) (by simp) (by simp) (by simp)
    obtain ⟨L1, hL1, hL1mem, hL1len, hL1sz⟩ := frege_deduction_one hM hMsz
    obtain ⟨L2, hL2, hL2mem, hL2len, hL2sz⟩ := frege_deduction_one hL1 hL1sz
    obtain ⟨L3, hL3, hL3mem, hL3len, hL3sz⟩ := frege_deduction_one hL2 hL2sz
    exact ⟨L3, hL3, hL3mem _ (hL2mem _ (hL1mem ⊥ hbot)),
      (Frege.proofSize_le_mul hL3sz).trans (by nlinarith)⟩

private theorem ef_derive_extClauses [DecidableEq V] {Γ : List (Frege.Formula (V ⊕ ℕ))}
    {ds : List (ER.ExtDef V)} (hds : ER.ValidExtSeq ds)
    {L : List (Frege.Formula (V ⊕ ℕ))} (hL : EF.IsProof Γ ⊥ L)
    (hmem : ∀ d ∈ ds, extDefFormula d ∈ L) :
    ∃ M, EF.IsProof Γ ⊥ (M ++ L) ∧ Frege.proofSize M ≤ 4400000 * ds.length ∧
      ∀ c ∈ ds.flatMap ER.ExtDef.clauses, c.toFormula ∈ M ++ L := by
  induction hds with
  | nil =>
    exact ⟨[], hL, le_rfl, by simp only [List.flatMap_nil, List.not_mem_nil, false_implies,
      implies_true]⟩
  | @cons d ds _ hl hr _ ih =>
    obtain ⟨M0, hM0, hsz0, hcl0⟩ := ih (fun e he => hmem e (List.mem_cons_of_mem _ he))
    have hd_in : extDefFormula d ∈ M0 ++ L :=
      List.mem_append_right _ (hmem d List.mem_cons_self)
    obtain ⟨L1, hL1, hc1, hsz1⟩ := frege_extClause_proj d true hl
    obtain ⟨L2, hL2, hc2, hsz2⟩ := frege_extClause_proj d false hr
    obtain ⟨L3, hL3, hc3, hsz3⟩ := frege_extClause_both d hl hr
    obtain ⟨K1, hK1, -, hK1sz, hK1m⟩ := EF.IsProof.cut_frege
      (hL1.mono (List.subset_append_right Γ _)) hM0
      (fun δ hδ => (List.mem_singleton.1 hδ) ▸ hd_in)
    obtain ⟨K2, hK2, -, hK2sz, hK2m⟩ := EF.IsProof.cut_frege
      (hL2.mono (List.subset_append_right Γ _)) hK1
      (fun δ hδ => List.mem_append_right _ ((List.mem_singleton.1 hδ) ▸ hd_in))
    obtain ⟨K3, hK3, -, hK3sz, hK3m⟩ := EF.IsProof.cut_frege
      (hL3.mono (List.subset_append_right Γ _)) hK2
      (fun δ hδ => List.mem_append_right _
        (List.mem_append_right _ ((List.mem_singleton.1 hδ) ▸ hd_in)))
    refine ⟨K3 ++ K2 ++ K1 ++ M0, by simpa only [List.append_assoc] using hK3, ?_, fun c hc => ?_⟩
    · simp only [Frege.proofSize_append, List.length_cons]
      omega
    · rw [List.flatMap_cons, List.mem_append] at hc
      rcases hc with hcd | hcds
      · simp only [ER.ExtDef.clauses, List.mem_cons, List.mem_nil_iff, or_false] at hcd
        rcases hcd with rfl | rfl | rfl
        · have hm := hK1m _ (by simpa only [↓reduceIte] using hc1)
          simpa only [List.append_assoc] using
            List.mem_append_right K3 (List.mem_append_right K2 hm)
        · have hm := hK2m _ (by simpa only [Bool.false_eq_true, ↓reduceIte] using hc2)
          simpa only [List.append_assoc] using List.mem_append_right K3 hm
        · simpa only [List.append_assoc] using hK3m _ hc3
      · have hm := hcl0 c hcds
        simpa only [List.append_assoc] using
          List.mem_append_right K3 (List.mem_append_right K2 (List.mem_append_right K1 hm))

private theorem ef_replay_resProof [DecidableEq V] {φ : CNF V} {ds : List (ER.ExtDef V)}
    {ls : List (Clause (V ⊕ ℕ))} {w : ℕ}
    (hls : (φ.relabel Sum.inl ++ ds.flatMap ER.ExtDef.clauses).IsProof ls)
    (hw : ∀ c ∈ ls, c.width ≤ w)
    {L : List (Frege.Formula (V ⊕ ℕ))}
    (hL : EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ L)
    (hext : ∀ c ∈ ds.flatMap ER.ExtDef.clauses, c.toFormula ∈ L) :
    ∃ M, EF.IsProof ((φ.relabel Sum.inl).map Clause.toFormula) ⊥ (M ++ L) ∧
      Frege.proofSize M ≤ ls.length * ((240 * w ^ 2 + 280 * w + 80) * (432 * w + 853)) ∧
      ∀ c ∈ ls, c.toFormula ∈ M ++ L := by
  set Γ := (φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula
  set stepSz := (240 * w ^ 2 + 280 * w + 80) * (432 * w + 853)
  induction hls with
  | nil =>
    exact ⟨[], hL, Nat.zero_le _, by simp only [List.not_mem_nil, false_implies, implies_true]⟩
  | @mem ls c _ hc ih =>
    have hcw : c.width ≤ w := hw c List.mem_cons_self
    obtain ⟨M0, hM0, hsz0, hmem0⟩ := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
    rcases List.mem_append.1 hc with hφ | hds
    · refine ⟨c.toFormula :: M0, hM0.hyp (List.mem_map_of_mem hφ), ?_, fun d hd => ?_⟩
      · have hcsz : c.toFormula.size ≤ 4 * w + 1 := (size_toFormula_le c).trans (by omega)
        have hstep : 4 * w + 1 ≤ stepSz := by
          simp only [stepSz]
          nlinarith
        simp only [Frege.proofSize_cons, List.length_cons]
        nlinarith
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem0 d hd)
    · refine ⟨M0, hM0, ?_, fun d hd => ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact List.mem_append_right _ (hext d hds)
        · exact hmem0 d hd
  | @resolvent ls c₁ c₂ v _ h₁ h₂ _ _ ih =>
    have hw₁ : c₁.width ≤ w := hw c₁ (List.mem_cons_of_mem _ h₁)
    have hw₂ : c₂.width ≤ w := hw c₂ (List.mem_cons_of_mem _ h₂)
    obtain ⟨M0, hM0, hsz0, hmem0⟩ := ih (fun d hd => hw d (List.mem_cons_of_mem _ hd))
    obtain ⟨K, hK, hR, hKsz⟩ := frege_resolvent_symbolSize hw₁ hw₂ v
    obtain ⟨K', hK', -, hK'sz, hK'm⟩ := EF.IsProof.cut_frege
      (hK.mono (List.subset_append_right Γ _)) hM0 (fun δ hδ => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hδ
        rcases hδ with rfl | rfl
        · exact hmem0 c₁ h₁
        · exact hmem0 c₂ h₂)
    refine ⟨K' ++ M0, by simpa only [List.append_assoc] using hK', ?_, fun d hd => ?_⟩
    · simp only [Frege.proofSize_append, List.length_cons]
      have hK'le : Frege.proofSize K' ≤ stepSz := hK'sz.trans hKsz
      nlinarith
    · rcases List.mem_cons.1 hd with rfl | hd
      · simpa only [List.append_assoc] using hK'm _ hR
      · simpa only [List.append_assoc] using List.mem_append_right K' (hmem0 d hd)

end ERToEF

/-- **Tseitin (1968) / Cook–Reckhow (1979, Section 2) Width-Free Quartic Simulation `ER → EF`.** -/
theorem ER.RefutableInSize.toEF [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : ER.RefutableInSize φ s) :
    EF.RefutableInSize
      ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula) (10 ^ 7 * (s + 1) ^ 4) := by
  obtain ⟨ds, ls, hds, hls, hnil, hsz⟩ := h
  obtain ⟨ls', hls', hnil', hlen', hwidth'⟩ := prune_refutation_width hls hnil
  have hL0 := isProof_extLines φ hds
  have hL0sz : Frege.proofSize (ds.map extDefFormula) ≤ 19 * ds.length := by
    have h1 := Frege.proofSize_le_mul (L := ds.map extDefFormula) (w := 19) fun ψ hψ => by
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hψ
      exact size_extDefFormula_le d
    rwa [List.length_map, Nat.mul_comm] at h1
  obtain ⟨M1, hM1, hM1sz, hcl1⟩ := ef_derive_extClauses hds hL0
    (fun d hd => List.mem_map_of_mem hd)
  obtain ⟨M2, hM2, hM2sz, hmem2⟩ := ef_replay_resProof hls' hwidth' hM1 hcl1
  have hbot : (⊥ : Frege.Formula (V ⊕ ℕ)) ∈ M2 ++ (M1 ++ ds.map extDefFormula) :=
    hmem2 [] hnil'
  refine ⟨M2 ++ (M1 ++ ds.map extDefFormula), hM2, hbot, ?_⟩
  simp only [Frege.proofSize_append]
  have hds_le : ds.length ≤ s := by omega
  have hls_le : ls.length ≤ s := by omega
  have hls'_le : ls'.length ≤ s := hlen'.trans hls_le
  have hstep1 : 240 * (2 * ls.length) ^ 2 + 280 * (2 * ls.length) + 80 ≤ 960 * (s + 1) ^ 2 := by
    nlinarith
  have hstep2 : 432 * (2 * ls.length) + 853 ≤ 864 * (s + 1) := by omega
  have hM2_bound : Frege.proofSize M2 ≤ s * (960 * (s + 1) ^ 2 * (864 * (s + 1))) :=
    hM2sz.trans (Nat.mul_le_mul hls'_le (Nat.mul_le_mul hstep1 hstep2))
  have h1 : s * (960 * (s + 1) ^ 2 * (864 * (s + 1))) ≤ 830000 * (s + 1) ^ 4 := by
    have hle : s ≤ s + 1 := Nat.le_succ s
    have hmul : s * (s + 1) ^ 3 ≤ (s + 1) ^ 4 := by
      have : (s + 1) ^ 4 = (s + 1) * (s + 1) ^ 3 := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hle
    have hrew : s * (960 * (s + 1) ^ 2 * (864 * (s + 1))) = 829440 * (s * (s + 1) ^ 3) := by ring
    rw [hrew]
    omega
  have h2 : (4400000 + 19) * ds.length ≤ 4400019 * (s + 1) ^ 4 := by
    have hpow : ds.length ≤ (s + 1) ^ 4 := by
      have h1' : s + 1 ≤ (s + 1) ^ 4 := by
        have hpos : 1 ≤ s + 1 := Nat.succ_pos s
        nlinarith [Nat.pow_le_pow_right hpos (show 1 ≤ 4 by omega)]
      omega
    omega
  omega

end Cslib.Logic.PL
