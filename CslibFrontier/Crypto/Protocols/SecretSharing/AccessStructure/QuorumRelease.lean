/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Independent approvals of linear statistics

A party approves a subspace of rows. Each authorized coalition releases its common
rows, and the reader can take linear combinations across coalitions.

The span program here recognizes the **dual** access structure. A degree-`h` test
is linear on products in the symmetric algebra. Whenever a product contains a
party's matrix row, the test must return a row approved by that party. At the
target power these tests give exactly the released rows. The degree need only
reach the dimension of the query space or a size at which every coalition wins.
This is an algebraic characterization, independent of sampling or runtime.

## Main definitions

* `AccessStructure.releasedRows` sums the intersections over authorized coalitions.
* `RespectsApprovals` checks products of exactly the requested degree.

## Main results

* `mem_releasedRows_iff` characterizes release using the dual span program.

## References

Independent formulation. The symmetric products are motivated by the symmetric
multilinear maps used for conference key predistribution. Here approvals can
differ from party to party and the output is a space of statistics.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Circuits Module SymmetricAlgebra

variable {K Party E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Close the rows common to each authorized coalition under linear combinations. -/
@[expose] noncomputable def AccessStructure.releasedRows (A : AccessStructure Party)
    (U : Party → Submodule K E) : Submodule K E :=
  ⨆ s : {s : Finset Party // A.authorized s}, ⨅ i : s.val, U i.val

variable (P : MonotoneSpanProgram K Party)

/-- The row space of the span program, including its target coordinate. -/
abbrev ApprovalRow (P : MonotoneSpanProgram K Party) := Fin (P.tailDim + 1) → K

/-- A test may output only rows approved by every party represented in a product.
Using a multiset allows repeated factors in arbitrary characteristic. -/
@[expose] def RespectsApprovals (U : Party → Submodule K E) (h : ℕ)
    (T : SymmetricAlgebra K (ApprovalRow P) →ₗ[K] E) : Prop :=
  ∀ (m : Multiset (ApprovalRow P)), m.card = h →
    ∀ (i : Party) (r : Fin (P.rowDim i)), P.matrix i r ∈ m →
      T (m.map (ι K _)).prod ∈ U i

variable [Fintype Party] [DecidableEq Party] (U : Party → Submodule K E) {h : ℕ}

/-- A null vector for the complement evaluates the target at one and kills every
product that uses a row from outside the coalition. -/
private theorem coalitionTest (s : Finset Party) (hs : P.accessStructure.dual.authorized s)
    (x : E) (hx : x ∈ ⨅ i : s, U i.val) (h : ℕ) :
    ∃ T, RespectsApprovals P U h T ∧ T (ι K _ P.target ^ h) = x := by
  obtain ⟨v, hv, hnull⟩ := P.exists_nullVector_of_not_accepts
    (s := Finset.univ \ s) hs
  let f : ApprovalRow P →ₗ[K] K :=
    { toFun := fun w => dotProduct w v
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  let ev := SymmetricAlgebra.lift f
  have ht : f P.target = 1 := by
    change dotProduct (Pi.single 0 (1 : K)) v = 1
    rw [single_one_dotProduct, hv]
  refine ⟨ev.toLinearMap.smulRight x, ?_, ?_⟩
  · intro m _ i r hr
    change ev (m.map (ι K _)).prod • x ∈ U i
    by_cases hi : i ∈ s
    · exact (U i).smul_mem _ ((Submodule.mem_iInf _).mp hx ⟨i, hi⟩)
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hr
    have hz : f (P.matrix i r) = 0 :=
      congrFun (hnull i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)) r
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, lift_ι_apply, hz,
      zero_mul, zero_smul]
    exact (U i).zero_mem
  · change ev (ι K _ P.target ^ h) • x = x
    rw [map_pow, lift_ι_apply, ht, one_pow, one_smul]

variable [FiniteDimensional K E]

private theorem descend {T : SymmetricAlgebra K (ApprovalRow P) →ₗ[K] E}
    (ht : RespectsApprovals P U h T) (n : ℕ) (s : Finset Party) (q : Multiset (ApprovalRow P))
    (hlen : n + q.card = h) (hq : ∀ i ∈ s, ∃ r, P.matrix i r ∈ q)
    (hstop : finrank K ↥(⨅ i : s, U i.val) ≤ n ∨
      ∀ t : Finset Party, n + s.card ≤ t.card → P.accessStructure.dual.authorized t) :
    T ((Multiset.replicate n P.target + q).map (ι K _)).prod ∈
      P.accessStructure.dual.releasedRows U := by
  classical
  induction n generalizing s q
  all_goals
    let W := ⨅ i : s, U i.val
    by_cases hcovered : W ≤ P.accessStructure.dual.releasedRows U
    · apply hcovered
      refine (Submodule.mem_iInf _).mpr fun i => ?_
      obtain ⟨r, hr⟩ := hq i.val i.property
      exact ht _ (by simp only [Multiset.card_add, Multiset.card_replicate, hlen])
        i.val r (Multiset.mem_add.mpr (.inr hr))
    let good := Finset.univ.filter fun i => W ≤ U i
    have hbad : ¬ P.accessStructure.dual.authorized good := by
      intro ha
      apply hcovered
      unfold AccessStructure.releasedRows
      exact le_iSup_of_le (⟨good, ha⟩ : {t // P.accessStructure.dual.authorized t})
        (le_iInf fun i => (Finset.mem_filter.mp i.property).2)
    have hsg : s ⊆ good := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, iInf_le (fun j : s => U j.val) ⟨i, hi⟩⟩
  · exfalso
    rcases hstop with hdim | hsize
    · exact hcovered ((Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim)).le.trans bot_le)
    · exact hbad (hsize good (by simpa using Finset.card_le_card hsg))
  · rename_i n ih
    have ha : P.Accepts (Finset.univ \ good) := not_not.mp hbad
    obtain ⟨w, he⟩ := (P.accepts_iff_exists_vecMul _).mp ha
    let p := (Multiset.replicate n P.target + q).map (ι K _)
    let g := (T.comp (LinearMap.mulRight K p.prod)).comp (ι K (ApprovalRow P))
    rw [Multiset.replicate_succ, Multiset.cons_add, Multiset.map_cons, Multiset.prod_cons]
    change g P.target ∈ _
    rw [← he, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.vecMul_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [map_smul]
    apply Submodule.smul_mem
    let i := j.val
    have hout : i ∉ good := (Finset.mem_sdiff.mp j.property).2
    have hi : i ∉ s := fun hmem => hout (hsg hmem)
    have hlt : (⨅ l : ↥(insert i s), U l.val) < W := by
      refine lt_of_le_not_ge (le_iInf fun l : s =>
        iInf_le (fun a : ↥(insert i s) => U a.val) ⟨l.val, Finset.mem_insert_of_mem l.property⟩) ?_
      intro hw
      apply hout
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hw.trans (iInf_le (fun a : ↥(insert i s) => U a.val) ⟨i, Finset.mem_insert_self i s⟩)⟩
    have step := ih (insert i s) (P.matrix i r ::ₘ q)
      (by rw [Multiset.card_cons]; omega)
      (by
        intro l hl
        rcases Finset.mem_insert.mp hl with heq | hl
        · subst l
          exact ⟨r, Multiset.mem_cons_self _ _⟩
        obtain ⟨a, ha'⟩ := hq l hl
        exact ⟨a, Multiset.mem_cons.mpr (.inr ha')⟩)
      (by
        rcases hstop with hd | hc
        · exact .inl (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hd))
        · exact .inr fun t ht' => hc t (by rw [Finset.card_insert_of_notMem hi] at ht'; omega))
    rw [Multiset.add_cons, Multiset.map_cons, Multiset.prod_cons] at step
    exact step

/-- The values attainable at the target power are exactly the rows released by the dual
policy. One can stop at either the dimension of the query space or a cardinality above
which every coalition is authorized, whichever comes first. -/
theorem mem_releasedRows_iff (x : E)
    (hdeg : finrank K E ≤ h ∨
      ∀ s : Finset Party, h ≤ s.card → P.accessStructure.dual.authorized s) :
    x ∈ P.accessStructure.dual.releasedRows U ↔
      ∃ T, RespectsApprovals P U h T ∧ T (ι K _ P.target ^ h) = x := by
  constructor
  · unfold AccessStructure.releasedRows
    intro hx
    refine Submodule.iSup_induction _
      (motive := fun y => ∃ T, RespectsApprovals P U h T ∧ T (ι K _ P.target ^ h) = y)
      hx ?_ ?_ ?_
    · exact fun s y hy => coalitionTest P U s.val s.property y hy h
    · exact ⟨0, fun _ _ i _ _ => (U i).zero_mem, rfl⟩
    · rintro a b ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
      exact ⟨S + T, fun m hm i r hr => (U i).add_mem
        (hS m hm i r hr) (hT m hm i r hr), rfl⟩
  · rintro ⟨T, ht, rfl⟩
    have base := descend P U ht h ∅ 0 (by simp) (by simp) (by
      rcases hdeg with hd | hc
      · exact .inl ((Submodule.finrank_le _).trans hd)
      · exact .inr fun t he => hc t (by simpa using he))
    simpa only [add_zero, Multiset.map_replicate, Multiset.prod_replicate] using base

-- If everyone approves everything, every row has a test at the dimension bound.
private example (x : E) :
    ∃ T, RespectsApprovals P (fun _ => ⊤) (finrank K E) T ∧
      T (ι K _ P.target ^ finrank K E) = x := by
  apply (mem_releasedRows_iff P (fun _ => ⊤) x (.inl le_rfl)).mp
  have hall : P.accessStructure.dual.authorized Finset.univ := by
    rw [AccessStructure.dual_authorized_iff, Finset.sdiff_self]
    exact P.not_accepts_empty
  unfold AccessStructure.releasedRows
  apply Submodule.mem_iSup_of_mem
    (⟨Finset.univ, hall⟩ : {s // P.accessStructure.dual.authorized s})
  exact (Submodule.mem_iInf _).mpr fun _ => Submodule.mem_top

end Cslib.Crypto.Protocols.SecretSharing
