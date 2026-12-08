/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.SymmetricAbsorption
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! # Tests for `CslibFrontier.Logics.Polymorphism.SymmetricAbsorption` -/

public section

namespace CslibFrontierTests.Logics.Polymorphism.SymmetricAbsorption

open Cslib.Logic.Polymorphism

/-- Concrete 2-element join-semilattice `SymAlg Bool` (`op r hr x = true` iff `true` occurs). -/
def boolJoinAlg : SymAlg Bool where
  op r _ x := decide (∃ i : Fin r, x i = true)
  op_perm _ x σ := by
    simp only [Function.comp_apply, decide_eq_decide]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
  op_idem hr a := by
    cases a
    · simp
    · simp [show Nonempty (Fin _) from ⟨⟨0, hr⟩⟩]

/-- In `boolJoinAlg`, `{true}` absorbs `Bool` via `SymTerm.op2 (.var 0) (.var 1)`. -/
example :
    IsAbsorbingBy boolJoinAlg (SymTerm.op2 (.var 0) (.var 1) : SymTerm 2) {true} ∧
      ¬ IsBinAbsFree boolJoinAlg := by
  have habs : IsAbsorbingBy boolJoinAlg (SymTerm.op2 (.var 0) (.var 1) : SymTerm 2) {true} := by
    refine ⟨fun hr x hx => decide_eq_true ⟨⟨0, hr⟩, hx _⟩,
      isSubalg_univ _, Set.subset_univ _, fun x j _ hx => ?_⟩
    rw [SymTerm.eval_op2, SymTerm.eval_var, SymTerm.eval_var]
    change decide (∃ i : Fin 2, (![x 0, x 1] : Fin 2 → Bool) i = true) = true
    fin_cases j
    · exact decide_eq_true ⟨1, hx 1 (by decide)⟩
    · exact decide_eq_true ⟨0, hx 0 (by decide)⟩
  exact ⟨habs, fun hfree =>
    hfree {true} ⟨true, rfl⟩ (fun hU => by
      have : false ∈ ({true} : Set Bool) := by rw [hU]; trivial
      cases this) ⟨_, habs⟩⟩

/-- Concrete nontrivial 3-element rock-paper-scissors set-function `SymAlg (Fin 3)`:
constant on singletons, cyclic tournament winner (`0 < 1 < 2 < 0`) on 2-element supports, and `0`
on `{0, 1, 2}`. -/
def rpsSetOp (h0 h1 h2 : Bool) : Fin 3 :=
  match h0, h1, h2 with
  | true, false, false => 0
  | false, true, false => 1
  | false, false, true => 2
  | true, true, false => 1
  | false, true, true => 2
  | true, false, true => 0
  | _, _, _ => 0

/-- Concrete nontrivial 3-element rock-paper-scissors `SymAlg (Fin 3)` induced by `rpsSetOp`. -/
def rpsAlg : SymAlg (Fin 3) where
  op r _ x :=
    rpsSetOp (decide (∃ i : Fin r, x i = 0))
      (decide (∃ i : Fin r, x i = 1)) (decide (∃ i : Fin r, x i = 2))
  op_perm _ x σ := by
    have hmem : ∀ v : Fin 3, decide (∃ i, x (σ i) = v) = decide (∃ i, x i = v) := fun v =>
      decide_eq_decide.mpr ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
    simp only [Function.comp_apply, hmem]
  op_idem hr a := by
    have : Nonempty (Fin _) := ⟨⟨0, hr⟩⟩
    fin_cases a <;> simp [rpsSetOp]

/-- Every 2-element cyclic edge `{a, a + 1}` in `rpsAlg` is a join-semilattice subalgebra with
absorbing top `a + 1`, so `rpsAlg` has no proper nonempty absorbing subalgebra of any arity and in
particular satisfies `IsAbsFree23 rpsAlg` and `IsBinAbsFree rpsAlg`. -/
theorem rpsAlg_isAbsFree23 : IsAbsFree23 rpsAlg := by
  have htop : ∀ (a : Fin 3) {r : ℕ} (hr : 0 < r) (y : Fin r → Fin 3),
      (∀ i, y i = a ∨ y i = a + 1) → (∃ i, y i = a + 1) → rpsAlg.op r hr y = a + 1 := by
    intro a r hr y hsub ⟨i₀, hi₀⟩
    have hno : ¬ ∃ i, y i = a + 2 := fun ⟨i, hi⟩ => by
      rcases hsub i with h | h <;> fin_cases a <;> simp_all
    have hyes : ∃ i, y i = a + 1 := ⟨i₀, hi₀⟩
    fin_cases a
    · change rpsSetOp _ (decide (∃ i, y i = 1)) (decide (∃ i, y i = 2)) = 1
      rw [decide_eq_true (p := ∃ i, y i = 1) hyes, decide_eq_false (p := ∃ i, y i = 2) hno]
      cases decide (∃ i, y i = 0) <;> rfl
    · change rpsSetOp (decide (∃ i, y i = 0)) _ (decide (∃ i, y i = 2)) = 2
      rw [decide_eq_true (p := ∃ i, y i = 2) hyes, decide_eq_false (p := ∃ i, y i = 0) hno]
      cases decide (∃ i, y i = 1) <;> rfl
    · change rpsSetOp (decide (∃ i, y i = 0)) (decide (∃ i, y i = 1)) _ = 0
      rw [decide_eq_true (p := ∃ i, y i = 0) hyes, decide_eq_false (p := ∃ i, y i = 1) hno]
      cases decide (∃ i, y i = 2) <;> rfl
  have hpair : ∀ a : Fin 3, IsSubalg rpsAlg ({a, a + 1} : Set (Fin 3)) := fun a {_} hr y hy => by
    by_cases hex : ∃ i, y i = a + 1
    · exact Or.inr (htop a hr y hy hex)
    · have hall : ∀ i, y i = a := fun i => (hy i).resolve_right fun h => hex ⟨i, h⟩
      rw [show y = fun _ => a from funext hall, rpsAlg.op_idem hr]
      exact Or.inl rfl
  have heval : ∀ (a : Fin 3) {k : ℕ} (t : SymTerm k),
      ∃ j : Fin k, t.eval rpsAlg (fun i => if i = j then a + 1 else a) = a + 1 := by
    intro a k t
    induction t with
    | var j => exact ⟨j, by simp⟩
    | op r hr ts ih =>
      obtain ⟨j, hj⟩ := ih ⟨0, hr⟩
      refine ⟨j, htop a hr _ (fun l => IsSubalg.eval_mem (hpair a) (ts l) fun i => ?_)
        ⟨⟨0, hr⟩, hj⟩⟩
      split_ifs <;> simp
  intro k _ S ⟨a₀, ha₀⟩ hneU ⟨t, ht⟩
  have ⟨a, haS, ha1⟩ : ∃ a : Fin 3, a ∈ S ∧ a + 1 ∉ S := by
    by_contra h; push Not at h
    have ha1 := h a₀ ha₀
    have ha2 := h (a₀ + 1) ha1
    exact hneU <| Set.eq_univ_of_forall fun x => by fin_cases a₀ <;> fin_cases x <;> assumption
  obtain ⟨j, hj⟩ := heval a t
  exact ha1 (hj ▸ ht.2.2.2 _ j (fun _ => trivial) fun i hi => by simp [hi, haS])

/-- Concrete nontrivial instantiation of `IsAbsFree23.prod` and `IsAbsFree23.pi` on `rpsAlg`. -/
example :
    IsBinAbsFree rpsAlg ∧ IsAbsFree23 (rpsAlg.prod rpsAlg) ∧
      IsAbsFree23 (SymAlg.pi fun _ : Fin 2 => rpsAlg) :=
  ⟨rpsAlg_isAbsFree23.isBinAbsFree, rpsAlg_isAbsFree23.prod rpsAlg_isAbsFree23,
    IsAbsFree23.pi fun _ => rpsAlg_isAbsFree23⟩

/-- Concrete nontrivial application of `left_center_ternary_absorbing_of_no_binabs`: for
`R = {(a, b) ∈ Bool × Fin 3 | a = true ∨ b = 0} ≤ boolJoinAlg × rpsAlg`, the proper nonempty left
center `{true}` is forced to be `3`-ary absorbing in `boolJoinAlg`. -/
example : IsAbsorbing boolJoinAlg 3 ({true} : Set Bool) := by
  let R : Set (Bool × Fin 3) := {p | p.1 = true ∨ p.2 = 0}
  have hR : IsSubalg (boolJoinAlg.prod rpsAlg) R := fun hr x hx => by
    by_cases ht : ∃ i, (x i).1 = true
    · exact Or.inl (decide_eq_true ht)
    · have hall0 : ∀ i, (x i).2 = 0 := fun i => (hx i).resolve_left fun h => ht ⟨i, h⟩
      refine Or.inr ?_
      change rpsAlg.op _ hr (Prod.snd ∘ x) = 0
      rw [show (Prod.snd ∘ x) = fun _ => (0 : Fin 3) from funext hall0, rpsAlg.op_idem hr]
  have hC : {a : Bool | ∀ b : Fin 3, (a, b) ∈ R} = {true} := by
    ext a; cases a
    · refine ⟨fun h => ?_, fun h => Bool.noConfusion h⟩
      rcases h 1 with h1 | h1
      · exact Bool.noConfusion h1
      · exact absurd h1 (by decide)
    · simp [R]
  rw [← hC]
  refine left_center_ternary_absorbing_of_no_binabs rpsAlg_isAbsFree23.isBinAbsFree hR
    (fun a => ⟨0, Or.inr rfl⟩) ⟨true, fun _ => Or.inl rfl⟩ ?_
  rw [hC]; intro hU
  have : false ∈ ({true} : Set Bool) := by rw [hU]; trivial
  cases this

/-- Concrete nontrivial application of `subdirect_linked_eq_univ` and `linkedCongL`: the subalgebra
of `rpsAlg × rpsAlg` generated by the off-diagonal relation `{(a, b) | a ≠ b}` is subdirect and
linked (hence has top left linkedness congruence) and therefore equals `Set.univ`, forcing every
diagonal pair `(a, a)` into `Subgen (rpsAlg.prod rpsAlg) {p | p.1 ≠ p.2}`. -/
example :
    let R : Set (Fin 3 × Fin 3) := {p | Subgen (rpsAlg.prod rpsAlg) {q | q.1 ≠ q.2} p}
    ∃ (hR : IsSubalg (rpsAlg.prod rpsAlg) R) (hSub : IsSubdirect R),
      linkedCongL hR hSub = SymCong.top rpsAlg ∧ R = Set.univ ∧
        ∀ a : Fin 3, Subgen (rpsAlg.prod rpsAlg) {q | q.1 ≠ q.2} (a, a) := by
  intro R
  have hmem : ∀ {a b : Fin 3}, a ≠ b → (a, b) ∈ R := fun h => Subgen.mem h
  have hR : IsSubalg (rpsAlg.prod rpsAlg) R := isSubalg_subgen _ _
  have hSub : IsSubdirect R :=
    ⟨fun a => ⟨a + 1, hmem (by fin_cases a <;> decide)⟩,
     fun b => ⟨b + 1, hmem (by fin_cases b <;> decide)⟩⟩
  have hLink : IsLinked R := ⟨1, Nat.one_pos, Set.eq_univ_of_forall fun ⟨a₁, a₂⟩ => by
    simp only [relPow, SetRel.id_comp]
    obtain ⟨b, hb1, hb2⟩ : ∃ b : Fin 3, a₁ ≠ b ∧ a₂ ≠ b := by
      fin_cases a₁ <;> fin_cases a₂ <;> decide
    exact ⟨b, hmem hb1, hmem hb2⟩⟩
  have hU := subdirect_linked_eq_univ rpsAlg_isAbsFree23 rpsAlg_isAbsFree23 hR hSub hLink
  exact ⟨hR, hSub, (linkedCongL_top_iff_isLinked hR hSub).mpr hLink, hU,
    fun a => show (a, a) ∈ R by rw [hU]; trivial⟩

end CslibFrontierTests.Logics.Polymorphism.SymmetricAbsorption
