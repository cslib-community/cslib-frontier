/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/
module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Logics.Polymorphism.SymmetricAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! # Tests for `CslibFrontier.Logics.Polymorphism.SymmetricAlgebra` -/

public section

namespace CslibFrontierTests.Logics.Polymorphism.SymmetricAlgebra

open Cslib.Logic.Polymorphism

/-- Bounded join-semilattice `SymAlg` on `Fin (k + 1)`: `op r hr x` is the maximum of `x`. -/
def finSupSymAlg (k : ℕ) : SymAlg (Fin (k + 1)) where
  op r hr x :=
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    Finset.univ.sup' Finset.univ_nonempty x
  op_perm _ x σ := by
    apply le_antisymm <;> refine Finset.sup'_le _ _ fun i _ => ?_
    · exact Finset.le_sup' x (Finset.mem_univ (σ i))
    · exact (show x i = (x ∘ σ) (σ.symm i) by simp).trans_le
        (Finset.le_sup' (x ∘ σ) (Finset.mem_univ (σ.symm i)))
  op_idem hr a := by
    have : Nonempty (Fin _) := ⟨⟨0, hr⟩⟩
    exact Finset.sup'_const Finset.univ_nonempty a

/-- Term substitution and evaluation on the three-element join-semilattice `finSupSymAlg 2`. -/
example :
    let A := finSupSymAlg 2
    let t : SymTerm 2 := SymTerm.op2 (.var 0) (.var 1)
    t.eval A ![0, 2] = 2 ∧ (t.subst ![.var 1, .var 1]).eval A ![2, 1] = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [SymTerm.eval_op2, SymTerm.eval_var, SymAlg.op2, finSupSymAlg]
    decide
  · rw [SymTerm.eval_subst]
    simp only [SymTerm.eval_op2, SymTerm.eval_var, SymAlg.op2, finSupSymAlg]
    decide

/-- On `finSupSymAlg 2`, identifying `{0, 1}` while separating `2` is a maximal congruence, so
its quotient is simple. -/
example :
    let A := finSupSymAlg 2
    let θ : SymCong A :=
      { r := fun x y => (x = 2 ↔ y = 2)
        refl := fun _ => Iff.rfl
        symm := fun h => h.symm
        trans := fun h₁ h₂ => h₁.trans h₂
        op_rel := fun {n} hn x y hxy => by
          have htop : ∀ z : Fin n → Fin 3, A.op n hn z = 2 ↔ ∃ i, z i = 2 := fun z => by
            constructor
            · intro hz
              by_contra hall
              push Not at hall
              have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
              have hle : A.op n hn z ≤ 1 :=
                Finset.sup'_le Finset.univ_nonempty z fun i _ =>
                  Fin.le_def.mpr (by have := hall i; omega)
              exact absurd hle (by rw [hz]; decide)
            · rintro ⟨i, hi⟩
              exact le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt (A.op n hn z).isLt))
                (hi ▸ Finset.le_sup' z (Finset.mem_univ i))
          rw [htop x, htop y]
          exact ⟨fun ⟨i, hi⟩ => ⟨i, (hxy i).mp hi⟩, fun ⟨i, hi⟩ => ⟨i, (hxy i).mpr hi⟩⟩ }
    SymCong.IsSimple θ.quotAlg := by
  intro A θ
  rw [SymCong.isSimple_quotAlg_iff_isMaxCong]
  refine ⟨fun htop => ?_, fun η hle => ?_⟩
  · have h02 : θ.r 0 2 := by rw [htop]; trivial
    exact absurd (h02.mpr rfl) (by decide)
  · by_cases h02 : η.r 0 2
    · right
      ext x y
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have h01 : η.r 0 1 := hle 0 1 (by decide)
      have h12 : η.r 1 2 := η.trans (η.symm h01) h02
      fin_cases x <;> fin_cases y
      · exact η.refl 0
      · exact h01
      · exact h02
      · exact η.symm h01
      · exact η.refl 1
      · exact h12
      · exact η.symm h02
      · exact η.symm h12
      · exact η.refl 2
    · left
      ext x y
      refine ⟨fun hxy => ?_, hle x y⟩
      have h01 : η.r 0 1 := hle 0 1 (by decide)
      fin_cases x <;> fin_cases y <;>
        first
        | decide
        | exact (h02 hxy).elim
        | exact (h02 (η.symm hxy)).elim
        | exact (h02 (η.trans h01 hxy)).elim
        | exact (h02 (η.trans h01 (η.symm hxy))).elim

/-- On `finSupSymAlg 2`, the irreflexive-at-`1` relation `R = {(a, b) | 3 ≤ a.val + b.val}` is a
subalgebra of `A × A` with positive out-degree on `S = {1, 2}` (mapping `1 ↦ 2` and `2 ↦ 1`), and
`exists_diag_of_outdeg_pos` extracts the unique diagonal witness `a = 2`. -/
example :
    let S : Set (Fin 3) := {x | 1 ≤ x}
    let R : Set (Fin 3 × Fin 3) := {p | 3 ≤ p.1.val + p.2.val}
    (∃ a ∈ S, (a, a) ∈ R) ∧ ∀ a ∈ S, (a, a) ∈ R → a = 2 := by
  intro S R
  let A := finSupSymAlg 2
  have hS : IsSubalg A S := fun hr x hx =>
    le_trans (hx ⟨0, hr⟩) (Finset.le_sup' x (Finset.mem_univ _))
  have hR : IsSubalg (A.prod A) R := fun {r} hr x hx => by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have h0 : 3 ≤ (x ⟨0, hr⟩).1.val + (x ⟨0, hr⟩).2.val := hx ⟨0, hr⟩
    have h1 : (x ⟨0, hr⟩).1.val ≤ ((A.prod A).op r hr x).1.val :=
      Fin.le_def.mp (show (Prod.fst ∘ x) ⟨0, hr⟩ ≤ A.op r hr (Prod.fst ∘ x) from
        Finset.le_sup' (Prod.fst ∘ x) (Finset.mem_univ ⟨0, hr⟩))
    have h2 : (x ⟨0, hr⟩).2.val ≤ ((A.prod A).op r hr x).2.val :=
      Fin.le_def.mp (show (Prod.snd ∘ x) ⟨0, hr⟩ ≤ A.op r hr (Prod.snd ∘ x) from
        Finset.le_sup' (Prod.snd ∘ x) (Finset.mem_univ ⟨0, hr⟩))
    exact h0.trans (Nat.add_le_add h1 h2)
  refine ⟨exists_diag_of_outdeg_pos hS hR ⟨1, by decide⟩ fun a ha => ?_, fun a _ haR => ?_⟩
  · fin_cases a
    · exact absurd ha (by decide)
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  · fin_cases a <;> first | rfl | exact absurd haR (by decide)

/-- No `Bool.xor` quasigroup structure is compatible with any `SymAlg` on `Bool`. -/
example (A : SymAlg Bool) :
    ¬ ∃ f : SymHom (A.prod A) A, f.toFun = fun p => xor p.1 p.2 := by
  rintro ⟨f, hf⟩
  have hsub : Subsingleton Bool := subsingleton_of_quasigroup f
    (fun a => by rw [hf]; cases a <;> exact ⟨by decide, by decide⟩)
    (fun b => by rw [hf]; cases b <;> exact ⟨by decide, by decide⟩)
  exact absurd (@Subsingleton.elim Bool hsub false true) (by decide)

end CslibFrontierTests.Logics.Polymorphism.SymmetricAlgebra
