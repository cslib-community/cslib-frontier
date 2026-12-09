/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.PositiveCharJacobianAndBMS

/-!
# Tests for `CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.PositiveCharJacobianAndBMS`

Concrete instances exercising exact and bounded BMS faithfulness transfer (including an infinite
index type).
-/

namespace CslibFrontierTests.Foundations.RingTheory.AlgebraicIndependent.Faithful

open MvPolynomial

/-- Test family `![X 0, X 0 ^ 2]`. -/
public noncomputable def pairFam : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![X 0, X 0 ^ 2]

/-- Test algebra homomorphism dropping `X 1`. -/
public noncomputable def dropSecond : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
  aeval ![X 0, 0]

private theorem not_algIndep_of_zero_one_mem {A : Type*} [CommRing A] [Algebra ℚ A]
    {h : Fin 2 → A} (hh : h 1 = h 0 ^ 2) {S : Finset (Fin 2)} (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    ¬ AlgebraicIndependent ℚ (fun b : S => h b.val) := by
  intro hind
  let Q : MvPolynomial S ℚ := X ⟨0, h0⟩ ^ 2 - X ⟨1, h1⟩
  have hQ0 : aeval (fun b : S => h b.val) Q = 0 := by simp [Q, hh]
  have hQeq := algebraicIndependent_iff.mp hind Q hQ0
  have heval := congrArg (aeval (fun b : S => if b.val = 0 then (1 : ℚ) else 0)) hQeq
  simp [Q] at heval

/-- Concrete BMS faithfulness check on `![X 0, X 0 ^ 2]` under `aeval ![X 0, 0]`. -/
public theorem bms_pair_faithful_check :
    dropSecond (aeval pairFam (X 0 + C 1 : MvPolynomial (Fin 2) ℚ)) = 0 ↔
      aeval pairFam (X 0 + C 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
  refine aeval_map_eq_zero_iff_of_max_algebraicIndependent pairFam dropSecond {0} ?_ ?_ _
  · intro S hS
    by_contra hgt
    have h1 : ({0} : Finset (Fin 2)).card = 1 := rfl
    have h2 : S.card ≤ 2 := (Finset.card_le_univ S).trans (by simp)
    have hcard : S.card = 2 := by omega
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hcard)
    exact not_algIndep_of_zero_one_mem (h := pairFam) (by simp [pairFam])
      (hS_univ ▸ Finset.mem_univ 0) (hS_univ ▸ Finset.mem_univ 1) hS
  · rw [algebraicIndependent_iff]
    intro Q hQ
    let f : ({0} : Finset (Fin 2)) → Fin 1 := fun _ => 0
    have hinj : Function.Injective f := fun a b _ => Subtype.ext (by
      have ha := Finset.mem_singleton.mp a.property
      have hb := Finset.mem_singleton.mp b.property
      omega)
    have hfn : (fun b : ({0} : Finset (Fin 2)) => dropSecond (pairFam b.val)) =
        (fun b => X (f b)) := by
      funext b
      have hb := Finset.mem_singleton.mp b.property
      simp [f, hb, pairFam, dropSecond]
    have hren : ∀ P : MvPolynomial ({0} : Finset (Fin 2)) ℚ,
        aeval (fun b => (X (f b) : MvPolynomial (Fin 1) ℚ)) P = rename f P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [hfn, hren Q] at hQ
    exact rename_injective f hinj (hQ.trans (map_zero _).symm)

/-- Bounded BMS faithfulness check on an infinite index type `ℕ` (`n ↦ X 0 ^ (n + 1)` with
`R_max = 1`), exercising `aeval_map_ne_zero_of_bounded_algebraicIndependent` without
`[Finite ι]`. -/
public theorem bms_nat_bounded_check :
    dropSecond (aeval (fun n : ℕ => (X 0 : MvPolynomial (Fin 2) ℚ) ^ (n + 1))
      (X 0 + C 1 : MvPolynomial ℕ ℚ)) ≠ 0 := by
  let g : ℕ → MvPolynomial (Fin 2) ℚ := fun n => X 0 ^ (n + 1)
  have hbound : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (x : A) (S : Finset ℕ),
      AlgebraicIndependent ℚ (fun b : S => x ^ (b.val + 1)) → S.card ≤ 1 := by
    intro A _ _ x S hS
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    let Q : MvPolynomial S ℚ := X ⟨a, ha⟩ ^ (b + 1) - X ⟨b, hb⟩ ^ (a + 1)
    have hQ0 : aeval (fun c : S => x ^ (c.val + 1)) Q = 0 := by
      simp only [Q, map_sub, map_pow, aeval_X, ← pow_mul, mul_comm (a + 1) (b + 1), sub_self]
    have hQeq := algebraicIndependent_iff.mp hS Q hQ0
    have heval := congrArg (aeval (fun c : S => if c.val = a then (1 : ℚ) else 0)) hQeq
    simp [Q, hab.symm] at heval
  have hne : aeval g (X 0 + C 1 : MvPolynomial ℕ ℚ) ≠ 0 := by
    intro h0
    have heval := congrArg (aeval (fun _ : Fin 2 => (0 : ℚ))) h0
    simp [g] at heval
  refine aeval_map_ne_zero_of_bounded_algebraicIndependent g dropSecond 1 (fun S _ hS => ?_)
    (fun S hS => ?_) hne
  · have hle : S.card ≤ 1 := hbound _ (X 0) S hS
    rw [algebraicIndependent_iff]
    intro Q hQ
    have hcard01 : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcard01 with h0 | h1
    · have hEmpty : IsEmpty S := Finset.card_eq_zero.mp h0 ▸ inferInstance
      have hconst : Q = C (Q.coeff 0) := by
        ext m
        have hm : m = 0 := Finsupp.ext fun i => hEmpty.elim i
        subst hm
        simp
      rw [hconst] at hQ
      have hc : Q.coeff 0 = 0 := by
        have hev := congrArg (aeval (fun _ : Fin 1 => (0 : ℚ))) hQ
        simpa using hev
      rw [hconst, hc, map_zero]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hfn : (fun b : ({a} : Finset ℕ) => dropSecond (g b.val)) =
          fun _ => (X 0 : MvPolynomial (Fin 1) ℚ) ^ (a + 1) := by
        funext b
        have hb := Finset.mem_singleton.mp b.property
        simp [hb, g, dropSecond]
      rw [hfn] at hQ
      have hQ' : aeval (fun _ : ({a} : Finset ℕ) => (X 0 : MvPolynomial (Fin 2) ℚ) ^ (a + 1)) Q =
          0 := by
        have hcomp := congrArg (aeval (fun _ : Fin 1 => (X 0 : MvPolynomial (Fin 2) ℚ))) hQ
        have hmap : aeval (fun _ : Fin 1 => (X 0 : MvPolynomial (Fin 2) ℚ))
            (aeval (fun _ : ({a} : Finset ℕ) => (X 0 : MvPolynomial (Fin 1) ℚ) ^ (a + 1)) Q) =
            aeval (fun _ : ({a} : Finset ℕ) => (X 0 : MvPolynomial (Fin 2) ℚ) ^ (a + 1)) Q := by
          rw [comp_aeval_apply]
          congr 2
          funext _
          simp
        simpa [hmap] using hcomp
      have hfn2 : (fun b : ({a} : Finset ℕ) => g b.val) =
          fun _ => (X 0 : MvPolynomial (Fin 2) ℚ) ^ (a + 1) := by
        funext b
        have hb := Finset.mem_singleton.mp b.property
        simp [hb, g]
      rw [← hfn2] at hQ'
      exact algebraicIndependent_iff.mp hS Q hQ'
  · have hfn : (fun b : S => dropSecond (g b.val)) =
        fun b : S => (X 0 : MvPolynomial (Fin 1) ℚ) ^ (b.val + 1) := by
      funext b
      simp [g, dropSecond]
    rw [hfn] at hS
    exact hbound _ (X 0) S hS

end CslibFrontierTests.Foundations.RingTheory.AlgebraicIndependent.Faithful
