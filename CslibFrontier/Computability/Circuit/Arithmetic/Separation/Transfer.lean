/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Foundations.RingTheory.Specialization
import CslibFrontier.Computability.Circuit.Arithmetic.Specialization

/-!
# Constants in an algebraically closed field of the same characteristic

* `Separation.lem_transfer` (Lemma M.1, p. 60): a polynomial with integer coefficients that is
  computed within `S` nodes over a field of characteristic `p` is computed within `S` nodes over
  every algebraically closed field `KK` of characteristic `p`.
* `Separation.lem_transfer_approx` (Lemma N.2, p. 62): an approximation within `s` nodes
  gives a circuit with constants in `KK[ε, ε⁻¹]` whose output is `q + ε KK[ε][x]`.

Appendix Q of *VP ≠ VNP over every field* [AnthropicVPVNP2026] identifies these results with
`Paper.lem_transfer` and `Paper.lem_transfer_approx` in Table 3. Section Q.3 explains that the Lean
formalization allows any algebraically closed target field of the same characteristic. The paper
takes the algebraic closure of the prime field as its target.

The exact transfer uses `Circuit.exists_specialization_of_rename_polynomial_eq` with the input
renaming of the given circuit. The approximate transfer pushes the circuit into a common ring of
the two fields (`Cslib.exists_common_ring`), cuts its constants off to Laurent polynomials
(`Arithmetic.ApproximatedWithin.exists_laurentPolynomial`), and lifts their coefficients into a
subring that has a homomorphism to `KK` (`Cslib.exists_specialisation`).

## Main results

* `Separation.lem_transfer`, `Separation.lem_transfer_approx`.
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation

open MvPolynomial

variable {F : Type*} {KK : Type} [Field F] [Field KK] [IsAlgClosed KK] {X : Type*}

/-- **Exact transfer** [AnthropicVPVNP2026, Lemma M.1, p. 60 and Section Q.3]: a circuit for an
integer-coefficient polynomial transfers to any algebraically closed field `KK` of the same
characteristic with the same bound on its number of nodes, counting both inputs and gates. -/
theorem lem_transfer (p : ℕ) [CharP F p] [CharP KK p] (q : MvPolynomial X ℤ) {S : ℕ}
    (h : ComputedWithin (map (Int.castRingHom F) q) S) :
    ComputedWithin (map (Int.castRingHom KK) q) S := by
  obtain ⟨n, x, c, hs, hc⟩ := h
  obtain ⟨φ, hφ⟩ := c.exists_specialization_of_rename_polynomial_eq KK p x 0 q hc
  exact ⟨n, x, c.mapOp (ArithOp.map φ), hs, hφ⟩

/-- **Approximate transfer** [AnthropicVPVNP2026, Lemma N.2, p. 62 and Section Q.3]: a circuit
approximating an integer-coefficient polynomial transfers to `KK[ε, ε⁻¹]` with the same node bound.
Its output has the prescribed constant coefficient in `ε` and no negative powers of `ε`. Here
`KK` is any algebraically closed field of the same characteristic. -/
theorem lem_transfer_approx (p : ℕ) [CharP F p] [CharP KK p] (q : MvPolynomial X ℤ) {s : ℕ}
    (h : ApproximatedWithin (map (Int.castRingHom F) q) s) :
    ∃ P : MvPolynomial X (LaurentPolynomial KK), ComputedWithin P s ∧
      ∀ d : X →₀ ℕ, (∀ i : ℤ, i < 0 → (P.coeff d).coeff i = 0) ∧
        (P.coeff d).coeff 0 = (map (Int.castRingHom KK) q).coeff d := by
  suffices main : ∃ P : MvPolynomial X (LaurentPolynomial KK), ComputedWithin P s ∧
      ∀ (d : X →₀ ℕ) (i : ℤ), i ≤ 0 →
        (P.coeff d).coeff i = if i = 0 then (map (Int.castRingHom KK) q).coeff d else 0 by
    obtain ⟨P, hP, hc⟩ := main
    exact ⟨P, hP, fun d => ⟨fun i hi => by rw [hc d i hi.le, ite_eq_right hi.ne],
      by rw [hc d 0 le_rfl, ite_eq_left rfl]⟩⟩
  obtain ⟨T, _, _, ⟨f⟩, ⟨g⟩⟩ := exists_common_ring F KK p
  obtain ⟨P₀, hP₀, hc₀⟩ := h.exists_laurentPolynomial
  obtain ⟨C, hC⟩ := (hP₀.map (AddMonoidAlgebra.mapRingHom ℤ f)).exists_finset_lift
  classical
  obtain ⟨A, hA, ⟨ψ⟩⟩ := exists_specialisation g (C.biUnion fun c => c.coeff.support.image c.coeff)
  obtain ⟨L, hL, hm⟩ := hC (AddMonoidAlgebra.mapRingHom ℤ A.subtype) fun c hc => by
    rw [AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.range_map]
    refine fun i => ⟨⟨c.coeff i, ?_⟩, rfl⟩
    by_cases hi : c.coeff i = 0
    · rw [hi]
      exact A.zero_mem
    · exact hA (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image.2
        ⟨i, Finsupp.mem_support_iff.2 hi, rfl⟩⟩))
  refine ⟨map (AddMonoidAlgebra.mapRingHom ℤ ψ) L, hL.map _, fun d i hi => ?_⟩
  have hP₀c : (P₀.coeff d).coeff i = if i = 0 then (map (Int.castRingHom F) q).coeff d else 0 := by
    have := hc₀ d i hi
    rwa [coeff_map, RingTheory.LaurentSeries.coeff_ofLaurentPolynomial] at this
  have e1 : (L.coeff d).coeff i = if i = 0 then ((q.coeff d : ℤ) : A) else 0 := by
    apply A.subtype_injective
    have := congrArg (fun P => (P.coeff d).coeff i) hm
    simp only [coeff_map] at this
    rw [← AddMonoidAlgebra.coeff_mapRingHom, this, AddMonoidAlgebra.coeff_mapRingHom, hP₀c,
      coeff_map]
    split_ifs <;> simp
  rw [coeff_map, AddMonoidAlgebra.coeff_mapRingHom, e1, coeff_map]
  split_ifs <;> simp

end Cslib.Circuits.Arithmetic.Separation
