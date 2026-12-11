/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryHybrid

/-!
# Tests for closed programs whose gates differ until a point

Two families of one-wire programs indexed by `n : Bool`: a query, a measurement, and the returned
bit. Side A queries the gate `queryGate n`, a bit flip for `n = true` and the identity for
`n = false`; side B queries the identity for every `n`. The energy bound holds with `c = 2`, checked
by hand: only `n = true` contributes, and `‖(X - I) φ‖ ≤ ‖X φ‖ + ‖φ‖ = 2 ‖φ‖`. The derivation of
`GatesDifferUntil` has one query, one measurement and a `done`, and gives
`∑ n, (Pr[A n] - Pr[B n])² ≤ (1 · 2)²`  from every initial state.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.UCQuantumQueryHybrid

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum Matrix
open scoped Kronecker ENNReal

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- The one wire of the programs. -/
abbrev wire : Fin 1 ↪ Fin 1 := Function.Embedding.refl _

/-- The query gate of side A: a bit flip for `n = true`, the identity for `n = false`. -/
noncomputable def queryGate (n : Bool) : Gate 1 := if n then Gate.not else 1

/-- A unitary on the register preserves norms next to the reference. -/
theorem norm_unitary_kronecker_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ (ι × Ref)) :
    ‖((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ = ‖φ‖ := by
  let W : unitaryGroup (ι × Ref) ℂ :=
    ⟨(U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ), kronecker_mem_unitary U.property (one_mem _)⟩
  have h : ((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ = unitaryEquiv W φ := by
    ext i
    simp [W, Matrix.toLpLin_apply]
  rw [h, LinearIsometryEquiv.norm_map]

/-- **The energy bound of the query gates**, with `c = 2`. -/
theorem energy {m : ℕ} (e : Fin 1 ↪ Fin m) (φ : EuclideanSpace ℂ ((Fin m → Bool) × Ref)) :
    ∑ n, ‖(((place e (queryGate n) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
      (place e 1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ ^ 2 ≤ 2 ^ 2 * ‖φ‖ ^ 2 := by
  rw [Fintype.sum_bool]
  have hfalse : ‖(((place e (queryGate false) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
      (place e 1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ = 0 := by
    simp [queryGate]
  have htrue : ‖(((place e (queryGate true) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
      (place e 1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)).toEuclideanLin φ‖ ≤ 2 * ‖φ‖ := by
    have hk : ((place e (queryGate true) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
        (place e 1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) ⊗ₖ (1 : Matrix Ref Ref ℂ) =
        (place e (queryGate true) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ
          (1 : Matrix Ref Ref ℂ) -
        (place e 1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ) := by
      ext i j
      simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, sub_mul]
    rw [hk, map_sub, LinearMap.sub_apply]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_unitary_kronecker_one, norm_unitary_kronecker_one]
    ring
  rw [hfalse, zero_pow two_ne_zero, add_zero]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htrue 2

/-- Side A: the query `queryGate n`, a measurement of the wire, and the measured bit. -/
noncomputable def progA (n : Bool) : ProbOracleComp (ClosedPorts (Fin 1)) Bool := do
  let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 1))
    (.inl ⟨1, wire, .unitary (queryGate n)⟩)
  let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)
  return x 0

/-- Side B: the same program with the identity as its query, for every `n`. -/
noncomputable def progB (_n : Bool) : ProbOracleComp (ClosedPorts (Fin 1)) Bool := do
  let _ ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .unitary 1⟩)
  let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)
  return x 0

/-- What both sides do after the query: measure the wire and return the bit. -/
noncomputable def measureBit : ProbOracleComp (ClosedPorts (Fin 1)) Bool := do
  let x ← ProbOracleComp.query (spec := ClosedPorts (Fin 1)) (.inl ⟨1, wire, .measure⟩)
  return x 0

/-- **The derivation**: one query, then one measurement on both sides, then `done`. -/
theorem gatesDifferUntil : GatesDifferUntil Ref 2 1 progA progB :=
  GatesDifferUntil.query (q := 0) wire queryGate 1 (fun _ _ => measureBit) (fun _ _ => measureBit)
    (energy _)
    (GatesDifferUntil.measure wire (fun _ x => pure (x 0)) (fun _ x => pure (x 0)) fun _ =>
      GatesDifferUntil.done fun _ => rfl)

/-- **The bound it gives**: the squared gaps of `Pr[output = true]` add up to at most `4`. -/
theorem sum_sq_le (s : DeviceState (Wires.card (Fin 1)) Ref Unit) :
    ∑ n, ((((ProbOracleComp.runWith (closedHandler (Fin 1)) (progA n) s).map
        Prod.fst).toOuterMeasure {true}).toReal -
      (((ProbOracleComp.runWith (closedHandler (Fin 1)) (progB n) s).map
        Prod.fst).toOuterMeasure {true}).toReal) ^ 2 ≤ 4 :=
  (gatesDifferUntil.sum_sq_le {true} s).trans (by norm_num)

/-- On the zero basis input the changed gate is detected with certainty at the marked nonce. -/
theorem marked_output :
    ((ProbOracleComp.runWith (closedHandler (Fin 1)) (progA true)
      (basis fun _ => false)).map Prod.fst) = PMF.pure true := by
  let w := wire.trans (Wires.equiv (W := Fin 1)).toEmbedding
  have h : (basis (fun _ : Fin 1 => false)).evolve (place w Gate.not) = basis (fun _ => true) := by
    unfold Gate.not Gate.ofInvolutive
    apply evolve_basis_ofPerm
    · intro i
      rfl
    · intro j hj
      exact (hj ⟨j, rfl⟩).elim
  simp only [progA, queryGate, ite_true, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, closedHandler_unitary,
    PMF.pure_bind, closedHandler_measure]
  erw [h, measure_basis]
  simp

/-- The reference query on the same input leaves the measured bit zero. -/
theorem reference_output :
    ((ProbOracleComp.runWith (closedHandler (Fin 1)) (progB true)
      (basis fun _ => false)).map Prod.fst) = PMF.pure false := by
  have h : (basis (fun _ : Fin 1 => false)).evolve 1 = basis (fun _ => false) := by
    apply DeviceState.ext
    · simp [DeviceState.evolve_density]
    · rfl
  simp only [progB, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, closedHandler_unitary, map_one, PMF.pure_bind,
    closedHandler_measure]
  erw [h, measure_basis]
  simp

end CslibFrontierTests.Crypto.UCQuantumQueryHybrid
