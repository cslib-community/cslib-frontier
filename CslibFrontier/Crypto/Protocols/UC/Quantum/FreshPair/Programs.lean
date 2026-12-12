/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Occupation
public import Mathlib.Algebra.Order.Chebyshev
public import Cslib.Probability.PMF

/-! # Table-local programs and the purified path functional

This file is the program layer of the fresh-pair bound (eq. (4)): it proves the bound for a
family of closed programs `Y : Table → ProbOracleComp (ClosedPorts V) α`, one per table of a
uniform oracle, in the purified picture of
`CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Basic`, without a joint
history type. The machine level, a program run against a closed machine that holds the table, is
`CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.TableOracle`.

The route is a forward induction that carries the purified vector:

* `histMass Y u s` is the path functional of one closed program from the vector `u`, with a
  score `s` on outputs: `∑ h, weight h · s (output h) · ‖(kraus h ⊗ 1) u‖²`. For a unit `u` it is
  the expected score of the runs (`histMass_eq_sum_runWith`).
* `pathMass Y φ s` is the purified path functional of a family:
  `∑ T, histMass (Y T) φ(·, T) (s · T)`. It is defined per table, so it needs no joint history.
  From the purified state `ψ ⊗ |+⟩^X` it is the mean over a uniform table of the expected score
  (`pathMass_allPlus_eq_expect`).
* Its step equations (`pathMass_pure`, `pathMass_sample`, `pathMass_same`, `pathMass_measure`,
  `pathMass_query`, `pathMass_read`) only ever see the purified vector: every step is an operator
  on the space `D × Table` of `Cslib.Quantum.TableRegister`.
* `TableLocal Ref q Y`: the families whose steps are table-free except local queries and classical
  reads of the table, at most `q` of them along every branch.
* A local Kraus element moves the remainder `B_p = R_{p.1} R_{p.2}` of a target pair only through
  the commutator (5) (`Bmat_mul_ctrl_sub`).
* `Eq4Inv`: the induction invariant of eq. (4), from the data `Eq4Setup` (a sparsity model, the
  target pairs, the scores and the split bound). `eq4Inv_of_tableLocal` proves it for every
  table-local family, `pathMass_allPlus_le` is the abstract eq. (4), `p ≤ L_Q β² ‖ψ‖²`, and
  `expect_score_le` is its form for the runs, with the loss `L_Q = freshLoss Q` (`freshLoss_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.placedGate`,
  `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.placedOutcome`: a gate and a measurement outcome,
  placed on the register of a closed program as `closedHandler` applies them.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.histMass`: the path functional of a closed program.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.pathMass`: the purified path functional of a
  table-indexed family.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.Bmat`: the remainder projector of a target pair.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.TableLocal`: table-local families of closed
  programs.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.freshLoss`: the loss `L_Q` of eq. (4).
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.Eq4Setup`,
  `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.Eq4Inv`: the data and the induction invariant of
  eq. (4).
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.SplitBound`: the split bound on the sparse vectors,
  for every register.

## Main results

* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.histMass_eq_sum_runWith`,
  `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.pathMass_allPlus_eq_expect`: the path functionals
  compute the expected score of the runs.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.pathMass_query`,
  `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.pathMass_read`: the step equations of the table
  steps, with the other step equations next to them.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.Bmat_mul_ctrl_sub`: the commutator (5).
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.freshLoss_eq`: the closed form of the loss.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.eq4Inv_of_tableLocal`: the invariant holds for
  every table-local family.
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.pathMass_allPlus_le`: the abstract eq. (4).
* `Cslib.Crypto.Protocols.UC.Quantum.FreshPair.expect_score_le`: eq. (4) for the runs from a pure
  state.

## References

* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019]
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.FreshPair

open Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle Matrix Finset
open scoped ENNReal Kronecker

/-- The register of a closed program on the wires `V`, next to the reference `Ref`. -/
abbrev ClosedDev (V : Type) [Wires V] (Ref : Type) : Type := (Fin (Wires.card V) → Bool) × Ref

/-! ### Operators on the register of a closed program -/

section Placed

variable {V : Type} [Wires V]

/-- The unitary `U` on the wires `w`, placed on the register of a closed program and extended by
the identity on the reference, as `closedHandler` applies it. -/
noncomputable def placedGate (Ref : Type) [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V) (U : Gate k) :
    Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  (place (w.trans (Wires.equiv (W := V)).toEmbedding) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)

/-- The projector of the outcome `x` of a measurement of the wires `w`, placed as
`closedHandler` applies it. -/
noncomputable def placedOutcome (Ref : Type) [DecidableEq Ref] {k : ℕ} (w : Fin k ↪ V)
    (x : Fin k → Bool) : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ :=
  outcomeProjection (fun z => z ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) x ⊗ₖ
    (1 : Matrix Ref Ref ℂ)

theorem conjTranspose_placedGate_mul (Ref : Type) [Fintype Ref] [DecidableEq Ref] {k : ℕ}
    (w : Fin k ↪ V) (U : Gate k) : (placedGate Ref w U)ᴴ * placedGate Ref w U = 1 := by
  rw [placedGate, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.star_eq_conjTranspose,
    Unitary.star_mul_self_of_mem (place (w.trans (Wires.equiv (W := V)).toEmbedding) U).property,
    one_kronecker_one]

end Placed

/-! ### The path functional of one closed program -/

section HistMass

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **The path functional of a closed program** from the vector `u`, with the score `s` on its
outputs: `∑ h, weight h · s (output h) · ‖(K_h ⊗ 1) u‖²`. For `s` the indicator of `b` and a unit
`u`, it is the probability of the output `b` (`histMass_eq_sum_runWith`). -/
noncomputable def histMass (Y : ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) : ℝ :=
  ∑ h : History Y, History.weight Y h * s (History.output Y h) *
    ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin u‖ ^ 2

theorem histMass_pure (a : α) (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    histMass (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α) u s = s a * ‖u‖ ^ 2 := by
  rw [histMass, History.sum_pure, History.output_pure, History.weight_pure, History.kraus_pure,
    one_kronecker_one, one_mul, Matrix.toLpLin_one, LinearMap.id_apply]

theorem histMass_sample (k : ℕ) (cont : Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    histMass (PFunctor.FreeM.liftBind (Sum.inl k) cont : ProbOracleComp (ClosedPorts V) α) u s =
      ∑ i, ((k : ℝ) + 1)⁻¹ * histMass (cont i) u s := by
  rw [histMass, History.sum_sample]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [histMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_sample, History.weight_sample, History.kraus_sample]
  ring

theorem histMass_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Unit → ProbOracleComp (ClosedPorts V) α) (u : EuclideanSpace ℂ (ClosedDev V Ref))
    (s : α → ℝ) :
    histMass (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) u s =
      histMass (cont ()) ((placedGate Ref w U).toEuclideanLin u) s := by
  rw [histMass, History.sum_unitary, histMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_unitary, History.weight_unitary, History.kraus_unitary,
    toEuclideanLin_mul_kronecker_one, placedGate]

theorem histMass_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    histMass (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) cont :
      ProbOracleComp (ClosedPorts V) α) u s =
      ∑ x, histMass (cont x) ((placedOutcome Ref w x).toEuclideanLin u) s := by
  rw [histMass, History.sum_measure]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [histMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [History.output_measure, History.weight_measure, History.kraus_measure,
    toEuclideanLin_mul_kronecker_one, placedOutcome]

theorem histMass_smul (Y : ProbOracleComp (ClosedPorts V) α) (c : ℂ)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) :
    histMass Y (c • u) s = ‖c‖ ^ 2 * histMass Y u s := by
  rw [histMass, histMass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, norm_smul, mul_pow]
  ring

theorem histMass_zero (Y : ProbOracleComp (ClosedPorts V) α) (s : α → ℝ) :
    histMass Y (0 : EuclideanSpace ℂ (ClosedDev V Ref)) s = 0 := by
  simp [histMass]

theorem histMass_nonneg (Y : ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) {s : α → ℝ} (hs : ∀ a, 0 ≤ s a) :
    0 ≤ histMass Y u s :=
  Finset.sum_nonneg fun h _ =>
    mul_nonneg (mul_nonneg (History.weight_nonneg Y h) (hs _)) (sq_nonneg _)

theorem histMass_mono (Y : ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) {s s' : α → ℝ} (hs : ∀ a, s a ≤ s' a) :
    histMass Y u s ≤ histMass Y u s' :=
  Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hs _) (History.weight_nonneg Y h)) (sq_nonneg _)

/-- **Completeness**: with a constant score `c`, the path functional is `c ‖u‖²`. -/
theorem histMass_const (Y : ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (c : ℝ) :
    histMass Y u (fun _ => c) = c * ‖u‖ ^ 2 := by
  rw [histMass, ← History.sum_weight_mul_norm_sq Y u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **The path functional is the expected score of the run**, from a unit vector. -/
theorem histMass_eq_sum_runWith [Fintype α] (Y : ProbOracleComp (ClosedPorts V) α)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : ‖ψ‖ = 1) (s : α → ℝ) :
    histMass Y ψ s = ∑ b, s b *
      ((ProbOracleComp.runWith (closedHandler V) Y (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal := by
  classical
  have h1 : ∀ b, ((∑ h : History Y, if History.output Y h = b then
        ENNReal.ofReal (History.weight Y h *
          ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin ψ‖ ^ 2) else 0 :
        ℝ≥0∞)).toReal =
      ∑ h : History Y, if History.output Y h = b then History.weight Y h *
          ‖(History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin ψ‖ ^ 2 else 0 := by
    intro b
    rw [ENNReal.toReal_sum fun h _ => by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs
    · exact ENNReal.toReal_ofReal (mul_nonneg (History.weight_nonneg Y h) (sq_nonneg _))
    · rfl
  simp_rw [map_fst_runWith_closedHandler_pure_apply, h1, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, histMass]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- A unitary placed on a closed program's register preserves norms. -/
theorem norm_sq_placedGate {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ‖(placedGate Ref w U).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := histMass_const (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩))
    fun _ => PFunctor.FreeM.pure () : ProbOracleComp (ClosedPorts V) Unit) u 1
  rwa [histMass_unitary, histMass_pure, one_mul, one_mul] at h

/-- The outcome projectors of a measurement split the squared norm. -/
theorem sum_norm_sq_placedOutcome {k : ℕ} (w : Fin k ↪ V)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ x, ‖(placedOutcome Ref w x).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2 := by
  have h := histMass_const (PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩))
    PFunctor.FreeM.pure : ProbOracleComp (ClosedPorts V) (Fin k → Bool)) u 1
  simpa only [histMass_measure, histMass_pure, one_mul] using h

end HistMass

/-! ### The purified path functional of a table-indexed family -/

section PathMass

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **The purified path functional** of a family of closed programs, one per table, from a vector
of the purified space and with a score on outputs and tables:
`p(Y, φ, s) = ∑ T, ∑ h, weight h · s (output h) T · ‖(K_h ⊗ 1) φ(·, T)‖²`. -/
noncomputable def pathMass (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) : ℝ :=
  ∑ T, histMass (Y T) (slice φ T) fun a => s a T

/-! #### The step equations -/

theorem pathMass_pure (a : α) (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val))
    (s : α → Table Val → ℝ) :
    pathMass (fun _ => (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α)) φ s =
      ∑ T, s a T * ‖slice φ T‖ ^ 2 := by
  simp only [pathMass, histMass_pure]

theorem pathMass_sample (k : ℕ)
    (cont : Table Val → Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => PFunctor.FreeM.liftBind (Sum.inl k) (cont T)) φ s =
      ∑ i, ((k : ℝ) + 1)⁻¹ * pathMass (fun T => cont T i) φ s := by
  simp only [pathMass, histMass_sample, Finset.mul_sum]
  exact Finset.sum_comm

section Steps

variable [∀ x, DecidableEq (Val x)]

theorem pathMass_same {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (cont T))
      φ s = pathMass (fun T => cont T ()) ((onDevice (placedGate Ref w U)).toEuclideanLin φ) s := by
  simp only [pathMass, histMass_unitary, slice_onDevice]

theorem pathMass_measure {k : ℕ} (w : Fin k ↪ V)
    (cont : Table Val → (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (cont T))
        φ s =
      ∑ x, pathMass (fun T => cont T x)
        ((onDevice (placedOutcome Ref w x)).toEuclideanLin φ) s := by
  simp only [pathMass, histMass_measure, slice_onDevice]
  exact Finset.sum_comm

/-- A query applies the controlled gate `Σ_T U(T) ⊗ |T⟩⟨T|`. -/
theorem pathMass_query {k : ℕ} (w : Fin k ↪ V) (U : Table Val → Gate k)
    (cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (U T)⟩))
      (cont T)) φ s =
      pathMass (fun T => cont T ())
        ((ctrl fun T => placedGate Ref w (U T)).toEuclideanLin φ) s := by
  simp only [pathMass, histMass_unitary, slice_ctrl]

/-- A classical read of the table at `x` applies the value projectors of register `x`. -/
theorem pathMass_read (x : X) (cont : Val x → Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass (fun T => cont (T x) T) φ s =
      ∑ v, pathMass (cont v) ((valueProj x v).toEuclideanLin φ) s := by
  simp only [pathMass, slice_valueProj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single (T x) (fun v _ hv => by rw [ite_eq_right (Ne.symm hv), histMass_zero])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]

end Steps

/-! #### Basic properties -/

theorem pathMass_smul (Y : Table Val → ProbOracleComp (ClosedPorts V) α) (c : ℂ)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass Y (c • φ) s = ‖c‖ ^ 2 * pathMass Y φ s := by
  simp only [pathMass, slice_smul, histMass_smul, Finset.mul_sum]

theorem pathMass_neg (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ) :
    pathMass Y (-φ) s = pathMass Y φ s := by
  rw [← neg_one_smul ℂ φ, pathMass_smul, norm_neg, norm_one, one_pow, one_mul]

theorem pathMass_zero (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (s : α → Table Val → ℝ) :
    pathMass Y (0 : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) s = 0 := by
  simp only [pathMass, slice_zero, histMass_zero, Finset.sum_const_zero]

theorem pathMass_nonneg (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) {s : α → Table Val → ℝ}
    (hs : ∀ a T, 0 ≤ s a T) : 0 ≤ pathMass Y φ s :=
  Finset.sum_nonneg fun T _ => histMass_nonneg _ _ fun a => hs a T

theorem pathMass_mono (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) {s s' : α → Table Val → ℝ}
    (hs : ∀ a T, s a T ≤ s' a T) : pathMass Y φ s ≤ pathMass Y φ s' :=
  Finset.sum_le_sum fun T _ => histMass_mono _ _ fun a => hs a T

/-- **Suffix completeness**: a score that depends only on the table sums to its value on the
slices, whatever the program does. -/
theorem pathMass_const (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (c : Table Val → ℝ) :
    pathMass Y φ (fun _ T => c T) = ∑ T, c T * ‖slice φ T‖ ^ 2 := by
  simp only [pathMass, histMass_const]

/-- **Fact 3, suffix completeness**: a score in `[0, 1]` gives at most `‖φ‖²`. -/
theorem pathMass_le (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) {s : α → Table Val → ℝ}
    (hs : ∀ a T, s a T ≤ 1) : pathMass Y φ s ≤ ‖φ‖ ^ 2 := by
  refine (pathMass_mono Y φ (s' := fun _ _ => 1) hs).trans_eq ?_
  rw [pathMass_const, norm_sq_eq_sum_slice]
  simp only [one_mul]

/-- The value of `pathMass` at the purified state: the mean over tables of the path functional
from `ψ`. -/
theorem pathMass_allPlus [∀ x, Nonempty (Val x)]
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α) (ψ : EuclideanSpace ℂ (ClosedDev V Ref))
    (s : α → Table Val → ℝ) :
    pathMass Y (allPlus ψ) s =
      (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, histMass (Y T) ψ fun a => s a T := by
  simp only [pathMass, slice_allPlus, histMass_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Fact 2, the purification bridge**: at the purified state of a unit vector `ψ`, `pathMass`
is the expected score of the runs `Y T` from `ψ`, over a uniform table. -/
theorem pathMass_allPlus_eq_expect [∀ x, Nonempty (Val x)] [Fintype α]
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α) (ψ : EuclideanSpace ℂ (ClosedDev V Ref))
    (hψ : ‖ψ‖ = 1) (s : α → Table Val → ℝ) :
    pathMass Y (allPlus ψ) s = (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ b, s b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) (pureDeviceState ψ hψ)).map Prod.fst
        b).toReal := by
  rw [pathMass_allPlus]
  simp only [histMass_eq_sum_runWith _ ψ hψ]

end PathMass

/-! ### Local Kraus families -/

section LocalKraus

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)]

variable {D : Type} [Fintype D] [DecidableEq D]

theorem sum_norm_sq_ctrl {Rep : Type} [Fintype Rep] (Q : Rep → Table Val → Matrix D D ℂ)
    (hQ : ∀ T, ∑ r, (Q r T)ᴴ * Q r T = 1) (φ : EuclideanSpace ℂ (D × Table Val)) :
    ∑ r, ‖(ctrl (Q r)).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [norm_sq_eq_sum_slice (φ := φ), norm_sq_eq_sum_slice ((ctrl _).toEuclideanLin φ),
    slice_ctrl]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => sum_norm_sq_of_kraus _ (hQ T) _

theorem sum_norm_sq_onDevice {Rep : Type} [Fintype Rep] (G : Rep → Matrix D D ℂ)
    (hG : ∀ u : EuclideanSpace ℂ D, ∑ r, ‖(G r).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2)
    (φ : EuclideanSpace ℂ (D × Table Val)) :
    ∑ r, ‖(onDevice (G r)).toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp only [norm_sq_eq_sum_slice (φ := φ), norm_sq_eq_sum_slice ((onDevice _).toEuclideanLin φ),
    slice_onDevice]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => hG _

theorem sum_norm_sq_A_le {Rep : Type} [Fintype Rep] {Q : Rep → Table Val → Matrix D D ℂ}
    {A : Option X → Matrix D D ℂ} (hQ : IsLocalKraus Q A) (φ : EuclideanSpace ℂ (D × Table Val)) :
    ∑ z, ‖(onDevice (A (some z))).toEuclideanLin φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  have h := sum_norm_sq_onDevice A (fun u => sum_norm_sq_of_kraus A (by
    simp only [fun a => (hQ.isHermitian a).eq, hQ.mul_self]
    exact hQ.sum_eq_one) u) φ
  rw [Fintype.sum_option] at h
  linarith [sq_nonneg ‖(onDevice (W := Val) (A none)).toEuclideanLin φ‖]

/-! #### The commutator (5) -/

variable (Val D) in
/-- The remainder projector `B_p = R_{p.1} R_{p.2}` of a target pair. -/
noncomputable def Bmat (p : X × X) : Matrix (D × Table Val) (D × Table Val) ℂ :=
  R Val D p.1 * R Val D p.2

private theorem comm_aux {S : Type*} [Ring S] (Ez Rw C Az : S) (h1 : Commute Rw (C * Az))
    (h2 : Commute Az Ez) (h3 : Commute Az Rw) :
    (1 - Ez) * Rw * (C * Az) - C * Az * ((1 - Ez) * Rw) = (C * Ez - Ez * C) * Rw * Az := by
  calc (1 - Ez) * Rw * (C * Az) - C * Az * ((1 - Ez) * Rw)
      = (1 - Ez) * (Rw * (C * Az)) - C * Az * ((1 - Ez) * Rw) := by noncomm_ring
    _ = (1 - Ez) * (C * Az * Rw) - C * Az * ((1 - Ez) * Rw) := by rw [h1.eq]
    _ = (C * (Az * Ez) - Ez * C * Az) * Rw := by noncomm_ring
    _ = (C * (Ez * Az) - Ez * C * Az) * Rw := by rw [h2.eq]
    _ = (C * Ez - Ez * C) * (Az * Rw) := by noncomm_ring
    _ = (C * Ez - Ez * C) * Rw * Az := by rw [h3.eq]; noncomm_ring

/-- **The commutator (5)**: for a local Kraus element and a pair of distinct addresses,
`[B_p, Q̂] = Σ_{(z, w) ∈ {p, p.swap}} (Q̂ E_z − E_z Q̂) R_w A_z`. -/
theorem Bmat_mul_ctrl_sub {Rep : Type} [Fintype Rep] {Q : Rep → Table Val → Matrix D D ℂ}
    {A : Option X → Matrix D D ℂ} (hQ : IsLocalKraus Q A) (r : Rep) {p : X × X} (hp : p.1 ≠ p.2) :
    Bmat Val D p * ctrl (Q r) - ctrl (Q r) * Bmat Val D p =
      ∑ j ∈ ({p, p.swap} : Finset (X × X)),
        (ctrl (Q r) * E Val D j.1 - E Val D j.1 * ctrl (Q r)) * R Val D j.2 *
          onDevice (A (some j.1)) := by
  set C := ctrl (Q r)
  have hsplit : C = ∑ a, C * onDevice (A a) := by
    rw [← Finset.mul_sum, ← onDevice_sum, hQ.sum_eq_one, onDevice_one, Matrix.mul_one]
  have hloc : ∀ a y, (∀ x, a = some x → x ≠ y) → Commute (R Val D y) (C * onDevice (A a)) := by
    intro a y ha
    rw [onDevice_eq_ctrl, ctrl_mul]
    refine R_commute_ctrl y fun T T' hTT' => ?_
    rcases a with _ | x
    · exact hQ.local_none r T T'
    · exact hQ.local_some r x T T' (hTT' x (ha x rfl))
  have hne : p ≠ p.swap := fun h => hp (congrArg Prod.fst h)
  rw [Finset.sum_pair hne]
  conv_lhs => rw [hsplit]
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Fintype.sum_eq_add (some p.1) (some p.2) (by simpa using hp)]
  · congr 1
    · -- the term at `some p.1`
      have h := comm_aux (E Val D p.1) (R Val D p.2) C (onDevice (A (some p.1)))
        (hloc _ _ fun x hx => (Option.some_inj.1 hx) ▸ hp)
        (E_commute_onDevice p.1 _).symm (R_commute_onDevice p.2 _).symm
      have hR1 : R Val D p.1 = 1 - E Val D p.1 := rfl
      rw [Bmat, hR1]
      exact h
    · -- the term at `some p.2`
      have hRR : R Val D p.1 * R Val D p.2 = R Val D p.2 * R Val D p.1 := (R_commute_R hp).eq
      have h := comm_aux (E Val D p.2) (R Val D p.1) C (onDevice (A (some p.2)))
        (hloc _ _ fun x hx => (Option.some_inj.1 hx) ▸ Ne.symm hp)
        (E_commute_onDevice p.2 _).symm (R_commute_onDevice p.1 _).symm
      have hR2 : R Val D p.2 = 1 - E Val D p.2 := rfl
      rw [Bmat, hRR, Prod.fst_swap, Prod.snd_swap, hR2]
      exact h
  · rintro a ⟨ha1, ha2⟩
    have h := hloc a p.1 (fun x hx h' => ha1 (hx.trans (congrArg some h')))
    have h' := hloc a p.2 (fun x hx h' => ha2 (hx.trans (congrArg some h')))
    rw [Bmat, mul_assoc, h'.eq, ← mul_assoc, h.eq, mul_assoc, sub_self]

variable [∀ x, Nonempty (Val x)]

theorem E_E_apply (x : X) (φ : EuclideanSpace ℂ (D × Table Val)) :
    (E Val D x).toEuclideanLin ((E Val D x).toEuclideanLin φ) = (E Val D x).toEuclideanLin φ := by
  rw [← toEuclideanLin_mul_apply, E_mul_self]

end LocalKraus

/-! ### Table-local families -/

section TableLocal

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)]
variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (Ref) in
/-- `TableLocal Ref q Y`: the family of closed programs `Y T`, one per table, is table-free except
for local queries and classical reads of the table, at most `q` of them along every branch.
The table-free steps (samples, measurements, unitaries) are the same for every table; only their
continuations are families. A query applies a gate `U T` whose placed family is a local Kraus
family; a read at `x` continues with the value `T x`. -/
inductive TableLocal : ℕ → (Table Val → ProbOracleComp (ClosedPorts V) α) → Prop
  /-- The same value for every table. -/
  | pure {q : ℕ} (a : α) : TableLocal q fun _ => PFunctor.FreeM.pure a
  | mono {q q' : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (hq : q ≤ q')
      (h : TableLocal q Y) : TableLocal q' Y
  | sample {q : ℕ} (k : ℕ) (cont : Table Val → Fin (k + 1) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ i, TableLocal q fun T => cont T i) :
      TableLocal q fun T => PFunctor.FreeM.liftBind (Sum.inl k) (cont T)
  | measure {q k : ℕ} (w : Fin k ↪ V)
      (cont : Table Val → (Fin k → Bool) → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ x, TableLocal q fun T => cont T x) :
      TableLocal q fun T => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .measure⟩)) (cont T)
  | same {q k : ℕ} (w : Fin k ↪ V) (U : Gate k)
      (cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α)
      (h : TableLocal q fun T => cont T ()) :
      TableLocal q fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary U⟩)) (cont T)
  /-- A local query, of cost 1. -/
  | query {q k : ℕ} (w : Fin k ↪ V) (U : Table Val → Gate k)
      (A : Option X → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
      (hU : IsLocalKraus (fun (_ : Unit) T => placedGate Ref w (U T)) A)
      (cont : Table Val → Unit → ProbOracleComp (ClosedPorts V) α)
      (h : TableLocal q fun T => cont T ()) :
      TableLocal (q + 1) fun T =>
        PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨k, w, .unitary (U T)⟩)) (cont T)
  /-- A classical read of the table at `x`, of cost 1. -/
  | read {q : ℕ} (x : X) (cont : Val x → Table Val → ProbOracleComp (ClosedPorts V) α)
      (h : ∀ v, TableLocal q (cont v)) : TableLocal (q + 1) fun T => cont (T x) T

end TableLocal

/-! ### Eq. (4): the invariant and the abstract theorem -/

section Eq4

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)]

/-- `Matches i p`: the ordered pair `i` is `p` or its swap. -/
def Matches (i p : X × X) : Prop := i = p ∨ i.swap = p

instance (i p : X × X) : Decidable (Matches i p) := inferInstanceAs (Decidable (_ ∨ _))

/-- The number of pieces, for `q` more queries from a `k`-sparse vector: `4Q - 2` from `0`
(`1` for `Q = 0`). -/
def need : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 2
  | q + 1, k => if k = 0 then need q 1 else 4 + need q (k + 1)

/-- The split weight, for `q` more queries from a `k`-sparse vector:
`W(q + 1, k) = 2k + W(q, k + 1)`, so `W(Q, 0) = Q(Q - 1)`. -/
def splitWeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, k => 2 * k + splitWeight q (k + 1)

theorem need_le_succ (q k : ℕ) : need q k ≤ need (q + 1) k := by
  induction q generalizing k with
  | zero => rcases k with _ | k <;> simp [need]
  | succ q ih =>
    have e1 : need (q + 1) k = if k = 0 then need q 1 else 4 + need q (k + 1) := rfl
    have e2 : need (q + 1 + 1) k =
        if k = 0 then need (q + 1) 1 else 4 + need (q + 1) (k + 1) := rfl
    rw [e1, e2]
    split_ifs
    · exact ih 1
    · exact Nat.add_le_add_left (ih _) 4

theorem need_mono {q q' : ℕ} (h : q ≤ q') (k : ℕ) : need q k ≤ need q' k :=
  monotone_nat_of_le_succ (fun q => need_le_succ q k) h

theorem splitWeight_le_succ (q k : ℕ) : splitWeight q k ≤ splitWeight (q + 1) k := by
  induction q generalizing k with
  | zero => simp [splitWeight]
  | succ q ih =>
    simp only [splitWeight]
    exact Nat.add_le_add_left (ih _) _

theorem splitWeight_mono {q q' : ℕ} (h : q ≤ q') (k : ℕ) : splitWeight q k ≤ splitWeight q' k :=
  monotone_nat_of_le_succ (fun q => splitWeight_le_succ q k) h

theorem need_of_ne_zero (q : ℕ) {k : ℕ} (hk : k ≠ 0) : need q k = 4 * q + 2 := by
  induction q generalizing k with
  | zero => simp [need, hk]
  | succ q ih => simp only [need, hk, ↓reduceIte, ih (Nat.succ_ne_zero k)]; ring

theorem splitWeight_eq (q k : ℕ) :
    (splitWeight q k : ℝ) = 2 * q * k + q * ((q : ℝ) - 1) := by
  induction q generalizing k with
  | zero => simp [splitWeight]
  | succ q ih =>
    simp only [splitWeight]
    push_cast
    rw [ih]
    push_cast
    ring

/-- The loss of eq. (4): `L_Q = (4Q − 2)(1 + Q(Q − 1))`, `L_0 = 1`. -/
noncomputable def freshLoss (Q : ℕ) : ℝ := need Q 0 * (1 + splitWeight Q 0)

theorem freshLoss_eq (Q : ℕ) :
    freshLoss Q = if Q = 0 then 1 else (4 * (Q : ℝ) - 2) * (1 + (Q : ℝ) * ((Q : ℝ) - 1)) := by
  rw [freshLoss, splitWeight_eq]
  rcases Q with _ | Q
  · simp [need]
  · simp only [need, ↓reduceIte, need_of_ne_zero Q one_ne_zero, Nat.succ_ne_zero]
    push_cast
    ring

variable {D : Type} [Fintype D] [DecidableEq D]

variable [∀ x, Nonempty (Val x)]

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **The data of eq. (4)**: a sparsity model, the target pair `t a` of each output (two distinct
addresses), a nonnegative final score `G` below the pair score `Γ` in both orders, and the split
bound `⟨ξ, Γ̂_{z,w} ξ⟩ ≤ β² ‖ξ‖²` on the `K`-sparse vectors that pass the test `E_z`. -/
structure Eq4Setup (Sp : ℕ → EuclideanSpace ℂ (ClosedDev V Ref × Table Val) → Prop) (K : ℕ)
    (t : α → X × X) (G : α → Table Val → ℝ) (Γ : X → X → Table Val → ℝ) (β : ℝ) : Prop where
  sparsity : SparsityModel Sp
  pair_ne : ∀ a, (t a).1 ≠ (t a).2
  G_nonneg : ∀ a T, 0 ≤ G a T
  Γ_nonneg : ∀ z w T, 0 ≤ Γ z w T
  G_le : ∀ a T, G a T ≤ Γ (t a).1 (t a).2 T
  G_le_swap : ∀ a T, G a T ≤ Γ (t a).2 (t a).1 T
  split : ∀ z w (ξ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)), z ≠ w → Sp K ξ →
    (E Val _ z).toEuclideanLin ξ = ξ → ∑ T, Γ z w T * ‖slice ξ T‖ ^ 2 ≤ β ^ 2 * ‖ξ‖ ^ 2

/-- The final score restricted to the outputs whose target pair matches `i`. -/
noncomputable def restrict (t : α → X × X) (G : α → Table Val → ℝ) (i : X × X) (a : α)
    (T : Table Val) : ℝ :=
  if Matches i (t a) then G a T else 0

/-- **The induction invariant of eq. (4).** From a `k`-sparse vector `φ` with `q` more queries
(`k + q ≤ K`), and pieces `π i` tagged by pairs, whose matching pieces add up to the remainder
`B_p φ` for every pair `p` of distinct addresses, at most `m` of them for each `p`:
`p(Y, φ, G) ≤ (m + need q k) · (Σ_i p(Y, π i, G|tag i) + β² (1 + W(q, k)) ‖φ‖²)`. -/
def Eq4Inv (Sp : ℕ → EuclideanSpace ℂ (ClosedDev V Ref × Table Val) → Prop) (K : ℕ)
    (t : α → X × X) (G : α → Table Val → ℝ) (β : ℝ) (q : ℕ)
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α) : Prop :=
  ∀ k : ℕ, k + q ≤ K → ∀ φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val), Sp k φ →
    ∀ (ι : Type) [Fintype ι] (π : ι → EuclideanSpace ℂ (ClosedDev V Ref × Table Val))
      (tag : ι → X × X) (m : ℕ),
      (∀ p : X × X, p.1 ≠ p.2 → (Bmat Val _ p).toEuclideanLin φ =
        ∑ i ∈ univ.filter (fun i => Matches (tag i) p), π i) →
      (∀ p : X × X, (univ.filter fun i => Matches (tag i) p).card ≤ m) →
      pathMass Y φ G ≤ ((m : ℝ) + need q k) *
        (∑ i, pathMass Y (π i) (restrict t G (tag i)) +
          β ^ 2 * (1 + splitWeight q k) * ‖φ‖ ^ 2)

variable {Sp : ℕ → EuclideanSpace ℂ (ClosedDev V Ref × Table Val) → Prop} {K : ℕ}
  {t : α → X × X} {G : α → Table Val → ℝ} {Γ : X → X → Table Val → ℝ} {β : ℝ}

omit [∀ x, Nonempty (Val x)] in
theorem Eq4Setup.restrict_nonneg (hS : Eq4Setup Sp K t G Γ β) (i : X × X) (a : α)
    (T : Table Val) : 0 ≤ restrict t G i a T := by
  by_cases h : Matches i (t a)
  · simp only [restrict, h, ↓reduceIte]
    exact hS.G_nonneg a T
  · simp only [restrict, h, ↓reduceIte, le_refl]

omit [∀ x, Nonempty (Val x)] in
theorem Eq4Setup.restrict_le (hS : Eq4Setup Sp K t G Γ β) (i : X × X) (a : α) (T : Table Val) :
    restrict t G i a T ≤ Γ i.1 i.2 T := by
  by_cases h : Matches i (t a)
  · simp only [restrict, h, ↓reduceIte]
    rcases h with h | h
    · subst h; exact hS.G_le a T
    · have := hS.G_le_swap a T
      rw [← h] at this
      simpa using this
  · simp only [restrict, h, ↓reduceIte]
    exact hS.Γ_nonneg _ _ T

omit [∀ x, Nonempty (Val x)] in
theorem Eq4Setup.restrict_eq_zero (hS : Eq4Setup Sp K t G Γ β) {i : X × X} (hi : i.1 = i.2) :
    restrict t G i = 0 := by
  funext a T
  have h : ¬ Matches i (t a) := by
    rintro (h | h)
    · exact hS.pair_ne a (h ▸ hi)
    · exact hS.pair_ne a (h ▸ hi.symm)
  simp only [restrict, h, ↓reduceIte, Pi.zero_apply]

omit [∀ x, Nonempty (Val x)] in
/-- **Fact 5, dropping the continuation**: a piece's continuation, scored on the outputs whose
pair matches its tag, is at most its split score. -/
theorem Eq4Setup.pathMass_restrict_le (hS : Eq4Setup Sp K t G Γ β)
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (ξ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (i : X × X) :
    pathMass Y ξ (restrict t G i) ≤ ∑ T, Γ i.1 i.2 T * ‖slice ξ T‖ ^ 2 :=
  (pathMass_mono Y ξ fun a T => hS.restrict_le i a T).trans_eq (pathMass_const _ _ _)

omit [∀ x, Nonempty (Val x)] in
/-- The split bound of a piece through its tag: `0` if the tag is degenerate. -/
theorem Eq4Setup.pathMass_restrict_le_split (hS : Eq4Setup Sp K t G Γ β)
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α)
    (ξ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (i : X × X)
    (hξ : i.1 ≠ i.2 → Sp K ξ ∧ (E Val _ i.1).toEuclideanLin ξ = ξ) :
    pathMass Y ξ (restrict t G i) ≤ β ^ 2 * ‖ξ‖ ^ 2 := by
  by_cases hi : i.1 = i.2
  · rw [hS.restrict_eq_zero hi]
    have : pathMass Y ξ (fun _ _ => (0 : ℝ)) = 0 := by
      rw [pathMass_const]; simp
    rw [show (0 : α → Table Val → ℝ) = fun _ _ => 0 from rfl, this]
    positivity
  · exact (hS.pathMass_restrict_le Y ξ i).trans (hS.split _ _ ξ hi (hξ hi).1 (hξ hi).2)

private theorem sq_add_sum_le {ι : Type*} (F : Finset ι) (x : ℝ) (f : ι → ℝ) :
    (x + ∑ i ∈ F, f i) ^ 2 ≤ (1 + #F) * (x ^ 2 + ∑ i ∈ F, f i ^ 2) := by
  classical
  have h := sq_sum_le_card_mul_sum_sq (s := insert none (F.map Function.Embedding.some))
    (f := fun o : Option ι => o.elim x f)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.sum_map, Finset.sum_map, Finset.card_map] at h
  simp only [Option.elim, Function.Embedding.some_apply] at h
  push_cast at h
  linarith

private theorem sq_add_add_sum_le {ι : Type*} (F : Finset ι) (x x' : ℝ) (f : ι → ℝ) :
    (x + x' + ∑ i ∈ F, f i) ^ 2 ≤ (2 + #F) * (x ^ 2 + x' ^ 2 + ∑ i ∈ F, f i ^ 2) := by
  classical
  have h := sq_add_sum_le (insert none (F.map Function.Embedding.some)) x
    (fun o : Option ι => o.elim x' f)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.sum_map, Finset.sum_map, Finset.card_map] at h
  simp only [Option.elim, Function.Embedding.some_apply] at h
  push_cast at h
  calc (x + x' + ∑ i ∈ F, f i) ^ 2 = (x + (x' + ∑ i ∈ F, f i)) ^ 2 := by ring
    _ ≤ _ := h
    _ = _ := by ring

omit [∀ x, Nonempty (Val x)] in
theorem Eq4Inv.bracket_nonneg (hS : Eq4Setup Sp K t G Γ β) {q k : ℕ}
    (Y : Table Val → ProbOracleComp (ClosedPorts V) α) {ι : Type} [Fintype ι]
    (π : ι → EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (tag : ι → X × X)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) :
    0 ≤ ∑ i, pathMass Y (π i) (restrict t G (tag i)) +
      β ^ 2 * (1 + splitWeight q k) * ‖φ‖ ^ 2 :=
  add_nonneg (Finset.sum_nonneg fun i _ => pathMass_nonneg _ _ (hS.restrict_nonneg _))
    (by positivity)

/-- **The base case of eq. (4)**: at a leaf, the final vector splits as
`E_{t₀} φ + R_{t₀} E_{t₁} φ + B_t φ`, and Cauchy–Schwarz over the pieces. -/
theorem eq4Inv_pure (hS : Eq4Setup Sp K t G Γ β) (q : ℕ) (a : α) :
    Eq4Inv Sp K t G β q fun _ => PFunctor.FreeM.pure a := by
  intro k hk φ hφ ι _ π tag m hrem hcount
  have hSp := hS.sparsity
  set p := t a with hpdef
  have hp : p.1 ≠ p.2 := hS.pair_ne a
  set F := univ.filter (fun i => Matches (tag i) p) with hF
  set S := scoreOp (D := ClosedDev V Ref) (V := Val) (G a) with hSdef
  have hSnorm : ∀ ψ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val),
      ‖S.toEuclideanLin ψ‖ ^ 2 = ∑ T, G a T * ‖slice ψ T‖ ^ 2 :=
    fun ψ => norm_sq_scoreOp (G a) (hS.G_nonneg a) ψ
  set v1 := (E Val _ p.1).toEuclideanLin φ with hv1
  set v2 := (R Val _ p.1).toEuclideanLin ((E Val _ p.2).toEuclideanLin φ) with hv2
  have hdec : φ = v1 + v2 + ∑ i ∈ F, π i := by
    rw [← hrem p hp, Bmat, toEuclideanLin_mul_apply, add_assoc, hv2, ← map_add,
      ← LinearMap.add_apply, ← map_add, E_add_R, Matrix.toLpLin_one, LinearMap.id_apply, hv1,
      ← LinearMap.add_apply, ← map_add, E_add_R, Matrix.toLpLin_one, LinearMap.id_apply]
  -- the norm bound before squaring
  have hn : ‖S.toEuclideanLin φ‖ ≤ ‖S.toEuclideanLin v1‖ + ‖S.toEuclideanLin v2‖ +
      ∑ i ∈ F, ‖S.toEuclideanLin (π i)‖ := by
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_sum]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
  -- the terminal pieces
  have hx1 : ‖S.toEuclideanLin v1‖ ^ 2 ≤ β ^ 2 * ‖v1‖ ^ 2 := by
    rw [hSnorm]
    refine (Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hS.G_le a T)
      (sq_nonneg _)).trans ?_
    exact hS.split _ _ v1 hp (hSp.mono (by omega) (hSp.map_E _ hφ)) (E_E_apply _ _)
  have hx2 : ‖S.toEuclideanLin v2‖ ^ 2 ≤ β ^ 2 * ‖v2‖ ^ 2 := by
    rw [hSnorm]
    refine (Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hS.G_le_swap a T)
      (sq_nonneg _)).trans ?_
    refine hS.split _ _ v2 (Ne.symm hp) (hSp.mono (by omega) (hSp.map_R _ (hSp.map_E _ hφ))) ?_
    rw [hv2, toEuclideanLin_comm_apply (E_commute_R (Ne.symm hp)), E_E_apply]
  have hv12 : ‖v1‖ ^ 2 + ‖v2‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    have h1 := norm_sq_E_apply_add_norm_sq_R_apply p.1 φ
    have h2 : ‖v2‖ ^ 2 ≤ ‖(R Val _ p.1).toEuclideanLin φ‖ ^ 2 := by
      rw [hv2, toEuclideanLin_comm_apply (E_commute_R (Ne.symm hp)).symm]
      exact norm_sq_E_apply_le _ _
    linarith
  -- the pieces
  have hy : ∀ i ∈ F, ‖S.toEuclideanLin (π i)‖ ^ 2 =
      pathMass (fun _ => (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α)) (π i)
        (restrict t G (tag i)) := by
    intro i hi
    rw [pathMass_pure, hSnorm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [restrict, ite_eq_left ((Finset.mem_filter.1 hi).2)]
  have hyF : ∑ i ∈ F, ‖S.toEuclideanLin (π i)‖ ^ 2 ≤
      ∑ i, pathMass (fun _ => (PFunctor.FreeM.pure a : ProbOracleComp (ClosedPorts V) α)) (π i)
        (restrict t G (tag i)) := by
    rw [Finset.sum_congr rfl hy]
    exact Finset.sum_le_univ_sum_of_nonneg fun i =>
      pathMass_nonneg _ _ (hS.restrict_nonneg _)
  -- Cauchy–Schwarz
  have hcs : ‖S.toEuclideanLin φ‖ ^ 2 ≤ ((need 0 k : ℕ) + #F) *
      (‖S.toEuclideanLin v1‖ ^ 2 + ‖S.toEuclideanLin v2‖ ^ 2 +
        ∑ i ∈ F, ‖S.toEuclideanLin (π i)‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    by_cases hk0 : k = 0
    · subst hk0
      have hv2z : v2 = 0 := by
        rw [hv2, toEuclideanLin_comm_apply (E_commute_R (Ne.symm hp)).symm,
          hSp.R_apply_eq_zero hφ, map_zero]
      rw [hv2z, map_zero, norm_zero, add_zero]
      simpa [need] using sq_add_sum_le F _ fun i => ‖S.toEuclideanLin (π i)‖
    · simpa [need, hk0] using sq_add_add_sum_le F _ _ fun i => ‖S.toEuclideanLin (π i)‖
  rw [pathMass_pure, ← hSnorm]
  refine hcs.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · have h1 : (#F : ℝ) ≤ m := by exact_mod_cast hcount p
    have h2 : (need 0 k : ℝ) ≤ need q k := by exact_mod_cast need_mono (Nat.zero_le q) k
    linarith
  · have hW : (0 : ℝ) ≤ splitWeight q k := Nat.cast_nonneg _
    have hβ : β ^ 2 * (‖v1‖ ^ 2 + ‖v2‖ ^ 2) ≤ β ^ 2 * (1 + splitWeight q k) * ‖φ‖ ^ 2 := by
      calc β ^ 2 * (‖v1‖ ^ 2 + ‖v2‖ ^ 2) ≤ β ^ 2 * ‖φ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hv12 (sq_nonneg β)
        _ ≤ β ^ 2 * (1 + splitWeight q k) * ‖φ‖ ^ 2 := by
            nlinarith [sq_nonneg β, sq_nonneg ‖φ‖, mul_nonneg (sq_nonneg β) (sq_nonneg ‖φ‖)]
    linarith

omit [∀ x, Nonempty (Val x)] in
/-- The invariant survives a weaker query budget. -/
theorem eq4Inv_mono (hS : Eq4Setup Sp K t G Γ β) {q q' : ℕ} (hq : q ≤ q')
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (h : Eq4Inv Sp K t G β q Y) :
    Eq4Inv Sp K t G β q' Y := by
  intro k hk φ hφ ι _ π tag m hrem hcount
  refine (h k (by omega) φ hφ ι π tag m hrem hcount).trans
    (mul_le_mul ?_ ?_ (Eq4Inv.bracket_nonneg hS Y π tag φ) (by positivity))
  · exact add_le_add le_rfl (by exact_mod_cast need_mono hq k)
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (sq_nonneg β)) (sq_nonneg _))
    exact add_le_add le_rfl (by exact_mod_cast splitWeight_mono hq k)

omit [∀ x, Nonempty (Val x)] in
/-- **A table-free step** (sample, measurement, unitary): a device instrument `G r`, which
commutes with the remainder and preserves sparsity. -/
theorem eq4Inv_device (hS : Eq4Setup Sp K t G Γ β) {Rep : Type} [Fintype Rep]
    (Gd : Rep → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (hG : ∀ u, ∑ r, ‖(Gd r).toEuclideanLin u‖ ^ 2 = ‖u‖ ^ 2) {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α}
    {Y' : Rep → Table Val → ProbOracleComp (ClosedPorts V) α}
    (hY : ∀ φ s, pathMass Y φ s = ∑ r, pathMass (Y' r) ((onDevice (Gd r)).toEuclideanLin φ) s)
    (ih : ∀ r, Eq4Inv Sp K t G β q (Y' r)) : Eq4Inv Sp K t G β q Y := by
  intro k hk φ hφ ι _ π tag m hrem hcount
  have key : ∀ r, pathMass (Y' r) ((onDevice (Gd r)).toEuclideanLin φ) G ≤
      ((m : ℝ) + need q k) * (∑ i, pathMass (Y' r) ((onDevice (Gd r)).toEuclideanLin (π i))
        (restrict t G (tag i)) + β ^ 2 * (1 + splitWeight q k) *
          ‖(onDevice (Gd r)).toEuclideanLin φ‖ ^ 2) := by
    intro r
    refine ih r k hk _ (hS.sparsity.map_onDevice _ hφ) ι _ tag m (fun p hp => ?_) hcount
    have hc : Commute (Bmat Val (ClosedDev V Ref) p) (onDevice (Gd r)) :=
      (R_commute_onDevice p.1 _).mul_left (R_commute_onDevice p.2 _)
    rw [toEuclideanLin_comm_apply hc, hrem p hp, map_sum]
  rw [hY φ G]
  refine (Finset.sum_le_sum fun r _ => key r).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_norm_sq_onDevice Gd hG φ, Finset.sum_comm]
  simp only [← hY]

/-- **The query step of eq. (4)**: a local Kraus node. The commutator (5) adds four pieces per
pair `(z, w)`, `Q̂ E_z R_w A_z φ` and `−E_z Q̂ R_w A_z φ`, each bounded by its split score; by
fact 2 they cost `2 β² k ‖φ‖²` in all. From a `0`-sparse vector they vanish. -/
theorem eq4Inv_kraus (hS : Eq4Setup Sp K t G Γ β) {Rep : Type} [Fintype Rep]
    {Q : Rep → Table Val → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ}
    {A : Option X → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ} (hQ : IsLocalKraus Q A)
    {q : ℕ} {Y : Table Val → ProbOracleComp (ClosedPorts V) α}
    {Y' : Rep → Table Val → ProbOracleComp (ClosedPorts V) α}
    (hY : ∀ φ s, pathMass Y φ s = ∑ r, pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin φ) s)
    (ih : ∀ r, Eq4Inv Sp K t G β q (Y' r)) : Eq4Inv Sp K t G β (q + 1) Y := by
  intro k hk φ hφ ι _ π tag m hrem hcount
  have hSp := hS.sparsity
  have hnorm : ∀ ψ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val),
      ∑ r, ‖(ctrl (Q r)).toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 :=
    sum_norm_sq_ctrl Q hQ.complete
  -- the split vectors before the query
  set η : X × X → EuclideanSpace ℂ (ClosedDev V Ref × Table Val) := fun j =>
    (R Val _ j.2).toEuclideanLin ((onDevice (A (some j.1))).toEuclideanLin φ) with hη
  -- the commutator (5) on vectors
  have hcomm : ∀ r p, p.1 ≠ p.2 →
      (Bmat Val _ p).toEuclideanLin ((ctrl (Q r)).toEuclideanLin φ) =
        (ctrl (Q r)).toEuclideanLin ((Bmat Val _ p).toEuclideanLin φ) +
          ∑ j ∈ ({p, p.swap} : Finset (X × X)),
            ((ctrl (Q r)).toEuclideanLin ((E Val _ j.1).toEuclideanLin (η j)) -
              (E Val _ j.1).toEuclideanLin ((ctrl (Q r)).toEuclideanLin (η j))) := by
    intro r p hp
    have h := congrArg (fun M => M.toEuclideanLin φ)
      (eq_add_of_sub_eq' (Bmat_mul_ctrl_sub hQ r hp)).symm
    simp only [toEuclideanLin_mul_apply, map_add, map_sub, map_sum, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.sum_apply] at h
    exact h.symm
  have hrest : ∀ (ψ : EuclideanSpace ℂ (ClosedDev V Ref × Table Val)) (s : α → Table Val → ℝ), ∑ r,
      pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin ψ) s = pathMass Y ψ s :=
    fun ψ s => (hY ψ s).symm
  by_cases hk0 : k = 0
  · subst hk0
    have hη0 : ∀ j, η j = 0 := fun j => by
      rw [hη]
      simp only
      rw [toEuclideanLin_comm_apply (R_commute_onDevice _ _), hSp.R_apply_eq_zero hφ, map_zero]
    have key : ∀ r, pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin φ) G ≤
        ((m : ℝ) + need q 1) * (∑ i, pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin (π i))
          (restrict t G (tag i)) + β ^ 2 * (1 + splitWeight q 1) *
            ‖(ctrl (Q r)).toEuclideanLin φ‖ ^ 2) := by
      intro r
      refine ih r 1 (by omega) _ (hSp.map_ctrl hQ r hφ) ι _ tag m (fun p hp => ?_) hcount
      rw [hcomm r p hp, hrem p hp, map_sum]
      simp only [hη0, map_zero, sub_self, Finset.sum_const_zero, add_zero]
    have hneed : need (q + 1) 0 = need q 1 := by simp [need]
    have hW : splitWeight (q + 1) 0 = splitWeight q 1 := by simp [splitWeight]
    rw [hY φ G, hneed, hW]
    refine (Finset.sum_le_sum fun r _ => key r).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm, Finset.sum_comm]
    simp only [hrest]
  · -- the new pieces, indexed by a pair and the term of the commutator
    let ι' := ι ⊕ ((X × X) × Bool)
    let π' : Rep → ι' → EuclideanSpace ℂ (ClosedDev V Ref × Table Val) := fun r =>
      Sum.elim (fun i => (ctrl (Q r)).toEuclideanLin (π i)) fun jb =>
        if jb.2 then (ctrl (Q r)).toEuclideanLin ((E Val _ jb.1.1).toEuclideanLin (η jb.1))
        else -(E Val _ jb.1.1).toEuclideanLin ((ctrl (Q r)).toEuclideanLin (η jb.1))
    let tag' : ι' → X × X := Sum.elim tag fun jb => jb.1
    have hmatch : ∀ {M : Type} [AddCommMonoid M] (p : X × X), p.1 ≠ p.2 → ∀ f : X × X → M,
        ∑ j, (if Matches j p then f j else 0) = f p + f p.swap := by
      intro M _ p hp f
      have hne : p ≠ p.swap := fun h => hp (congrArg Prod.fst h)
      rw [Fintype.sum_eq_add p p.swap hne]
      · simp only [Matches, true_or, ↓reduceIte, Prod.swap_swap, or_true]
      · rintro j ⟨h1, h2⟩
        rw [ite_eq_right]
        rintro (h | h)
        · exact h1 h
        · exact h2 (by rw [← h, Prod.swap_swap])
    have hrem' : ∀ r p, p.1 ≠ p.2 →
        (Bmat Val _ p).toEuclideanLin ((ctrl (Q r)).toEuclideanLin φ) =
          ∑ i ∈ univ.filter (fun i => Matches (tag' i) p), π' r i := by
      intro r p hp
      have hne : p ≠ p.swap := fun h => hp (congrArg Prod.fst h)
      rw [hcomm r p hp, hrem p hp, map_sum, Finset.sum_pair hne, Finset.sum_filter,
        Finset.sum_filter, Fintype.sum_sum_type]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [tag', π', Sum.elim_inr]
      have : ∀ j : X × X, (∑ b : Bool, if Matches j p then
          (if b then (ctrl (Q r)).toEuclideanLin ((E Val _ j.1).toEuclideanLin (η j))
            else -(E Val _ j.1).toEuclideanLin ((ctrl (Q r)).toEuclideanLin (η j))) else 0) =
          if Matches j p then (ctrl (Q r)).toEuclideanLin ((E Val _ j.1).toEuclideanLin (η j)) -
            (E Val _ j.1).toEuclideanLin ((ctrl (Q r)).toEuclideanLin (η j)) else 0 := by
        intro j
        by_cases h : Matches j p
        · simp only [h, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, sub_eq_add_neg]
        · simp only [h, ↓reduceIte, Finset.sum_const_zero]
      simp only [this]
      rw [hmatch p hp]
    have hcount' : ∀ p, (univ.filter fun i => Matches (tag' i) p).card ≤ m + 4 := by
      intro p
      rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter]
      refine Nat.add_le_add (hcount p) ?_
      simp only [tag', Sum.elim_inr]
      rw [Fintype.sum_prod_type]
      calc ∑ j : X × X, ∑ _b : Bool, (if Matches j p then 1 else 0)
          = 2 * (univ.filter fun j : X × X => Matches j p).card := by
            rw [Finset.card_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Fintype.sum_bool]
            ring
        _ ≤ 2 * ({p, p.swap} : Finset (X × X)).card := by
            refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj => ?_)
            rcases (Finset.mem_filter.1 hj).2 with h | h
            · simp [h]
            · simp [← h]
        _ ≤ 2 * 2 := Nat.mul_le_mul_left 2 (Finset.card_le_two)
    have key : ∀ r, pathMass (Y' r) ((ctrl (Q r)).toEuclideanLin φ) G ≤
        (((m + 4 : ℕ) : ℝ) + need q (k + 1)) * (∑ i', pathMass (Y' r) (π' r i')
          (restrict t G (tag' i')) + β ^ 2 * (1 + splitWeight q (k + 1)) *
            ‖(ctrl (Q r)).toEuclideanLin φ‖ ^ 2) :=
      fun r => ih r (k + 1) (by omega) _ (hSp.map_ctrl hQ r hφ) ι' (π' r) tag' (m + 4)
        (hrem' r) hcount'
    -- the new pieces cost `2 β² ‖η j‖²` per pair
    have hnew : ∀ j : X × X, ∑ r, ∑ b : Bool, pathMass (Y' r) (π' r (.inr (j, b)))
        (restrict t G j) ≤ 2 * (β ^ 2 * ‖η j‖ ^ 2) := by
      intro j
      simp only [π', Sum.elim_inr, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
        pathMass_neg, Finset.sum_add_distrib, hrest]
      have hη : Sp k (η j) := hSp.map_R _ (hSp.map_onDevice _ hφ)
      have h1 : pathMass Y ((E Val _ j.1).toEuclideanLin (η j)) (restrict t G j) ≤
          β ^ 2 * ‖η j‖ ^ 2 :=
        (hS.pathMass_restrict_le_split Y _ j fun _ =>
          ⟨hSp.mono (by omega) (hSp.map_E _ hη), E_E_apply _ _⟩).trans
          (mul_le_mul_of_nonneg_left (norm_sq_E_apply_le _ _) (sq_nonneg β))
      have h2 : ∑ r, pathMass (Y' r) ((E Val _ j.1).toEuclideanLin
          ((ctrl (Q r)).toEuclideanLin (η j))) (restrict t G j) ≤ β ^ 2 * ‖η j‖ ^ 2 := by
        rw [← hnorm (η j), Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        exact (hS.pathMass_restrict_le_split _ _ j fun _ =>
          ⟨hSp.mono (by omega) (hSp.map_E _ (hSp.map_ctrl hQ r hη)), E_E_apply _ _⟩).trans
          (mul_le_mul_of_nonneg_left (norm_sq_E_apply_le _ _) (sq_nonneg β))
      linarith
    -- fact 2: the split vectors weigh at most `k ‖φ‖²`
    have hsum_η : ∑ j : X × X, ‖η j‖ ^ 2 ≤ k * ‖φ‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [hη]
      simp only [toEuclideanLin_comm_apply (R_commute_onDevice _ _)]
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun w _ => sum_norm_sq_A_le hQ _).trans (hSp.sum_R hφ)
    have hneed : need (q + 1) k = 4 + need q (k + 1) := by simp [need, hk0]
    have hW : (splitWeight (q + 1) k : ℝ) = 2 * k + splitWeight q (k + 1) := by
      simp [splitWeight]
    rw [hY φ G, hneed, hW]
    refine (Finset.sum_le_sum fun r _ => key r).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm]
    have hpieces : ∑ r, ∑ i', pathMass (Y' r) (π' r i') (restrict t G (tag' i')) ≤
        ∑ i, pathMass Y (π i) (restrict t G (tag i)) + 2 * β ^ 2 * (k * ‖φ‖ ^ 2) := by
      rw [Finset.sum_comm, Fintype.sum_sum_type]
      simp only [π', tag', Sum.elim_inl, Sum.elim_inr, hrest]
      refine add_le_add le_rfl ?_
      rw [Fintype.sum_prod_type]
      calc ∑ j : X × X, ∑ b : Bool, ∑ r, pathMass (Y' r) (π' r (.inr (j, b))) (restrict t G j)
          = ∑ j : X × X, ∑ r, ∑ b : Bool, pathMass (Y' r) (π' r (.inr (j, b)))
              (restrict t G j) := Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ ≤ ∑ j : X × X, 2 * (β ^ 2 * ‖η j‖ ^ 2) := Finset.sum_le_sum fun j _ => hnew j
        _ = 2 * β ^ 2 * ∑ j : X × X, ‖η j‖ ^ 2 := by rw [Finset.mul_sum]; ring_nf
        _ ≤ 2 * β ^ 2 * (k * ‖φ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_η (by positivity)
    have hn : (0 : ℝ) ≤ ((m + 4 : ℕ) : ℝ) + need q (k + 1) := by positivity
    calc (((m + 4 : ℕ) : ℝ) + need q (k + 1)) * (∑ r, ∑ i', pathMass (Y' r) (π' r i')
          (restrict t G (tag' i')) + β ^ 2 * (1 + splitWeight q (k + 1)) * ‖φ‖ ^ 2)
        ≤ (((m + 4 : ℕ) : ℝ) + need q (k + 1)) * (∑ i, pathMass Y (π i) (restrict t G (tag i)) +
            2 * β ^ 2 * (k * ‖φ‖ ^ 2) + β ^ 2 * (1 + splitWeight q (k + 1)) * ‖φ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hn
      _ = _ := by push_cast; ring

/-- **The invariant holds for every table-local family.** -/
theorem eq4Inv_of_tableLocal (hS : Eq4Setup Sp K t G Γ β) {q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (h : TableLocal Ref q Y) :
    Eq4Inv Sp K t G β q Y := by
  induction h with
  | pure a => exact eq4Inv_pure hS _ a
  | mono hq _ ih => exact eq4Inv_mono hS hq ih
  | sample k cont _ ih =>
    refine eq4Inv_device hS (fun _ : Fin (k + 1) =>
      ((((√((k : ℝ) + 1))⁻¹ : ℝ) : ℂ) • (1 : Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)))
      (fun u => ?_) (fun φ s => ?_) ih
    · have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      simp only [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hk.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    · rw [pathMass_sample]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      rw [onDevice, Matrix.smul_kronecker, one_kronecker_one,
        map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, pathMass_smul,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk]
  | measure w cont _ ih =>
    exact eq4Inv_device hS (placedOutcome Ref w) (sum_norm_sq_placedOutcome w)
      (fun φ s => pathMass_measure w cont φ s) ih
  | same w U cont _ ih =>
    refine eq4Inv_device hS (fun _ : Unit => placedGate Ref w U)
      (fun u => by simp [norm_sq_placedGate]) (fun φ s => ?_) fun _ => ih
    rw [pathMass_same, Fintype.sum_unique]
  | query w U A hU cont _ ih =>
    refine eq4Inv_kraus hS hU (fun φ s => ?_) fun _ => ih
    rw [pathMass_query, Fintype.sum_unique]
  | read x cont _ ih =>
    exact eq4Inv_kraus hS (isLocalKraus_read x) (fun φ s => pathMass_read x cont φ s) ih

/-- **The abstract eq. (4)**: for a table-local family with at most `Q ≤ K` queries and reads,
from the purified state of `ψ`, `p(Y, ψ ⊗ |+⟩^X, G) ≤ L_Q β² ‖ψ‖²`. -/
theorem pathMass_allPlus_le (hS : Eq4Setup Sp K t G Γ β) {Q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (h : TableLocal Ref Q Y) (hQK : Q ≤ K)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ : Sp 0 (allPlus ψ)) :
    pathMass Y (allPlus ψ) G ≤ freshLoss Q * β ^ 2 * ‖ψ‖ ^ 2 := by
  have key := eq4Inv_of_tableLocal hS h 0 (by omega) _ hψ Empty Empty.elim Empty.elim 0
    (fun p _ => by rw [Bmat, toEuclideanLin_mul_apply, R_allPlus, map_zero]; simp)
    (fun p => by simp)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, CharP.cast_eq_zero,
    norm_allPlus] at key
  refine key.trans_eq ?_
  rw [freshLoss]
  ring

/-- **Eq. (4) for the runs**: the mean over a uniform table of the expected final score of the
runs `Y T` from a unit vector `ψ` is at most `L_Q β²`. -/
theorem expect_score_le [Fintype α] (hS : Eq4Setup Sp K t G Γ β) {Q : ℕ}
    {Y : Table Val → ProbOracleComp (ClosedPorts V) α} (h : TableLocal Ref Q Y) (hQK : Q ≤ K)
    (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) (hψ1 : ‖ψ‖ = 1) (hψ : Sp 0 (allPlus ψ)) :
    (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ b, G b T *
      ((ProbOracleComp.runWith (closedHandler V) (Y T) (pureDeviceState ψ hψ1)).map Prod.fst
        b).toReal ≤ freshLoss Q * β ^ 2 := by
  rw [← pathMass_allPlus_eq_expect]
  simpa [hψ1] using pathMass_allPlus_le hS h hQK ψ hψ

end Eq4

/-! ### The split bound -/

section Sparse

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)] {D : Type} [Fintype D] [DecidableEq D]

/-- The split bound with constant `β` on the `K`-sparse vectors, for every register `D`. Fact 6
(`OuterCell.lean`) gives it with `β = √ε + √(K / κ)` under (H2). -/
def SplitBound (Γ : X → X → Table Val → ℝ) (β : ℝ) (K : ℕ) : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] (z w : X) (ξ : EuclideanSpace ℂ (D × Table Val)),
    z ≠ w → Sparse K ξ → (E Val D z).toEuclideanLin ξ = ξ →
      ∑ T, Γ z w T * ‖slice ξ T‖ ^ 2 ≤ β ^ 2 * ‖ξ‖ ^ 2

end Sparse

end Cslib.Crypto.Protocols.UC.Quantum.FreshPair
