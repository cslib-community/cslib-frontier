/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Quantum.Controlled
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
public import CslibFrontier.Computability.QueryComplexity.Quantum.Polynomial
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Measurement.Restrict
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Ring

/-!
# Classical-oracle polynomial barrier for `QMA`

The polynomial method of [Beals, Buhrman, Cleve, Mosca, de Wolf][BealsBuhrmanCleveMoscaDeWolf2001]
shows that the acceptance probability of any `T`-query quantum algorithm accessing a
classical Boolean oracle `x : Fin N → Bool` is a real multilinear polynomial of degree at most
`2T` in `x`. Applied to a `QMA` verifier with a fixed quantum witness `ψ`, this yields a real
polynomial `x ↦ p_ψ(x)` of degree at most `2T` bounded in `[0, 1]`, and acceptance is the
Hermitian quadratic form `⟨ψ, M_x ψ⟩` of a `2^m × 2^m` acceptance POVM matrix `M_x` whose entries
all lie in `lowDegree ℂ (Fin N) (2 * T)`. Every yes-instance of a classical-oracle promise problem
decided by a `T`-query `QMA` verifier therefore admits a real degree-`2T`, `[0, 1]`-valued
certificate polynomial separating it from all no-instances.

We prove this barrier in both the canonical query model (`Cslib.Quantum.run`) and the uniform
unitary-oracle verifier model (`Cslib.Quantum.UnitaryOracleCircuit`,
`Cslib.Quantum.UniformUnitaryOracleVerifierFamily`) via `Cslib.Quantum.bitTableUnitaryOracle`, and
record the open classical-oracle separation problem `Cslib.Complexity.OpenClassicalOracleQMAvsQCMA`.

## Main definitions

* `Cslib.Quantum.classicalOracleQmaAcceptMatrix`: Hermitian acceptance POVM matrix `M_x`.
* `Cslib.Quantum.bitTablePerm`, `Cslib.Quantum.bitTableUnitaryOracle`: involutive `(n + 1)`-qubit
  coherent XOR embedding of `f : (Fin n → Bool) → Bool` into `UnitaryOracle`.
* `Cslib.Complexity.OpenClassicalOracleQMAvsQCMA`: open classical-oracle `QMA` vs `QCMA` gap.

## Main results

* `Cslib.BitString.conj_mem_lowDegree`, `Cslib.BitString.norm_sq_mem_lowDegree`,
  `Cslib.BitString.ite_bit_mem_lowDegree`, `Cslib.BitString.lowDegree_reindex`.
* `Cslib.Quantum.classicalOracleQmaAcceptMatrix_entry_mem_lowDegree`,
  `Cslib.Quantum.classicalOracle_qma_acceptProb_eq_quadForm`,
  `Cslib.Quantum.classicalOracle_qma_yes_certificate_poly`.
* `Cslib.Quantum.bitTableUnitaryOracle_inv`,
  `Cslib.Quantum.bitTableUnitaryOracle_eq_languageUnitaryOracle`,
  `Cslib.Quantum.bitTableUnitaryOracle_amplitude_mem_lowDegree`,
  `Cslib.Quantum.bitTableUnitaryOracle_measureProb_mem_lowDegree`,
  `Cslib.Quantum.bitTableUnitaryOracle_qma_witness_poly_degree_le`,
  `Cslib.Quantum.bitTableUnitaryOracle_qma_yes_certificate_poly`.
* `Cslib.Quantum.bitTableUnitaryOracle_approxDegree_le_two_mul`,
  `Cslib.Quantum.bitTableUnitaryOracle_blockSensitivity_le_sixteen_mul_sq`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
  (open classical-oracle `QMA` vs `QCMA` problem)
* [R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf, *Quantum lower bounds by
  polynomials*][BealsBuhrmanCleveMoscaDeWolf2001]
-/

public section

open scoped NNReal

namespace Cslib

/-! ### Complex conjugation, branching, and reindexing for `lowDegree` -/

namespace BitString

open Finset

variable {ι κ : Type*} {D : ℕ}

/-- **Complex conjugation preserves `lowDegree`**: if `f` has degree at most `D`, then its
pointwise complex conjugate `x ↦ star (f x)` also has degree at most `D`. -/
theorem conj_mem_lowDegree {f : (ι → Bool) → ℂ} (hf : f ∈ lowDegree ℂ ι D) :
    (fun x => star (f x)) ∈ lowDegree ℂ ι D := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rw [show (fun x => star (monomial ℂ S x)) = monomial ℂ S from funext fun x => by
      rw [monomial_apply]; split_ifs <;> simp]
    exact monomial_mem_lowDegree hS
  | zero =>
    rw [show (fun x : ι → Bool => star ((0 : (ι → Bool) → ℂ) x)) = fun _ => 0 from
      funext fun _ => star_zero ℂ]
    exact const_mem_lowDegree D 0
  | add g h _ _ hg hh =>
    rw [show (fun x => star ((g + h) x)) = (fun x => star (g x)) + (fun x => star (h x)) from
      funext fun x => star_add (g x) (h x)]
    exact Submodule.add_mem _ hg hh
  | smul c g _ hg =>
    rw [show (fun x => star ((c • g) x)) = star c • (fun x => star (g x)) from
      funext fun x => by simp only [Pi.smul_apply, smul_eq_mul, star_mul']]
    exact Submodule.smul_mem _ (star c) hg

/-- The squared modulus of a complex function of degree at most `D` is a real function of degree
at most `2 * D`. -/
theorem norm_sq_mem_lowDegree {f : (ι → Bool) → ℂ} (hf : f ∈ lowDegree ℂ ι D) :
    (fun x => ‖f x‖ ^ 2) ∈ lowDegree ℝ ι (2 * D) := by
  have hEq : (fun x => ‖f x‖ ^ 2) = (fun x => (f x).re) ^ 2 + (fun x => (f x).im) ^ 2 :=
    funext fun x => by
      simp only [Pi.add_apply, Pi.pow_apply, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hEq]
  exact Submodule.add_mem _
    (pow_mem_lowDegree (re_mem_lowDegree hf) 2) (pow_mem_lowDegree (im_mem_lowDegree hf) 2)

/-- Branching on a single coordinate `x i` raises polynomial degree by at most `1`. -/
theorem ite_bit_mem_lowDegree {R : Type*} [CommRing R] (i : ι) {g h : (ι → Bool) → R}
    (hg : g ∈ lowDegree R ι D) (hh : h ∈ lowDegree R ι D) :
    (fun x => if x i then g x else h x) ∈ lowDegree R ι (D + 1) := by
  have hEq : (fun x => if x i then g x else h x) =
      (fun x => bitVal R (x i)) * g + (1 - fun x => bitVal R (x i)) * h :=
    funext fun x => by
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
      cases x i <;> simp [bitVal]
  rw [hEq, Nat.add_comm D 1]
  exact Submodule.add_mem _
    (mul_mem_lowDegree (bitVal_mem_lowDegree (R := R) i) hg)
    (mul_mem_lowDegree (one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := R) i)) hh)

/-- Reindexing the coordinate type along an equivalence preserves `lowDegree`. -/
theorem lowDegree_reindex {R : Type*} [CommRing R] (e : ι ≃ κ) {p : (ι → Bool) → R}
    (hp : p ∈ lowDegree R ι D) :
    (fun x : κ → Bool => p (x ∘ e)) ∈ lowDegree R κ D := by
  induction hp using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hEq : (fun x : κ → Bool => monomial R S (x ∘ e)) = monomial R (S.map e.toEmbedding) :=
      funext fun x => by
        simp only [monomial, Finset.prod_map, Function.comp_apply, Equiv.coe_toEmbedding]
    rw [hEq]
    exact monomial_mem_lowDegree (by rw [Finset.card_map]; exact hS)
  | zero => exact const_mem_lowDegree D 0
  | add g h _ _ hg hh => exact Submodule.add_mem _ hg hh
  | smul c g _ hg => exact Submodule.smul_mem _ c hg

end BitString

/-! ### Canonical query-model `QMA` polynomial barrier -/

namespace Quantum

open Finset BitString Matrix QueryComplexity

section QueryModelQMA

variable {N m : ℕ} {W : Type*} [Fintype W]

private theorem run_add (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₁ ψ₂ : State N W)
    (x : Fin N → Bool) (t : ℕ) :
    run U (ψ₁ + ψ₂) x t = run U ψ₁ x t + run U ψ₂ x t := by
  induction t with
  | zero => exact map_add (U 0) ψ₁ ψ₂
  | succ t ih => simp only [run, ih, map_add]

private theorem run_smul (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (c : ℂ) (ψ : State N W)
    (x : Fin N → Bool) (t : ℕ) :
    run U (c • ψ) x t = c • run U ψ x t := by
  induction t with
  | zero => exact map_smul (U 0) c ψ
  | succ t ih => simp only [run, ih, map_smul]

private theorem run_sum {α : Type*} (s : Finset α) (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    (f : α → State N W) (x : Fin N → Bool) (t : ℕ) :
    run U (∑ a ∈ s, f a) x t = ∑ a ∈ s, run U (f a) x t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    induction t with
    | zero => exact map_zero (U 0)
    | succ t ih => simp only [run, ih, map_zero]
  | insert a s ha ih => rw [sum_insert ha, run_add, ih, sum_insert ha]

private theorem inner_projOutcomes_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (φ ψ : EuclideanSpace ℂ ι) :
    inner ℂ (projOutcomes (· ∈ S) φ) (projOutcomes (· ∈ S) ψ) =
      ∑ p ∈ S, star (φ.ofLp p) * ψ.ofLp p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← sum_subset (subset_univ S)]
  · exact sum_congr rfl fun p hp => by
      simp only [Pi.star_apply, projOutcomes_apply, hp, ↓reduceIte, mul_comm]
  · exact fun p _ hp => by simp only [Pi.star_apply, projOutcomes_apply, hp, ↓reduceIte, zero_mul]

/-- For any unit quantum witness `ψ`, the query-model acceptance probability lies in `[0, 1]`. -/
private theorem classicalOracle_qma_witness_acceptProb_mem_Icc
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) {ψ : Qubits m} (hψ : ‖ψ‖ = 1) (x : Fin N → Bool) :
    0 ≤ measureProb (run U (init ψ) x T) S ∧ measureProb (run U (init ψ) x T) S ≤ 1 := by
  refine ⟨measureProb_nonneg _ _, ?_⟩
  have hle := measureProb_le_measureProb_univ (run U (init ψ) x T) S
  rwa [measureProb_univ, norm_run, init.norm_map, hψ, one_pow] at hle

/-- **Acceptance POVM matrix of a classical-oracle `QMA` verifier** in the canonical query model:
its `(a, b)` entry is `⟪P_S (run U (init |a⟩) x T), P_S (run U (init |b⟩) x T)⟫`. -/
@[expose] noncomputable def classicalOracleQmaAcceptMatrix [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (x : Fin N → Bool) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  fun a b =>
    inner ℂ (projOutcomes (· ∈ S) (run U (init (ket a)) x T))
      (projOutcomes (· ∈ S) (run U (init (ket b)) x T))

/-- Entry formula for `classicalOracleQmaAcceptMatrix` as a sum over `S`. -/
theorem classicalOracleQmaAcceptMatrix_apply [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (x : Fin N → Bool) (a b : Fin m → Bool) :
    classicalOracleQmaAcceptMatrix U init T S x a b =
      ∑ p ∈ S, star ((run U (init (ket a)) x T).ofLp p) *
        (run U (init (ket b)) x T).ofLp p :=
  inner_projOutcomes_mem S _ _

/-- The acceptance POVM matrix `M_x` is Hermitian for every oracle `x`. -/
theorem classicalOracleQmaAcceptMatrix_isHermitian [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (x : Fin N → Bool) :
    (classicalOracleQmaAcceptMatrix U init T S x).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, classicalOracleQmaAcceptMatrix]
  exact inner_conj_symm _ _

/-- **Every entry of the acceptance POVM matrix `M_x` has degree at most `2T`** in the classical
oracle `x` (following [Beals, Buhrman, Cleve, Mosca, de Wolf][BealsBuhrmanCleveMoscaDeWolf2001],
applied entrywise on the basis runs `run U (init |a⟩) x T`). -/
theorem classicalOracleQmaAcceptMatrix_entry_mem_lowDegree [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (a b : Fin m → Bool) :
    (fun x => classicalOracleQmaAcceptMatrix U init T S x a b) ∈
      lowDegree ℂ (Fin N) (2 * T) := by
  have hEq : (fun x => classicalOracleQmaAcceptMatrix U init T S x a b) =
      ∑ p ∈ S,
        (fun x => star ((run U (init (ket a)) x T).ofLp p)) *
          (fun x => (run U (init (ket b)) x T).ofLp p) :=
    funext fun x => by rw [classicalOracleQmaAcceptMatrix_apply, Finset.sum_apply]; rfl
  rw [hEq]
  refine sum_mem_lowDegree S fun p _ => ?_
  have hprod := mul_mem_lowDegree
    (conj_mem_lowDegree (amplitude_mem_lowDegree U (init (ket a)) T p))
    (amplitude_mem_lowDegree U (init (ket b)) T p)
  rwa [← two_mul T] at hprod

/-- **Quadratic-form representation of acceptance probability**: `measureProb (run U (init ψ) x T)`
equals the real part of `∑ a, ∑ b, star (ψ a) * M_x a b * ψ b`. -/
theorem classicalOracle_qma_acceptProb_eq_quadForm [DecidableEq W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) (ψ : Qubits m) (x : Fin N → Bool) :
    measureProb (run U (init ψ) x T) S =
      (∑ a, ∑ b, star (ψ.ofLp a) * classicalOracleQmaAcceptMatrix U init T S x a b *
        ψ.ofLp b).re := by
  have hexpand : projOutcomes (· ∈ S) (run U (init ψ) x T) =
      ∑ a : Fin m → Bool, ψ.ofLp a • projOutcomes (· ∈ S) (run U (init (ket a)) x T) := by
    conv_lhs => rw [← sum_smul_ket ψ]
    rw [map_sum, run_sum, map_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul, run_smul, map_smul]
  have hcomplex : (measureProb (run U (init ψ) x T) S : ℂ) =
      ∑ a, ∑ b, star (ψ.ofLp a) * classicalOracleQmaAcceptMatrix U init T S x a b *
        ψ.ofLp b := by
    have hnorm : (measureProb (run U (init ψ) x T) S : ℂ) =
        inner ℂ (projOutcomes (· ∈ S) (run U (init ψ) x T))
          (projOutcomes (· ∈ S) (run U (init ψ) x T)) := by
      rw [inner_self_eq_norm_sq_to_K, ← norm_projOutcomes_sq_mem, Complex.ofReal_pow]
      rfl
    rw [hnorm, hexpand, sum_inner]
    refine sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp only [classicalOracleQmaAcceptMatrix, starRingEnd_apply]
    ring
  rw [← hcomplex, Complex.ofReal_re]

/-- **Query-model yes-instance certificate polynomial**: if a `T`-query `QMA` verifier decides a
promise `(Yes, No)` on `Fin N → Bool` with completeness `c` and soundness `s`, then every `x ∈ Yes`
admits a real polynomial `p ∈ lowDegree ℝ (Fin N) (2 * T)` bounded in `[0, 1]` with `c ≤ p x` and
`p y ≤ s` for all `y ∈ No`. -/
theorem classicalOracle_qma_yes_certificate_poly
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (init : Qubits m →ₗᵢ[ℂ] State N W)
    (T : ℕ) (S : Finset (Fin N × Bool × W)) {Yes No : Set (Fin N → Bool)} {c s : ℝ}
    (hYes : ∀ x ∈ Yes, ∃ ψ : Qubits m, ‖ψ‖ = 1 ∧ c ≤ measureProb (run U (init ψ) x T) S)
    (hNo : ∀ y ∈ No, ∀ ψ : Qubits m, ‖ψ‖ = 1 → measureProb (run U (init ψ) y T) S ≤ s)
    {x : Fin N → Bool} (hx : x ∈ Yes) :
    ∃ p : (Fin N → Bool) → ℝ,
      p ∈ lowDegree ℝ (Fin N) (2 * T) ∧ (∀ y, 0 ≤ p y ∧ p y ≤ 1) ∧ c ≤ p x ∧
        ∀ y ∈ No, p y ≤ s := by
  obtain ⟨ψ, hψ, hc⟩ := hYes x hx
  exact ⟨fun y => measureProb (run U (init ψ) y T) S,
    measureProb_run_mem_lowDegree U (init ψ) T S,
    fun y => classicalOracle_qma_witness_acceptProb_mem_Icc U init T S hψ y,
    hc, fun y hy => hNo y hy ψ hψ⟩

end QueryModelQMA

/-! ### Classical truth tables as involutive unitary oracles -/

section BitTableUnitaryOracle

/-- The `(n + 1)`-qubit coherent XOR permutation `|q, b⟩ ↦ |q, b ^^ f q⟩` induced by a Boolean
truth table `f : (Fin n → Bool) → Bool`. -/
@[expose] def bitTablePerm (n : ℕ) (f : (Fin n → Bool) → Bool) :
    Equiv.Perm (Fin (n + 1) → Bool) :=
  let step : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) := fun z =>
    Function.update z (Fin.last n) (z (Fin.last n) ^^ f (Fin.init z))
  have hinv : Function.Involutive step := fun z => by
    have hinit : Fin.init (step z) = Fin.init z := funext fun i => by
      simp only [Fin.init, step, Function.update_of_ne (Fin.castSucc_ne_last i)]
    funext j
    by_cases hj : j = Fin.last n
    · subst hj
      simp only [step, Function.update_self, hinit]
      cases z (Fin.last n) <;> cases f (Fin.init z) <;> rfl
    · simp only [step, Function.update_of_ne hj]
  ⟨step, step, hinv, hinv⟩

@[simp] theorem bitTablePerm_apply (n : ℕ) (f : (Fin n → Bool) → Bool) (z : Fin (n + 1) → Bool) :
    bitTablePerm n f z = Function.update z (Fin.last n) (z (Fin.last n) ^^ f (Fin.init z)) :=
  rfl

theorem bitTablePerm_involutive (n : ℕ) (f : (Fin n → Bool) → Bool) :
    Function.Involutive (bitTablePerm n f) :=
  (bitTablePerm n f).left_inv

@[simp] theorem bitTablePerm_symm (n : ℕ) (f : (Fin n → Bool) → Bool) :
    (bitTablePerm n f).symm = bitTablePerm n f :=
  rfl

/-- Embed a Boolean truth table `f : (Fin n → Bool) → Bool` into `UnitaryOracle`: at arity `n + 1`
it applies `Gate.ofPerm (bitTablePerm n f)`, and at every other arity it acts as `1`. -/
@[expose] noncomputable def bitTableUnitaryOracle (n : ℕ) (f : (Fin n → Bool) → Bool) :
    UnitaryOracle := fun k =>
  if h : k = n + 1 then h ▸ Gate.ofPerm (bitTablePerm n f) else 1

@[simp] theorem bitTableUnitaryOracle_self (n : ℕ) (f : (Fin n → Bool) → Bool) :
    bitTableUnitaryOracle n f (n + 1) = Gate.ofPerm (bitTablePerm n f) := by
  simp only [bitTableUnitaryOracle, ↓reduceDIte]

@[simp] theorem bitTableUnitaryOracle_ne (n : ℕ) (f : (Fin n → Bool) → Bool) {k : ℕ}
    (hk : k ≠ n + 1) :
    bitTableUnitaryOracle n f k = 1 := by
  simp only [bitTableUnitaryOracle, hk, ↓reduceDIte]

/-- Every gate in `bitTableUnitaryOracle n f` is its own inverse. -/
theorem bitTableUnitaryOracle_inv (n : ℕ) (f : (Fin n → Bool) → Bool) (k : ℕ) :
    (bitTableUnitaryOracle n f k)⁻¹ = bitTableUnitaryOracle n f k := by
  by_cases hk : k = n + 1
  · subst hk
    rw [bitTableUnitaryOracle_self]
    refine inv_eq_of_mul_eq_one_right (Subtype.ext (Matrix.ext fun y x => ?_))
    rw [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply]
    simp only [Gate.ofPerm_apply]
    rw [Finset.sum_eq_single (bitTablePerm n f x)]
    · rw [bitTablePerm_involutive n f x]; by_cases hyx : y = x <;> simp [hyx]
    · exact fun z _ hz => by simp only [hz, ↓reduceIte, mul_zero]
    · exact fun hmem => absurd (mem_univ _) hmem
  · rw [bitTableUnitaryOracle_ne n f hk, inv_one]

/-- On positive query width `0 < n`, `bitTableUnitaryOracle n f` agrees with
`languageUnitaryOracle A` at arity `n + 1` whenever `f` agrees with `languageOracleBit A`. -/
theorem bitTableUnitaryOracle_eq_languageUnitaryOracle {n : ℕ} (hn : 0 < n)
    (A : Set (List Bool)) {f : (Fin n → Bool) → Bool}
    (hf : ∀ q, f q = languageOracleBit A q) :
    bitTableUnitaryOracle n f (n + 1) = languageUnitaryOracle A (n + 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [bitTableUnitaryOracle_self, languageUnitaryOracle_apply]
  congr 1; ext z j
  simp only [bitTablePerm_apply, languageUnitaryPerm, Equiv.coe_fn_mk, hf]

/-- On circuits whose oracle calls all have arity `< 2` or `n + 1`, `bitTableUnitaryOracle n f`
produces the exact same circuit as `languageUnitaryOracle A` when `f` agrees with
`languageOracleBit A`. -/
theorem toCircuit_bitTableUnitaryOracle_eq_languageUnitaryOracle {n W : ℕ} (hn : 0 < n)
    (A : Set (List Bool)) {f : (Fin n → Bool) → Bool}
    (hf : ∀ q, f q = languageOracleBit A q) {codes : UnitaryOracleCircuit}
    (hcodes : ∀ q, UnitaryOracleGateCode.query q ∈ codes →
      q.wires.length < 2 ∨ q.wires.length = n + 1) :
    UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes =
      UnitaryOracleCircuit.toCircuit W (languageUnitaryOracle A) codes := by
  refine UnitaryOracleCircuit.toCircuit_congr fun q hq => ?_
  rcases hcodes q hq with hlt | heq
  · rw [bitTableUnitaryOracle_ne n f (by omega), languageUnitaryOracle_apply]
    have hperm : languageUnitaryPerm A q.wires.length = Equiv.refl _ := by
      rcases hlen : q.wires.length with _ | _ | _ <;> [rfl; rfl; omega]
    rw [hperm]
    exact Subtype.ext (Matrix.ext fun y x => by
      rw [Submonoid.coe_one, Matrix.one_apply, Gate.ofPerm_apply, Equiv.refl_apply])
  · rw [heq, bitTableUnitaryOracle_eq_languageUnitaryOracle hn A hf]

end BitTableUnitaryOracle

/-! ### Polynomial degree barrier for `UnitaryOracleCircuit` and uniform `QMA` verifiers -/

section UnitaryOraclePolynomialBarrier

private theorem eval_const_placedGate_mem_lowDegree {n W d : ℕ} (pg : PlacedGate W)
    (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f => (pg.eval (ψ f)).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d := by
  have hEq : (fun f => (pg.eval (ψ f)).ofLp y) =
      ∑ x : Fin W → Bool, (pg.matrix : Matrix _ _ ℂ) y x • fun f => (ψ f).ofLp x :=
    funext fun f => by
      simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
  rw [hEq]
  exact sum_mem_lowDegree univ fun x _ => Submodule.smul_mem _ _ (hψ x)

/-- Any single-qubit controlled XOR `z ↦ update z t (z t ^^ p z)` whose predicate `p` does not
depend on qubit `t` is involutive, so a placed gate implementing it on basis states acts by
branching on `p y`. -/
private theorem eval_placed_bitFlip_apply {W : ℕ} (pg : PlacedGate W) (t : Fin W)
    (p : (Fin W → Bool) → Bool) (hp : ∀ z b, p (Function.update z t b) = p z)
    (hket : ∀ x, pg.eval (ket x) = ket (Function.update x t (x t ^^ p x)))
    (φ : Qubits W) (y : Fin W → Bool) :
    (pg.eval φ).ofLp y =
      if p y then φ.ofLp (Function.update y t (!y t)) else φ.ofLp y := by
  have hinv : Function.Involutive (fun z : Fin W → Bool => Function.update z t (z t ^^ p z)) := by
    intro z; funext j; dsimp only
    by_cases hj : j = t
    · subst hj; rw [Function.update_self, Function.update_self, hp]
      cases z j <;> cases p z <;> rfl
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  rw [PlacedGate.eval_apply_of_involutive pg hinv hket]
  cases hpy : p y
  · simp only [Bool.xor_false, Function.update_eq_self, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.xor_true, ↓reduceIte]

private theorem eval_bitTableGate_apply {n W : ℕ} (f : (Fin n → Bool) → Bool)
    (A : Fin (n + 1) ↪ Fin W) (φ : Qubits W) (y : Fin W → Bool) :
    ((PlacedGate.mk (n + 1) (Gate.ofPerm (bitTablePerm n f)) A).eval φ).ofLp y =
      if f (Fin.init (y ∘ A)) then
        φ.ofLp (Function.update y (A (Fin.last n)) (!y (A (Fin.last n))))
      else φ.ofLp y := by
  refine eval_placed_bitFlip_apply _ (A (Fin.last n)) (fun z => f (Fin.init (z ∘ A)))
    (fun z b => congrArg f (funext fun i => by
      simp only [Fin.init, Function.comp_apply,
        Function.update_of_ne (fun h => Fin.castSucc_ne_last i (A.injective h))]))
    (fun x => ?_) φ y
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1; rw [Equiv.symm_apply_eq]; apply Prod.ext
  · funext i
    simp only [splitEquiv_apply_fst, Function.comp_apply, bitTablePerm_apply]
    by_cases hi : i = Fin.last n
    · subst hi; simp only [Function.update_self]
    · simp only [Function.update_of_ne hi,
        Function.update_of_ne (fun h => hi (A.injective h)), Function.comp_apply]
  · funext ⟨j, hj⟩
    simp only [splitEquiv_apply_snd,
      Function.update_of_ne (fun h => hj ⟨Fin.last n, h.symm⟩)]

private theorem eval_controlled_bitTableGate_apply {n W : ℕ} (f : (Fin n → Bool) → Bool)
    (A : Fin (n + 2) ↪ Fin W) (φ : Qubits W) (y : Fin W → Bool) :
    ((PlacedGate.mk (n + 2) (Gate.controlledGate (Gate.ofPerm (bitTablePerm n f))) A).eval
        φ).ofLp y =
      if y (A 0) then
        if f (Fin.init (Fin.tail (y ∘ A))) then
          φ.ofLp (Function.update y (A (Fin.last (n + 1))) (!y (A (Fin.last (n + 1)))))
        else φ.ofLp y
      else φ.ofLp y := by
  let t : Fin W := A (Fin.last (n + 1))
  let p : (Fin W → Bool) → Bool := fun z => z (A 0) && f (Fin.init (Fin.tail (z ∘ A)))
  have h0ne : A 0 ≠ t := fun h => by
    have hval := congrArg Fin.val (A.injective h)
    simp only [Fin.val_zero, Fin.val_last] at hval; omega
  have hp (z : Fin W → Bool) (b : Bool) : p (Function.update z t b) = p z := by
    dsimp only [p]; rw [Function.update_of_ne h0ne]; congr 2; funext i
    have hne : A i.castSucc.succ ≠ t := fun h => by
      have hval := congrArg Fin.val (A.injective h)
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hval; omega
    simp only [Fin.init, Fin.tail, Function.comp_apply, Function.update_of_ne hne]
  have hket (x : Fin W → Bool) :
      (PlacedGate.mk (n + 2) (Gate.controlledGate (Gate.ofPerm (bitTablePerm n f))) A).eval
          (ket x) =
        ket (Function.update x t (x t ^^ p x)) := by
    ext z
    rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]; dsimp only
    rw [Gate.controlledGate_apply, ket_apply]
    by_cases hoff : ∀ j, (¬∃ i, A i = j) → z j = x j
    · rw [ite_eq_left hoff]
      by_cases h0 : z (A 0) = x (A 0)
      · rw [ite_eq_right (show ¬((z ∘ A) 0 ≠ (x ∘ A) 0) from not_not.mpr h0)]
        cases hx0 : x (A 0)
        · have hp0 : p x = false := by simp only [p, hx0, Bool.false_and]
          simp only [hp0, Bool.xor_false, Function.update_eq_self, Function.comp_apply, hx0,
            ↓reduceIte]
          refine if_congr ⟨fun hcomp => funext fun j => ?_, fun hzx => hzx ▸ rfl⟩ rfl rfl
          by_cases hj : ∃ i, A i = j
          · obtain ⟨i, rfl⟩ := hj; exact congrFun hcomp i
          · exact hoff j hj
        · simp only [Function.comp_apply, hx0, Bool.true_eq_false, ↓reduceIte, Gate.ofPerm_apply]
          have htailEq (k : Fin (n + 1)) :
              Function.update x t (x t ^^ p x) (A k.succ) =
                bitTablePerm n f (Fin.tail (x ∘ A)) k := by
            rw [bitTablePerm_apply]
            by_cases hkl : k = Fin.last n
            · subst hkl
              have hl : A (Fin.last n).succ = t := congrArg A (Fin.succ_last n)
              rw [hl, Function.update_self, Function.update_self]
              simp only [p, hx0, Bool.true_and, Fin.tail, Function.comp_apply, hl]
            · have hne : A k.succ ≠ t := fun h => by
                have hval := congrArg Fin.val (A.injective h)
                simp only [Fin.val_succ, Fin.val_last] at hval
                exact hkl (Fin.ext (by simp only [Fin.val_last]; omega))
              rw [Function.update_of_ne hne, Function.update_of_ne hkl]; rfl
          refine if_congr ⟨fun htail => funext fun j => ?_, fun hzx => funext fun k => ?_⟩ rfl rfl
          · by_cases hj : ∃ i, A i = j
            · obtain ⟨i, rfl⟩ := hj
              refine Fin.cases ?_ (fun k => (htailEq k).symm ▸ congrFun htail k) i
              rw [Function.update_of_ne h0ne, h0]
            · rw [hoff j hj, Function.update_of_ne (fun h => hj ⟨Fin.last (n + 1), h.symm⟩)]
          · exact hzx ▸ htailEq k
      · rw [ite_eq_left (show (z ∘ A) 0 ≠ (x ∘ A) 0 from h0), ite_eq_right]
        exact fun hzx => h0 (by rw [hzx, Function.update_of_ne h0ne])
    · rw [ite_eq_right hoff, ite_eq_right]
      exact fun hzx => hoff fun j hj => by
        rw [hzx, Function.update_of_ne (fun h => hj ⟨Fin.last (n + 1), h.symm⟩)]
  rw [eval_placed_bitFlip_apply _ t p hp hket φ y]
  dsimp only [p, t]
  by_cases hy0 : y (A 0) = true
  · simp only [hy0, Bool.true_and, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr hy0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem eval_bitTableUnitaryOracle_mem_lowDegree {n k W d : ℕ} (hk : k = n + 1)
    (A : Fin k ↪ Fin W) (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f => ((PlacedGate.mk k (bitTableUnitaryOracle n f k) A).eval (ψ f)).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (d + 1) := by
  subst hk
  have hEq :
      (fun f =>
        ((PlacedGate.mk (n + 1) (bitTableUnitaryOracle n f (n + 1)) A).eval (ψ f)).ofLp y) =
      fun f => if f (Fin.init (y ∘ A)) then
        (ψ f).ofLp (Function.update y (A (Fin.last n)) (!y (A (Fin.last n))))
      else (ψ f).ofLp y :=
    funext fun f => by rw [bitTableUnitaryOracle_self, eval_bitTableGate_apply]
  exact hEq ▸ ite_bit_mem_lowDegree (Fin.init (y ∘ A)) (hψ _) (hψ y)

private theorem eval_controlled_bitTableUnitaryOracle_mem_lowDegree {n k W d : ℕ} (hk : k = n + 1)
    (A : Fin (k + 1) ↪ Fin W) (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f =>
      ((PlacedGate.mk (k + 1) (Gate.controlledGate (bitTableUnitaryOracle n f k)) A).eval
        (ψ f)).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (d + 1) := by
  subst hk
  have hEq :
      (fun f =>
        ((PlacedGate.mk (n + 2) (Gate.controlledGate (bitTableUnitaryOracle n f (n + 1))) A).eval
          (ψ f)).ofLp y) =
      fun f => if y (A 0) then
        if f (Fin.init (Fin.tail (y ∘ A))) then
          (ψ f).ofLp (Function.update y (A (Fin.last (n + 1))) (!y (A (Fin.last (n + 1)))))
        else (ψ f).ofLp y
      else (ψ f).ofLp y :=
    funext fun f => by rw [bitTableUnitaryOracle_self, eval_controlled_bitTableGate_apply]
  rw [hEq]
  cases y (A 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact lowDegree_mono (Nat.le_succ d) (hψ y)
  · simp only [↓reduceIte]; exact ite_bit_mem_lowDegree (Fin.init (Fin.tail (y ∘ A))) (hψ _) (hψ y)

private theorem eval_queryCode_bitTableUnitaryOracle_mem_lowDegree {n W d : ℕ}
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed W)
    (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f => ((q.toPlacedGate (bitTableUnitaryOracle n f) hq).eval (ψ f)).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (d + if q.wires.length = n + 1 then 1 else 0) := by
  by_cases hlen : q.wires.length = n + 1
  · rw [ite_eq_left hlen]
    rcases q with ⟨inv, ctrl, wires⟩; dsimp only at hlen
    have hcore (f : (Fin n → Bool) → Bool) :
        (bif inv then (bitTableUnitaryOracle n f wires.length)⁻¹
          else bitTableUnitaryOracle n f wires.length) =
        bitTableUnitaryOracle n f wires.length := by
      cases inv <;> [rfl; exact bitTableUnitaryOracle_inv n f wires.length]
    cases ctrl with
    | none =>
      simpa only [UnitaryOracleQueryCode.toPlacedGate, hcore] using
        eval_bitTableUnitaryOracle_mem_lowDegree hlen (UnitaryOracleQueryCode.targetEmb hq) ψ hψ y
    | some c =>
      simpa only [UnitaryOracleQueryCode.toPlacedGate, hcore] using
        eval_controlled_bitTableUnitaryOracle_mem_lowDegree hlen
          (UnitaryOracleQueryCode.controlledEmb hq rfl) ψ hψ y
  · rw [ite_eq_right hlen, Nat.add_zero]
    have hconst (f : (Fin n → Bool) → Bool) :
        q.toPlacedGate (bitTableUnitaryOracle n f) hq = q.toPlacedGate (fun _ => 1) hq := by
      simp only [UnitaryOracleQueryCode.toPlacedGate, bitTableUnitaryOracle_ne n f hlen]
    simpa only [hconst] using
      eval_const_placedGate_mem_lowDegree (q.toPlacedGate (fun _ => 1) hq) ψ hψ y

private theorem bitTableUnitaryOracle_amplitude_mem_lowDegree_of_state {n W d : ℕ}
    (codes : UnitaryOracleCircuit)
    (ψ : ((Fin n → Bool) → Bool) → Qubits W)
    (hψ : ∀ y, (fun f => (ψ f).ofLp y) ∈ lowDegree ℂ (Fin n → Bool) d)
    (y : Fin W → Bool) :
    (fun f =>
      ((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval
        (ψ f)).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (d + UnitaryOracleCircuit.queryCountAt (n + 1) codes) := by
  induction codes generalizing d ψ y with
  | nil =>
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil,
      UnitaryOracleCircuit.queryCountAt, List.countP_nil, Nat.add_zero]
    exact hψ y
  | cons g gs ih =>
    cases g with
    | gate c =>
      have hcnt : UnitaryOracleCircuit.queryCountAt (n + 1) (UnitaryOracleGateCode.gate c :: gs) =
          UnitaryOracleCircuit.queryCountAt (n + 1) gs := by
        simp only [UnitaryOracleCircuit.queryCountAt, List.countP_cons,
          UnitaryOracleGateCode.isQueryAt, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hcnt]
      cases hc : c.toPlacedGate? W with
      | none =>
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, hc]
        exact ih ψ hψ y
      | some pg =>
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, hc, Circuit.eval_cons]
        exact ih (fun f => pg.eval (ψ f))
          (fun z => eval_const_placedGate_mem_lowDegree pg ψ hψ z) y
    | query q =>
      have hcnt :
          UnitaryOracleCircuit.queryCountAt (n + 1) (UnitaryOracleGateCode.query q :: gs) =
          UnitaryOracleCircuit.queryCountAt (n + 1) gs +
            if q.wires.length = n + 1 then 1 else 0 := by
        simp only [UnitaryOracleCircuit.queryCountAt, List.countP_cons,
          UnitaryOracleGateCode.isQueryAt, decide_eq_true_eq]
      rw [hcnt, show d + (UnitaryOracleCircuit.queryCountAt (n + 1) gs +
          if q.wires.length = n + 1 then 1 else 0) =
        (d + if q.wires.length = n + 1 then 1 else 0) +
          UnitaryOracleCircuit.queryCountAt (n + 1) gs by omega]
      by_cases hq : q.WellFormed W
      · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, hq, ↓reduceDIte, Circuit.eval_cons]
        exact ih (fun f => (q.toPlacedGate (bitTableUnitaryOracle n f) hq).eval (ψ f))
          (fun z => eval_queryCode_bitTableUnitaryOracle_mem_lowDegree q hq ψ hψ z) y
      · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
          UnitaryOracleGateCode.toPlacedGate?, hq, ↓reduceDIte]
        exact ih ψ (fun z => lowDegree_mono (Nat.le_add_right d _) (hψ z)) y

/-- **Amplitude degree bound for `UnitaryOracleCircuit` against `bitTableUnitaryOracle`**:
for every circuit `codes` (uncontrolled or controlled, forward or inverse queries), initial state
`ψ`, and basis outcome `y`, the final amplitude lies in
`lowDegree ℂ (Fin n → Bool) (codes.queryCountAt (n + 1))`. -/
theorem bitTableUnitaryOracle_amplitude_mem_lowDegree (n W : ℕ)
    (codes : UnitaryOracleCircuit) (ψ : Qubits W) (y : Fin W → Bool) :
    (fun f : (Fin n → Bool) → Bool =>
      ((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval ψ).ofLp y) ∈
      lowDegree ℂ (Fin n → Bool) (codes.queryCountAt (n + 1)) := by
  simpa only [Nat.zero_add] using bitTableUnitaryOracle_amplitude_mem_lowDegree_of_state
    (n := n) (d := 0) codes (fun _ => ψ) (fun z => const_mem_lowDegree 0 (ψ.ofLp z)) y

/-- **Measurement-probability degree bound for `UnitaryOracleCircuit`**: for any outcome set `S`,
the probability of measuring an outcome in `S` lies in
`lowDegree ℝ (Fin n → Bool) (2 * codes.queryCountAt (n + 1))`. -/
theorem bitTableUnitaryOracle_measureProb_mem_lowDegree (n W : ℕ)
    (codes : UnitaryOracleCircuit) (ψ : Qubits W) (S : Finset (Fin W → Bool)) :
    (fun f : (Fin n → Bool) → Bool =>
      measureProb ((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval ψ)
        S) ∈
      lowDegree ℝ (Fin n → Bool) (2 * codes.queryCountAt (n + 1)) := by
  rw [show (fun f : (Fin n → Bool) → Bool =>
      measureProb ((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval ψ)
        S) =
      ∑ y ∈ S, fun f =>
        ‖((UnitaryOracleCircuit.toCircuit W (bitTableUnitaryOracle n f) codes).eval ψ).ofLp y‖ ^
          2 from funext fun f => by simp only [measureProb, Finset.sum_apply]]
  exact sum_mem_lowDegree S fun y _ =>
    norm_sq_mem_lowDegree (bitTableUnitaryOracle_amplitude_mem_lowDegree n W codes ψ y)

/-- **Uniform `QMA` verifier witness polynomial degree bound**: for every uniform verifier family
`V`, input `x`, and quantum witness `ψ`, the acceptance probability as a function of `f` lies in
`lowDegree ℝ (Fin n → Bool) (2 * (V.description x.length).instructions.queryCountAt (n + 1))`. -/
theorem bitTableUnitaryOracle_qma_witness_poly_degree_le
    (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) (x : List Bool)
    (ψ : Qubits (V.description x.length).witnessLength) :
    (fun f : (Fin n → Bool) → Bool => V.acceptProb (bitTableUnitaryOracle n f) x ψ) ∈
      lowDegree ℝ (Fin n → Bool)
        (2 * (V.description x.length).instructions.queryCountAt (n + 1)) :=
  bitTableUnitaryOracle_measureProb_mem_lowDegree n (V.description x.length).width
    (V.description x.length).instructions (V.initialState x ψ) (accepting _)

/-- For a unit witness `ψ`, the acceptance probability of `V` lies in `[0, 1]`. -/
private theorem bitTableUnitaryOracle_qma_acceptProb_mem_Icc
    (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) (x : List Bool)
    {ψ : Qubits (V.description x.length).witnessLength} (hψ : ‖ψ‖ = 1)
    (f : (Fin n → Bool) → Bool) :
    0 ≤ V.acceptProb (bitTableUnitaryOracle n f) x ψ ∧
      V.acceptProb (bitTableUnitaryOracle n f) x ψ ≤ 1 := by
  refine ⟨V.acceptProb_nonneg _ x ψ, (measureProb_le_measureProb_univ _ _).trans_eq ?_⟩
  rw [measureProb_univ, UniformUnitaryOracleVerifierFamily.run, Circuit.norm_eval,
    LinearIsometry.norm_map, hψ, one_pow]

/-- **Yes-instance certificate polynomial for a uniform `QMA` verifier**
(following [Beals, Buhrman, Cleve, Mosca, de Wolf][BealsBuhrmanCleveMoscaDeWolf2001],
applied to an accepting witness against `bitTableUnitaryOracle`): if `V` verifies a promise
`(Yes, No)` of Boolean truth tables `f : (Fin n → Bool) → Bool` with completeness `c` and
soundness `s`, then every `f ∈ Yes` admits a real polynomial
`p ∈ lowDegree ℝ (Fin n → Bool) (2 * T)` bounded in `[0, 1]` with `c ≤ p f` and `p g ≤ s` for all
`g ∈ No`, where `T = (V.description x.length).instructions.queryCountAt (n + 1)`. -/
theorem bitTableUnitaryOracle_qma_yes_certificate_poly
    (V : UniformUnitaryOracleVerifierFamily) (n : ℕ) (x : List Bool)
    {Yes No : Set ((Fin n → Bool) → Bool)} {c s : ℝ}
    (hYes : ∀ f ∈ Yes, ∃ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 ∧ c ≤ V.acceptProb (bitTableUnitaryOracle n f) x ψ)
    (hNo : ∀ g ∈ No, ∀ ψ : Qubits (V.description x.length).witnessLength,
      ‖ψ‖ = 1 → V.acceptProb (bitTableUnitaryOracle n g) x ψ ≤ s)
    {f : (Fin n → Bool) → Bool} (hf : f ∈ Yes) :
    ∃ p : ((Fin n → Bool) → Bool) → ℝ,
      p ∈ lowDegree ℝ (Fin n → Bool)
        (2 * (V.description x.length).instructions.queryCountAt (n + 1)) ∧
      (∀ g, 0 ≤ p g ∧ p g ≤ 1) ∧ c ≤ p f ∧ ∀ g ∈ No, p g ≤ s := by
  obtain ⟨ψ, hψ, hc⟩ := hYes f hf
  exact ⟨fun g => V.acceptProb (bitTableUnitaryOracle n g) x ψ,
    bitTableUnitaryOracle_qma_witness_poly_degree_le V n x ψ,
    fun g => bitTableUnitaryOracle_qma_acceptProb_mem_Icc V n x hψ g,
    hc, fun g hg => hNo g hg ψ hψ⟩

/-- **Polynomial-degree bound for uniform `QMA` verifier families**: for every uniform verifier
family `V`, there is a single polynomial `2 * C * (|x| + 1) ^ d` bounding the degree of the
classical-oracle acceptance polynomial uniformly over all inputs `x`, widths `n`, and witnesses
`ψ`. -/
theorem bitTableUnitaryOracle_qma_exists_poly_degree_bound
    (V : UniformUnitaryOracleVerifierFamily) :
    ∃ C d : ℕ, ∀ (n : ℕ) (x : List Bool)
      (ψ : Qubits (V.description x.length).witnessLength),
      (fun f : (Fin n → Bool) → Bool => V.acceptProb (bitTableUnitaryOracle n f) x ψ) ∈
        lowDegree ℝ (Fin n → Bool) (2 * (C * (x.length + 1) ^ d)) := by
  obtain ⟨C, d, hbound⟩ := V.exists_poly_bound
  refine ⟨C, d, fun n x ψ => lowDegree_mono (Nat.mul_le_mul_left 2 ?_)
    (bitTableUnitaryOracle_qma_witness_poly_degree_le V n x ψ)⟩
  have h1 := UnitaryOracleCircuit.queryCountAt_le_length (n + 1)
    (V.description x.length).instructions
  have h2 := hbound x.length
  omega

/-! ### Fixed-witness approximate-degree and block-sensitivity bounds -/

/-- **Approximate-degree lower bound for `UnitaryOracleCircuit` against `bitTableUnitaryOracle`**:
if a circuit `codes` with a fixed initial state `ψ` approximates a total Boolean property
`F : BooleanFunction (2 ^ n)` within `ε`, then `adeg_ε(F) ≤ 2 * codes.queryCountAt (n + 1)`. -/
theorem bitTableUnitaryOracle_approxDegree_le_two_mul {n W : ℕ} {F : BooleanFunction (2 ^ n)}
    {ε : ℝ≥0} (codes : UnitaryOracleCircuit) (ψ : Qubits W)
    (h : ∀ x : BitString (2 ^ n),
      |measureProb ((UnitaryOracleCircuit.toCircuit W
          (bitTableUnitaryOracle n (x ∘ BitString.equivFin n)) codes).eval ψ) (accepting W) -
        bitVal ℝ (F x)| ≤ ε) :
    approxDegree ε F ≤ 2 * codes.queryCountAt (n + 1) :=
  approxDegree_le_of_mem_lowDegree
    (lowDegree_reindex (BitString.equivFin n)
      (bitTableUnitaryOracle_measureProb_mem_lowDegree n W codes ψ (accepting W))) h

/-- **Nisan–Szegedy block-sensitivity bound for `UnitaryOracleCircuit`**: if a circuit `codes`
with a unit initial state `ψ` computes a total Boolean property `F : BooleanFunction (2 ^ n)` with
error at most `1 / 3`, then `bs(F) ≤ 16 * (codes.queryCountAt (n + 1)) ^ 2`. -/
theorem bitTableUnitaryOracle_blockSensitivity_le_sixteen_mul_sq {n W : ℕ}
    {F : BooleanFunction (2 ^ n)} (codes : UnitaryOracleCircuit) {ψ : Qubits W} (hψ : ‖ψ‖ = 1)
    (h : ∀ x : BitString (2 ^ n),
      |measureProb ((UnitaryOracleCircuit.toCircuit W
          (bitTableUnitaryOracle n (x ∘ BitString.equivFin n)) codes).eval ψ) (accepting W) -
        bitVal ℝ (F x)| ≤ 1 / 3) :
    blockSensitivity F ≤ 16 * codes.queryCountAt (n + 1) ^ 2 := by
  have hns := one_sub_two_mul_mul_blockSensitivity_le_of_mem_Icc
    (lowDegree_reindex (BitString.equivFin n)
      (bitTableUnitaryOracle_measureProb_mem_lowDegree n W codes ψ (accepting W))) h
    (δ := 0) (fun x => ⟨by simpa only [neg_zero] using measureProb_nonneg _ _, by
      simpa only [add_zero, measureProb_univ, Circuit.norm_eval, hψ, one_pow] using
        measureProb_le_measureProb_univ
          ((UnitaryOracleCircuit.toCircuit W
            (bitTableUnitaryOracle n (x ∘ BitString.equivFin n)) codes).eval ψ) (accepting W)⟩)
    (by norm_num)
  cast_linarith

end UnitaryOraclePolynomialBarrier

end Quantum

/-! ### The open classical-oracle `QMA` vs `QCMA` problem -/

namespace Complexity

open Quantum Turing.MultiTapeTM

/-- **Open problem: classical-oracle separation of `QMA` and `QCMA`**
([Aaronson and Kuperberg][AaronsonKuperberg2007]).

Whereas Aaronson and Kuperberg separate `QCMA^U` from `QMA^U` relative to a *quantum unitary*
oracle `U`, it remains open whether there exists a *classical* language oracle
`A : Set (List Bool)` such that `QCMA^{U_A} ⊂ QMA^{U_A}`. The polynomial-degree barrier proved in
this module (following [Beals, Buhrman, Cleve, Mosca, de Wolf][BealsBuhrmanCleveMoscaDeWolf2001])
captures one structural obstruction: for every classical truth-table oracle `f`, any
`T`-query `QMA` verifier's acceptance probability for a fixed witness is a degree-`2T` polynomial
in the bits of `f`, and the acceptance POVM matrix `M_f` has entries of degree at most `2T`. -/
@[expose] def OpenClassicalOracleQMAvsQCMA : Prop :=
  ∃ A : Set (List Bool),
    QCMAWithUnitaryOracle (languageUnitaryOracle A) encBits ⊂
      QMAWithUnitaryOracle (languageUnitaryOracle A) encBits

end Complexity

end Cslib
