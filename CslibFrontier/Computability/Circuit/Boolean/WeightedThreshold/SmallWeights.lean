/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Small integer weights for threshold functions

Every real-weight (and in particular natural-weight) linear threshold function on `N` Boolean
inputs has an equivalent integer-weight threshold function with all weights and its threshold
bounded in absolute value by `(N + 1)!`, both in strict (`exists_small_threshold`) and non-strict
(`exists_small_real_threshold`) forms. This is the small-weight step needed to simulate majority
gates with repeated wires and arbitrary real-weight linear threshold gates.

A full-rank set of tight inequalities determines a separating vertex. Cramer's rule clears its
denominator, and the Leibniz determinant bound controls every coefficient. For the classical
weight-bound problem see [Muroga, §9.3.2][Muroga1971]. [Håstad, §3, Theorem 3.2][Hastad1994]
treats signed inputs and proves the sharper bound `2^(-N) (N + 1)^((N + 1)/2)`.
-/

public section

namespace Cslib.SmallWeights

open Finset Module Matrix

variable {ι : Type*} [Finite ι] {m : ℕ}

/-- The rows of `r` tight at `v`: those with `r j ⬝ᵥ v = 1`. -/
private noncomputable def tight (r : ι → Fin m → ℝ) (v : Fin m → ℝ) : Set (Fin m → ℝ) :=
  r '' {j | r j ⬝ᵥ v = 1}

/-- The rank of the rows tight at `v`. -/
private noncomputable def tightRank (r : ι → Fin m → ℝ) (v : Fin m → ℝ) : ℕ :=
  finrank ℝ (Submodule.span ℝ (tight r v))

omit [Finite ι] in
private theorem tightRank_le (r : ι → Fin m → ℝ) (v : Fin m → ℝ) : tightRank r v ≤ m :=
  (Submodule.finrank_le _).trans_eq (by simp)

/-- A linear functional on `Fin m → ℝ` is the dot product with its values on the basis vectors. -/
private theorem dual_apply_eq_dotProduct (f : Module.Dual ℝ (Fin m → ℝ)) (x : Fin m → ℝ) :
    f x = x ⬝ᵥ fun i => f (Pi.single i 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- **One step towards a vertex**: if the rows tight at a feasible point do not span, moving along
a direction orthogonal to them makes a further row tight, so the tight rank grows. -/
private theorem exists_tightRank_lt (r : ι → Fin m → ℝ) (hspan : Submodule.span ℝ (Set.range r) = ⊤)
    {v : Fin m → ℝ} (hv : ∀ j, 1 ≤ r j ⬝ᵥ v) (hlt : Submodule.span ℝ (tight r v) ≠ ⊤) :
    ∃ v' : Fin m → ℝ, (∀ j, 1 ≤ r j ⬝ᵥ v') ∧ tightRank r v < tightRank r v' := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨f₀, hf₀, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hlt)
  -- some row is not annihilated
  have hrow : ∃ j, f₀ (r j) ≠ 0 := by
    by_contra h
    push Not at h
    apply hf₀
    have : Submodule.span ℝ (Set.range r) ≤ LinearMap.ker f₀ :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => h j)
    rw [hspan, top_le_iff] at this
    exact LinearMap.ker_eq_top.mp this
  obtain ⟨j₀, hj₀⟩ := hrow
  -- orient the functional so that `j₀` decreases
  let f : Module.Dual ℝ (Fin m → ℝ) := if f₀ (r j₀) < 0 then f₀ else -f₀
  have hfj₀ : f (r j₀) < 0 := by
    simp only [f]
    split_ifs with h
    · exact h
    · simp only [LinearMap.neg_apply, neg_neg_iff_pos]
      exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hj₀)
  have hfker : Submodule.span ℝ (tight r v) ≤ LinearMap.ker f := by
    intro x hx
    have := hker hx
    simp only [LinearMap.mem_ker] at this ⊢
    simp only [f]
    split_ifs <;> simp [this]
  set d : Fin m → ℝ := fun i => f (Pi.single i 1)
  have hfd (x : Fin m → ℝ) : f x = x ⬝ᵥ d := dual_apply_eq_dotProduct f x
  let A : Matrix ι (Fin m) ℝ := -(Matrix.of r)
  have hA (z : Fin m → ℝ) (j : ι) : (A *ᵥ z) j = -(r j ⬝ᵥ z) := by
    exact congrFun (Matrix.neg_mulVec z (Matrix.of r)) j
  have hle : A *ᵥ v ≤ fun _ => (-1 : ℝ) := fun j => by
    rw [hA]
    exact neg_le_neg (hv j)
  have hdir : 0 < (A *ᵥ d) j₀ := by simpa only [hA, neg_pos, ← hfd] using hfj₀
  obtain ⟨t, j₁, hj₁, hfeas, htight⟩ := Matrix.exists_tight_add_smul hle hdir
  let v' := v + t • d
  have hj₁d : r j₁ ⬝ᵥ d < 0 := by simpa only [hA, neg_pos] using hj₁
  have hdot (j : ι) : r j ⬝ᵥ v' = r j ⬝ᵥ v + t * (r j ⬝ᵥ d) := by
    simp [v', dotProduct_add, dotProduct_smul]
  refine ⟨v', fun j => ?_, ?_⟩
  · simpa only [hA, neg_le_neg_iff] using hfeas j
  · -- Old tight rows stay tight, and a row outside their span becomes tight.
    have hsub : tight r v ⊆ tight r v' := by
      rintro _ ⟨j, hj, rfl⟩
      refine ⟨j, ?_, rfl⟩
      have hj' : r j ⬝ᵥ v = 1 := hj
      have h0 : f (r j) = 0 := hfker (Submodule.subset_span ⟨j, hj, rfl⟩)
      change r j ⬝ᵥ v' = 1
      rw [hdot, ← hfd, h0, mul_zero, add_zero, hj']
    have hj₁t : r j₁ ∈ tight r v' := by
      refine ⟨j₁, ?_, rfl⟩
      change r j₁ ⬝ᵥ (v + t • d) = 1
      simpa only [hA, neg_inj] using htight
    have hnot : r j₁ ∉ Submodule.span ℝ (tight r v) := by
      intro hmem
      have h0 : f (r j₁) = 0 := hfker hmem
      rw [hfd] at h0
      linarith
    have hlt' : Submodule.span ℝ (tight r v) < Submodule.span ℝ (tight r v') := by
      refine lt_of_le_of_ne (Submodule.span_mono hsub) fun heq => hnot ?_
      rw [heq]
      exact Submodule.subset_span hj₁t
    exact Submodule.finrank_lt_finrank_of_lt hlt'

/-- **A vertex of a feasible polyhedron whose rows span**: some feasible point has tight rows
spanning the whole space. -/
private theorem exists_span_tight_eq_top (r : ι → Fin m → ℝ)
    (hspan : Submodule.span ℝ (Set.range r) = ⊤)
    (hfeas : ∃ v : Fin m → ℝ, ∀ j, 1 ≤ r j ⬝ᵥ v) :
    ∃ v : Fin m → ℝ, (∀ j, 1 ≤ r j ⬝ᵥ v) ∧ Submodule.span ℝ (tight r v) = ⊤ := by
  classical
  let P : ℕ → Prop := fun k => ∃ v : Fin m → ℝ, (∀ j, 1 ≤ r j ⬝ᵥ v) ∧ k ≤ tightRank r v
  have hP0 : P 0 := by
    obtain ⟨v, hv⟩ := hfeas
    exact ⟨v, hv, Nat.zero_le _⟩
  obtain ⟨v, hv, hK⟩ := Nat.findGreatest_spec (Nat.zero_le m) hP0
  refine ⟨v, hv, ?_⟩
  by_contra hne
  obtain ⟨v', hv', hlt⟩ := exists_tightRank_lt r hspan hv hne
  have hPv' : P (tightRank r v') := ⟨v', hv', le_rfl⟩
  have := Nat.le_findGreatest (tightRank_le r v') hPv'
  omega

/-- **Tight linearly independent rows at a vertex**: there are a feasible point and `m` linearly
independent rows that are tight at it. -/
private theorem exists_tight_basis (r : ι → Fin m → ℝ) (hspan : Submodule.span ℝ (Set.range r) = ⊤)
    (hfeas : ∃ v : Fin m → ℝ, ∀ j, 1 ≤ r j ⬝ᵥ v) :
    ∃ (σ : Fin m → ι) (v : Fin m → ℝ), (∀ j, 1 ≤ r j ⬝ᵥ v) ∧ (∀ k, r (σ k) ⬝ᵥ v = 1) ∧
      LinearIndependent ℝ (fun k => r (σ k)) := by
  classical
  obtain ⟨v, hv, htop⟩ := exists_span_tight_eq_top r hspan hfeas
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (tight r v)
  have hbfin : b.Finite := hbli.setFinite
  have : Fintype b := hbfin.fintype
  let B : Basis b ℝ (Fin m → ℝ) := Basis.mk hbli (by rw [Subtype.range_coe, hbspan, htop])
  have hcard : Fintype.card b = m := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e : Fin m ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hmem (k : Fin m) : ∃ j, r j ⬝ᵥ v = 1 ∧ r j = (e k : Fin m → ℝ) := by
    obtain ⟨j, hj, hjr⟩ := hbsub (e k).property
    exact ⟨j, hj, hjr⟩
  choose σ hσ hσr using hmem
  refine ⟨σ, v, hv, hσ, ?_⟩
  have : (fun k => r (σ k)) = (fun x : b => (x : Fin m → ℝ)) ∘ e := funext fun k => hσr k
  rw [this]
  exact hbli.comp e e.injective

/-- The real vector of an integer vector. -/
private abbrev toReal (x : Fin m → ℤ) : Fin m → ℝ := fun i => (x i : ℝ)

private theorem toReal_dotProduct (x y : Fin m → ℤ) :
    toReal x ⬝ᵥ toReal y = ((x ⬝ᵥ y : ℤ) : ℝ) := by
  simp [dotProduct]

omit [Finite ι] in
/-- **Integer weights from a vertex, by Cramer's rule**: if the integer rows `R` with entries in
`[-1, 1]` have a feasible point at which `m` linearly independent rows `R ∘ σ` are tight, there is
an integer point with every row at least `1` and every coordinate at most `m!` in absolute
value. -/
private theorem exists_int_point (R : ι → Fin m → ℤ) (hR : ∀ j i, |R j i| ≤ 1) (σ : Fin m → ι)
    (v : Fin m → ℝ) (hv : ∀ j, 1 ≤ toReal (R j) ⬝ᵥ v) (htight : ∀ k, toReal (R (σ k)) ⬝ᵥ v = 1)
    (hli : LinearIndependent ℝ (fun k => toReal (R (σ k)))) :
    ∃ u : Fin m → ℤ, (∀ j, 1 ≤ R j ⬝ᵥ u) ∧ ∀ i, |u i| ≤ m.factorial := by
  classical
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun k i => R (σ k) i
  let AR : Matrix (Fin m) (Fin m) ℝ := (Int.castRingHom ℝ).mapMatrix A
  have hAR : AR.row = fun k => toReal (R (σ k)) := rfl
  have hdetR : AR.det ≠ 0 := by
    have := (Matrix.linearIndependent_row_iff_isUnit (A := AR)).mp (hAR ▸ hli)
    exact (Matrix.isUnit_iff_isUnit_det AR).mp this |>.ne_zero
  have hdet : A.det ≠ 0 := by
    intro h
    apply hdetR
    rw [show AR.det = ((Int.castRingHom ℝ) A.det) from (RingHom.map_det _ _).symm, h, map_zero]
  let w : Fin m → ℤ := A.cramer fun _ => 1
  have hw : toReal w = (A.det : ℝ) • v := by
    have hcast : A.map (Int.cast : ℤ → ℝ) *ᵥ v = fun _ => (1 : ℝ) := funext fun k => htight k
    exact Matrix.map_cramer_eq_det_smul (Int.castRingHom ℝ) (b := fun _ => (1 : ℤ))
      (by simpa only [eq_intCast, Int.coe_castRingHom, Int.cast_one] using hcast)
  refine ⟨A.det.sign • w, fun j => ?_, fun i => ?_⟩
  · have hreal : ((R j ⬝ᵥ (A.det.sign • w) : ℤ) : ℝ) =
        ((|A.det| : ℤ) : ℝ) * (toReal (R j) ⬝ᵥ v) := by
      rw [dotProduct_smul, smul_eq_mul, Int.cast_mul, ← toReal_dotProduct, hw, dotProduct_smul,
        smul_eq_mul, ← Int.sign_mul_self_eq_abs]
      push_cast
      ring
    have : (1 : ℝ) ≤ ((R j ⬝ᵥ (A.det.sign • w) : ℤ) : ℝ) := by
      rw [hreal]
      cast_nlinarith [Int.one_le_abs hdet, hv j]
    exact_mod_cast this
  · have hcoord : |w i| ≤ m.factorial := by
      simpa only [Fintype.card_fin, one_pow, mul_one] using Matrix.abs_cramer_le
        (A := A) (b := fun _ => (1 : ℤ)) (H := 1) (fun k l => hR (σ k) l) (by simp) i
    simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_sign_of_ne_zero hdet, one_mul]
      using hcoord

/-- The dot product with an appended last coordinate. -/
private theorem snoc_dotProduct_snoc {R : Type*} [CommSemiring R] {N : ℕ} (x y : Fin N → R)
    (a b : R) :
    (Fin.snoc x a : Fin (N + 1) → R) ⬝ᵥ Fin.snoc y b = x ⬝ᵥ y + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- The weight bound `(N + 1)!` of `N`-input threshold functions. -/
@[expose] def weightBound (N : ℕ) : ℕ := (N + 1).factorial

/-- For any shift `c ≤ 2`, `(2 * K + 2) * (weightBound K + c) < 2 ^ (K + 2) ^ 2`.
Used to bound the bit-width of small-weight integer threshold realizations by `(K + 2) ^ 2`. -/
theorem mul_weightBound_add_lt_two_pow (K : ℕ) {c : ℕ} (hc : c ≤ 2) :
    (2 * K + 2) * (weightBound K + c) < 2 ^ (K + 2) ^ 2 := by
  rcases K with _ | k'
  · have : weightBound 0 = 1 := rfl
    omega
  · have hfac : (k' + 1 + 1).factorial ≤ 2 ^ ((k' + 2) * (k' + 2)) :=
      (Nat.factorial_le_pow _).trans
        (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    have hpow2 : 2 ≤ 2 ^ ((k' + 2) * (k' + 2)) :=
      (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h2 : weightBound (k' + 1) + c ≤ 2 ^ (1 + (k' + 2) * (k' + 2)) := by
      rw [weightBound, pow_add, pow_one]
      omega
    have h4 : 2 * (k' + 1) + 2 ≤ 2 ^ (k' + 2) := by
      have : k' + 1 < 2 ^ (k' + 1) := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
    calc (2 * (k' + 1) + 2) * (weightBound (k' + 1) + c)
        ≤ 2 ^ (k' + 2) * 2 ^ (1 + (k' + 2) * (k' + 2)) := Nat.mul_le_mul h4 h2
      _ = 2 ^ (k' + 2 + (1 + (k' + 2) * (k' + 2))) := (pow_add ..).symm
      _ < 2 ^ ((k' + 3) ^ 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

/-- The signed augmented Boolean row `±(x, -1)` oriented by a predicate `P`. -/
private def signedRow {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P]
    (x : Fin N → Bool) : Fin (N + 1) → ℤ :=
  (if P x then (1 : ℤ) else -1) • Fin.snoc (fun i => ((x i).toNat : ℤ)) (-1)

/-- The signed augmented Boolean rows `±(x, -1)` span `ℝ^(N + 1)`. -/
private theorem span_signedRow_eq_top {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    Submodule.span ℝ (Set.range fun x => toReal (signedRow P x)) = ⊤ := by
  let val : (Fin N → Bool) → Fin N → ℤ := fun x i => ((x i).toNat : ℤ)
  set S := Submodule.span ℝ (Set.range fun x => toReal (signedRow P x))
  have hmem (x : Fin N → Bool) : toReal (Fin.snoc (val x) (-1)) ∈ S := by
    have hsq : ((if P x then (1 : ℤ) else -1 : ℤ) : ℝ) * (if P x then (1 : ℤ) else -1 : ℤ) = 1 := by
      split_ifs <;> norm_num
    have hvec : toReal (Fin.snoc (val x) (-1)) =
        ((if P x then (1 : ℤ) else -1 : ℤ) : ℝ) • toReal (signedRow P x) := by
      funext k
      simp only [toReal, signedRow, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      rw [← mul_assoc, hsq, one_mul]
    rw [hvec]
    exact S.smul_mem _ (Submodule.subset_span ⟨x, rfl⟩)
  have hlast : (Pi.single (Fin.last N) 1 : Fin (N + 1) → ℝ) ∈ S := by
    convert S.neg_mem (hmem fun _ => false) using 1
    funext k
    induction k using Fin.lastCases with
    | last => simp [toReal]
    | cast i => simp [toReal, val, Fin.castSucc_ne_last]
  have hcast (i : Fin N) : (Pi.single i.castSucc 1 : Fin (N + 1) → ℝ) ∈ S := by
    convert S.add_mem (hmem fun j => decide (j = i)) hlast using 1
    funext k
    induction k using Fin.lastCases with
    | last => simp [toReal, Fin.castSucc_ne_last]
    | cast j =>
      by_cases hij : j = i
      · subst hij
        simp [toReal, val, Fin.castSucc_ne_last]
      · simp [toReal, val, hij, Fin.castSucc_ne_last, (Fin.castSucc_injective N).ne hij]
  rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin (N + 1))).span_eq, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  induction k using Fin.lastCases with
  | last => simpa using hlast
  | cast i => simpa using hcast i

private theorem abs_signedRow_le_one {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P]
    (x : Fin N → Bool) (k : Fin (N + 1)) : |signedRow P x k| ≤ 1 := by
  have hsgn : |if P x then (1 : ℤ) else -1| = 1 := by split_ifs <;> simp
  simp only [signedRow, Pi.smul_apply, smul_eq_mul, abs_mul, hsgn, one_mul]
  induction k using Fin.lastCases with
  | last => simp
  | cast i =>
    simp only [Fin.snoc_castSucc]
    cases x i <;> simp

private theorem signedRow_dotProduct {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P]
    (x : Fin N → Bool) (u : Fin (N + 1) → ℤ) :
    signedRow P x ⬝ᵥ u =
      (if P x then (1 : ℤ) else -1) * (∑ i, u i.castSucc * (x i).toNat - u (Fin.last N)) := by
  have huEq : u = Fin.snoc (fun i => u i.castSucc) (u (Fin.last N)) := by
    funext k
    induction k using Fin.lastCases <;> simp
  conv_lhs => rw [huEq]
  rw [signedRow, smul_dotProduct, snoc_dotProduct_snoc]
  simp only [dotProduct, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => mul_comm ((x i).toNat : ℤ) (u i.castSucc)]
  ring

private theorem toReal_signedRow_dotProduct {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P]
    (x : Fin N → Bool) (w : Fin N → ℝ) (b : ℝ) :
    toReal (signedRow P x) ⬝ᵥ Fin.snoc w b =
      ((if P x then (1 : ℤ) else -1 : ℤ) : ℝ) * ((∑ i, w i * (x i).toNat) - b) := by
  have hvec : toReal (signedRow P x) =
      Fin.snoc (fun i => ((if P x then (1 : ℤ) else -1 : ℤ) : ℝ) * ((x i).toNat : ℝ))
        (-((if P x then (1 : ℤ) else -1 : ℤ) : ℝ)) := by
    funext k
    induction k using Fin.lastCases with
    | last => simp [toReal, signedRow]
    | cast i => simp [toReal, signedRow]
  rw [hvec, snoc_dotProduct_snoc]
  sum_ring [dotProduct]

private theorem iff_lt_of_signed_dot {P : Prop} [Decidable P] {s t : ℤ}
    (h1 : 1 ≤ (if P then (1 : ℤ) else -1) * (s - t)) : P ↔ t < s := by
  split_ifs at h1 with h
  · exact ⟨fun _ => by linarith, fun _ => h⟩
  · exact ⟨fun h' => absurd h' h, fun h' => by linarith⟩

private theorem iff_le_of_signed_dot {P : Prop} [Decidable P] {s t : ℤ}
    (h1 : 1 ≤ (if P then (1 : ℤ) else -1) * (s - t)) : P ↔ t ≤ s := by
  split_ifs at h1 with h
  · exact ⟨fun _ => by linarith, fun _ => h⟩
  · exact ⟨fun h' => absurd h' h, fun h' => by linarith⟩

/-- Small-weight step for a majority gate with repeated wires. A threshold
function with nonnegative integer weights `c` and threshold `t` on `N` inputs is also a strict
threshold function with integer weights and threshold of absolute value at most
`(N + 1)!`. The non-strict natural cutoff includes ties, while the signed realization
uses a strict cutoff. Håstad’s signed-input Theorem 3.2 [Hastad1994] gives a sharper bound. -/
theorem exists_small_threshold {N : ℕ} (c : Fin N → ℕ) (t : ℕ) :
    ∃ (u : Fin N → ℤ) (θ : ℤ), (∀ i, |u i| ≤ weightBound N) ∧ |θ| ≤ weightBound N ∧
      ∀ x : Fin N → Bool, (t ≤ ∑ i, c i * (x i).toNat ↔ θ < ∑ i, u i * (x i).toNat) := by
  classical
  let P : (Fin N → Bool) → Prop := fun x => t ≤ ∑ i, c i * (x i).toNat
  have hfeas : ∃ v : Fin (N + 1) → ℝ, ∀ x, 1 ≤ toReal (signedRow P x) ⬝ᵥ v := by
    refine ⟨Fin.snoc (fun i => 2 * (c i : ℝ)) (2 * t - 1), fun x => ?_⟩
    rw [toReal_signedRow_dotProduct]
    have hsum : (∑ i, (2 * (c i : ℝ)) * (x i).toNat) =
        2 * ((∑ i, c i * (x i).toNat : ℕ) : ℝ) := by
      sum_ring [Nat.cast_sum, Nat.cast_mul]
    rw [hsum]
    split_ifs with h <;> simp only [Int.cast_one, Int.cast_neg]
    · cast_linarith [h]
    · cast_linarith [Nat.lt_of_not_le h]
  obtain ⟨σ, v, hv, htight, hli⟩ := exists_tight_basis _ (span_signedRow_eq_top P) hfeas
  obtain ⟨u, hu, hub⟩ := exists_int_point (signedRow P) (abs_signedRow_le_one P) σ v hv htight hli
  refine ⟨fun i => u i.castSucc, u (Fin.last N), fun i => by simpa [weightBound] using hub _,
    by simpa [weightBound] using hub _, fun x => ?_⟩
  exact iff_lt_of_signed_dot (by simpa only [signedRow_dotProduct] using hu x)

/-- Small-weight integer realization for an arbitrary real-weight linear threshold function. Every
linear threshold function `θ ≤ ∑ i, if x i then a i else 0` on `N` Boolean inputs has an
equivalent integer-weight threshold function with weights `w : Fin N → ℤ` and threshold `t : ℤ`
bounded in absolute value by the factorial (Leibniz determinant) bound `(N + 1)!` (`weightBound N`;
after [Muroga, §9.3.2][Muroga1971], which proves the sharper Hadamard bound
`2^(-N) (N + 1)^((N + 1)/2)`). -/
theorem exists_small_real_threshold {N : ℕ} (a : Fin N → ℝ) (θ : ℝ) :
    ∃ (w : Fin N → ℤ) (t : ℤ), (∀ i, |w i| ≤ weightBound N) ∧ |t| ≤ weightBound N ∧
      ∀ x : Fin N → Bool,
        (θ ≤ ∑ i, if x i then a i else 0) ↔ (t ≤ ∑ i, if x i then w i else 0) := by
  classical
  let S : (Fin N → Bool) → ℝ := fun x => ∑ i, a i * (x i).toNat
  let P : (Fin N → Bool) → Prop := fun x => θ ≤ S x
  have hfeas : ∃ v : Fin (N + 1) → ℝ, ∀ x, 1 ≤ toReal (signedRow P x) ⬝ᵥ v := by
    let F : Finset (Fin N → Bool) := Finset.univ.filter fun x => S x < θ
    let δ : ℝ := if hF : F.Nonempty then F.inf' hF (fun x => θ - S x) else 1
    have hδ_pos : 0 < δ := by
      simp only [δ]
      split_ifs with hF
      · exact (Finset.lt_inf'_iff hF).mpr fun x hx => sub_pos.mpr (Finset.mem_filter.mp hx).2
      · norm_num
    have hδ_le : ∀ x, S x < θ → δ ≤ θ - S x := by
      intro x hx
      have hmem : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      have hF : F.Nonempty := ⟨x, hmem⟩
      simp only [δ, dite_eq_left hF]
      exact Finset.inf'_le (fun y => θ - S y) hmem
    refine ⟨Fin.snoc (fun i => (2 / δ) * a i) ((2 / δ) * (θ - δ / 2)), fun x => ?_⟩
    rw [toReal_signedRow_dotProduct]
    have hsum : (∑ i, ((2 / δ) * a i) * (x i).toNat) - (2 / δ) * (θ - δ / 2) =
        (2 / δ) * (S x - (θ - δ / 2)) := by
      sum_ring [S]
    rw [hsum]
    have hprod : (2 / δ) * (δ / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm 2 δ, div_self (mul_ne_zero hδ_pos.ne' (by norm_num))]
    have h2pos : 0 < 2 / δ := div_pos (by norm_num) hδ_pos
    split_ifs with h <;> simp only [Int.cast_one, Int.cast_neg]
    · have : δ / 2 ≤ S x - (θ - δ / 2) := by linarith
      nlinarith
    · have := hδ_le x (lt_of_not_ge h)
      have : δ / 2 ≤ -(S x - (θ - δ / 2)) := by linarith
      nlinarith
  obtain ⟨σ, v, hv, htight, hli⟩ := exists_tight_basis _ (span_signedRow_eq_top P) hfeas
  obtain ⟨u, hu, hub⟩ := exists_int_point (signedRow P) (abs_signedRow_le_one P) σ v hv htight hli
  refine ⟨fun i => u i.castSucc, u (Fin.last N), fun i => by simpa [weightBound] using hub _,
    by simpa [weightBound] using hub _, fun x => ?_⟩
  have hsumR : (∑ i, if x i then a i else 0) = S x :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  have hsumZ : (∑ i, if x i then u i.castSucc else 0) = ∑ i, u i.castSucc * (x i).toNat :=
    Finset.sum_congr rfl fun i _ => by cases x i <;> simp
  rw [hsumR, hsumZ]
  exact iff_le_of_signed_dot (by simpa only [signedRow_dotProduct] using hu x)

end Cslib.SmallWeights
