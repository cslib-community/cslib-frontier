/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Foundations.Data.MvPolynomial.CoeffNorm1
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Computability.Circuit.Arithmetic.VNPFormula.Comb
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Foundations.Data.MvPolynomial.ParameterCoeffNorm

/-!
# Parse tables

**[OpenAI2026HamiltonianPermanent, Lemma 16.1 (Parse tables)].** For `m` variables, `s` nodes
and degree `n ≥ 1` there is one table of polynomials with integer coefficients in parameters `X`
(`Cslib.Circuits.Arithmetic.ParseTable.table`) such that over every commutative ring, the
homogeneous component of degree `n` of every polynomial computed within `s` nodes is the table
with the parameters specialized (`Cslib.Circuits.Arithmetic.ParseTable.exists_eq_map_table`).
The parameters (`Cslib.Circuits.Arithmetic.ParseTable.Param`) are, for each of `s + 1` gate
slots `g`, one coefficient for each variable, and one for each degree `d ≤ n`, split `e` and
ordered pair `a, b` of child slots; there are `(s + 1) m + (s + 1)³ (n + 1)²` of them. The table
is the recursion
`T_{g,1} = ∑_i X_{g,i} Z_i`, `T_{g,d} = ∑_{e = 1}^{d - 1} ∑_{a, b} X_{g,d,e,a,b} T_{a,e} T_{b,d-e}`.
Its coordinates are the coefficients of `T_{last,n}`
(`Cslib.Circuits.Arithmetic.ParseTable.coord`). Each has total degree at most `2n - 1` in the
parameters (`Cslib.Circuits.Arithmetic.ParseTable.totalDegree_coord_le`) and coefficient
`ℓ¹`-norm `MvPolynomial.coeffNorm1` at most `B^{2n - 1}` for `B ≥ max(m, n (s + 1)²)`
(`Cslib.Circuits.Arithmetic.ParseTable.coeffNorm1_coord_le`). With `m = 2n` variables, the
logarithm of the norm is `O(n log (n + s + 2))`, as in the paper.

**Deviations from the source.** The paper states the lemma for `2n` variables over a field; here
there are `m` variables and the ring is any commutative ring. The paper's size counts binary
addition, subtraction and multiplication gates, with variables and scalars free, and reserves
`G = O(n + s)` slots. Here `ComputedWithin P s` counts every node, inputs and constants included,
and there are `s + 1` slots. A circuit of the paper's size `s` in `m` variables is computed
within `m + 5s` nodes (each gate costs at most two constants for scalar operands and three nodes
for `a + (-1) * b`), so the parameter count stays `(n + s)^{O(1)}` and the norm bound
`O(n log (n + s + 2))` for `m = 2n`.

The proof is the paper's. The components of degree `d ≥ 2` of the wires of a straight-line
program are linear combinations of products of components of degrees `e` and `d - e`,
`1 ≤ e < d` (`Cslib.Circuits.Arithmetic.progHomog_eq_bilinear`), and their coefficients are the
parameters. The wires fill the first slots and the last slot copies the output. For the norm,
all coefficients of the table are collected into one integer polynomial, whose norm is the sum of
their norms (`MvPolynomial.coeffNorm1_sumRingEquiv_symm`) and is subadditive and
submultiplicative.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.Param`: the parameters.
* `Cslib.Circuits.Arithmetic.ParseTable.table`: the parse table `T_{g,d}`.
* `Cslib.Circuits.Arithmetic.ParseTable.spec`: the specialization of the parameters.
* `Cslib.Circuits.Arithmetic.ParseTable.coord`: the coordinates of the table.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.card_param`: the number of parameters.
* `Cslib.Circuits.Arithmetic.ParseTable.exists_eq_map_table`,
  `Cslib.Circuits.Arithmetic.ParseTable.exists_coeff_eq_spec_coord`: the table specializes to the
  homogeneous component of degree `n` of every polynomial computed within `s` nodes.
* `Cslib.Circuits.Arithmetic.ParseTable.totalDegree_coeff_table_le`,
  `Cslib.Circuits.Arithmetic.ParseTable.totalDegree_coord_le`: degree at most `2n - 1` in the
  parameters.
* `Cslib.Circuits.Arithmetic.ParseTable.coeffNorm1_coord_le`: the coefficient norm of a
  coordinate.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma 16.1
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open MvPolynomial Finset

namespace Cslib.Circuits.Arithmetic.ParseTable

/-- The parameters of the parse table with `m` variables, `s + 1` gate slots and degrees at most
`n`: a coefficient for each slot and variable, and one for each slot, degree, split and ordered
pair of child slots. -/
abbrev Param (m s n : ℕ) : Type :=
  (Fin (s + 1) × Fin m) ⊕ (Fin (s + 1) × Fin (n + 1) × Fin (n + 1) × Fin (s + 1) × Fin (s + 1))

/-- **The number of parameters** of the parse table. -/
theorem card_param (m s n : ℕ) :
    Fintype.card (Param m s n) = (s + 1) * m + (s + 1) ^ 3 * (n + 1) ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

variable {m s n : ℕ}

/-- The index of a degree in the parameters, capped at `n`. -/
@[expose] def deg (n d : ℕ) : Fin (n + 1) := ⟨min d n, Nat.lt_succ_of_le (min_le_right d n)⟩

theorem deg_val {d : ℕ} (hd : d ≤ n) : (deg n d : ℕ) = d := min_eq_left hd

variable (m s n) in
/-- **The parse table** `T_{g,d}`: `T_{g,0} = 0`, `T_{g,1} = ∑_i X_{g,i} Z_i` and
`T_{g,d} = ∑_{e = 1}^{d - 1} ∑_{a, b} X_{g,d,e,a,b} T_{a,e} T_{b,d-e}` for `d ≥ 2`. -/
@[expose] noncomputable def table :
    ℕ → Fin (s + 1) → MvPolynomial (Fin m) (MvPolynomial (Param m s n) ℤ)
  | 0, _ => 0
  | 1, g => ∑ i, C (X (Sum.inl (g, i))) * X i
  | d + 2, g => ∑ e : Fin (d + 1), ∑ a, ∑ b,
      C (X (Sum.inr (g, deg n (d + 2), deg n (e + 1), a, b))) *
        table (e + 1) a * table (d + 1 - e) b
  decreasing_by
    all_goals
      have := e.isLt
      omega

theorem table_one (g : Fin (s + 1)) :
    table m s n 1 g = ∑ i, C (X (Sum.inl (g, i))) * X i := by
  rw [table]

theorem table_add_two (d : ℕ) (g : Fin (s + 1)) :
    table m s n (d + 2) g = ∑ e : Fin (d + 1), ∑ a, ∑ b,
      C (X (Sum.inr (g, deg n (d + 2), deg n (e + 1), a, b))) *
        table m s n (e + 1) a * table m s n (d + 1 - e) b := by
  rw [table]

/-! ### Degrees in the parameters -/

/-- Every coefficient of `p` has total degree at most `D`. -/
private def CoeffDegLE {σ τ : Type*} (D : ℕ) (p : MvPolynomial σ (MvPolynomial τ ℤ)) : Prop :=
  ∀ μ, (p.coeff μ).totalDegree ≤ D

private theorem CoeffDegLE.add {σ τ : Type*} {D : ℕ} {p q : MvPolynomial σ (MvPolynomial τ ℤ)}
    (hp : CoeffDegLE D p) (hq : CoeffDegLE D q) : CoeffDegLE D (p + q) := fun μ => by
  have : (p + q).coeff μ = p.coeff μ + q.coeff μ := by simp
  rw [this]
  exact (totalDegree_add _ _).trans (max_le (hp μ) (hq μ))

private theorem CoeffDegLE.sum {σ τ ι : Type*} {D : ℕ} (S : Finset ι)
    {p : ι → MvPolynomial σ (MvPolynomial τ ℤ)} (hp : ∀ i ∈ S, CoeffDegLE D (p i)) :
    CoeffDegLE D (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun μ => by simp
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (hp i (mem_insert_self _ _)).add (ih fun j hj => hp j (mem_insert_of_mem hj))

private theorem CoeffDegLE.mul {σ τ : Type*} {D E : ℕ} {p q : MvPolynomial σ (MvPolynomial τ ℤ)}
    (hp : CoeffDegLE D p) (hq : CoeffDegLE E q) : CoeffDegLE (D + E) (p * q) := fun μ => by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun ab _ =>
    (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

private theorem CoeffDegLE.C_X_mul {σ τ : Type*} {D : ℕ} (t : τ)
    {p : MvPolynomial σ (MvPolynomial τ ℤ)} (hp : CoeffDegLE D p) :
    CoeffDegLE (1 + D) (C (X t) * p) := fun μ => by
  rw [coeff_C_mul]
  exact (totalDegree_mul _ _).trans (add_le_add (by rw [totalDegree_X]) (hp μ))

/-- **The degree of the parse table in the parameters:** every coefficient of `T_{g,d}`, `d ≥ 1`,
has total degree at most `2d - 1`. -/
theorem totalDegree_coeff_table_le (d : ℕ) (hd : 1 ≤ d) (g : Fin (s + 1))
    (μ : Fin m →₀ ℕ) : ((table m s n d g).coeff μ).totalDegree ≤ 2 * d - 1 := by
  induction d using Nat.strong_induction_on generalizing g μ with
  | _ d ih =>
    match d, hd with
    | 1, _ =>
      rw [table_one]
      refine CoeffDegLE.sum (D := 1) _ (fun i _ => ?_) μ
      intro ν
      rw [coeff_C_mul]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, coeff_X]
      split_ifs <;> simp
    | d + 2, _ =>
      rw [table_add_two]
      refine CoeffDegLE.sum _ (fun e _ => CoeffDegLE.sum _ fun a _ => CoeffDegLE.sum _
        fun b _ => ?_) μ
      have he := e.isLt
      have h1 := ih (e + 1) (by omega) (by omega)
      have h2 := ih (d + 1 - e) (by omega) (by omega)
      have h := ((CoeffDegLE.C_X_mul (Sum.inr (g, deg n (d + 2), deg n (e + 1), a, b))
        (fun ν => h1 a ν)).mul (fun ν => h2 b ν))
      exact fun ν => (h ν).trans (by omega)

/-! ### Specializing the parameters -/

variable {K : Type*} [CommRing K]

/-- The specialization of the parameters at `x`. -/
@[expose] noncomputable def spec (x : Param m s n → K) : MvPolynomial (Param m s n) ℤ →+* K :=
  eval₂Hom (Int.castRingHom K) x

private theorem map_table_one (x : Param m s n → K) (g : Fin (s + 1)) :
    map (spec x) (table m s n 1 g) = ∑ i, C (x (Sum.inl (g, i))) * X i := by
  simp [table_one, spec]

private theorem map_table_add_two (x : Param m s n → K) (d : ℕ) (g : Fin (s + 1)) :
    map (spec x) (table m s n (d + 2) g) = ∑ e : Fin (d + 1), ∑ a, ∑ b,
      C (x (Sum.inr (g, deg n (d + 2), deg n (e + 1), a, b))) *
        map (spec x) (table m s n (e + 1) a) * map (spec x) (table m s n (d + 1 - e) b) := by
  simp [table_add_two, spec]

/-! ### The table computes every circuit -/

/-- **Parse tables** [OpenAI2026HamiltonianPermanent, Lemma 16.1]: over every commutative ring,
the homogeneous component of degree `n ≥ 1` of a polynomial computed within `s` nodes is the parse
table at the last slot with the parameters specialized. The paper works over a field, with `2n`
variables, and counts gates with variables and scalars free; see the module docstring. -/
theorem exists_eq_map_table {P : MvPolynomial (Fin m) K} (hP : ComputedWithin P s)
    (hn : 1 ≤ n) :
    ∃ x : Param m s n → K,
      homogeneousComponent n P = map (spec x) (table m s n n (Fin.last s)) := by
  classical
  obtain ⟨N, v, c, hs, rfl⟩ := hP
  -- the wires fill the first `N + c.size` slots; the other slots, the last among them, copy the
  -- output
  let wire : Fin (s + 1) → Wire N c.size := fun g =>
    if h : (g : ℕ) < N + c.size then Wire.ofNat g h else c.outputs 0
  let slot : Wire N c.size → Fin (s + 1) := fun w => ⟨w.toNat, by have := w.toNat_lt; omega⟩
  have hwire (w : Wire N c.size) : wire (slot w) = w := by
    simp [wire, slot, w.toNat_lt]
  have hslot : Function.Injective slot := fun u w h => by rw [← hwire u, h, hwire w]
  have hrange (a : Fin (s + 1)) (ha : a ∉ Set.range slot) : ¬(a : ℕ) < N + c.size := fun h =>
    ha ⟨Wire.ofNat a h, Fin.ext (Wire.toNat_ofNat _ _)⟩
  -- the homogeneous components of the wires, in the variables of `P`
  let H : Wire N c.size → ℕ → MvPolynomial (Fin m) K := fun w d =>
    rename v (progHomog c.program w d)
  let x : Param m s n → K := fun
    | .inl (g, i) => ∑ j with v j = i, progAlpha c.program (wire g) j
    | .inr (g, D, E, a, b) => if (a : ℕ) < N + c.size ∧ (b : ℕ) < N + c.size then
        progBeta c.program (wire g) D E (wire a) (wire b) else 0
  refine ⟨x, ?_⟩
  have key (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) (g : Fin (s + 1)) :
      map (spec x) (table m s n d g) = H (wire g) d := by
    induction d using Nat.strong_induction_on generalizing g with
    | _ d ih =>
      match d, hd with
      | 1, _ =>
        rw [map_table_one]
        simp only [H, progHomog_one, map_sum, map_mul, rename_C, rename_X, x]
        rw [← Finset.sum_fiberwise univ v]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun j hj => ?_
        rw [(mem_filter.1 hj).2]
      | d + 2, _ =>
        rw [map_table_add_two]
        simp only [H, progHomog_eq_bilinear c.program (wire g) (show 2 ≤ d + 2 by omega),
          map_sum, map_mul, rename_C]
        rw [sum_Ico_eq_sum_range, show d + 2 - 1 = d + 1 by omega,
          ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun e _ => ?_
        have he := e.isLt
        simp only [ih (e + 1) (by omega) (by omega) (by omega),
          ih (d + 1 - e) (by omega) (by omega) (by omega)]
        symm
        refine Fintype.sum_of_injective slot hslot _ _ (fun a ha => ?_) fun u => ?_
        · refine sum_eq_zero fun b _ => ?_
          simp [x, hrange a ha]
        refine Fintype.sum_of_injective slot hslot _ _ (fun b hb => ?_) fun w => ?_
        · simp [x, hrange b hb]
        simp only [x, slot, hwire, w.toNat_lt, u.toNat_lt, and_self, ite_true,
          deg_val (show d + 2 ≤ n by omega), deg_val (show (e : ℕ) + 1 ≤ n by omega)]
        rw [add_comm 1 (e : ℕ), show d + 2 - ((e : ℕ) + 1) = d + 1 - e by omega]
  have hlast : wire (Fin.last s) = c.outputs 0 := by
    simp [wire, show ¬s < N + c.size by omega]
  rw [key n hn le_rfl, hlast, ← rename_homogeneousComponent]
  simp only [H, progHomog_eq]
  rfl

/-- The coordinates of the parse table: the coefficients of the monomials of degree `n` of the
table at the last slot, polynomials with integer coefficients in the parameters. -/
@[expose] noncomputable def coord (m s n : ℕ) (μ : Fin m →₀ ℕ) : MvPolynomial (Param m s n) ℤ :=
  (table m s n n (Fin.last s)).coeff μ

/-- **Parse tables, coordinatewise** [OpenAI2026HamiltonianPermanent, Lemma 16.1]: some
specialization of the parameters gives every coefficient of the degree-`n` component. -/
theorem exists_coeff_eq_spec_coord {P : MvPolynomial (Fin m) K} (hP : ComputedWithin P s)
    (hn : 1 ≤ n) :
    ∃ x : Param m s n → K, ∀ μ, (homogeneousComponent n P).coeff μ = spec x (coord m s n μ) := by
  obtain ⟨x, hx⟩ := exists_eq_map_table hP hn
  exact ⟨x, fun μ => by rw [hx, coeff_map, coord]⟩

/-- **The degree of the coordinates** [OpenAI2026HamiltonianPermanent, Lemma 16.1]: each
coordinate has total degree at most `2n - 1` in the parameters. -/
theorem totalDegree_coord_le (hn : 1 ≤ n) (μ : Fin m →₀ ℕ) :
    (coord m s n μ).totalDegree ≤ 2 * n - 1 :=
  totalDegree_coeff_table_le n hn _ μ

/-! ### The coefficients of the parse table -/

/-- With the parameters joined to the variables, the table at degree `d`, `1 ≤ d ≤ n`, has
coefficient norm at most `B^{2d - 1}` for `B ≥ max(m, n (s + 1)²)`. -/
private theorem coeffNorm1_table_le {B : ℕ} (hBm : m ≤ B) (hBn : n * (s + 1) ^ 2 ≤ B) (d : ℕ)
    (hd : 1 ≤ d) (hdn : d ≤ n) (g : Fin (s + 1)) :
    ((sumRingEquiv ℤ (Fin m) (Param m s n)).symm (table m s n d g)).coeffNorm1 ≤
      B ^ (2 * d - 1) := by
  set e := (sumRingEquiv ℤ (Fin m) (Param m s n)).symm
  have hCX (t : Param m s n) : (e (C (X t))).coeffNorm1 = 1 := by
    rw [sumRingEquiv_symm_C_X, coeffNorm1_X]
  have hX (i : Fin m) : (e (X i)).coeffNorm1 = 1 := by
    rw [sumRingEquiv_symm_X, coeffNorm1_X]
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d, hd with
    | 1, _ =>
      rw [table_one, map_sum]
      refine (coeffNorm1_sum_le _ _).trans ?_
      calc ∑ i, (e (C (X (Sum.inl (g, i))) * X i)).coeffNorm1
          ≤ ∑ _i : Fin m, 1 := sum_le_sum fun i _ => by
            rw [map_mul]
            exact (coeffNorm1_mul_le _ _).trans (by rw [hCX, hX])
        _ ≤ B ^ (2 * 1 - 1) := by simpa using hBm
    | d + 2, _ =>
      rw [table_add_two]
      simp only [map_sum, map_mul]
      refine (coeffNorm1_sum_le _ _).trans ?_
      calc ∑ e' : Fin (d + 1), (∑ a, ∑ b, e (C (X (Sum.inr (g, deg n (d + 2),
            deg n (e' + 1), a, b)))) * e (table m s n (e' + 1) a) *
              e (table m s n (d + 1 - e') b)).coeffNorm1
          ≤ ∑ _e' : Fin (d + 1), ∑ _a : Fin (s + 1), ∑ _b : Fin (s + 1), B ^ (2 * d + 2) := by
            refine sum_le_sum fun e' _ => (coeffNorm1_sum_le _ _).trans <|
              sum_le_sum fun a _ => (coeffNorm1_sum_le _ _).trans <| sum_le_sum fun b _ => ?_
            have he := e'.isLt
            refine (coeffNorm1_mul_le _ _).trans <|
              (Nat.mul_le_mul_right _ (coeffNorm1_mul_le _ _)).trans ?_
            rw [hCX, one_mul, show 2 * d + 2 = (2 * (e' + 1) - 1) + (2 * (d + 1 - e') - 1) by
              omega, pow_add]
            exact Nat.mul_le_mul (ih _ (by omega) (by omega) (by omega) a)
              (ih _ (by omega) (by omega) (by omega) b)
        _ = (d + 1) * (s + 1) ^ 2 * B ^ (2 * d + 2) := by
            simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            ring
        _ ≤ B * B ^ (2 * d + 2) :=
            Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by omega)).trans hBn)
        _ = B ^ (2 * (d + 2) - 1) := by
            rw [← pow_succ']
            congr 1

/-- **The coefficients of the coordinates** [OpenAI2026HamiltonianPermanent, Lemma 16.1]: each
coordinate has coefficient `ℓ¹`-norm at most `B^{2n - 1}` for `B ≥ max(m, n (s + 1)²)`. For
`m = 2n` and `B = max(2n, n (s + 1)²)` its logarithm is `O(n log (n + s + 2))`. -/
theorem coeffNorm1_coord_le {B : ℕ} (hBm : m ≤ B) (hBn : n * (s + 1) ^ 2 ≤ B) (hn : 1 ≤ n)
    (μ : Fin m →₀ ℕ) : (coord m s n μ).coeffNorm1 ≤ B ^ (2 * n - 1) := by
  refine le_trans ?_ (coeffNorm1_table_le hBm hBn n hn le_rfl (Fin.last s))
  rw [coeffNorm1_sumRingEquiv_symm, coord]
  by_cases hμ : μ ∈ (table m s n n (Fin.last s)).support
  · exact single_le_sum (f := fun μ' => ((table m s n n (Fin.last s)).coeff μ').coeffNorm1)
      (fun _ _ => Nat.zero_le _) hμ
  · rw [notMem_support_iff.1 hμ, coeffNorm1_zero]
    exact Nat.zero_le _

end Cslib.Circuits.Arithmetic.ParseTable
