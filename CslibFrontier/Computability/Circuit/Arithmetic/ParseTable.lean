/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import CslibFrontier.Foundations.Data.MvPolynomial.HomogeneousComponent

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
Every coefficient of `T_{g,d}` has total degree at most `2d - 1` in the parameters
(`Cslib.Circuits.Arithmetic.ParseTable.totalDegree_coeff_table_le`).

The proof is the paper's. The degree-`d` component of a gate, `d ≥ 2`, is a linear combination of
products of components of degrees `e` and `d - e`, `1 ≤ e < d`
(`Cslib.Circuits.Arithmetic.ParseTable.exists_comb`): for a product the components of degree
`0` are constants, and the dependencies on earlier degree-`d` components are expanded in
topological order. The last slot copies the output gate.

All coefficients of the table are nonnegative integers, so the `ℓ¹`-norm of the coefficients of
a coordinate (`Cslib.Circuits.Arithmetic.ParseTable.l1`) is at most the value of the table at all
ones, which the recursion bounds by `B^{2n - 1}` for `B ≥ max(m, n (s + 1)²)`
(`Cslib.Circuits.Arithmetic.ParseTable.l1_coord_le`); with `m = 2n` variables its logarithm is
`O(n log (n + s + 2))`, as in the paper.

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

theorem card_param (m s n : ℕ) :
    Fintype.card (Param m s n) = (s + 1) * m + (s + 1) ^ 3 * (n + 1) ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

variable {m s n : ℕ}

/-- The index of a degree in the parameters, capped at `n`. -/
@[expose] def deg (n d : ℕ) : Fin (n + 1) := ⟨min d n, Nat.lt_succ_of_le (min_le_right d n)⟩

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
def CoeffDegLE {σ τ : Type} (D : ℕ) (p : MvPolynomial σ (MvPolynomial τ ℤ)) : Prop :=
  ∀ μ, (p.coeff μ).totalDegree ≤ D

theorem CoeffDegLE.add {σ τ : Type} {D : ℕ} {p q : MvPolynomial σ (MvPolynomial τ ℤ)}
    (hp : CoeffDegLE D p) (hq : CoeffDegLE D q) : CoeffDegLE D (p + q) := fun μ => by
  have : (p + q).coeff μ = p.coeff μ + q.coeff μ := by simp
  rw [this]
  exact (totalDegree_add _ _).trans (max_le (hp μ) (hq μ))

theorem CoeffDegLE.sum {σ τ ι : Type} {D : ℕ} (S : Finset ι)
    {p : ι → MvPolynomial σ (MvPolynomial τ ℤ)} (hp : ∀ i ∈ S, CoeffDegLE D (p i)) :
    CoeffDegLE D (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun μ => by simp
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (hp i (mem_insert_self _ _)).add (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem CoeffDegLE.mul {σ τ : Type} {D E : ℕ} {p q : MvPolynomial σ (MvPolynomial τ ℤ)}
    (hp : CoeffDegLE D p) (hq : CoeffDegLE E q) : CoeffDegLE (D + E) (p * q) := fun μ => by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun ab _ =>
    (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem CoeffDegLE.C_X_mul {σ τ : Type} {D : ℕ} (t : τ) {p : MvPolynomial σ (MvPolynomial τ ℤ)}
    (hp : CoeffDegLE D p) : CoeffDegLE (1 + D) (C (X t) * p) := fun μ => by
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

variable {K : Type} [CommRing K]

/-- The specialization of the parameters at `x`. -/
@[expose] noncomputable def spec (x : Param m s n → K) : MvPolynomial (Param m s n) ℤ →+* K :=
  eval₂Hom (Int.castRingHom K) x

theorem map_table_one (x : Param m s n → K) (g : Fin (s + 1)) :
    map (spec x) (table m s n 1 g) = ∑ i, C (x (Sum.inl (g, i))) * X i := by
  simp [table_one, spec]

theorem map_table_add_two (x : Param m s n → K) (d : ℕ) (g : Fin (s + 1)) :
    map (spec x) (table m s n (d + 2) g) = ∑ e : Fin (d + 1), ∑ a, ∑ b,
      C (x (Sum.inr (g, deg n (d + 2), deg n (e + 1), a, b))) *
        map (spec x) (table m s n (e + 1) a) * map (spec x) (table m s n (d + 1 - e) b) := by
  simp [table_add_two, spec]

/-! ### Linear combinations of products of components -/

variable (hc : ℕ → ℕ → MvPolynomial (Fin m) K)

/-- `Q` is a linear combination of the products `hc a (e + 1) * hc b (d - (e + 1))`,
`e + 1 < d`, `a, b < s`. -/
def Comb (s d : ℕ) (Q : MvPolynomial (Fin m) K) : Prop :=
  ∃ y : ℕ → ℕ → ℕ → K, Q = ∑ e ∈ range (d - 1), ∑ a ∈ range s, ∑ b ∈ range s,
    C (y e a b) * hc a (e + 1) * hc b (d - (e + 1))

variable {hc}

theorem Comb.zero (d : ℕ) : Comb hc s d 0 := ⟨0, by simp⟩

theorem Comb.add {d : ℕ} {Q Q' : MvPolynomial (Fin m) K} (h : Comb hc s d Q)
    (h' : Comb hc s d Q') : Comb hc s d (Q + Q') := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨y', rfl⟩ := h'
  refine ⟨y + y', ?_⟩
  simp only [Pi.add_apply, C_add, add_mul, sum_add_distrib]

theorem Comb.C_mul {d : ℕ} (c : K) {Q : MvPolynomial (Fin m) K} (h : Comb hc s d Q) :
    Comb hc s d (C c * Q) := by
  obtain ⟨y, rfl⟩ := h
  refine ⟨fun e a b => c * y e a b, ?_⟩
  simp only [mul_sum, map_mul, mul_assoc]

theorem Comb.sum {d : ℕ} {ι : Type} (S : Finset ι) {Q : ι → MvPolynomial (Fin m) K}
    (h : ∀ i ∈ S, Comb hc s d (Q i)) : Comb hc s d (∑ i ∈ S, Q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Comb.zero d
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Comb.basic {d e a b : ℕ} (he : e + 1 < d) (ha : a < s) (hb : b < s) :
    Comb hc s d (hc a (e + 1) * hc b (d - (e + 1))) := by
  classical
  refine ⟨fun e' a' b' => if e' = e ∧ a' = a ∧ b' = b then 1 else 0, ?_⟩
  rw [sum_eq_single e, sum_eq_single a, sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro h
    exact absurd (mem_range.2 hb) h
  · intro a' _ ha'
    refine sum_eq_zero fun b' _ => ?_
    simp [ha']
  · intro h
    exact absurd (mem_range.2 ha) h
  · intro e' _ he'
    refine sum_eq_zero fun a' _ => sum_eq_zero fun b' _ => ?_
    simp [he']
  · intro h
    exact absurd (mem_range.2 (by omega)) h

/-- **Components of a straight-line program.** If each of the first `s` entries of `l` is a
variable, a constant, or the sum or product of two earlier entries, the component of degree
`d ≥ 2` of each entry is a linear combination of products of components of degrees `e` and
`d - e`, `1 ≤ e < d`. -/
theorem exists_comb (l : ℕ → MvPolynomial (Fin m) K)
    (hl : ∀ k < s, (∃ i, l k = X i) ∨ (∃ a, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j))
    {d : ℕ} (hd : 2 ≤ d) :
    ∀ k < s, Comb (fun a e => homogeneousComponent e (l a)) s d
      (homogeneousComponent d (l k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases hl k hk with ⟨i, hi⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
    · have hX : homogeneousComponent d (X i : MvPolynomial (Fin m) K) = 0 := by
        ext μ
        rw [coeff_homogeneousComponent]
        by_cases h1 : μ.degree = d
        · rw [ite_eq_left h1, coeff_X]
          by_cases h2 : Finsupp.single i 1 = μ
          · subst h2
            simp at h1
            omega
          · simp [h2]
        · simp [h1]
      rw [hi, hX]
      exact Comb.zero d
    · rw [ha, homogeneousComponent_eq_zero _ _ (by rw [totalDegree_C]; omega)]
      exact Comb.zero d
    · rw [hij, map_add]
      exact (ih i hi (by omega)).add (ih j hj (by omega))
    · rw [hij, homogeneousComponent_mul_eq_sum]
      refine Comb.sum _ fun ef hef => ?_
      have hsum := mem_antidiagonal.1 hef
      rcases Nat.eq_zero_or_pos ef.1 with h0 | h0
      · rw [h0, homogeneousComponent_zero, show ef.2 = d by omega]
        exact (ih j hj (by omega)).C_mul _
      rcases Nat.eq_zero_or_pos ef.2 with h0' | h0'
      · rw [h0', homogeneousComponent_zero, mul_comm, show ef.1 = d by omega]
        exact (ih i hi (by omega)).C_mul _
      · have h := Comb.basic (hc := fun a e => homogeneousComponent e (l a)) (s := s)
          (d := d) (e := ef.1 - 1) (a := i) (b := j) (by omega) (by omega) (by omega)
        rwa [show ef.1 - 1 + 1 = ef.1 by omega, show d - ef.1 = ef.2 by omega] at h

/-! ### The table computes every circuit -/

theorem exists_eq_single_of_degree_eq_one {μ : Fin m →₀ ℕ} (h : μ.degree = 1) :
    ∃ i, μ = Finsupp.single i 1 := by
  classical
  rw [Finsupp.degree_eq_sum] at h
  have hle (k : Fin m) : μ k ≤ 1 := h ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
    by_contra h0
    push Not at h0
    simp [h0] at h
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj
    have := hle j
    simp only [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hj)]
    have hpair : μ i + μ j ≤ 1 := by
      rw [← h, ← sum_pair (Ne.symm hj)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    omega

/-- The component of degree one is a linear form. -/
theorem homogeneousComponent_one (P : MvPolynomial (Fin m) K) :
    homogeneousComponent 1 P = ∑ i, C (P.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext μ
  rw [coeff_homogeneousComponent]
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  by_cases h1 : μ.degree = 1
  · rw [ite_eq_left h1]
    obtain ⟨i₀, rfl⟩ := exists_eq_single_of_degree_eq_one h1
    rw [sum_eq_single i₀]
    · simp
    · intro i _ hi
      have : Finsupp.single i 1 ≠ Finsupp.single i₀ 1 := fun h =>
        hi (Finsupp.single_left_injective one_ne_zero h)
      simp [this]
    · exact fun h => absurd (mem_univ _) h
  · rw [ite_eq_right h1]
    refine (sum_eq_zero fun i _ => ?_).symm
    have : Finsupp.single i 1 ≠ μ := by
      rintro rfl
      simp at h1
    simp [this]

theorem deg_val {d : ℕ} (hd : d ≤ n) : (deg n d : ℕ) = d := min_eq_left hd

/-- **Parse tables** [OpenAI2026HamiltonianPermanent, Lemma 16.1]: over every commutative ring,
the homogeneous component of degree `n ≥ 1` of a polynomial computed within `s` nodes is the parse
table at the last slot with the parameters specialized. -/
theorem exists_eq_map_table {P : MvPolynomial (Fin m) K} (hP : ComputedWithin P s)
    (hn : 1 ≤ n) :
    ∃ x : Param m s n → K,
      homogeneousComponent n P = map (spec x) (table m s n n (Fin.last s)) := by
  classical
  obtain ⟨l, hl, kout, hkout, hPl⟩ := hP.exists_steps
  -- the gate held by each slot; the last slot copies the output
  let kOf : Fin (s + 1) → ℕ := fun g => if g = Fin.last s then kout else g.val
  have hkOf (g : Fin (s + 1)) : kOf g < s := by
    by_cases hg : g = Fin.last s
    · simp only [kOf, hg, ite_true]
      exact hkout
    · simp only [kOf, hg, ite_false]
      exact Fin.val_lt_last hg
  have hkOf_castSucc (a : Fin s) : kOf a.castSucc = a := by
    simp only [kOf, ite_eq_right (Fin.castSucc_ne_last a), Fin.val_castSucc]
  choose y hy using fun (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : k < s) => exists_comb l hl hd k hk
  let x : Param m s n → K := fun
    | .inl (g, i) => (l (kOf g)).coeff (Finsupp.single i 1)
    | .inr (g, D, E, a, b) => if h : 2 ≤ (D : ℕ) ∧ a ≠ Fin.last s ∧ b ≠ Fin.last s then
        y D h.1 (kOf g) (hkOf g) (E - 1) a b else 0
  refine ⟨x, ?_⟩
  have key (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) (g : Fin (s + 1)) :
      map (spec x) (table m s n d g) = homogeneousComponent d (l (kOf g)) := by
    induction d using Nat.strong_induction_on generalizing g with
    | _ d ih =>
      match d, hd1 with
      | 1, _ =>
        rw [map_table_one, homogeneousComponent_one]
      | d + 2, _ =>
        rw [map_table_add_two, hy (d + 2) (by omega) (kOf g) (hkOf g)]
        rw [show d + 2 - 1 = d + 1 by omega, ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun e _ => ?_
        have he := e.isLt
        rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range]
        have hlast (b : Fin (s + 1)) :
            x (.inr (g, deg n (d + 2), deg n (e + 1), Fin.last s, b)) = 0 :=
          dite_eq_right fun h => absurd rfl h.2.1
        simp only [hlast, C_0, zero_mul, sum_const_zero, add_zero]
        refine sum_congr rfl fun a _ => ?_
        rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range]
        have hlast' : x (.inr (g, deg n (d + 2), deg n (e + 1), a.castSucc, Fin.last s)) = 0 :=
          dite_eq_right fun h => absurd rfl h.2.2
        simp only [hlast', C_0, zero_mul, add_zero]
        refine sum_congr rfl fun b _ => ?_
        rw [ih (e + 1) (by omega) (by omega) (by omega), ih (d + 1 - e) (by omega) (by omega)
          (by omega), hkOf_castSucc, hkOf_castSucc,
          show d + 2 - (e + 1) = d + 1 - e by omega]
        congr 3
        have h2 : 2 ≤ ((deg n (d + 2) : Fin (n + 1)) : ℕ) := by rw [deg_val (by omega)]; omega
        simp only [x, dite_eq_left (show 2 ≤ ((deg n (d + 2) : Fin (n + 1)) : ℕ) ∧
          a.castSucc ≠ Fin.last s ∧ b.castSucc ≠ Fin.last s from
            ⟨h2, Fin.castSucc_ne_last a, Fin.castSucc_ne_last b⟩)]
        have hD : ((deg n (d + 2) : Fin (n + 1)) : ℕ) = d + 2 := deg_val (by omega)
        have hE : ((deg n (e + 1) : Fin (n + 1)) : ℕ) - 1 = e := by
          rw [deg_val (by omega)]
          omega
        simp only [Fin.val_castSucc]
        rw [hE]
        have hyD : ∀ (D : ℕ) (_ : D = d + 2) (h1 : 2 ≤ D) (h2 : 2 ≤ d + 2),
            y D h1 (kOf g) (hkOf g) = y (d + 2) h2 (kOf g) (hkOf g) := by
          rintro D rfl h1 h2
          rfl
        rw [hyD _ hD]
  have hlast : kOf (Fin.last s) = kout := by simp [kOf]
  rw [key n hn le_rfl, hlast, hPl]

/-- The coordinates of the parse table: the coefficients of the monomials of degree `n` of the
table at the last slot, polynomials with integer coefficients in the parameters. -/
@[expose] noncomputable def coord (m s n : ℕ) (μ : Fin m →₀ ℕ) : MvPolynomial (Param m s n) ℤ :=
  (table m s n n (Fin.last s)).coeff μ

/-- **Parse tables, coordinatewise** [OpenAI2026HamiltonianPermanent, Lemma 16.1]: some
specialization of the parameters gives every coefficient of the degree-`n` component, and each
coordinate has total degree at most `2n - 1` in the parameters. -/
theorem exists_coeff_eq_spec_coord {P : MvPolynomial (Fin m) K} (hP : ComputedWithin P s)
    (hn : 1 ≤ n) :
    ∃ x : Param m s n → K, ∀ μ, (homogeneousComponent n P).coeff μ = spec x (coord m s n μ) := by
  obtain ⟨x, hx⟩ := exists_eq_map_table hP hn
  exact ⟨x, fun μ => by rw [hx, coeff_map, coord]⟩

theorem totalDegree_coord_le (hn : 1 ≤ n) (μ : Fin m →₀ ℕ) :
    (coord m s n μ).totalDegree ≤ 2 * n - 1 :=
  totalDegree_coeff_table_le n hn _ μ

/-! ### The coefficients of the parse table -/

/-- The `ℓ¹`-norm of the coefficients of a polynomial with integer coefficients. -/
@[expose] def l1 {τ : Type} (q : MvPolynomial τ ℤ) : ℤ := ∑ ν ∈ q.support, |q.coeff ν|

/-- All coefficients of all coefficients are nonnegative. -/
def Nonneg {σ τ : Type} (p : MvPolynomial σ (MvPolynomial τ ℤ)) : Prop :=
  ∀ μ ν, 0 ≤ (p.coeff μ).coeff ν

theorem Nonneg.add {σ τ : Type} {p q : MvPolynomial σ (MvPolynomial τ ℤ)} (hp : Nonneg p)
    (hq : Nonneg q) : Nonneg (p + q) := fun μ ν => by
  have : ((p + q).coeff μ).coeff ν = (p.coeff μ).coeff ν + (q.coeff μ).coeff ν := by simp
  rw [this]
  exact add_nonneg (hp μ ν) (hq μ ν)

theorem Nonneg.sum {σ τ ι : Type} (S : Finset ι) {p : ι → MvPolynomial σ (MvPolynomial τ ℤ)}
    (hp : ∀ i ∈ S, Nonneg (p i)) : Nonneg (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun μ ν => by simp
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (hp i (mem_insert_self _ _)).add (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem Nonneg.mul {σ τ : Type} {p q : MvPolynomial σ (MvPolynomial τ ℤ)} (hp : Nonneg p)
    (hq : Nonneg q) : Nonneg (p * q) := fun μ ν => by
  classical
  rw [coeff_mul, coeff_sum]
  refine sum_nonneg fun ab _ => ?_
  rw [coeff_mul]
  exact sum_nonneg fun cd _ => mul_nonneg (hp _ _) (hq _ _)

theorem Nonneg.C_X {σ τ : Type} (t : τ) : Nonneg (C (X t) : MvPolynomial σ (MvPolynomial τ ℤ)) :=
  fun μ ν => by
    classical
    rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> norm_num
    · simp

theorem Nonneg.X {σ τ : Type} (i : σ) : Nonneg (X i : MvPolynomial σ (MvPolynomial τ ℤ)) :=
  fun μ ν => by
    classical
    rw [coeff_X]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> norm_num
    · simp

theorem nonneg_table (d : ℕ) (g : Fin (s + 1)) : Nonneg (table m s n d g) := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d with
    | 0 => rw [table]; exact fun μ ν => by simp
    | 1 =>
      rw [table_one]
      exact Nonneg.sum _ fun i _ => (Nonneg.C_X _).mul (Nonneg.X i)
    | d + 2 =>
      rw [table_add_two]
      refine Nonneg.sum _ fun e _ => Nonneg.sum _ fun a _ => Nonneg.sum _ fun b _ => ?_
      have he := e.isLt
      exact ((Nonneg.C_X _).mul (ih _ (by omega) a)).mul (ih _ (by omega) b)

/-- The value at all ones, in both sets of variables. -/
@[expose] noncomputable def ones {σ τ : Type} : MvPolynomial σ (MvPolynomial τ ℤ) →+* ℤ :=
  (eval fun _ => (1 : ℤ)).comp (map (eval fun _ => (1 : ℤ)))

theorem eval_one_eq_sum {τ : Type} (q : MvPolynomial τ ℤ) :
    eval (fun _ => (1 : ℤ)) q = ∑ ν ∈ q.support, q.coeff ν := by
  rw [eval_eq]
  simp

/-- With nonnegative coefficients, the `ℓ¹`-norm of each coefficient is at most the value at all
ones. -/
theorem l1_coeff_le_ones {σ τ : Type} {p : MvPolynomial σ (MvPolynomial τ ℤ)} (hp : Nonneg p)
    (μ : σ →₀ ℕ) : l1 (p.coeff μ) ≤ ones p := by
  classical
  have hl1 : l1 (p.coeff μ) = eval (fun _ => (1 : ℤ)) (p.coeff μ) := by
    rw [l1, eval_one_eq_sum]
    exact sum_congr rfl fun ν _ => abs_of_nonneg (hp μ ν)
  have hev (μ' : σ →₀ ℕ) : 0 ≤ eval (fun _ => (1 : ℤ)) (p.coeff μ') := by
    rw [eval_one_eq_sum]
    exact sum_nonneg fun ν _ => hp μ' ν
  have hones : ones p = ∑ μ' ∈ (map (eval fun _ => (1 : ℤ)) p).support,
      eval (fun _ => (1 : ℤ)) (p.coeff μ') := by
    rw [ones, RingHom.comp_apply, eval_one_eq_sum]
    exact sum_congr rfl fun μ' _ => coeff_map _ _ _
  rw [hl1, hones]
  by_cases hμ : μ ∈ (map (eval fun _ => (1 : ℤ)) p).support
  · exact single_le_sum (fun μ' _ => hev μ') hμ
  · rw [mem_support_iff, coeff_map, not_not] at hμ
    rw [hμ]
    exact sum_nonneg fun μ' _ => hev μ'

theorem ones_C_X {σ τ : Type} (t : τ) : ones (C (X t) : MvPolynomial σ (MvPolynomial τ ℤ)) = 1 := by
  simp [ones]

theorem ones_X {σ τ : Type} (i : σ) : ones (X i : MvPolynomial σ (MvPolynomial τ ℤ)) = 1 := by
  simp [ones]

/-- **The size of the parse table:** its value at all ones is at most `B^{2d - 1}` for
`B ≥ max(m, n (s + 1)²)`, `1 ≤ d ≤ n`. -/
theorem ones_table_le {B : ℤ} (hBm : (m : ℤ) ≤ B) (hBn : (n : ℤ) * (s + 1) ^ 2 ≤ B)
    (hB1 : 1 ≤ B) (d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) (g : Fin (s + 1)) :
    ones (table m s n d g) ≤ B ^ (2 * d - 1) := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    match d, hd with
    | 1, _ =>
      rw [table_one, map_sum]
      simp only [map_mul, ones_C_X, ones_X, mul_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      simpa using hBm
    | d + 2, _ =>
      rw [table_add_two]
      simp only [map_sum, map_mul, ones_C_X, one_mul]
      have hterm (e : Fin (d + 1)) (a b : Fin (s + 1)) :
          ones (table m s n (e + 1) a) * ones (table m s n (d + 1 - e) b) ≤ B ^ (2 * d + 2) := by
        have he := e.isLt
        have h1 := ih (e + 1) (by omega) (by omega) (by omega) a
        have h2 := ih (d + 1 - e) (by omega) (by omega) (by omega) b
        have h1' : 0 ≤ ones (table m s n (e + 1) a) := by
          have := l1_coeff_le_ones (nonneg_table (m := m) (s := s) (n := n) (e + 1) a) 0
          exact (sum_nonneg fun _ _ => abs_nonneg _).trans this
        calc ones (table m s n (e + 1) a) * ones (table m s n (d + 1 - e) b)
            ≤ B ^ (2 * ((e : ℕ) + 1) - 1) * B ^ (2 * (d + 1 - (e : ℕ)) - 1) :=
              mul_le_mul h1 h2 (by
                have := l1_coeff_le_ones (nonneg_table (m := m) (s := s) (n := n) (d + 1 - e) b) 0
                exact (sum_nonneg fun _ _ => abs_nonneg _).trans this) (by positivity)
          _ = B ^ (2 * d + 2) := by rw [← pow_add]; congr 1; omega
      calc ∑ e : Fin (d + 1), ∑ a, ∑ b,
            ones (table m s n (e + 1) a) * ones (table m s n (d + 1 - e) b)
          ≤ ∑ _e : Fin (d + 1), ∑ _a : Fin (s + 1), ∑ _b : Fin (s + 1), B ^ (2 * d + 2) :=
            sum_le_sum fun e _ => sum_le_sum fun a _ => sum_le_sum fun b _ => hterm e a b
        _ = ((d + 1) * (s + 1) ^ 2 : ℕ) * B ^ (2 * d + 2) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ B * B ^ (2 * d + 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine le_trans ?_ hBn
            push_cast
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show d + 1 ≤ n by omega))
              (by positivity)
        _ = B ^ (2 * (d + 2) - 1) := by
            rw [← pow_succ']
            congr 1

/-- **The coefficients of the coordinates** [OpenAI2026HamiltonianPermanent, Lemma 16.1]: each
coordinate has coefficient `ℓ¹`-norm at most `B^{2n - 1}` for `B ≥ max(m, n (s + 1)²)`. -/
theorem l1_coord_le {B : ℤ} (hBm : (m : ℤ) ≤ B) (hBn : (n : ℤ) * (s + 1) ^ 2 ≤ B) (hB1 : 1 ≤ B)
    (hn : 1 ≤ n) (μ : Fin m →₀ ℕ) : l1 (coord m s n μ) ≤ B ^ (2 * n - 1) :=
  (l1_coeff_le_ones (nonneg_table n _) μ).trans (ones_table_le hBm hBn hB1 n hn le_rfl _)

end Cslib.Circuits.Arithmetic.ParseTable
