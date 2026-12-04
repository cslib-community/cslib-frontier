/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Unit

/-!
# Price systems and spectral spaces

A *price system* (`Cslib.PartyTensor.PriceSystem`) on a pseudometric space `X` has a spectral
point `φ_z` and a *rate* `r(z) ≥ 0` for every finite family `z` of points; the price of a tensor
whose party `p` is placed at `z p` is `H(t; z) = r(z) log φ_z(t)`. It satisfies the transport rule
of [OpenAI2026HamiltonianPermanent, Lemma 2.1] and gives zero price to nonzero tensors placed at a
single site when the party set is nonempty. On nonzero tensors with nonempty party sets,
restrictions do not raise prices and prices add on products. A cover by `L` tensors, each zero
or of price at most `c`, costs at most `c + r(z) log L`
(`Cslib.PartyTensor.PriceSystem.price_le_of_coveredBy`).

The library's spectral points are multiplicative upper functionals with cover subadditivity.
The manuscript assumes direct-sum additivity. This interface allows pseudometric placements
and uses real prices, assigning zero to a zero array through `Real.log_zero`. The manuscript uses
metric sites and assigns the zero tensor price `-∞`. The cover theorem treats zero arrays
explicitly and the weighted supremum ranges over nonzero sectors.

Two price systems:

* a priced space (`Cslib.PartyTensor.PricedSpace.toPriceSystem`), with rate `scale z`;
* a *spectral space* (`Cslib.PartyTensor.SpectralSpace`), after
  [OpenAI2026HamiltonianPermanent, Section 2.1]: the rate of `z` is `δ(A)` for the set `A` of the
  occupied sites. Positive-rate points are normalized at unit tensors. Prices agree after grouping
  legs or adding one-dimensional slots. The rate of two points is their distance. Its rate at `z` is
  the diagonal rate `δ(A) = H(Δ_A(2)) / log 2` of the sites
  (`Cslib.PartyTensor.SpectralSpace.price_unit_two`), so the sum rule is the paper's (P3) with
  `δ(A)`, and transport (P2) follows by the paper's proof: the legs of a tensor at `y` are a
  restriction of the legs at `x` times one wire per leg, and a wire of dimension `q` from `a` to
  `b` costs `d(a, b) log q` (`Cslib.PartyTensor.SpectralSpace.transport`).

## Main definitions

* `Cslib.PartyTensor.PriceSystem`, `Cslib.PartyTensor.PriceSystem.price`,
  `Cslib.PartyTensor.PriceSystem.weightedPrice`.
* `Cslib.PartyTensor.SpectralSpace`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 2.1 and
  Lemma 2.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor

open Finset

/-- A *price system*: a spectral point and a nonnegative rate for every finite family of points,
the price being `rate · log φ`, with the transport rule and price at most zero at one point. -/
structure PriceSystem (K : Type) [Field K] (X : Type*) [PseudoMetricSpace X] where
  /-- The spectral point on the tensors over a finite family of points. -/
  point : ∀ {I : Type} [Fintype I] [DecidableEq I], (I → X) → SpectralPoint K I
  /-- The rate of a finite family of points. -/
  rate : ∀ {I : Type} [Fintype I] [DecidableEq I], (I → X) → ℝ
  rate_nonneg : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → X), 0 ≤ rate z
  /-- **Transport**: moving the legs of a nonzero tensor from `z'` to `z` raises its price at most
  by the distances moved times the logarithms of the local dimensions. -/
  transport_le : ∀ {I : Type} [Fintype I] [DecidableEq I] (z z' : I → X) (t : PartyTensor K I)
    (y : ∀ p, t.Index p), t.entry y ≠ 0 →
    rate z * Real.log (point z t) ≤
      rate z' * Real.log (point z' t) + ∑ p, dist (z p) (z' p) * Real.log (Fintype.card (t.Index p))
  /-- A tensor with all its legs at one point costs at most nothing. -/
  const_le : ∀ {I : Type} [Fintype I] [DecidableEq I] (o : X) (t : PartyTensor K I),
    rate (fun _ : I => o) * Real.log (point (fun _ : I => o) t) ≤ 0

namespace PriceSystem

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] (P : PriceSystem K X)
  {I : Type} [Fintype I] [DecidableEq I]

/-- The real *price* `H(t; z) = r(z) log φ_z(t)`, with value zero on the zero array. -/
@[expose] noncomputable def price (z : I → X) (t : PartyTensor K I) : ℝ :=
  P.rate z * Real.log (P.point z t)

/-- **Transport** (P2) [OpenAI2026HamiltonianPermanent, Lemma 2.1]. -/
theorem transport (z z' : I → X) (t : PartyTensor K I) (y : ∀ p, t.Index p)
    (hy : t.entry y ≠ 0) :
    |P.price z t - P.price z' t| ≤
      ∑ p, dist (z p) (z' p) * Real.log (Fintype.card (t.Index p)) := by
  rw [abs_sub_le_iff]
  constructor
  · rw [price, price]
    linarith [P.transport_le z z' t y hy]
  · have := P.transport_le z' z t y hy
    simp only [dist_comm (z' _)] at this
    rw [price, price]
    linarith

theorem price_const_le (o : X) (t : PartyTensor K I) : P.price (fun _ => o) t ≤ 0 :=
  P.const_le o t

theorem one_le_point [Nonempty I] (z : I → X) {t : PartyTensor K I} {y : ∀ p, t.Index p}
    (h : t.entry y ≠ 0) : 1 ≤ P.point z t :=
  (P.point z).toUpperFunctional.one_le h

/-- **(P1), restrictions.** -/
theorem price_le_of_le [Nonempty I] (z : I → X) {s t : PartyTensor K I} (hst : s ≤ t)
    {y : ∀ p, s.Index p} (hs : s.entry y ≠ 0) : P.price z s ≤ P.price z t := by
  have h1 := P.one_le_point z hs
  have h2 : P.point z s ≤ P.point z t := (P.point z).toUpperFunctional.monotone hst
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h2) (P.rate_nonneg z)

/-- **(P1), products.** -/
theorem price_mul [Nonempty I] (z : I → X) {s t : PartyTensor K I} {y : ∀ p, s.Index p}
    {y' : ∀ p, t.Index p} (hs : s.entry y ≠ 0) (ht : t.entry y' ≠ 0) :
    P.price z (s * t) = P.price z s + P.price z t := by
  have h1 := P.one_le_point z hs
  have h2 := P.one_le_point z ht
  rw [price, price, price, (P.point z).map_mul s t,
    Real.log_mul (by positivity) (by positivity), mul_add]

/-- Equivalent tensors have the same price. -/
theorem price_congr (z : I → X) {s t : PartyTensor K I} (h : AntisymmRel (· ≤ ·) s t) :
    P.price z s = P.price z t := by
  rw [price, price, (P.point z).toUpperFunctional.congr h]

/-- The price of a power. -/
theorem price_pow (z : I → X) (t : PartyTensor K I) (h : ℕ) :
    P.price z (t ^ h) = h * P.price z t := by
  rw [price, price, (P.point z).map_pow, Real.log_pow]
  ring

/-- **The sum rule** (P3) [OpenAI2026HamiltonianPermanent, Lemma 2.1] with the rate of the
placement: a nonzero tensor covered by `L` tensors, each zero or of price at most `c`, has price
at most `c + r(z) log L`. -/
theorem price_le_of_coveredBy [Nonempty I] (z : I → X) {L : ℕ} {s : PartyTensor K I}
    {b : Fin L → PartyTensor K I} (hs : s.CoveredBy b) {y : ∀ p, s.Index p} (hy : s.entry y ≠ 0)
    {c : ℝ} (hb : ∀ k, (∀ x, (b k).entry x = 0) ∨ P.price z (b k) ≤ c) :
    P.price z s ≤ c + P.rate z * Real.log L :=
  (P.point z).mul_log_le_of_coveredBy (P.rate_nonneg z) hs hy hb

/-- The *weighted price* [OpenAI2026HamiltonianPermanent, Equation (11.1)]: the supremum over
`h ≥ 1` and the weights `w` of `(H([t^{⊗h}]_w; z) + ∑ p, w p) / h`, over the nonzero sectors. -/
@[expose] noncomputable def weightedPrice (z : I → X) (t : PartyTensor K I)
    (wt : ∀ p, t.Index p → ℝ) : EReal :=
  weightedPriceOf (P.price z) t wt

/-- Each nonzero sector bounds the weighted price from below. -/
theorem le_weightedPrice (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) {h : ℕ}
    (hh : 1 ≤ h) (w : I → ℝ) {x} (hx : (t.sector wt h w).entry x ≠ 0) :
    (((P.price z (t.sector wt h w) + ∑ p, w p) / h : ℝ) : EReal) ≤ P.weightedPrice z t wt :=
  le_weightedPriceOf (P.price z) t wt hh w hx

end PriceSystem

/-- A priced space is a price system with its placement-dependent scale. -/
@[expose] noncomputable def PricedSpace.toPriceSystem {K : Type} [Field K] {X : Type*}
    [PseudoMetricSpace X] (P : PricedSpace K X) : PriceSystem K X where
  point := P.point
  rate := P.scale
  rate_nonneg z := (P.scale_pos z).le
  transport_le z z' t _ hy := by
    change P.price z t ≤ P.price z' t + _
    have h := (abs_le.mp (P.transport z z' t hy)).2
    linarith
  const_le o t := by
    by_cases h : ∃ y, t.entry y ≠ 0
    · obtain ⟨y, hy⟩ := h
      exact (P.price_const o hy).le
    · push Not at h
      rw [(P.point _).toUpperFunctional.eq_zero h, Real.log_zero, mul_zero]

theorem PricedSpace.toPriceSystem_price {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X]
    (P : PricedSpace K X) {I : Type} [Fintype I] [DecidableEq I] (z : I → X)
    (t : PartyTensor K I) : P.toPriceSystem.price z t = P.price z t :=
  rfl

theorem PricedSpace.toPriceSystem_weightedPrice {K : Type} [Field K] {X : Type*}
    [PseudoMetricSpace X] (P : PricedSpace K X) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → X) (t : PartyTensor K I) (wt : ∀ p, t.Index p → ℝ) :
    P.toPriceSystem.weightedPrice z t wt = P.weightedPrice z t wt :=
  rfl

/-- A *spectral space* after [OpenAI2026HamiltonianPermanent, Section 2.1]: a pseudometric
space with multiplicative upper functionals on finite placements and a rate `δ(A)` for each
finite set. The functionals are normalized on unit tensors whenever the rate is positive.
The price at `z` is `δ(A) log φ_z` for the set `A` of occupied sites. Prices of nonzero arrays
agree after grouping legs or adding one-dimensional slots. The rate of two points is their
distance, and the empty set has rate `0`. -/
structure SpectralSpace (K : Type) [Field K] (X : Type*) [PseudoMetricSpace X] [DecidableEq X] where
  /-- The spectral point on the tensors over a finite family of points. -/
  point : ∀ {I : Type} [Fintype I] [DecidableEq I], (I → X) → SpectralPoint K I
  /-- The rate `δ(A)` of a finite set of points. -/
  delta : Finset X → ℝ
  delta_nonneg : ∀ A, 0 ≤ delta A
  delta_empty : delta ∅ = 0
  /-- A wire costs its length: `δ({a, b}) = d(a, b)`. -/
  delta_pair : ∀ a b : X, delta {a, b} = dist a b
  /-- On a support of positive rate the spectral point is normalized on unit tensors. -/
  point_unit : ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → X),
    0 < delta (univ.image z) → ∀ n : ℕ, 1 ≤ n → point z (unit K I n) = n
  /-- Prices agree after grouping legs at their points or adding one-dimensional slots. -/
  price_push : ∀ {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (z : I → X) (π : J → I) (t : PartyTensor K J) (y : ∀ j, t.Index j), t.entry y ≠ 0 →
    delta (univ.image z) * Real.log (point z (push π t)) =
      delta (univ.image (z ∘ π)) * Real.log (point (z ∘ π) t)

namespace SpectralSpace

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
  (S : SpectralSpace K X)

omit [PseudoMetricSpace X] in
private theorem image_pair (a b : X) : (univ : Finset (Fin 2)).image ![a, b] = {a, b} := by
  ext c
  simp [Fin.exists_fin_two, eq_comm]

/-- The logarithmic price of a unit tensor is its support rate times the logarithm of
the unit size, including supports of zero rate. -/
theorem delta_mul_log_unit {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → X)
    (n : ℕ) (hn : 1 ≤ n) : S.delta (univ.image z) * Real.log (S.point z (unit K I n)) =
      S.delta (univ.image z) * Real.log n := by
  rcases (S.delta_nonneg (univ.image z)).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · rw [S.point_unit z h n hn]

/-- The zero-rate spectral system on a singleton uses the support functional on every
party set, including one-party placements. -/
noncomputable def ofSubsingleton (K : Type) [Field K] (Y : Type*) [PseudoMetricSpace Y]
    [DecidableEq Y] [Subsingleton Y] : SpectralSpace K Y where
  point := fun {I} _ _ _ => SpectralPoint.support K I
  delta := fun _ => 0
  delta_nonneg := fun _ => le_rfl
  delta_empty := rfl
  delta_pair := fun x y => by rw [Subsingleton.elim x y, dist_self]
  point_unit := fun _ h => (lt_irrefl _ h).elim
  price_push := by intros; simp

/-- **A wire of dimension `q` from `a` to `b` costs `d(a, b) log q`**. -/
theorem price_wire {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (p q : I) {n : ℕ}
    (hn : 1 ≤ n) :
    S.delta (univ.image z) * Real.log (S.point z (wire K n p q)) =
      dist (z p) (z q) * Real.log n := by
  have hy : (unit K (Fin 2) n).entry (fun _ => (⟨0, hn⟩ : Fin n)) ≠ 0 := by simp [unit_entry]
  rw [wire, S.price_push z ![p, q] _ _ hy, S.delta_mul_log_unit _ n hn]
  congr 1
  have : z ∘ ![p, q] = ![z p, z q] := by
    funext i
    fin_cases i <;> rfl
  rw [this, image_pair, S.delta_pair]

/-- **Transport** (P2) [OpenAI2026HamiltonianPermanent, Lemma 2.1] in a spectral space: the legs
of a tensor at `z` are a restriction of its legs at `z'` times one wire per leg. -/
theorem transport_le {I : Type} [Fintype I] [DecidableEq I] (z z' : I → X) (t : PartyTensor K I)
    (y : ∀ p, t.Index p) (hy : t.entry y ≠ 0) :
    S.delta (univ.image z) * Real.log (S.point z t) ≤
      S.delta (univ.image z') * Real.log (S.point z' t) +
        ∑ p, dist (z p) (z' p) * Real.log (Fintype.card (t.Index p)) := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · have : z = z' := funext fun p => (hI.false p).elim
    subst this
    simp
  let Z : I ⊕ I → X := Sum.elim z z'
  have hcard (p : I) : 1 ≤ Fintype.card (t.Index p) := Fintype.card_pos_iff.2 ⟨y p⟩
  have h1 := S.price_push Z Sum.inl t y hy
  have h2 := S.price_push Z Sum.inr t y hy
  have hZl : Z ∘ Sum.inl = z := rfl
  have hZr : Z ∘ Sum.inr = z' := rfl
  rw [hZl] at h1
  rw [hZr] at h2
  rw [← h1, ← h2]
  -- moving the legs along wires
  have hle := (S.point Z).toUpperFunctional.le_mul (push_le_mul_push Sum.inl Sum.inr t)
  rw [(S.point Z).map_prod] at hle
  have hwire (p : I) : 1 ≤ S.point Z (wire K (Fintype.card (t.Index p)) (Sum.inl p) (Sum.inr p)) :=
    (S.point Z).toUpperFunctional.one_le (y := fun _ _ => ⟨0, hcard p⟩) (by
      change (if ∀ i j : Fin 2, (⟨0, hcard p⟩ : Fin _) = ⟨0, hcard p⟩ then (1 : K) else 0) ≠ 0
      rw [ite_eq_left (fun _ _ => rfl)]
      exact one_ne_zero)
  have hr : 1 ≤ S.point Z (push Sum.inr t) :=
    (S.point Z).toUpperFunctional.one_le (push_entry_ne_zero Sum.inr hy)
  have hl : 1 ≤ S.point Z (push Sum.inl t) :=
    (S.point Z).toUpperFunctional.one_le (push_entry_ne_zero Sum.inl hy)
  have hlog : Real.log (S.point Z (push Sum.inl t)) ≤
      ∑ p, Real.log (S.point Z (wire K (Fintype.card (t.Index p)) (Sum.inl p) (Sum.inr p))) +
        Real.log (S.point Z (push Sum.inr t)) := by
    refine (Real.log_le_log (by linarith) hle).trans_eq ?_
    rw [Real.log_mul (prod_pos fun p _ => by linarith [hwire p]).ne' (by linarith),
      Real.log_prod fun p _ => by linarith [hwire p]]
  have hδ := S.delta_nonneg (univ.image Z)
  have := mul_le_mul_of_nonneg_left hlog hδ
  rw [mul_add, mul_sum] at this
  simp only [S.price_wire Z _ _ (hcard _)] at this
  simpa [Z, add_comm] using this

/-- **A spectral space is a price system** with the rate `δ` of the occupied sites. -/
@[expose] noncomputable def toPriceSystem : PriceSystem K X where
  point := S.point
  rate z := S.delta (univ.image z)
  rate_nonneg _ := S.delta_nonneg _
  transport_le := S.transport_le
  const_le {I} _ _ o t := by
    classical
    rcases isEmpty_or_nonempty I with hI | hI
    · simp [univ_eq_empty, S.delta_empty]
    · have : (univ : Finset I).image (fun _ => o) = {o} := by
        ext c
        simp [eq_comm]
      rw [this, show ({o} : Finset X) = {o, o} by simp, S.delta_pair, dist_self, zero_mul]

/-- **The rate is the diagonal rate** `δ(A) = H(Δ_A(2)) / log 2` of the sites. -/
theorem price_unit_two {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → X) :
    S.toPriceSystem.price z (unit K I 2) = S.delta (univ.image z) * Real.log 2 := by
  change S.delta _ * Real.log (S.point z (unit K I 2)) = _
  simpa using S.delta_mul_log_unit z 2 one_le_two

/-- A tensor with a nonzero entry has nonnegative price at every placement. -/
theorem price_nonneg_of_entry {I : Type} [Fintype I] [DecidableEq I] (z : I → X)
    (T : PartyTensor K I) (y : ∀ i, T.Index i) (hy : T.entry y ≠ 0) :
    0 ≤ S.toPriceSystem.price z T := by
  rcases isEmpty_or_nonempty I with hi | hi
  · simp [PriceSystem.price, toPriceSystem, univ_eq_empty, S.delta_empty]
  exact mul_nonneg (S.delta_nonneg _) (Real.log_nonneg (S.toPriceSystem.one_le_point z hy))

end SpectralSpace

end Cslib.PartyTensor
