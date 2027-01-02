/-
Copyright (c) 2026 Anthropic, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.CommonSubcube.Dial
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.ThresholdCounting

/-!
# Margins and the most profitable allocation (Lemmas 3.3 and 3.4)

A threshold function is a gate `ℓ x = ∑ i, w i x_i - c > 0` whose threshold `c` no input meets
exactly (`CommonSubcube.exists_strictGate_of_isLTF`). Its *margin* at `x` is `|ℓ x|`, and the
*share* of bit `i` is `|w i| / |ℓ x|`. If the shares of the free bits of a subcube add up to less
than one, the gate is constant on it (`CommonSubcube.StrictGate.pos_iff_of_sum_share_lt_one`).

A gate switches a dial on by buying a batch of bits (`CommonSubcube.Offer`), whose smallest weight
sets the dial's scale. No bit is sold twice (`CommonSubcube.IsAllocation`). Each input `x` is
weighted by the product of the squared lengths of the dials, `W_A x`
(`CommonSubcube.allocationWeight`). An allocation is *most profitable*
(`CommonSubcube.MostProfitable`) when it maximizes the total weight divided by `2` to the power of
the total price, the price of a dial that is on being its power; this is the paper's profit
`log ∑ W_A - ∑ price` after exponentiation. At the greatest profit no single switch helps, and
under the input distribution proportional to `W_A`:

* a dial that is on has a narrow margin, so its batch turns it; since few bits turn dials, few bits
  are sold (`CommonSubcube.MostProfitable.card_sold_le`, Lemma 3.4);
* a dial that is off has a wide margin, so fewer unsold bits are heavy than would make up its batch
  (`CommonSubcube.MostProfitable.exists_input`, from Lemma 3.3(b)).

The weighted averages are written as weighted sums over the cube. This follows Section 3 of the
note on threshold circuits for parity [AnthropicCryptoNotes2026ParityThreshold] and the
accompanying Lean, with the same constants.

## Main definitions

* `Cslib.Circuits.Boolean.CommonSubcube.StrictGate`: a threshold gate that no input meets exactly.
* `Cslib.Circuits.Boolean.CommonSubcube.Offer`: a dial on offer to a gate.
* `Cslib.Circuits.Boolean.CommonSubcube.IsAllocation`,
  `Cslib.Circuits.Boolean.CommonSubcube.MostProfitable`: allocations and the most profitable ones.

## Main results

* `Cslib.Circuits.Boolean.CommonSubcube.exists_strictGate_of_isLTF`: every threshold function has a
  strict gate.
* `Cslib.Circuits.Boolean.CommonSubcube.exists_mostProfitable`: a most profitable allocation
  exists.
* `Cslib.Circuits.Boolean.CommonSubcube.MostProfitable.card_sold_le`: Lemma 3.4.
* `Cslib.Circuits.Boolean.CommonSubcube.MostProfitable.exists_input`: an input at which every dial
  that is off has less than a batch of unsold heavy bits.

## References

* [Anthropic, *How Many Threshold Gates Parity Needs*, Section 3, Lemmas 3.3 and 3.4]
  [AnthropicCryptoNotes2026ParityThreshold]
-/

public section

namespace Cslib.Circuits.Boolean.CommonSubcube

open Finset BitString Real InnerProductGeometry
open Cslib.Circuits.Boolean.WeightedThreshold (IsLTF ltfEval)

variable {ι : Type*} [Fintype ι]

/-! ### Margins -/

/-- A threshold gate with weights `w` and a threshold `c` that no input meets exactly. -/
structure StrictGate (ι : Type*) [Fintype ι] where
  /-- The weights. -/
  w : ι → ℝ
  /-- The threshold. -/
  c : ℝ
  /-- No input meets the threshold exactly. -/
  strict : ∀ x : ι → Bool, ∑ i, w i * ((x i).toNat : ℝ) ≠ c

namespace StrictGate

variable (G : StrictGate ι) (x : ι → Bool)

/-- The weighted sum minus the threshold. Its absolute value is the *margin*. -/
noncomputable def ℓ : ℝ := ∑ i, G.w i * ((x i).toNat : ℝ) - G.c

/-- The share of the margin at `x` that a flip of bit `i` could use up. -/
noncomputable def share (i : ι) : ℝ := |G.w i| / |G.ℓ x|

theorem margin_pos : 0 < |G.ℓ x| := abs_pos.2 (sub_ne_zero.2 (G.strict x))

theorem share_nonneg (i : ι) : 0 ≤ G.share x i := div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The gate's sum has degree at most one. -/
theorem ℓ_mem_lowDegree : G.ℓ ∈ lowDegree ℝ ι 1 := by
  have hsum : (fun x : ι → Bool => ∑ i, G.w i * ((x i).toNat : ℝ)) =
      ∑ i, G.w i • fun x => bitVal ℝ (x i) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun i _ => ?_
    cases x i <;> simp
  have h : (fun x : ι → Bool => ∑ i, G.w i * ((x i).toNat : ℝ) - G.c) =
      (fun x : ι → Bool => ∑ i, G.w i * ((x i).toNat : ℝ)) - fun _ => G.c := rfl
  change (fun x : ι → Bool => ∑ i, G.w i * ((x i).toNat : ℝ) - G.c) ∈ _
  rw [h, hsum]
  exact Submodule.sub_mem _
    (sum_mem_lowDegree univ fun i _ => Submodule.smul_mem _ _ (bitVal_mem_lowDegree i))
    (const_mem_lowDegree 1 G.c)

/-- Flipping bit `i` moves the gate's sum by `|w i|`. -/
theorem abs_ℓ_update_not_sub [DecidableEq ι] (i : ι) :
    |G.ℓ (Function.update x i (!x i)) - G.ℓ x| = |G.w i| := by
  have h : G.ℓ (Function.update x i (!x i)) - G.ℓ x =
      G.w i * ((!x i).toNat - (x i).toNat : ℝ) := by
    simp only [ℓ, sub_sub_sub_cancel_right]
    rw [← sum_sub_distrib, Fintype.sum_eq_single i fun j hj => by
      rw [Function.update_of_ne hj, sub_self], Function.update_self, mul_sub]
  rw [h]
  cases x i <;> simp

/-- **Constancy from small shares**: if the shares of the bits of `S` add up to less than one,
the sign of the gate's sum is the same on the whole subcube `(x, S)`. -/
theorem pos_iff_of_sum_share_lt_one {S : Finset ι} (h : ∑ i ∈ S, G.share x i < 1)
    {y : ι → Bool} (hy : ∀ i ∉ S, y i = x i) : 0 < G.ℓ y ↔ 0 < G.ℓ x := by
  simp only [share] at h
  rw [← sum_div, div_lt_one (G.margin_pos x)] at h
  have move : |G.ℓ y - G.ℓ x| ≤ ∑ i ∈ S, |G.w i| := by
    have : G.ℓ y - G.ℓ x = ∑ i ∈ S, G.w i * ((y i).toNat - (x i).toNat : ℝ) := by
      simp only [ℓ, sub_sub_sub_cancel_right, ← sum_sub_distrib, ← mul_sub]
      exact (sum_subset (subset_univ S) fun i _ hi => by rw [hy i hi, sub_self, mul_zero]).symm
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    cases y i <;> cases x i <;> norm_num
  have close : |G.ℓ y - G.ℓ x| < |G.ℓ x| := move.trans_lt h
  constructor <;> intro hpos
  · by_contra hneg
    rw [abs_lt] at close
    rw [abs_of_nonpos (not_lt.1 hneg)] at close
    linarith [close.2]
  · rw [abs_lt, abs_of_pos hpos] at close
    linarith [close.1]

end StrictGate

/-- **Strict gates**: every threshold function `f` is `x ↦ 0 < ℓ x` for a gate `ℓ` whose
threshold no input meets: lower the threshold half way to the largest sum that fails the test. -/
theorem exists_strictGate_of_isLTF {f : (ι → Bool) → Bool} (hf : IsLTF f) :
    ∃ G : StrictGate ι, ∀ x, f x = true ↔ 0 < G.ℓ x := by
  obtain ⟨w, c, hf⟩ := hf
  let weightedSum (x : ι → Bool) : ℝ := ∑ i, w i * (x i).toNat
  let below (x : ι → Bool) : ℝ := if weightedSum x < c then weightedSum x else c - 1
  obtain ⟨y, hy⟩ := Finite.exists_max below
  have gap : below y < c := by simp only [below]; split_ifs <;> linarith
  have apart (x) : weightedSum x ≤ below y ∨ c ≤ weightedSum x :=
    (lt_or_ge _ c).imp_left fun h => (ite_eq_left h).ge.trans (hy x)
  refine ⟨⟨w, (below y + c) / 2, fun x _ => by rcases apart x with h | h <;> linarith⟩,
    fun x => ?_⟩
  have hx : f x = true ↔ c ≤ weightedSum x := by
    rw [hf, ltfEval, decide_eq_true_iff]
  simp only [hx, StrictGate.ℓ]
  rcases apart x with h | h <;> constructor <;> intro <;> linarith

/-! ### Offers and allocations -/

/-- A dial on offer to a gate, with its power and the size of the batch that it needs. -/
structure Offer (ι : Type*) [Fintype ι] where
  /-- The gate that the dial watches. -/
  gate : StrictGate ι
  /-- The number of bits the dial needs to be switched on. -/
  size : ℕ
  /-- The power of the dial. -/
  power : ℕ
  size_pos : 0 < size
  seven_le_power : 7 ≤ power

namespace Offer

variable (o : Offer ι) (B : Finset ι) (x : ι → Bool)

/-- The scale of the dial, if it is given the batch `B`: `u / 20` times the smallest weight in
`B`. An empty batch leaves the dial off, at scale zero. -/
noncomputable def scale : ℝ :=
  if h : B.Nonempty then o.power / 20 * B.inf' h fun i => |o.gate.w i| else 0

/-- A dial that is on costs its power. -/
def price : ℕ := if B.Nonempty then o.power else 0

/-- The position of the dial at the input `x`. -/
noncomputable def dialAt : EuclideanSpace ℂ (Fin (o.power + 1)) :=
  dial (o.scale B) o.power (o.gate.ℓ x)

/-- The squared length of the dial's pointer at the input `x`. -/
noncomputable def pointerSq : ℝ := o.gate.ℓ x ^ 2 + o.scale B ^ 2

theorem pointerSq_pos : 0 < o.pointerSq B x :=
  add_pos_of_pos_of_nonneg (by simpa only [sq_abs] using pow_pos (o.gate.margin_pos x) 2)
    (sq_nonneg _)

theorem pointerSq_empty : o.pointerSq ∅ x = o.gate.ℓ x ^ 2 := by
  simp [pointerSq, scale]

theorem scale_le {B : Finset ι} {i : ι} (hi : i ∈ B) :
    o.scale B ≤ o.power / 20 * |o.gate.w i| := by
  rw [scale, dite_eq_left ⟨i, hi⟩]
  exact mul_le_mul_of_nonneg_left (inf'_le _ hi) (by positivity)

theorem le_scale {B : Finset ι} {a : ℝ} (isOn : B.Nonempty) (h : ∀ i ∈ B, a ≤ |o.gate.w i|) :
    o.power / 20 * a ≤ o.scale B := by
  rw [scale, dite_eq_left isOn]
  exact mul_le_mul_of_nonneg_left (le_inf' isOn _ h) (by positivity)

end Offer

variable {δ : Type*}

section
variable (M : δ → Offer ι) (A : δ → Finset ι)

/-- An *allocation* gives each dial either nothing or a batch of the right size, and sells no bit
twice. -/
structure IsAllocation : Prop where
  card_eq : ∀ p, (A p).Nonempty → #(A p) = (M p).size
  disjoint : ∀ p q, p ≠ q → Disjoint (A p) (A q)

variable [Fintype δ]

/-- `W_A x`, the product of the squared lengths of all the dials at `x`. -/
noncomputable def allocationWeight (x : ι → Bool) : ℝ :=
  ∏ p, (M p).pointerSq (A p) x ^ (M p).power

theorem allocationWeight_pos (x : ι → Bool) : 0 < allocationWeight M A x :=
  prod_pos fun p _ => pow_pos ((M p).pointerSq_pos _ x) _

variable [DecidableEq ι]

/-- The profit of an allocation: the total weight divided by `2` to the power of the total
price. -/
noncomputable def profit : ℝ :=
  (∑ x, allocationWeight M A x) / 2 ^ (∑ p, (M p).price (A p))

/-- The bits that are sold. -/
def sold : Finset ι := univ.biUnion A

/-- No bit is sold twice, so the batches add up to the number of bits sold. -/
theorem IsAllocation.card_sold {M : δ → Offer ι} {A : δ → Finset ι} (hA : IsAllocation M A) :
    #(sold A) = ∑ p, #(A p) :=
  card_biUnion fun p _ q _ => hA.disjoint p q

omit [Fintype ι] in
theorem mem_sold {A : δ → Finset ι} {i : ι} : i ∈ sold A ↔ ∃ p, i ∈ A p := by
  simp [sold]

/-- An allocation with the greatest profit. -/
structure MostProfitable : Prop extends IsAllocation M A where
  best : ∀ A', IsAllocation M A' → profit M A' ≤ profit M A

theorem exists_mostProfitable [Finite δ] : ∃ A, MostProfitable M A := by
  classical
  obtain ⟨A, valid, best⟩ := Set.exists_max_image {A | IsAllocation M A} (fun A => profit M A)
    (Set.toFinite _)
    ⟨fun _ => ∅, fun _ h => absurd h not_nonempty_empty, fun _ _ _ => disjoint_empty_left _⟩
  exact ⟨A, valid, fun A' h => best A' h⟩

end

/-! ### Weighted averages -/

/-- Markov's inequality for a power, as a weighted sum. -/
private theorem markov_pow {α : Type*} [Fintype α] {W φ : α → ℝ} (E : α → Prop) [DecidablePred E]
    {c e : ℝ} {u : ℕ} (hW : ∀ x, 0 ≤ W x) (nonneg : ∀ x, 0 ≤ φ x)
    (mean : ∑ x, W x * φ x ^ u ≤ e ^ u * ∑ x, W x) (hc : 0 < c)
    (large : ∀ x, E x → c ≤ φ x) : ∑ x with E x, W x ≤ (e / c) ^ u * ∑ x, W x := by
  have hcu : 0 < c ^ u := pow_pos hc u
  calc ∑ x with E x, W x ≤ ∑ x with E x, W x * φ x ^ u / c ^ u :=
        sum_le_sum fun x hx => by
          rw [le_div_iff₀ hcu]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hc.le (large x (mem_filter.1 hx).2) u) (hW x)
    _ ≤ ∑ x, W x * φ x ^ u / c ^ u :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
          div_nonneg (mul_nonneg (hW x) (pow_nonneg (nonneg x) u)) hcu.le
    _ ≤ (e / c) ^ u * ∑ x, W x := by
        rw [← sum_div, div_le_iff₀ hcu, div_pow, div_mul_eq_mul_div, div_mul_cancel₀ _ hcu.ne']
        exact mean

namespace MostProfitable

variable [Fintype δ] [DecidableEq ι] {M : δ → Offer ι} {A : δ → Finset ι}
  (hA : MostProfitable M A)
include hA

/-- No single switch raises the profit: a new batch multiplies the total weight by no more than
its price allows. -/
theorem switch (p : δ) {B : Finset ι} (size : B.Nonempty → #B = (M p).size)
    (unsold : B ⊆ (sold A)ᶜ) :
    ∑ x, allocationWeight M A x * ((M p).pointerSq B x / (M p).pointerSq (A p) x) ^ (M p).power ≤
      (2 ^ (M p).price B / 2 ^ (M p).price (A p)) * ∑ x, allocationWeight M A x := by
  classical
  obtain ⟨A', new, old⟩ : ∃ A' : δ → Finset ι, A' p = B ∧ ∀ q, q ≠ p → A' q = A q :=
    ⟨Function.update A p B, Function.update_self .., fun q h => Function.update_of_ne h ..⟩
  have fresh (q) : Disjoint B (A q) :=
    disjoint_left.2 fun i hi hq => mem_compl.1 (unsold hi) (mem_sold.2 ⟨q, hq⟩)
  have valid : IsAllocation M A' := by
    refine ⟨fun q => ?_, fun q r ne => ?_⟩
    · rcases eq_or_ne q p with rfl | hq
      exacts [new ▸ size, old q hq ▸ hA.card_eq q]
    · rcases eq_or_ne q p with rfl | hq
      · rw [new, old r ne.symm]; exact fresh r
      rcases eq_or_ne r p with rfl | hr
      · rw [new, old q hq]; exact (fresh q).symm
      · rw [old q hq, old r hr]; exact hA.disjoint q r ne
  have others {q} (hq : q ∈ ({p}ᶜ : Finset δ)) : A' q = A q := old q (by simpa using hq)
  have weights (x) : allocationWeight M A x *
      ((M p).pointerSq B x / (M p).pointerSq (A p) x) ^ (M p).power = allocationWeight M A' x := by
    rw [allocationWeight, allocationWeight, Fintype.prod_eq_mul_prod_compl p,
      Fintype.prod_eq_mul_prod_compl p, new, mul_right_comm, ← mul_pow,
      mul_div_cancel₀ _ ((M p).pointerSq_pos _ x).ne']
    exact congrArg _ (prod_congr rfl fun q hq => by rw [others hq])
  have prices : ∑ q ∈ {p}ᶜ, (M q).price (A' q) = ∑ q ∈ {p}ᶜ, (M q).price (A q) :=
    sum_congr rfl fun q hq => by rw [others hq]
  have best := hA.best A' valid
  unfold profit at best
  rw [Fintype.sum_eq_add_sum_compl p (f := fun q => (M q).price (A q)),
    Fintype.sum_eq_add_sum_compl p (f := fun q => (M q).price (A' q)), new, prices, pow_add,
    pow_add] at best
  rw [sum_congr rfl fun x _ => weights x]
  have h2 : (0 : ℝ) < 2 ^ (M p).price (A p) := by positivity
  have h3 : (0 : ℝ) < 2 ^ (M p).price B := by positivity
  have h4 : (0 : ℝ) < 2 ^ ∑ q ∈ {p}ᶜ, (M q).price (A q) := by positivity
  rw [div_le_div_iff₀ (mul_pos h3 h4) (mul_pos h2 h4)] at best
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  nlinarith

/-- **Lemma 3.3(a)**: if a dial is on, the margin is very likely at most twice its scale;
otherwise it would pay to switch the dial off. -/
theorem narrow_if_on {p : δ} (isOn : (A p).Nonempty) :
    ∑ x with 2 * (M p).scale (A p) < |(M p).gate.ℓ x|, allocationWeight M A x ≤
      (5 / 8) ^ (M p).power * ∑ x, allocationWeight M A x := by
  have mean := hA.switch p (B := ∅) (fun h => absurd h not_nonempty_empty) (empty_subset _)
  have nonneg : 0 ≤ (M p).scale (A p) :=
    (mul_zero _).ge.trans ((M p).le_scale isOn fun _ _ => abs_nonneg _)
  rw [show (5 / 8 : ℝ) = (1 / 2) / (4 / 5) by norm_num]
  refine markov_pow _ (fun x => (allocationWeight_pos M A x).le)
    (fun x => (div_pos ((M p).pointerSq_pos ∅ x) ((M p).pointerSq_pos (A p) x)).le)
    (mean.trans_eq (by simp [Offer.price, isOn])) (by norm_num) fun x wide => ?_
  rw [le_div_iff₀ ((M p).pointerSq_pos _ x), Offer.pointerSq_empty, Offer.pointerSq]
  nlinarith [pow_le_pow_left₀ (by linarith) wide.le 2, sq_abs ((M p).gate.ℓ x)]

/-- **Lemma 3.3(b)**: if a dial is off although a batch of unsold bits of weight at least `a` is
for sale, the margin very likely exceeds `u a / 40`; otherwise it would pay to buy that batch. -/
theorem wide_if_off {p : δ} (off : A p = ∅) {a : ℝ}
    (forSale : (M p).size ≤ #{i ∈ (sold A)ᶜ | a ≤ |(M p).gate.w i|}) :
    ∑ x with |(M p).gate.ℓ x| ≤ (M p).power * a / 40, allocationWeight M A x ≤
      (2 / 5) ^ (M p).power * ∑ x, allocationWeight M A x := by
  obtain ⟨B, sub, card⟩ := exists_subset_card_eq forSale
  have isOn : B.Nonempty := card_pos.1 (card ▸ (M p).size_pos)
  have mean := hA.switch p (fun _ => card) (sub.trans (filter_subset _ _))
  have scale := (M p).le_scale isOn fun i hi => (mem_filter.1 (sub hi)).2
  refine markov_pow _ (fun x => (allocationWeight_pos M A x).le)
    (fun x => (div_pos ((M p).pointerSq_pos B x) ((M p).pointerSq_pos (A p) x)).le)
    (mean.trans_eq (by simp [Offer.price, isOn, off])) (by norm_num : (0 : ℝ) < 5)
    fun x narrow => ?_
  · have half : |(M p).gate.ℓ x| ≤ (M p).scale B / 2 := by linarith
    rw [le_div_iff₀ ((M p).pointerSq_pos _ x), off, Offer.pointerSq_empty, Offer.pointerSq]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) half 2, sq_abs ((M p).gate.ℓ x)]

/-- A sold bit usually turns the dial that bought it. -/
private theorem sold_bit_turns {p : δ} {i : ι} (hi : i ∈ A p) :
    2 / 3 * ∑ x, allocationWeight M A x ≤ ∑ x, allocationWeight M A x *
      sin (angle ((M p).dialAt (A p) x)
        ((M p).dialAt (A p) (Function.update x i (!x i)))) ^ 2 := by
  classical
  have rare := (hA.narrow_if_on ⟨i, hi⟩).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (M p).seven_le_power).trans
      (by norm_num : (5 / 8 : ℝ) ^ 7 ≤ 1 / 9))
    (sum_nonneg fun x _ => (allocationWeight_pos M A x).le))
  have split := sum_filter_add_sum_filter_not univ
    (fun x => 2 * (M p).scale (A p) < |(M p).gate.ℓ x|) (allocationWeight M A)
  have turns : 3 / 4 * ∑ x with ¬2 * (M p).scale (A p) < |(M p).gate.ℓ x|,
      allocationWeight M A x ≤ ∑ x, allocationWeight M A x *
        sin (angle ((M p).dialAt (A p) x)
          ((M p).dialAt (A p) (Function.update x i (!x i)))) ^ 2 := by
    rw [mul_sum]
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun x _ _ => mul_nonneg (allocationWeight_pos M A x).le (sq_nonneg _))
    have narrow := not_lt.1 (mem_filter.1 hx).2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (dial_turns (M p).seven_le_power
      (by linarith [(M p).gate.margin_pos x]) narrow ?_) (allocationWeight_pos M A x).le
    rw [StrictGate.abs_ℓ_update_not_sub]
    linarith [(M p).scale_le hi]
  linarith

/-- **Lemma 3.4 (few bits are sold)**: the number of bits sold is at most six times the total
power. -/
theorem card_sold_le [Nonempty δ] : (#(sold A) : ℝ) ≤ 6 * (∑ p, (M p).power : ℕ) := by
  classical
  let P (p : δ) (x : ι → Bool) := (M p).dialAt (A p) x
  let turning (i : ι) (x : ι → Bool) :=
    univ.sup' univ_nonempty fun p => sin (angle (P p x) (P p (Function.update x i (!x i)))) ^ 2
  have le_turning (p i x) :
      sin (angle (P p x) (P p (Function.update x i (!x i)))) ^ 2 ≤ turning i x :=
    le_sup' (fun p => sin (angle (P p x) (P p (Function.update x i (!x i)))) ^ 2) (mem_univ p)
  have total : 0 < ∑ x, allocationWeight M A x :=
    sum_pos (fun x _ => allocationWeight_pos M A x) univ_nonempty
  have weight (x : ι → Bool) : ∏ p, ‖P p x‖ ^ 2 = allocationWeight M A x :=
    prod_congr rfl fun p _ => by simp only [P, Offer.dialAt, norm_dial_sq, Offer.pointerSq]
  have few := sum_mul_sum_sup_sin_sq_angle_le P (fun p => (M p).power)
    (fun p v => inner_dial_mem_lowDegree (M p).gate.ℓ_mem_lowDegree _ _ v)
  simp only [weight] at few
  have := calc #(sold A) * (2 / 3 * ∑ x, allocationWeight M A x)
      = ∑ _i ∈ sold A, 2 / 3 * ∑ x, allocationWeight M A x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ sold A, ∑ x, allocationWeight M A x * turning i x := sum_le_sum fun i hi =>
        let ⟨p, hp⟩ := mem_sold.1 hi
        (hA.sold_bit_turns hp).trans (sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (le_turning p i x) (allocationWeight_pos M A x).le)
    _ ≤ ∑ i, ∑ x, allocationWeight M A x * turning i x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun x _ =>
          mul_nonneg (allocationWeight_pos M A x).le
            ((sq_nonneg _).trans (le_turning (Classical.arbitrary δ) i x))
    _ = ∑ x, allocationWeight M A x * ∑ i, turning i x := by
        rw [sum_comm]; exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    _ ≤ 4 * (∑ p, (M p).power : ℕ) * ∑ x, allocationWeight M A x := few
  nlinarith

/-- A dial that is off very likely has less than a batch of unsold bits that are heavy, in that
each could use up `40 / u` of the margin. -/
private theorem few_heavy_if_off (p : δ) :
    ∑ x with A p = ∅ ∧
        (M p).size ≤ #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i},
      allocationWeight M A x ≤ (2 / 5) ^ (M p).power * ∑ x, allocationWeight M A x := by
  classical
  have power : (0 : ℝ) < (M p).power :=
    Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (M p).seven_le_power)
  let bad : Finset (ι → Bool) := {x | A p = ∅ ∧
    (M p).size ≤ #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i}}
  by_cases some : bad.Nonempty
  · obtain ⟨y, hy, widest⟩ := exists_max_image bad (fun x => |(M p).gate.ℓ x|) some
    obtain ⟨off, many⟩ := (mem_filter.1 hy).2
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      fun x _ _ => (allocationWeight_pos M A x).le)
      (hA.wide_if_off off (a := 40 / (M p).power * |(M p).gate.ℓ y|) ?_)
    · refine mem_filter.2 ⟨mem_univ x, (widest x hx).trans_eq ?_⟩
      field_simp
    · simpa only [StrictGate.share, le_div_iff₀ ((M p).gate.margin_pos y)] using many
  · have none (x) : ¬(A p = ∅ ∧
        (M p).size ≤ #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i}) :=
      fun hx => some ⟨x, mem_filter.2 ⟨mem_univ x, hx⟩⟩
    rw [filter_false_of_mem fun x _ => none x, sum_empty]
    exact mul_nonneg (by positivity) (sum_nonneg fun x _ => (allocationWeight_pos M A x).le)

/-- **The input**: if the powers are large enough for a union bound, then at some input, every
dial that is off has less than a batch of unsold heavy bits. -/
theorem exists_input (exceptions : ∑ p, (2 / 5 : ℝ) ^ (M p).power < 1) :
    ∃ x, ∀ p, A p = ∅ →
      #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i} < (M p).size := by
  classical
  by_contra! hall
  have total : 0 < ∑ x, allocationWeight M A x :=
    sum_pos (fun x _ => allocationWeight_pos M A x) univ_nonempty
  have cover : ∑ x, allocationWeight M A x ≤ ∑ p, ∑ x with A p = ∅ ∧
      (M p).size ≤ #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i},
        allocationWeight M A x := by
    rw [sum_comm' (t' := univ) (s' := fun x => univ.filter fun p => A p = ∅ ∧
      (M p).size ≤ #{i ∈ (sold A)ᶜ | 40 / ((M p).power : ℝ) ≤ (M p).gate.share x i})
      (by intro p x; simp)]
    refine sum_le_sum fun x _ => ?_
    obtain ⟨p, off, many⟩ := hall x
    rw [sum_const]
    exact le_smul_of_one_le_left (allocationWeight_pos M A x).le
      (Nat.one_le_iff_ne_zero.2 (card_ne_zero.2 ⟨p, mem_filter.2 ⟨mem_univ p, off, many⟩⟩))
  have bound := cover.trans (sum_le_sum fun p _ => hA.few_heavy_if_off p)
  rw [← sum_mul] at bound
  nlinarith

end MostProfitable

end Cslib.Circuits.Boolean.CommonSubcube
