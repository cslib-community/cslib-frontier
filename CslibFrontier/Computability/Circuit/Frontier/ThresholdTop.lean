/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.AverageCase
public import CslibFrontier.Computability.Circuit.Frontier.Correlation
public import CslibFrontier.Computability.Circuit.Frontier.FanInTwo
public import CslibFrontier.Computability.Circuit.Frontier.Ledger.Sweep
public import CslibFrontier.Computability.Communication.QuadFormSignRank
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Components
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Computability.Circuit.Frontier.PolynomialWitness
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.Finset.Quantile
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Frontier lower bounds for circuits with unbounded-weight threshold tops

The ledger extension of the frontier method (`Cslib.Circuits.Frontier.Ledger`) absorbs unbounded
fan-in gates that aggregate in a *finite* commutative monoid `M` with `log |M| = o(n)`. That
approach cannot handle an unbounded-fan-in *real-weighted linear threshold gate* (perceptron)
reading all `n + g` wires of a bounded-fan-in program with arbitrary real weights: irrational or
exponentially growing weights generate `2^{Θ(n)}` distinct partial sums, and fixing the values on a
frontier edge cut leaves a two-party halfspace (`Greater-Than`) rather than a monochromatic
combinatorial rectangle.

This module proves that the full `4.575972 n` median-switched Gaussian frontier lower bound
nevertheless holds for arbitrary-real-weight multi-perceptron tops (`ThresholdTop`) over bounded
fan-in programs (`THR ∘ THR_t ∘ Circuit`, or any Boolean combination `G` of `t` unbounded-weight
linear threshold units reading all inputs and internal gates):

1. **Order-rank compression of two-party halfspaces** (`card_isHalfspaceComb_le`). A two-party
   halfspace `decide (φ a + ψ b < 0)` on `α × β` is determined by the strict rank map
   `z ↦ #{w : α ⊕ β | g w < g z} < |α| + |β|` of `g = Sum.elim φ (-ψ)`. Consequently, across all
   unbounded real weights, at most `2^{2^t} (|α| + |β|)^{t (|α| + |β|)}` functions on `α × β` are
   Boolean combinations of `t` two-party halfspaces (`IsHalfspaceComb`).
2. **Existence of small-bias targets** (`exists_halfspaceCombBias`,
   `exists_halfspaceCombBias_family`). A union bound applies Hoeffding's inequality to rectangles
   of side sizes `k₁, k₂ ≥ K` and their realizable truth tables. For `0 < b`, if
   `2 (t + 1) (n + 1) ≤ b^2 K` and `2^t + 3 n + 2 ≤ 2 K`, some set `S ⊆ Bool^n` has bias at most
   `b` against every `t`-halfspace combination on these rectangles (`HalfspaceCombBias`).
   For instance, one can take
   `K_n = 2 (t + 1) (n + 1)^3 + 2^t` and `b_n = 1 / (n + 1) → 0`.
3. **Realized-edge peeling on the unconstrained live network**
   (`eventually_agreement_thresholdTop_le_of_layoutBound`,
   `eventually_agreement_thresholdTop_le_switched`). Erasing no gates (`special := False`) turns a
   program `p` of fan-in at most two into `liveCircuit p`, whose constraint network accepts every
   input unambiguously (`accepted = univ`). On every state rectangle `peers τ x = rectangle X A B`,
   every wire of `p` depends on `X` alone or on `Xᶜ` alone, reducing `T.eval p I` on `A × B` to
   `IsHalfspaceComb t`. Bounding the realized edges at each step inside component `W` simultaneously
   by the frontier width and by `|readIn W|` eliminates disconnected-component blowup via the
   convex combination `min (A (s + 1 - n_W)) n_W ≤ (A / (1 + A)) (s + 1)`, yielding agreement at
   most `1/2 + b_n + exp (-γ n)` whenever `s ≤ (1 + 2π / (3 arccos (5/6)) - ε) n`.
4. **Single-cut sign-rank bound and Forster corollary** (`signRank_thresholdTop_le`,
   `eventually_lt_innerSize_thresholdTop_hardForm`). Across any single vertex cut `P` of the
   live network, integer order-ranks shifted by `1/2` factor a sign-representation of a single
   threshold unit (`t = 1`) through `2 |U|^{|edgeCut P|}` dimensions
   (`Communication.signRank_le_card_of_mul`), without topological perturbation. Paired with
   Forster's bilinear theorem (`Forster.lean`) and Lindsey's lemma on the nonconstructively chosen
   bilinear form `hardForm n`, every `THR ∘ B₂` circuit (including direct input skip-wires)
   computing `hardForm n` needs more than `(1 + π / (6 arccos (5/6)) - ε) n ≈ 1.893993 n` inner
   gates.
5. **Quartic witnesses against linearly many thresholds**. A median comparison resolves the
   first outstanding threshold on at least half the rows in each column. Iteration transfers
   ordinary rectangle bias to halfspace combinations, with a Gaussian tail for unfinished
   comparisons and a perimeter bound for small sides. The matched-pair layout then gives a
   single nonuniform quartic family for all `0 < ε ≤ 1`, up to `(1277773 / 277773 - ε) n`
   inner gates and `ε n / 37` real threshold units.

The original extensions to arbitrary-real-weight threshold tops developed in this library
combine order-rank compression with componentwise edge peeling, cut-wise shifted order ranks
with Forster's theorem on graphs, and the median comparison transfer with quartic witnesses.

## Main definitions

* `Cslib.Circuits.Frontier.IsHalfspaceComb`: Boolean combinations of `t` two-party real halfspaces.
* `Cslib.Circuits.Frontier.HalfspaceCombBias`: bounded signed discrepancy against every
  `t`-halfspace combination on rectangles with both sides of size at least `K`.
* `Cslib.Circuits.Frontier.ThresholdTop`, `Cslib.Circuits.Frontier.ThresholdTop.eval`: `t`
  arbitrary-real-weight threshold units over all wires of a program, with a Boolean combiner.

## Main results

* `Cslib.Circuits.Frontier.card_isHalfspaceComb_le`: upper bound on realizable `t`-halfspace
  combinations over finite domains.
* `Cslib.Circuits.Frontier.exists_halfspaceCombBias`,
  `Cslib.Circuits.Frontier.exists_halfspaceCombBias_family`: counting existence of low-bias sets.
* `Cslib.Circuits.Frontier.eventually_agreement_thresholdTop_le_of_layoutBound`,
  `Cslib.Circuits.Frontier.eventually_agreement_thresholdTop_le_switched`: average-case `4.575972 n`
  lower bound for `ThresholdTop` circuits.
* `Cslib.Circuits.Frontier.RectangleBias.halfspaceCombBias` transfers ordinary rectangle bias
  to a quantitative bound for combinations of halfspaces.
* `Cslib.Circuits.Frontier.exists_quartic_agreement_thresholdTop_le` gives a single family of
  quartics for linearly many thresholds at the matched-pair coefficient.
* `Cslib.Circuits.Frontier.signRank_le_two_of_isHalfspaceComb_one`,
  `Cslib.Circuits.Frontier.signRank_thresholdTop_le`,
  `Cslib.Circuits.Frontier.eventually_lt_innerSize_thresholdTop_hardForm`: single-cut sign-rank
  bounds and `hardForm` lower bound via Forster's theorem.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [S. Gaspers, *Path Decompositions of Sparse Graphs via Gaussian Sweeps and Faster
  Exponential Algorithms*][Gaspers2026]
* [A. A. Sherstov, P. Wu, *Near-Optimal Lower Bounds on the Threshold Degree and Sign-Rank of
  AC⁰*][SherstovWu2019]
-/

public section

namespace Cslib.Circuits.Frontier

open Set Filter Asymptotics Real
open scoped Finset Matrix

universe u v

/-! ### Two-party halfspace combinations and order-rank compression -/

/-- `f : α → β → Bool` is a Boolean combination of `t` two-party real halfspaces when there are
real potentials `φ r : α → ℝ` and `ψ r : β → ℝ` (`r : Fin t`) and a combiner
`G : (Fin t → Bool) → Bool` such that `f a b = G (fun r => decide (φ r a + ψ r b < 0))`. -/
@[expose]
def IsHalfspaceComb (t : ℕ) {α β : Type*} (f : α → β → Bool) : Prop :=
  ∃ (G : (Fin t → Bool) → Bool) (φ : Fin t → α → ℝ) (ψ : Fin t → β → ℝ),
    ∀ a b, f a b = G fun r => decide (φ r a + ψ r b < 0)

/-- `IsHalfspaceComb` is preserved under precomposition on both sides. -/
theorem IsHalfspaceComb.comp {t : ℕ} {α β α' β' : Type*} {f : α → β → Bool}
    (hf : IsHalfspaceComb t f) (ha : α' → α) (hb : β' → β) :
    IsHalfspaceComb t (fun a' b' => f (ha a') (hb b')) := by
  obtain ⟨G, φ, ψ, h⟩ := hf
  exact ⟨G, fun r a' => φ r (ha a'), fun r b' => ψ r (hb b'), fun a' b' => h (ha a') (hb b')⟩

/-- Negating the output preserves `IsHalfspaceComb`. -/
theorem IsHalfspaceComb.not {t : ℕ} {α β : Type*} {f : α → β → Bool}
    (hf : IsHalfspaceComb t f) : IsHalfspaceComb t (fun a b => !f a b) := by
  obtain ⟨G, φ, ψ, h⟩ := hf
  exact ⟨fun v => !G v, φ, ψ, fun a b => by dsimp only; rw [h]⟩

/-- Weak inequalities `decide (θ ≤ φ a + ψ b)` are `1`-halfspace combinations via negation. -/
theorem isHalfspaceComb_one_decide_le {α β : Type*} (φ : α → ℝ) (ψ : β → ℝ) (θ : ℝ) :
    IsHalfspaceComb 1 (fun a b => decide (θ ≤ φ a + ψ b)) := by
  refine ⟨fun v => !v 0, fun _ a => φ a - θ, fun _ b => ψ b, fun a b => ?_⟩
  by_cases h : φ a - θ + ψ b < 0
  · have h' : ¬(θ ≤ φ a + ψ b) := by linarith
    simp [h, h']
  · have h' : θ ≤ φ a + ψ b := by linarith
    simp [h, h']

/-- The strict rank `#{w | g w < g z}` of `z : α ⊕ β` under `g : α ⊕ β → ℝ`, valued in
`Fin (|α| + |β|)`. -/
private noncomputable def strictRank {α β : Type*} [Fintype α] [Fintype β]
    (g : α ⊕ β → ℝ) (z : α ⊕ β) : Fin (Fintype.card α + Fintype.card β) :=
  ⟨(Finset.univ.filter fun w => g w < g z).card, by
    have hlt : (Finset.univ.filter fun w => g w < g z).card <
        (Finset.univ : Finset (α ⊕ β)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h => by
          have hz : z ∈ (Finset.univ : Finset (α ⊕ β)) := Finset.mem_univ z
          rw [← h] at hz
          exact lt_irrefl (g z) (Finset.mem_filter.mp hz).2⟩)
    simpa only [Finset.card_univ, Fintype.card_sum] using hlt⟩

/-- Strict order on `g` coincides with strict order on `strictRank g`. -/
private theorem strictRank_lt_iff {α β : Type*} [Fintype α] [Fintype β]
    (g : α ⊕ β → ℝ) (x y : α ⊕ β) :
    strictRank g x < strictRank g y ↔ g x < g y := by
  rw [Fin.lt_def]
  dsimp only [strictRank]
  constructor
  · intro h
    by_contra hge
    have hyx : g y ≤ g x := not_lt.mp hge
    have hsub : (Finset.univ.filter fun w => g w < g y) ⊆
        (Finset.univ.filter fun w => g w < g x) := fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans_le hyx
    exact absurd (Finset.card_le_card hsub) (not_le.mpr h)
  · intro hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, fun h => ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw.trans hxy
    · have hx : x ∈ Finset.univ.filter (fun w => g w < g y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
      rw [← h] at hx
      exact lt_irrefl (g x) (Finset.mem_filter.mp hx).2

/-- **Number of `t`-halfspace combinations on `α × β`.** Over finite types `α` and `β` with
`m = |α| + |β|`, at most `2 ^ (2 ^ t) * m ^ (t * m)` functions `α → β → Bool` belong to
`IsHalfspaceComb t`, independent of the real weights. -/
theorem card_isHalfspaceComb_le (t : ℕ) (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    [DecidablePred (IsHalfspaceComb t (α := α) (β := β))] :
    (Finset.univ.filter fun f : α → β → Bool => IsHalfspaceComb t f).card ≤
      2 ^ (2 ^ t) * (Fintype.card α + Fintype.card β) ^
        (t * (Fintype.card α + Fintype.card β)) := by
  classical
  set m := Fintype.card α + Fintype.card β
  let decode : ((Fin t → Bool) → Bool) × (Fin t → α ⊕ β → Fin m) → α → β → Bool :=
    fun p a b => p.1 fun r => decide (p.2 r (.inl a) < p.2 r (.inr b))
  have hsub : (Finset.univ.filter fun f : α → β → Bool => IsHalfspaceComb t f) ⊆
      Finset.univ.image decode := by
    intro f hf
    obtain ⟨G, φ, ψ, h⟩ := (Finset.mem_filter.mp hf).2
    refine Finset.mem_image.mpr ⟨(G, fun r => strictRank (Sum.elim (φ r) (-ψ r))),
      Finset.mem_univ _, funext fun a => funext fun b => ?_⟩
    dsimp only [decode]
    rw [h a b]
    congr 1 with r
    exact decide_eq_decide.mpr ((strictRank_lt_iff _ _ _).trans lt_neg_iff_add_neg)
  calc (Finset.univ.filter fun f : α → β → Bool => IsHalfspaceComb t f).card
      ≤ (Finset.univ.image decode).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (((Fin t → Bool) → Bool) × (Fin t → α ⊕ β → Fin m))).card :=
        Finset.card_image_le
    _ = 2 ^ (2 ^ t) * m ^ (t * m) := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin, ← pow_mul]
        rw [mul_comm m t]

/-! ### Bias against `t`-halfspace combinations on large rectangles -/

/-- `S ⊆ (ι → U)` has *`t`-halfspace-combination bias* at most `b` above side threshold `K` when,
on every combinatorial rectangle `rectangle X A B` with `K ≤ |A|` and `K ≤ |B|`, every
`f : (X → U) → (↥Xᶜ → U) → Bool` satisfying `IsHalfspaceComb t f` agrees and disagrees with `S`
within `2 b |rectangle X A B|`. -/
@[expose]
def HalfspaceCombBias (t : ℕ) {ι U : Type*} (S : Set (ι → U)) (K : ℕ) (b : ℝ) : Prop :=
  ∀ (X : Set ι) (A : Set (X → U)) (B : Set (↥Xᶜ → U)),
    K ≤ A.ncard → K ≤ B.ncard →
    ∀ f : (X → U) → (↥Xᶜ → U) → Bool, IsHalfspaceComb t f →
      |signedCount {x | x ∈ S ↔ f (X.domRestrict x) (Xᶜ.domRestrict x) = true}
        (rectangle X A B)| ≤ 2 * b * (rectangle X A B).ncard

/-- `HalfspaceCombBias` is monotone in the side threshold `K`. -/
theorem HalfspaceCombBias.mono {t : ℕ} {ι U : Type*} {S : Set (ι → U)} {K K' : ℕ} {b : ℝ}
    (h : HalfspaceCombBias t S K b) (hK : K ≤ K') : HalfspaceCombBias t S K' b :=
  fun X A B hA hB f hf => h X A B (hK.trans hA) (hK.trans hB) f hf

/-- Every set has `HalfspaceCombBias` at most `1/2`. -/
theorem halfspaceCombBias_one_half (t : ℕ) {ι U : Type*} [Finite ι] [Finite U]
    (S : Set (ι → U)) (K : ℕ) : HalfspaceCombBias t S K (1 / 2) := by
  intro X A B _ _ f _
  have := abs_signedCount_le {x | x ∈ S ↔ f (X.domRestrict x) (Xᶜ.domRestrict x) = true}
    (rectangle X A B)
  linarith

/-- Nonnegativity of `b` once `K ≤ |U| ^ ⌊|ι| / 2⌋`: some rectangle has both sides of size `≥ K`. -/
private theorem HalfspaceCombBias.nonneg {t : ℕ} {ι U : Type*} [Finite ι] [Finite U] [Nonempty U]
    {S : Set (ι → U)} {K : ℕ} {b : ℝ} (hS : HalfspaceCombBias t S K b) (hKpos : 0 < K)
    (hK : K ≤ Nat.card U ^ (Nat.card ι / 2)) : 0 ≤ b := by
  classical
  have e := Finite.equivFin ι
  set X : Set ι := e ⁻¹' {i : Fin (Nat.card ι) | i.val < Nat.card ι / 2}
  have hX : X.ncard = Nat.card ι / 2 := by
    rw [ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])]
    have hsub : {i : Fin (Nat.card ι) | i.val < Nat.card ι / 2} =
        ((Finset.univ.filter fun i : Fin (Nat.card ι) => i.val < Nat.card ι / 2) : Set _) := by
      ext i; simp
    rw [hsub, ncard_coe_finset]
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.div_le_self _ _)]
  have hXc : Xᶜ.ncard = Nat.card ι - Nat.card ι / 2 := by
    have := ncard_add_ncard_compl X
    omega
  have hA : K ≤ (univ : Set (X → U)).ncard := by
    rw [ncard_univ, Nat.card_fun, Nat.card_coe_set_eq, hX]
    exact hK
  have hB : K ≤ (univ : Set (↥Xᶜ → U)).ncard := by
    rw [ncard_univ, Nat.card_fun, Nat.card_coe_set_eq, hXc]
    exact hK.trans (Nat.pow_le_pow_right Nat.card_pos (by omega))
  have hf : IsHalfspaceComb t (fun (_ : X → U) (_ : ↥Xᶜ → U) => false) :=
    ⟨fun _ => false, fun _ _ => 0, fun _ _ => 0, fun _ _ => rfl⟩
  have h := hS X univ univ hA hB _ hf
  have hpos : (0 : ℝ) < (rectangle X (univ : Set (X → U)) univ).ncard := by
    rw [ncard_rectangle]
    have : 0 < (univ : Set (X → U)).ncard * (univ : Set (↥Xᶜ → U)).ncard :=
      Nat.mul_pos (lt_of_lt_of_le hKpos hA) (lt_of_lt_of_le hKpos hB)
    exact_mod_cast this
  nlinarith [abs_nonneg (signedCount {x | x ∈ S ↔ false = true} (rectangle X univ univ))]

/-- A signed count on `R` depends only on the counted set's trace on `R`. -/
private theorem signedCount_congr {ι U : Type*} {D D' R : Set (ι → U)}
    (h : ∀ x ∈ R, x ∈ D ↔ x ∈ D') : signedCount D R = signedCount D' R := by
  have h₁ : R ∩ D = R ∩ D' := Set.ext fun x => and_congr_right (h x)
  have h₂ : R \ D = R \ D' := Set.ext fun x => and_congr_right fun hx => not_congr (h x hx)
  rw [signedCount, signedCount, h₁, h₂]

/-! ### From ordinary rectangle bias to combinations of real halfspaces -/

section Median

variable {ι U : Type*} [Finite ι] [Finite U] {b : ℝ} {K : ℕ} {S D : Set (ι → U)}

/-- The median score allows ties. In each column at least half the rows have the same
comparison outcome as the median. -/
private theorem exists_score_median {α : Type*} [Finite α] (A : Set α) (φ : α → ℝ) :
    ∃ m : ℝ, A.ncard ≤ 2 * (A ∩ {a | φ a ≤ m}).ncard ∧
      A.ncard ≤ 2 * (A ∩ {a | m ≤ φ a}).ncard := by
  classical
  letI := Fintype.ofFinite α
  have hcard (P : α → Prop) [DecidablePred P] :
      (A ∩ {a | P a}).ncard = (A.toFinset.filter P).card := by
    rw [ncard_eq_toFinset_card']
    congr 1
    ext a
    simp
  by_cases ha : A.toFinset.Nonempty
  · obtain ⟨a, -, hl, hr⟩ := A.toFinset.exists_median ha φ
    refine ⟨φ a, ?_, ?_⟩
    · rw [hcard, ncard_eq_toFinset_card']
      exact hl
    · rw [hcard, ncard_eq_toFinset_card']
      exact hr
  · refine ⟨0, ?_, ?_⟩ <;>
      simp [ncard_eq_toFinset_card' A, Finset.not_nonempty_iff_eq_empty.mp ha]

/-- Charge short sides to the perimeter once no comparison remains. -/
private theorem abs_signedCount_of_constant (hS : RectangleBias S K b) (hb : 0 ≤ b)
    (X : Set ι) (A : Set (X → U)) (B : Set (↥Xᶜ → U)) (P : Prop)
    (h : ∀ x ∈ rectangle X A B, x ∈ D ↔ (x ∈ S ↔ P)) :
    |signedCount D (rectangle X A B)| ≤
      2 * b * A.ncard * B.ncard + K * ((A.ncard : ℝ) + B.ncard) := by
  set R := rectangle X A B
  have heq : |signedCount D R| = |signedCount S R| := by
    by_cases hp : P
    · rw [signedCount_congr (D := D) (D' := S) (R := R) (fun x hx => by
        simpa only [hp, iff_true] using h x hx)]
    · have h₁ : R ∩ D = R \ S :=
        Set.ext fun x => and_congr_right fun hx => by simpa only [hp, iff_false] using h x hx
      have h₂ : R \ D = R ∩ S :=
        Set.ext fun x => and_congr_right fun hx => by
          simpa only [hp, iff_false, not_not] using not_congr (h x hx)
      rw [signedCount, signedCount, h₁, h₂, abs_sub_comm]
  rw [heq]
  unfold R
  by_cases hbig : K ≤ A.ncard ∧ K ≤ B.ncard
  · have h' := hS.abs_signedCount_rectangle_le (X := X) hbig.1 hbig.2
    rw [ncard_rectangle, Nat.cast_mul, ← mul_assoc] at h'
    exact h'.trans (le_add_of_nonneg_right (by positivity))
  refine (abs_signedCount_le S (rectangle X A B)).trans ?_
  rw [ncard_rectangle, Nat.cast_mul]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_add]
  rcases not_and_or.mp hbig with ha | hb'
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge ha))
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  · rw [mul_comm (A.ncard : ℝ)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hb'))
      (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

/-- The unresolved mass is at most half in each strip. Resolving a comparison saves
a factor `exp (-a)`, which pays for another round at rate `c`. -/
private theorem comparison_step {a c : ℝ} (ha : 0 ≤ a) (hgain : exp (-a) + 1 ≤ 2 * exp (-c))
    (t d : ℕ) {x y z : ℝ} (hxy : y ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    exp (a * t - c * d) * x * z + exp (a * ((t : ℝ) + 1) - c * d) * y * z ≤
      exp (a * ((t : ℝ) + 1) - c * ((d : ℝ) + 1)) * (x + y) * z := by
  set w := a * ((t : ℝ) + 1) - c * d
  rw [show a * t - c * d = w + -a by unfold w; ring,
    show a * ((t : ℝ) + 1) - c * ((d : ℝ) + 1) = w + -c by unfold w; ring,
    exp_add, exp_add]
  have hm : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hnn : 0 ≤ exp w * z := mul_nonneg (exp_pos _).le hz
  linarith only [mul_le_mul_of_nonneg_right hgain (mul_nonneg hnn (add_nonneg (hy.trans hxy) hy)),
    mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hnn (sub_nonneg.mpr hxy))]

/-- A split into two column strips, each split into resolved and unresolved rows, doubles
the total perimeter at most. Induction stops after `d` rounds or the last comparison. -/
private theorem abs_signedCount_median (hS : RectangleBias S K b) (hb : 0 ≤ b)
    {a c : ℝ} (ha : 0 ≤ a) (hgain : exp (-a) + 1 ≤ 2 * exp (-c))
    (X : Set ι) (d t : ℕ) (A : Set (X → U)) (B : Set (↥Xᶜ → U))
    (G : (Fin t → Bool) → Bool) (φ : Fin t → (X → U) → ℝ) (ψ : Fin t → (↥Xᶜ → U) → ℝ)
    (h : ∀ x ∈ rectangle X A B, x ∈ D ↔ (x ∈ S ↔
      G (fun i => decide (φ i (X.domRestrict x) + ψ i (Xᶜ.domRestrict x) < 0)) = true)) :
    |signedCount D (rectangle X A B)| ≤
      (2 * b + exp (a * t - c * d)) * A.ncard * B.ncard +
        2 ^ d * K * ((A.ncard : ℝ) + B.ncard) := by
  classical
  induction d generalizing t A B with
  | zero =>
    refine (abs_signedCount_le D _).trans ?_
    rw [ncard_rectangle, Nat.cast_mul]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hw : 1 ≤ 2 * b + exp (a * t - c * ((0 : ℕ) : ℝ)) :=
      le_add_of_nonneg_of_le (by positivity) (one_le_exp_iff.mpr (by
        simp only [Nat.cast_zero, mul_zero, sub_zero]
        positivity))
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hw
  | succ d ih =>
    cases t with
    | zero =>
      have hc := abs_signedCount_of_constant (D := D) hS hb X A B (G default = true)
        (fun x hx => by
          rw [h x hx]
          have he : (fun i => decide (φ i (X.domRestrict x) +
              ψ i (Xᶜ.domRestrict x) < 0)) = default := Subsingleton.elim _
            (default : Fin 0 → Bool)
          rw [he])
      refine hc.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (exp_pos _).le) (by positivity)) (by positivity)
      · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
          (by positivity) (one_le_pow₀ one_le_two)) (by positivity)
    | succ t =>
      obtain ⟨m, hm₁, hm₂⟩ := exists_score_median A (φ 0)
      have hstrip (C : Set (↥Xᶜ → U)) (hC : C ⊆ B) (P : Set (X → U)) (z : Bool)
          (hsize : A.ncard ≤ 2 * (A ∩ P).ncard)
          (hfix : ∀ a ∈ P, ∀ c ∈ C, decide (φ 0 a + ψ 0 c < 0) = z) :
          |signedCount D (rectangle X A C)| ≤
            (2 * b + exp (a * ((t : ℝ) + 1) - c * ((d : ℝ) + 1))) * A.ncard * C.ncard +
              2 ^ d * K * ((A.ncard : ℝ) + 2 * C.ncard) := by
        have heq : rectangle X A C \ rectangle X (A ∩ P) C = rectangle X (A \ P) C := by
          ext x
          simp only [mem_rectangle, mem_sdiff, mem_inter_iff]
          tauto
        rw [signedCount_eq_add_sdiff D (show rectangle X (A ∩ P) C ⊆ rectangle X A C from
          fun _ hx => ⟨hx.1.1, hx.2⟩), heq]
        have hres := ih t (A ∩ P) C (fun v => G (Fin.cons (α := fun _ => Bool) z v))
          (fun i => φ i.succ) (fun i => ψ i.succ) fun x hx => by
            rw [h x ⟨hx.1.1, hC hx.2⟩]
            have he : (fun i => decide (φ i (X.domRestrict x) + ψ i (Xᶜ.domRestrict x) < 0)) =
                Fin.cons (α := fun _ => Bool) z
                  (fun i => decide (φ i.succ (X.domRestrict x) +
                    ψ i.succ (Xᶜ.domRestrict x) < 0)) := by
              funext i
              cases i using Fin.cases with
              | zero => simpa only [Fin.cons_zero] using hfix _ hx.1.2 _ hx.2
              | succ i => rw [Fin.cons_succ]
            rw [he]
        have hrem := ih (t + 1) (A \ P) C G φ ψ
          (fun x hx => h x ⟨hx.1.1, hC hx.2⟩)
        have hcount : ((A ∩ P).ncard : ℝ) + (A \ P).ncard = A.ncard := by
          exact_mod_cast ncard_inter_add_ncard_sdiff_eq_ncard A P
        have hhalf : ((A \ P).ncard : ℝ) ≤ (A ∩ P).ncard := by
          cast_linarith only [hsize, hcount]
        have hw := comparison_step ha hgain t d hhalf (Nat.cast_nonneg _)
          (Nat.cast_nonneg (α := ℝ) C.ncard)
        refine (abs_add_le _ _).trans ((add_le_add hres hrem).trans ?_)
        rw [← hcount, Nat.cast_add, Nat.cast_one]
        linarith only [hw]
      let Q : Set (↥Xᶜ → U) := {c | m + ψ 0 c < 0}
      have hleft := hstrip (B ∩ Q) inter_subset_left {a | φ 0 a ≤ m} true hm₁
        (fun a ha c hc => decide_eq_true (lt_of_le_of_lt (add_le_add ha le_rfl) hc.2))
      have hright := hstrip (B \ Q) sdiff_subset {a | m ≤ φ 0 a} false hm₂
        (fun a ha c hc => decide_eq_false (not_lt.mpr
          ((le_of_not_gt hc.2).trans (add_le_add ha le_rfl))))
      have heq : rectangle X A B \ rectangle X A (B ∩ Q) = rectangle X A (B \ Q) := by
        ext x
        simp only [mem_rectangle, mem_sdiff, mem_inter_iff]
        tauto
      have hc : ((B ∩ Q).ncard : ℝ) + (B \ Q).ncard = B.ncard := by
        exact_mod_cast ncard_inter_add_ncard_sdiff_eq_ncard B Q
      rw [signedCount_eq_add_sdiff D (show rectangle X A (B ∩ Q) ⊆ rectangle X A B from
        fun _ hx => ⟨hx.1, hx.2.1⟩), heq]
      refine (abs_add_le _ _).trans ((add_le_add hleft hright).trans ?_)
      rw [← hc, pow_succ]
      push_cast
      exact le_of_eq (by ring)

/-- The exponential-moment estimate with a free tilt `s`. Each round tests a column
against the median row score, resolving the first comparison on at least half its rows.
Short sides cost at most `2^d K / K'` in agreement bias. -/
private theorem RectangleBias.halfspaceCombBias_of_tilt (hS : RectangleBias S K b)
    (hb : 0 ≤ b) {K' : ℕ} (hK' : 0 < K') (t d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    HalfspaceCombBias t S K'
      (b + exp (2 * s * t - (s - s ^ 2 / 2) * d) / 2 + 2 ^ d * K / K') := by
  have hgain : exp (-(2 * s)) + 1 ≤ 2 * exp (-(s - s ^ 2 / 2)) := by
    have h := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq s) (exp_pos (-s)).le
    rw [cosh_eq, mul_div_assoc', mul_add, ← exp_add, ← exp_add, ← exp_add,
      neg_add_cancel, exp_zero, show -s + -s = -(2 * s) by ring,
      show -s + s ^ 2 / 2 = -(s - s ^ 2 / 2) by ring] at h
    linarith only [h]
  intro X A B hA hB f hf
  obtain ⟨G, φ, ψ, he⟩ := hf
  let D : Set (ι → U) := {x | x ∈ S ↔ f (X.domRestrict x) (Xᶜ.domRestrict x) = true}
  have hmain := abs_signedCount_median (D := D) hS hb (mul_nonneg two_pos.le hs) hgain
    X d t A B G φ ψ (fun x _ => by simp only [D, mem_ofPred_eq, he])
  have hsmall {u v : ℕ} (hv : K' ≤ v) :
      (2 : ℝ) ^ d * K * u ≤ 2 ^ d * K / K' * (u * (v : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hv' : (K' : ℝ) ≤ v := by exact_mod_cast hv
    linarith only [mul_le_mul_of_nonneg_left hv' (show 0 ≤ (2 : ℝ) ^ d * K * u by positivity)]
  refine hmain.trans ?_
  rw [ncard_rectangle, Nat.cast_mul]
  linarith only [hsmall (u := A.ncard) hB, hsmall (u := B.ncard) hA]

/-- **Median comparison transfer.** Ordinary rectangle bias at side `K` controls agreement
with arbitrary Boolean combinations of `t` real halfspaces at side `K'`. For `d ≥ 2 t` rounds,
the excess consists of a Gaussian tail for unfinished comparisons and a short-side term.
The bound is uniform in the scores, allowing arbitrary ties. -/
theorem RectangleBias.halfspaceCombBias (hS : RectangleBias S K b) (hb : 0 ≤ b)
    {K' t d : ℕ} (hK' : 0 < K') (hd : 0 < d) (ht : 2 * t ≤ d) :
    HalfspaceCombBias t S K'
      (b + exp (-(((d : ℝ) - 2 * t) ^ 2 / (2 * d))) / 2 + 2 ^ d * K / K') := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let s := ((d : ℝ) - 2 * t) / d
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr (by exact_mod_cast ht)) hd'.le
  have h := hS.halfspaceCombBias_of_tilt hb hK' t d hs
  rwa [show 2 * s * t - (s - s ^ 2 / 2) * d =
    -(((d : ℝ) - 2 * t) ^ 2 / (2 * d)) by unfold s; field_simp; ring] at h

end Median

section Witness

/-- For a fixed finite subset `R ⊆ (ι → Bool)` and fixed pattern `p : (ι → Bool) → Bool`,
Hoeffding's inequality bounds the number of `f : (ι → Bool) → Bool` whose agreement signed count on
`R` exceeds `2 b |R|`. -/
private theorem card_filter_lt_abs_signedCount_agree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Set (ι → Bool)) (p : (ι → Bool) → Bool) {b : ℝ} (hb : 0 ≤ b) :
    (#(Finset.univ.filter fun f : (ι → Bool) → Bool =>
      2 * b * R.ncard < |signedCount {x | f x = p x} R|) : ℝ) ≤
        2 * 2 ^ Fintype.card (ι → Bool) * exp (-(2 * b ^ 2 * R.ncard)) := by
  classical
  set RF := R.toFinset
  have hR : R.ncard = RF.card := ncard_eq_toFinset_card' R
  let bij : ((ι → Bool) → Bool) ≃ ((ι → Bool) → Bool) :=
    { toFun := fun f x => !(xor (f x) (p x))
      invFun := fun g x => !(xor (g x) (p x))
      left_inv := fun f => funext fun x => by dsimp only; cases f x <;> cases p x <;> rfl
      right_inv := fun g => funext fun x => by dsimp only; cases g x <;> cases p x <;> rfl }
  have hsc (f : (ι → Bool) → Bool) :
      |signedCount {x | f x = p x} R| =
        2 * |((RF.filter fun x => bij f x = true).card : ℝ) - RF.card / 2| := by
    have h1 : (R ∩ {x | f x = p x}).ncard = (RF.filter fun x => bij f x = true).card := by
      rw [ncard_eq_toFinset_card']
      congr 1
      ext x
      simp only [RF, mem_toFinset, mem_inter_iff, mem_ofPred_eq, Finset.mem_filter, bij,
        Equiv.coe_fn_mk]
      cases f x <;> cases p x <;> simp
    have hpart : ((R ∩ {x | f x = p x}).ncard : ℝ) + (R \ {x | f x = p x}).ncard = RF.card := by
      rw [← hR]
      exact_mod_cast ncard_inter_add_ncard_sdiff_eq_ncard R {x | f x = p x}
    have hdef : signedCount {x | f x = p x} R =
        ((R ∩ {x | f x = p x}).ncard : ℝ) - (R \ {x | f x = p x}).ncard := rfl
    rw [hdef, show ((R ∩ {x | f x = p x}).ncard : ℝ) - (R \ {x | f x = p x}).ncard =
      2 * (((R ∩ {x | f x = p x}).ncard : ℝ) - RF.card / 2) by linarith, h1, abs_mul,
      abs_of_pos two_pos]
  have hcard_eq : (Finset.univ.filter fun f : (ι → Bool) → Bool =>
      2 * b * R.ncard < |signedCount {x | f x = p x} R|).card =
      (Finset.univ.filter fun g : (ι → Bool) → Bool =>
        b * RF.card < |((RF.filter fun x => g x = true).card : ℝ) - RF.card / 2|).card := by
    refine Finset.card_bij (fun f _ => bij f) (fun f hf => ?_)
      (fun f₁ _ f₂ _ h => bij.injective h) (fun g hg => ⟨bij.symm g, ?_, bij.apply_symm_apply g⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [hsc, hR] at hf
      linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [hsc, bij.apply_symm_apply, hR]
      linarith
  rw [hcard_eq]
  rcases RF.eq_empty_or_nonempty with hRF | hRF
  · simp only [hRF, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div, sub_zero,
      Finset.filter_empty, abs_zero, lt_self_iff_false, Finset.filter_false]
    positivity
  · calc (#(Finset.univ.filter fun g : (ι → Bool) → Bool =>
          b * RF.card < |((RF.filter fun x => g x = true).card : ℝ) - RF.card / 2|) : ℝ)
        ≤ #(Finset.univ.filter fun g : (ι → Bool) → Bool =>
            b * RF.card ≤ |((RF.filter fun x => g x = true).card : ℝ) - RF.card / 2|) := by
          exact_mod_cast Finset.card_le_card fun g hg => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
            exact hg.le
      _ ≤ 2 * 2 ^ Fintype.card (ι → Bool) * exp (-(2 * (b * RF.card) ^ 2 / RF.card)) :=
          BitString.card_filter_le_abs_card_filter_sub_half_le RF hRF (by positivity)
      _ = 2 * 2 ^ Fintype.card (ι → Bool) * exp (-(2 * b ^ 2 * R.ncard)) := by
          rw [hR]
          have h0 : (RF.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRF.card_pos.ne'
          congr 3
          field_simp

/-- **Sets of small `t`-halfspace-combination bias exist.** Let `n = |ι|`, `b > 0`,
`(2 (t + 1) (n + 1) : ℝ) ≤ b ^ 2 * K`, and `(2 ^ t + 3 * n + 2 : ℝ) ≤ 2 * K`. Then some set
`S ⊆ (ι → Bool)` satisfies `HalfspaceCombBias t S K b`. -/
theorem exists_halfspaceCombBias {ι : Type*} [Fintype ι] (t K : ℕ) {b : ℝ} (hb : 0 < b)
    (hKb : (2 * (t + 1) * (Fintype.card ι + 1) : ℝ) ≤ b ^ 2 * K)
    (hKt : ((2 ^ t + 3 * Fintype.card ι + 2 : ℕ) : ℝ) ≤ 2 * K) :
    ∃ S : Set (ι → Bool), HalfspaceCombBias t S K b := by
  classical
  set n := Fintype.card ι
  set N := Fintype.card (ι → Bool)
  have hN : N = 2 ^ n := by simp [N, n]
  have hKpos : 0 < K :=
    (Nat.cast_pos (α := ℝ)).mp
      (by linarith [show (0 : ℝ) < ((2 ^ t + 3 * n + 2 : ℕ) : ℝ) by positivity])
  -- Each witness records the rectangle sides and one realizable truth table on their indices.
  let Table (k₁ k₂ : ℕ) := {f : Fin k₁ → Fin k₂ → Bool // IsHalfspaceComb t f}
  let Witness (k₁ k₂ : ℕ) := (X : Set ι) ×
    (Fin k₁ → X → Bool) × (Fin k₂ → ↥Xᶜ → Bool) × Table k₁ k₂
  let rectOf (k₁ k₂ : ℕ) : Witness k₁ k₂ → Set (ι → Bool) :=
    fun ⟨X, a, c, _⟩ => rectangle X (range a) (range c)
  let patOf (k₁ k₂ : ℕ) : Witness k₁ k₂ → (ι → Bool) → Bool :=
    fun ⟨X, a, c, table⟩ z =>
      if hi : X.domRestrict z ∈ range a then
        if hj : Xᶜ.domRestrict z ∈ range c then table.val hi.choose hj.choose else false
      else false
  let E (k₁ k₂ : ℕ) (w : Witness k₁ k₂) : Finset ((ι → Bool) → Bool) :=
    Finset.univ.filter fun f => (rectOf k₁ k₂ w).ncard = k₁ * k₂ ∧
      2 * b * (rectOf k₁ k₂ w).ncard <
        |signedCount {z | f z = patOf k₁ k₂ w z} (rectOf k₁ k₂ w)|
  have hE (k₁ k₂ : ℕ) (w : Witness k₁ k₂) :
      (#(E k₁ k₂ w) : ℝ) ≤ 2 * 2 ^ N * exp (-(2 * b ^ 2 * (k₁ * k₂ : ℕ))) := by
    by_cases hw : (rectOf k₁ k₂ w).ncard = k₁ * k₂
    · simpa only [E, hw, true_and] using
        card_filter_lt_abs_signedCount_agree_le (rectOf k₁ k₂ w) (patOf k₁ k₂ w) hb.le
    · simp only [E, hw, false_and, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      positivity
  set bad : Finset ((ι → Bool) → Bool) :=
    Finset.univ.filter fun f => ¬HalfspaceCombBias t {z | f z = true} K b
  have hbad : bad ⊆ (Finset.Icc K N).biUnion fun k₁ => (Finset.Icc K N).biUnion fun k₂ =>
      Finset.univ.biUnion (E k₁ k₂) := by
    intro f hf
    simp only [bad, HalfspaceCombBias, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall, not_le] at hf
    obtain ⟨X, A, B, hA, hB, f₀, hf₀, hbias⟩ := hf
    obtain ⟨k₁, a, ha, rfl⟩ := (toFinite A).fin_param
    obtain ⟨k₂, c, hc, rfl⟩ := (toFinite B).fin_param
    have hAcard : (range a).ncard = k₁ := by simp [ncard_range_of_injective ha]
    have hBcard : (range c).ncard = k₂ := by simp [ncard_range_of_injective hc]
    rw [hAcard] at hA
    rw [hBcard] at hB
    have hrect_ncard : (rectangle X (range a) (range c)).ncard = k₁ * k₂ := by
      rw [ncard_rectangle, hAcard, hBcard]
    have hRN : k₁ * k₂ ≤ N :=
      hrect_ncard ▸ (ncard_le_card _).trans_eq Nat.card_eq_fintype_card
    have hk₁N : k₁ ≤ N := (Nat.le_mul_of_pos_right _ (by omega)).trans hRN
    have hk₂N : k₂ ≤ N := (Nat.le_mul_of_pos_left _ (by omega)).trans hRN
    let w : Witness k₁ k₂ := ⟨X, a, c, ⟨_, hf₀.comp a c⟩⟩
    refine Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_Icc.mpr ⟨hA, hk₁N⟩,
      Finset.mem_biUnion.mpr ⟨k₂, Finset.mem_Icc.mpr ⟨hB, hk₂N⟩,
        Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, ?_⟩⟩⟩
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, rectOf, w, hrect_ncard]
    rw [← hrect_ncard]
    refine hbias.trans_eq (congrArg abs (signedCount_congr fun z hz => ?_))
    obtain ⟨hzA, hzB⟩ := hz
    simp only [Set.mem_ofPred_eq, patOf, hzA, hzB, ↓reduceDIte,
      hzA.choose_spec, hzB.choose_spec, Bool.coe_iff_coe]
  have hterm (k₁ k₂ : ℕ) (hk₁ : K ≤ k₁) (hk₂ : K ≤ k₂) (hk₁N : k₁ ≤ N) (hk₂N : k₂ ≤ N) :
      ∑ w : Witness k₁ k₂, (#(E k₁ k₂ w) : ℝ) ≤
        2 ^ (2 ^ t + n + 1) * 2 ^ N * exp (-(2 * K)) := by
    have hk₁' : (K : ℝ) ≤ k₁ := by exact_mod_cast hk₁
    have hk₂' : (K : ℝ) ≤ k₂ := by exact_mod_cast hk₂
    have hsum_le : k₁ + k₂ ≤ 2 ^ (n + 1) := by
      rw [pow_succ', ← hN]
      omega
    have hWcard : (Fintype.card (Witness k₁ k₂) : ℝ) ≤
        2 ^ (2 ^ t + n) * 2 ^ ((t + 1) * (n + 1) * (k₁ + k₂)) := by
      norm_cast
      have htables : Fintype.card (Table k₁ k₂) ≤ 2 ^ (2 ^ t) * (k₁ + k₂) ^ (t * (k₁ + k₂)) := by
        simpa only [Table, Fintype.card_subtype, Fintype.card_fin] using
          card_isHalfspaceComb_le t (Fin k₁) (Fin k₂)
      have htables' := htables.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum_le _))
      rw [show Fintype.card (Witness k₁ k₂) = _ from Fintype.card_sigma]
      calc ∑ X : Set ι, _ ≤ ∑ _X : Set ι, (2 ^ (n + 1)) ^ k₁ * ((2 ^ (n + 1)) ^ k₂ *
            (2 ^ (2 ^ t) * (2 ^ (n + 1)) ^ (t * (k₁ + k₂)))) := by
            refine Finset.sum_le_sum fun X _ => ?_
            simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            have hX := set_fintype_card_le_univ X
            have hXc := set_fintype_card_le_univ Xᶜ
            gcongr <;> omega
        _ = 2 ^ (2 ^ t + n) * 2 ^ ((t + 1) * (n + 1) * (k₁ + k₂)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_set, nsmul_eq_mul,
              Nat.cast_id, ← pow_mul, ← pow_add, n]
            congr 1
            ring
    have hexp : (2 : ℝ) ^ ((t + 1) * (n + 1) * (k₁ + k₂)) *
        exp (-(2 * b ^ 2 * (k₁ * k₂ : ℕ))) ≤ exp (-(2 * K)) := by
      refine (mul_le_mul_of_nonneg_right (two_pow_le_exp _) (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      push_cast
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have htn1 : (1 : ℝ) ≤ ((t : ℝ) + 1) * ((n : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) n]
      -- `(t + 1) (n + 1) (k₁ + k₂) ≤ b² k₁ k₂` and `2 K ≤ 2 (t + 1) (n + 1) K ≤ b² K² ≤ b² k₁ k₂`.
      linarith [mul_le_mul_of_nonneg_right hKb (by positivity : (0 : ℝ) ≤ k₁ + k₂),
        mul_le_mul_of_nonneg_right hKb hK0, mul_le_mul_of_nonneg_right htn1 hK0,
        mul_le_mul_of_nonneg_left hk₂' (by positivity : (0 : ℝ) ≤ b ^ 2 * k₁),
        mul_le_mul_of_nonneg_left hk₁' (by positivity : (0 : ℝ) ≤ b ^ 2 * k₂),
        mul_le_mul_of_nonneg_left (mul_le_mul hk₁' hk₂' hK0 (Nat.cast_nonneg k₁)) (sq_nonneg b)]
    calc ∑ w : Witness k₁ k₂, (#(E k₁ k₂ w) : ℝ)
        ≤ (Fintype.card (Witness k₁ k₂) : ℝ) *
            (2 * 2 ^ N * exp (-(2 * b ^ 2 * (k₁ * k₂ : ℕ)))) := by
          simpa only [Finset.card_univ, nsmul_eq_mul] using
            Finset.univ.sum_le_card_nsmul _ _ fun w _ => hE k₁ k₂ w
      _ ≤ (2 ^ (2 ^ t + n) * 2 ^ ((t + 1) * (n + 1) * (k₁ + k₂))) *
            (2 * 2 ^ N * exp (-(2 * b ^ 2 * (k₁ * k₂ : ℕ)))) := by gcongr
      _ = 2 ^ (2 ^ t + n + 1) * 2 ^ N *
            ((2 : ℝ) ^ ((t + 1) * (n + 1) * (k₁ + k₂)) * exp (-(2 * b ^ 2 * (k₁ * k₂ : ℕ)))) := by
          rw [pow_succ]
          ring
      _ ≤ 2 ^ (2 ^ t + n + 1) * 2 ^ N * exp (-(2 * K)) := by gcongr
  have hcount : (#bad : ℝ) < 2 ^ N := by
    have hIcc : #(Finset.Icc K N) ≤ N := by
      rw [Nat.card_Icc]
      omega
    calc (#bad : ℝ)
        ≤ ∑ k₁ ∈ Finset.Icc K N, ∑ k₂ ∈ Finset.Icc K N,
            ∑ w : Witness k₁ k₂, (#(E k₁ k₂ w) : ℝ) := by
          refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hbad).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k₁ _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k₂ _ =>
                Finset.card_biUnion_le))))) ?_
          push_cast
          rfl
      _ ≤ ∑ _k₁ ∈ Finset.Icc K N, ∑ _k₂ ∈ Finset.Icc K N,
            2 ^ (2 ^ t + n + 1) * 2 ^ N * exp (-(2 * K)) :=
          Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ =>
            hterm k₁ k₂ (Finset.mem_Icc.mp hk₁).1 (Finset.mem_Icc.mp hk₂).1
              (Finset.mem_Icc.mp hk₁).2 (Finset.mem_Icc.mp hk₂).2
      _ ≤ N * N * (2 ^ (2 ^ t + n + 1) * 2 ^ N * exp (-(2 * K))) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have : (#(Finset.Icc K N) : ℝ) ≤ N := by exact_mod_cast hIcc
          gcongr
      _ = (2 : ℝ) ^ (2 ^ t + 3 * n + 1) * exp (-(2 * K)) * 2 ^ N := by
          rw [hN]; push_cast; ring
      _ < 2 ^ N := by
          refine mul_lt_of_lt_one_left (by positivity) ?_
          refine (mul_le_mul_of_nonneg_right (two_pow_le_exp _) (exp_pos _).le).trans_lt ?_
          rw [← exp_add, exp_lt_one_iff]
          cast_linarith only [hKt]
  by_contra! hall
  have huniv : bad = Finset.univ := Finset.eq_univ_of_forall fun f => by simp [bad, hall]
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hcount
  push_cast at hcount
  exact lt_irrefl _ hcount

/-- **Families meeting `HalfspaceCombBias` with bias tending to zero.** For any fixed `t : ℕ`,
there is a family `S_n ⊆ Bool^n` (selected nonconstructively via `Classical.choose` from the
counting witness `exists_halfspaceCombBias`) with
`HalfspaceCombBias t (S n) (2 (t + 1) (n + 1)^3 + 2^t) (1 / (n + 1))`, `log K_n = o(n)`, and
`b_n → 0`. -/
theorem exists_halfspaceCombBias_family (t : ℕ) :
    ∃ S : ∀ n, Set (Fin n → Bool),
      (∀ᶠ n in atTop,
        HalfspaceCombBias t (S n) (2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t) (1 / ((n : ℝ) + 1))) ∧
      (fun n : ℕ => Real.log (((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ))) =o[atTop]
        (fun n => (n : ℝ)) ∧
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (nhds 0) := by
  have hKb (n : ℕ) :
      (2 * (t + 1) * (Fintype.card (Fin n) + 1) : ℝ) ≤
        (1 / ((n : ℝ) + 1)) ^ 2 * ((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ) := by
    rw [Fintype.card_fin]
    have hsub : 2 * (t + 1) * (n + 1) ^ 3 ≤ 2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t :=
      Nat.le_add_right _ _
    calc (2 * (t + 1) * (n + 1) : ℝ)
        = (1 / ((n : ℝ) + 1)) ^ 2 * (((2 * (t + 1) * (n + 1) ^ 3 : ℕ) : ℝ)) := by
          push_cast; field_simp
      _ ≤ (1 / ((n : ℝ) + 1)) ^ 2 * ((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ) := by
          gcongr
  have hKt (n : ℕ) :
      ((2 ^ t + 3 * Fintype.card (Fin n) + 2 : ℕ) : ℝ) ≤
        2 * ((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ) := by
    rw [Fintype.card_fin]
    have hnat : 2 ^ t + 3 * n + 2 ≤ 2 * (2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t) := by
      have h1 : 1 ≤ 2 * (t + 1) := by omega
      have h2 : 3 * n + 2 ≤ 2 * (1 * (n + 1) ^ 3) := by
        have : (n + 1) ^ 3 = n ^ 3 + 3 * n ^ 2 + 3 * n + 1 := by ring
        omega
      have h3 : 2 * (1 * (n + 1) ^ 3) ≤ 2 * (2 * (t + 1) * (n + 1) ^ 3) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h1)
      have h4 : 2 ^ t ≤ 2 * 2 ^ t := Nat.le_mul_of_pos_left _ two_pos
      omega
    exact_mod_cast hnat
  choose S hS using fun n : ℕ =>
    exists_halfspaceCombBias (ι := Fin n) t (2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t) (by positivity)
      (hKb n) (hKt n)
  refine ⟨S, Eventually.of_forall hS, ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  set C : ℝ := ((2 * (t + 1) + 2 ^ t : ℕ) : ℝ)
  have hC1 : 1 ≤ C := by
    simp only [C]
    exact_mod_cast Nat.le_add_right_of_le (by omega : 1 ≤ 2 * (t + 1))
  have hlog1 := isLittleO_log_affine (α := (1 : ℝ)) (β := 1) zero_le_one le_rfl
  refine IsBigO.trans_isLittleO
    (g := fun n : ℕ => Real.log C + 3 * Real.log (1 * (n : ℝ) + 1)) ?_
    ((isLittleO_const_id_atTop (Real.log C)).natCast_atTop.add (hlog1.const_mul_left 3))
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  have hk_ge : (1 : ℝ) ≤ ((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_pos_right (2 * (t + 1) * (n + 1) ^ 3) (Nat.pow_pos two_pos)
  have hk_le : ((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ) ≤ C * ((n : ℝ) + 1) ^ 3 := by
    have hp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h2t_nn : (0 : ℝ) ≤ (2 : ℝ) ^ t := by positivity
    have hC_eq : C = (2 * ((t : ℝ) + 1)) + (2 : ℝ) ^ t := by simp only [C]; push_cast; ring
    rw [hC_eq]
    cast_nlinarith only [hp, h2t_nn]
  simp only [one_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.log_nonneg hk_ge),
    abs_of_nonneg (add_nonneg (Real.log_nonneg hC1)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))))]
  calc Real.log (((2 * (t + 1) * (n + 1) ^ 3 + 2 ^ t : ℕ) : ℝ))
      ≤ Real.log (C * ((n : ℝ) + 1) ^ 3) := Real.log_le_log (by positivity) hk_le
    _ = Real.log C + 3 * Real.log ((n : ℝ) + 1) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring

end Witness

/-! ### Unbounded-real-weight threshold tops over bounded-fan-in programs -/

/-- A *threshold top* of `t` unbounded-real-weight linear threshold units reading all `n + g`
wires of a program `p : Program σ n g`, combined by `combine : (Fin t → Bool) → Bool`. -/
structure ThresholdTop (U : Type u) (n g t : ℕ) where
  /-- Real contribution `weight r w u` when wire `w` carries value `u : U`. -/
  weight : Fin t → Wire n g → U → ℝ
  /-- Additive real bias of threshold unit `r`. -/
  bias : Fin t → ℝ
  /-- Outer Boolean combiner of the `t` threshold units. -/
  combine : (Fin t → Bool) → Bool

namespace ThresholdTop

/-- Evaluate `T` on the wire trace of `p` under interpretation `I` and input `x`. -/
@[expose]
noncomputable def eval {σ : Signature.{v}} {U : Type u} {n g t : ℕ}
    (T : ThresholdTop U n g t) (p : Program σ n g) (I : Interpretation σ U)
    (x : Fin n → U) : Bool :=
  T.combine fun r => decide (T.bias r + ∑ w : Wire n g, T.weight r w (p.trace I x w) < 0)

end ThresholdTop

/-! ### Live-network wire splicing and realized-edge peeling -/

section LivePeeling

private def unitLedger {σ : Signature.{v}} {U : Type u} {n g : ℕ}
    (p : Program σ n g) (I : Interpretation σ U) :
    Ledger (fun _ : Fin g => False) p I Unit where
  contribution _ _ := ()
  readout _ h := h.property.elim
  readout_prod _ h := h.property.elim

private theorem unitLedger_run_eq_trace {σ : Signature.{v}} {U : Type u} {n g : ℕ}
    (p : Program σ n g) (I : Interpretation σ U) (x : Fin n → U) :
    (unitLedger p I).run () x = p.trace I x :=
  (unitLedger p I).run_eq_trace rfl

/-- The live circuit of a fan-in-two program (no special gates) has fan-in two. -/
private theorem fanInAtMost_liveCircuit {σ : Signature.{v}} {n g : ℕ} {p : Program σ n g}
    (hfan : p.FanInAtMost 2) : (liveCircuit p (fun _ => False)).FanInAtMost 2 :=
  (Program.fanInAtMost_eraseGates_iff (special := fun _ => False)).2 fun k _ =>
    Program.fanInAtMost_iff.mp hfan k

/-- With no special gates, the live circuit keeps every inner gate. -/
private theorem innerSize_liveCircuit_false {σ : Signature.{v}} {n g : ℕ} (p : Program σ n g) :
    (liveCircuit p (fun _ => False)).innerSize = p.innerGates.card := by
  simp [innerSize_liveCircuit]

/-- The live circuit of a fan-in-two program with `se` inner gates has `≤ 7 se + 3 n` vertices. -/
private theorem card_vertex_liveCircuit_le {σ : Signature.{v}} {n g : ℕ} {p : Program σ n g}
    (hfan : p.FanInAtMost 2) :
    Nat.card (Compiler.Vertex (liveCircuit p (fun _ => False))) ≤
      7 * p.innerGates.card + 3 * n := by
  have h := Compiler.card_vertex_le (fanInAtMost_liveCircuit hfan)
  have hlive := card_live_le (p := p) (special := fun _ => False)
  rw [innerSize_liveCircuit_false] at h hlive
  omega

/-- A component `W` of the live network of a fan-in-two program with `se` inner gates has
`cycleRank W + |readIn W| ≤ se + 1`. -/
private theorem cycleRankOn_component_add_ncard_readIn_le {σ : Signature.{v}} {U : Type u}
    {n g : ℕ} {p : Program σ n g} (I : Interpretation σ U) (hfan : p.FanInAtMost 2)
    (v : Compiler.Vertex (liveCircuit p (fun _ => False))) :
    (Compiler.graph (liveCircuit p (fun _ => False))).cycleRankOn
        ((liveNetwork p (fun _ => False) U).component v) +
      ((liveNetwork p (fun _ => False) U).readIn
        ((liveNetwork p (fun _ => False) U).component v)).ncard ≤ p.innerGates.card + 1 :=
  (Compiler.cycleRankOn_add_ncard_readIn_le (I.withConstants ((unitLedger p I).readout ()))
    (fun _ => univ) (fanInAtMost_liveCircuit hfan)
    ((liveNetwork p (fun _ => False) U).edgeCut_component v)
    ((liveNetwork p (fun _ => False) U).ncard_component_le_ncard_touching_add_one v)).trans_eq
    (by simp [innerSize_liveCircuit_false])

open Classical in
/-- On any subset of inputs `R ⊆ univ` all sharing the same edge-cut transcript on `edgeCut P`,
`T.eval p I` restricts to a `t`-halfspace combination across `(readIn P, (readIn P)ᶜ)`. -/
private theorem exists_isHalfspaceComb_on_cut {σ : Signature.{v}} {U : Type u}
    {n g t : ℕ} (T : ThresholdTop U n g t) (p : Program σ n g) (I : Interpretation σ U)
    (P : Set (Compiler.Vertex (liveCircuit p (fun _ => False))))
    (τ : Compiler.Edge (liveCircuit p (fun _ => False)) → Option U) :
    ∃ f : ((liveNetwork p (fun _ => False) U).readIn P → U) →
        (↥((liveNetwork p (fun _ => False) U).readIn P)ᶜ → U) → Bool,
      IsHalfspaceComb t f ∧
      ∀ z : Fin n → U,
        (fun e => if e ∈ (liveNetwork p (fun _ => False) U).edgeCut P then
          some (p.trace I z e.signal.val) else none) = τ →
          T.eval p I z = f (((liveNetwork p (fun _ => False) U).readIn P).domRestrict z)
            (((liveNetwork p (fun _ => False) U).readIn P)ᶜ.domRestrict z) := by
  set X := (liveNetwork p (fun _ => False) U).readIn P
  set Ecut := (liveNetwork p (fun _ => False) U).edgeCut P
  let matchesCut (x : Fin n → U) : Prop :=
    (fun e => if e ∈ Ecut then some (p.trace I x e.signal.val) else none) = τ
  let φ : Fin t → (X → U) → ℝ := fun r a =>
    if ha : ∃ x : Fin n → U, matchesCut x ∧ X.domRestrict x = a then
      T.bias r + ∑ w ∈ Finset.univ.filter (· ∈ wiresIn P),
        T.weight r w (p.trace I (Classical.choose ha) w)
    else 0
  let ψ : Fin t → (↥Xᶜ → U) → ℝ := fun r b =>
    if hb : ∃ y : Fin n → U, matchesCut y ∧ Xᶜ.domRestrict y = b then
      ∑ w ∈ Finset.univ.filter (· ∉ wiresIn P),
        T.weight r w (p.trace I (Classical.choose hb) w)
    else 0
  refine ⟨fun a b => T.combine fun r => decide (φ r a + ψ r b < 0),
    ⟨T.combine, φ, ψ, fun _ _ => rfl⟩, fun z hz => ?_⟩
  have ha : ∃ x : Fin n → U, matchesCut x ∧ X.domRestrict x = X.domRestrict z := ⟨z, hz, rfl⟩
  have hb : ∃ y : Fin n → U, matchesCut y ∧ Xᶜ.domRestrict y = Xᶜ.domRestrict z := ⟨z, hz, rfl⟩
  obtain ⟨hax_cut, hax_dom⟩ := Classical.choose_spec ha
  obtain ⟨hby_cut, hby_dom⟩ := Classical.choose_spec hb
  set x₀ := Classical.choose ha
  set y₀ := Classical.choose hb
  have hcut_xy : EqOn (fun e => p.trace I x₀ e.signal.val)
      (fun e => p.trace I y₀ e.signal.val) Ecut :=
    fun e he => by
      have h1 := congrFun hax_cut e
      have h2 := congrFun hby_cut e
      simp only [he, ↓reduceIte] at h1 h2
      exact Option.some_injective _ (h1.trans h2.symm)
  have hzx : EqOn z x₀ X := domRestrict_eq_domRestrict_iff.mp hax_dom.symm
  have hzy : EqOn z y₀ Xᶜ := domRestrict_eq_domRestrict_iff.mp hby_dom.symm
  have hsplit := (unitLedger p I).trace_of_splice (x := x₀) (y := y₀) rfl rfl hcut_xy hzx hzy
  dsimp only [ThresholdTop.eval]
  congr 1 with r
  have hsum_eq : T.bias r + ∑ w : Wire n g, T.weight r w (p.trace I z w) =
      φ r (X.domRestrict z) + ψ r (Xᶜ.domRestrict z) := by
    simp only [φ, ψ, ha, hb, ↓reduceDIte]
    have hpart := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Wire n g)))
      (p := (· ∈ wiresIn P)) (f := fun w => T.weight r w (p.trace I z w))).symm
    rw [hpart]
    have h1 : ∑ w ∈ Finset.univ.filter (· ∈ wiresIn P), T.weight r w (p.trace I z w) =
        ∑ w ∈ Finset.univ.filter (· ∈ wiresIn P), T.weight r w (p.trace I x₀ w) :=
      Finset.sum_congr rfl fun w hw => by rw [(hsplit w).1 (Finset.mem_filter.mp hw).2]
    have h2 : ∑ w ∈ Finset.univ.filter (· ∉ wiresIn P), T.weight r w (p.trace I z w) =
        ∑ w ∈ Finset.univ.filter (· ∉ wiresIn P), T.weight r w (p.trace I y₀ w) :=
      Finset.sum_congr rfl fun w hw => by rw [(hsplit w).2 (Finset.mem_filter.mp hw).2]
    rw [h1, h2, add_assoc]
  rw [hsum_eq]

/-- The *realized edge count* of a read-once branching program: the sum across steps of the
number of edges traversed by chosen accepting paths of accepted inputs. -/
private noncomputable def realizedSize {ι U M : Type*} (B : ReadOnceNBP ι U M) : ℕ :=
  ∑ s ∈ Finset.range B.length, (B.edgeOf s '' B.accepted).ncard

private theorem transitionCount_le_realizedSize {ι U M : Type*} [Finite ι] [Finite U]
    (B : ReadOnceNBP ι U M) : B.sweep.transitionCount ≤ realizedSize B := by
  refine Finset.sum_le_sum fun t _ => ?_
  exact ncard_image_le_ncard_image_of_factorsThrough (toFinite _) fun x _ y _ h => by
    simp only [ReadOnceNBP.edgeOf, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1)

private theorem one_le_realizedSize {ι U M : Type*} [Finite ι] [Finite U]
    {B : ReadOnceNBP ι U M} (hL : 0 < B.length) (hne : B.accepted.Nonempty) :
    1 ≤ realizedSize B := by
  obtain ⟨x, hx⟩ := hne
  have h0 : 1 ≤ (B.edgeOf 0 '' B.accepted).ncard :=
    (ncard_pos (toFinite _)).mpr ⟨B.edgeOf 0 x, x, hx, rfl⟩
  exact h0.trans (Finset.single_le_sum (f := fun s => (B.edgeOf s '' B.accepted).ncard)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hL))

private theorem ncard_accepted_le_mul_realizedSize {ι U M : Type*} [Finite ι] [Finite U]
    {B : ReadOnceNBP ι U M} (hL : 0 < B.length) {K : ℕ} (hS : B.SmallSides K) :
    B.accepted.ncard ≤ (K - 1) ^ 2 * realizedSize B := by
  rcases B.accepted.eq_empty_or_nonempty with h | hne
  · simp [h]
  have hK1 := hS.one_lt hne
  by_cases hK : K ≤ B.accepted.ncard
  · calc B.accepted.ncard ≤ (K - 1) * (K - 1) * B.sweep.transitionCount :=
          B.sweep.ncard_le_mul_transitionCount hK1 hK fun t ht x hx =>
            (hS t ht x hx).imp
              (fun h => (encard_lt_coe_iff_finite_ncard_lt.mp h).2)
              (fun h => (encard_lt_coe_iff_finite_ncard_lt.mp h).2)
      _ ≤ (K - 1) ^ 2 * realizedSize B := by
          rw [sq]
          exact Nat.mul_le_mul_left _ (transitionCount_le_realizedSize B)
  · calc B.accepted.ncard ≤ K - 1 := by omega
      _ ≤ (K - 1) ^ 2 * 1 := by
          rw [sq, mul_one]
          exact Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (K - 1) ^ 2 * realizedSize B :=
          Nat.mul_le_mul_left _ (one_le_realizedSize hL hne)

private theorem realizedSize_eraseNode_le {ι U M : Type*} [Finite ι] [Finite U]
    {B : ReadOnceNBP ι U M} (hB : B.Unambiguous) (hL : 0 < B.length) {t : ℕ} (ht : t ≤ B.length)
    (m : M) : realizedSize (B.eraseNode t m) ≤ realizedSize B := by
  refine Finset.sum_le_sum fun s hs => ?_
  have hs' : s < B.length := Finset.mem_range.mp hs
  refine ncard_le_ncard ?_ ((toFinite B.accepted).image _)
  rintro _ ⟨x, hx, rfl⟩
  have hpath := ((B.isAcceptingPath_eraseNode_iff hL ht).mp
    ((B.eraseNode t m).isAcceptingPath_path hx)).1
  have hxB : x ∈ B.accepted := ⟨_, hpath⟩
  have eq_s := hB x _ _ hpath (B.isAcceptingPath_path hxB) s (by omega)
  have eq_s1 := hB x _ _ hpath (B.isAcceptingPath_path hxB) (s + 1) (by omega)
  exact ⟨x, hxB, Prod.ext eq_s.symm (Prod.ext rfl eq_s1.symm)⟩

/-- Peeling with `realizedSize` when `D` has bounded signed count on every `K × K`-large state
rectangle of a root unambiguous program `B₀`. -/
private theorem abs_signedCount_le_of_root_peers {ι U M : Type*} [Finite ι] [Finite U]
    {B₀ B : ReadOnceNBP ι U M} (hB : B.Unambiguous) (hLen : B.length = B₀.length)
    (hRev : B.revealed = B₀.revealed) (hL : 0 < B.length)
    (hsub : ∀ x ∈ B.accepted, x ∈ B₀.accepted ∧ ∀ s ≤ B₀.length, B.path x s = B₀.path x s)
    (D : Set (ι → U)) {K : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hpeer : ∀ s ≤ B₀.length, ∀ x ∈ B₀.accepted,
      ∀ (A : Set (B₀.revealed s → U)) (C : Set (↥(B₀.revealed s)ᶜ → U)),
        K ≤ A.ncard → K ≤ C.ncard → rectangle (B₀.revealed s) A C ⊆ B₀.sweep.peers s x →
          |signedCount D (rectangle (B₀.revealed s) A C)| ≤
            2 * b * (rectangle (B₀.revealed s) A C).ncard) :
    |signedCount D B.accepted| ≤
      2 * b * B.accepted.ncard + ((K - 1) ^ 2 * realizedSize B : ℕ) := by
  let Inv : ReadOnceNBP ι U M → Prop := fun B =>
    B.length = B₀.length ∧ B.revealed = B₀.revealed ∧
      ∀ x ∈ B.accepted, x ∈ B₀.accepted ∧ ∀ s ≤ B₀.length, B.path x s = B₀.path x s
  refine ReadOnceNBP.abs_signedCount_accepted_le_of_peeling (Inv := Inv) (sz := realizedSize) hb
    ?_ (fun hB hL _ hs _ => realizedSize_eraseNode_le hB hL hs _) ?_
    (fun _ hL _ hsm => ncard_accepted_le_mul_realizedSize hL hsm) hB hL ⟨hLen, hRev, hsub⟩
  · rintro B s x hB hL ⟨hLen, hRev, hsub⟩ hs _
    refine ⟨hLen, hRev, fun y hy => ?_⟩
    have hpy := ((B.isAcceptingPath_eraseNode_iff hL hs).mp
      ((B.eraseNode s (B.path x s)).isAcceptingPath_path hy)).1
    have hyB : y ∈ B.accepted := ⟨_, hpy⟩
    refine ⟨(hsub y hyB).1, fun u hu => ?_⟩
    rw [hB y _ _ hpy (B.isAcceptingPath_path hyB) u (hLen ▸ hu)]
    exact (hsub y hyB).2 u hu
  · rintro B s x hB _ ⟨hLen, hRev, hsub⟩ hs hx hA hC
    rw [hB.peers_eq_rectangle hs x]
    have hs0 : s ≤ B₀.length := hLen ▸ hs
    have hpeers_sub : B.sweep.peers s x ⊆ B₀.sweep.peers s x := fun y hy =>
      ⟨(hsub y hy.1).1, by
        change B₀.path y s = B₀.path x s
        rw [← (hsub y hy.1).2 s hs0, ← (hsub x hx).2 s hs0]
        exact hy.2⟩
    rw [hB.peers_eq_rectangle hs x] at hpeers_sub
    have htr {X₁ : Set ι} (heq : X₁ = B₀.revealed s)
        (A₁ : Set (X₁ → U)) (C₁ : Set (↥X₁ᶜ → U))
        (hA₁ : K ≤ A₁.ncard) (hC₁ : K ≤ C₁.ncard)
        (hsub₁ : rectangle X₁ A₁ C₁ ⊆ B₀.sweep.peers s x) :
        |signedCount D (rectangle X₁ A₁ C₁)| ≤ 2 * b * (rectangle X₁ A₁ C₁).ncard := by
      subst heq
      exact hpeer s hs0 x (hsub x hx).1 A₁ C₁ hA₁ hC₁ hsub₁
    exact htr (congrFun hRev s) _ _ hA hC hpeers_sub

/-- With no special gates, the chosen accepting path records the original trace. This
identification is shared by the realized-edge bound and the halfspace reduction on peers. -/
private theorem unitLedger_path_eq_trace {σ : Signature.{v}} {U : Type u} {n g : ℕ}
    (p : Program σ n g) (I : Interpretation σ U)
    (lay : Layout (Compiler.Vertex (liveCircuit p (fun _ => False))))
    (x : Fin n → U) (hx : x ∈ (((unitLedger p I).network ()).branchingProgram lay).accepted)
    (s : ℕ) (hs : s ≤ Nat.card (Compiler.Vertex (liveCircuit p (fun _ => False)))) :
    (((unitLedger p I).network ()).branchingProgram lay).path x s =
      ((unitLedger p I).network ()).frontierValues lay s (fun e => p.trace I x e.signal.val) := by
  set L := unitLedger p I
  obtain ⟨α, hα, hfv⟩ := (L.network ()).exists_satisfies_of_isAcceptingPath lay
    (((L.network ()).branchingProgram lay).isAcceptingPath_path hx)
  rw [hfv s (Nat.le_succ_of_le hs), Network.frontierValues_eq_iff]
  intro e _
  have h : α e = L.run () x e.signal.val := Compiler.eq_trace hα e
  rwa [unitLedger_run_eq_trace] at h

/-- At step `s < |V|` of a componentwise layout of `liveNetwork p (fun _ => False) U`, the number
of realized edges is bounded both by `|U| ^ (|frontier s| + 4)` (for fan-in `≤ 2`) and by
`|U| ^ |readIn W|`, where `W` is the component of the vertex processed at step `s`. -/
private theorem ncard_realizedEdge_le_min {σ : Signature.{v}} {U : Type u} [Finite U] [Nonempty U]
    {n g : ℕ} (p : Program σ n g) (I : Interpretation σ U)
    (hfan : (liveCircuit p (fun _ => False)).FanInAtMost 2)
    (lay : Layout (Compiler.Vertex (liveCircuit p (fun _ => False))))
    {s : ℕ} (hs : s < Nat.card (Compiler.Vertex (liveCircuit p (fun _ => False))))
    (hcomp : (liveNetwork p (fun _ => False) U).frontier lay s ∪
        (liveNetwork p (fun _ => False) U).frontier lay (s + 1) ⊆
      (liveNetwork p (fun _ => False) U).touching
        ((liveNetwork p (fun _ => False) U).component (lay.symm ⟨s, hs⟩))) :
    ((((unitLedger p I).network ()).branchingProgram lay).edgeOf s ''
        (((unitLedger p I).network ()).branchingProgram lay).accepted).ncard ≤
      min (Nat.card U ^ (((liveNetwork p (fun _ => False) U).frontier lay s).ncard + 4))
        (Nat.card U ^
          ((liveNetwork p (fun _ => False) U).readIn
            ((liveNetwork p (fun _ => False) U).component (lay.symm ⟨s, hs⟩))).ncard) := by
  set L := unitLedger p I
  set B₀ := (L.network ()).branchingProgram lay
  set W := (liveNetwork p (fun _ => False) U).component (lay.symm ⟨s, hs⟩)
  have hq : 1 ≤ Nat.card U := Nat.card_pos
  refine le_min ?_ ?_
  · -- Width bound: realized edges are a subset of `B₀.edges s`.
    have hsub : B₀.edgeOf s '' B₀.accepted ⊆ B₀.edges s := by
      rintro _ ⟨x, hx, rfl⟩
      exact B₀.edgeOf_mem_edges hx (Nat.lt_succ_of_lt hs)
    have hF := Compiler.ncard_frontier_union_add_ncard_readAt_le
      (I.withConstants (L.readout ())) (fun _ => univ) le_rfl hfan lay hs
    exact (ncard_le_ncard hsub (toFinite _)).trans
      (((L.network ()).ncard_edges_le lay hs).trans (Nat.pow_le_pow_right hq hF))
  · -- Component input bound: inside closed `W`, frontiers and `newly s` depend only on `readIn W`.
    have hW_closed : (liveNetwork p (fun _ => False) U).edgeCut W = ∅ :=
      (liveNetwork p (fun _ => False) U).edgeCut_component _
    have hnewly_sub : B₀.newly s ⊆ (liveNetwork p (fun _ => False) U).readIn W := by
      have h1 := (L.network ()).revealedBy_succ_diff_subset lay hs
      intro i hi
      have hi' : i ∈ (L.network ()).readAt (lay.symm ⟨s, hs⟩) := h1 hi
      exact ⟨lay.symm ⟨s, hs⟩, (liveNetwork p (fun _ => False) U).mem_component_self _, hi'⟩
    have hpath_eq := unitLedger_path_eq_trace p I lay
    calc (B₀.edgeOf s '' B₀.accepted).ncard
        ≤ (((liveNetwork p (fun _ => False) U).readIn W).domRestrict '' B₀.accepted).ncard := by
          refine ncard_image_le_ncard_image_of_factorsThrough (toFinite _) fun x hx y hy hxy => ?_
          have hxx' : EqOn x y ((liveNetwork p (fun _ => False) U).readIn W) :=
            domRestrict_eq_domRestrict_iff.mp hxy
          have hrun_eq {e : Compiler.Edge (liveCircuit p (fun _ => False))}
              (he : e ∈ (liveNetwork p (fun _ => False) U).touching W) :
              p.trace I x e.signal.val = p.trace I y e.signal.val := by
            have h := L.run_eq_of_eqOn_readIn () hW_closed hxx' he
            rwa [unitLedger_run_eq_trace, unitLedger_run_eq_trace] at h
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only [ReadOnceNBP.edgeOf]
            rw [hpath_eq x hx s hs.le, hpath_eq y hy s hs.le, Network.frontierValues_eq_iff]
            exact fun e he => hrun_eq (hcomp (Or.inl he))
          · exact domRestrict_eq_domRestrict_iff.mpr (hxx'.mono hnewly_sub)
          · dsimp only [ReadOnceNBP.edgeOf]
            rw [hpath_eq x hx (s + 1) hs, hpath_eq y hy (s + 1) hs, Network.frontierValues_eq_iff]
            exact fun e he => hrun_eq (hcomp (Or.inr he))
      _ ≤ Nat.card (((liveNetwork p (fun _ => False) U).readIn W) → U) := ncard_le_card _
      _ = Nat.card U ^ ((liveNetwork p (fun _ => False) U).readIn W).ncard := by
          rw [Nat.card_fun, Nat.card_coe_set_eq]

/-- The exponent of one step: with `f ≤ (A + η) ρ + η V + C` frontier wires, `ρ + n_W ≤ se + 1`
and `se ≤ (1 + 1/A - ε₀) n`, the convex combination `(f + 4 + A n_W) / (1 + A)` shows
`min (f + 4) n_W ≤ (1 - 3 μ) n + O(1)` for `4 (1 + A) μ = A ε₀`, once `η` absorbs `η V`. -/
private theorem step_exponent_le {A ε₀ η μ C : ℝ} (hA : 0 < A) (hε₀ : 0 ≤ ε₀) (hη : 0 < η)
    (hηB : η * (8 * (1 + 1 / A) + 3) = A * ε₀ / 8) (hμ : 4 * (1 + A) * μ = A * ε₀)
    {n se V f ρ nW : ℕ} (hsize : (se : ℝ) ≤ (1 + 1 / A - ε₀) * n) (hV : V ≤ 7 * se + 3 * n)
    (hf : (f : ℝ) ≤ (A + η) * ρ + η * V + C) (hρ : ρ + nW ≤ se + 1) :
    min ((f : ℝ) + 4) nW ≤ (1 - 3 * μ) * n + (|C| + A + η + 4) := by
  have hρ' : (ρ : ℝ) + nW ≤ se + 1 := by exact_mod_cast hρ
  have hV' : (V : ℝ) ≤ 7 * se + 3 * n := by exact_mod_cast hV
  have hAse : A * se ≤ (A + 1 - A * ε₀) * n := by
    have := mul_le_mul_of_nonneg_left hsize hA.le
    rwa [show A * ((1 + 1 / A - ε₀) * n) = (A + 1 - A * ε₀) * n by field_simp] at this
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 1 + A)
  linarith [min_le_left ((f : ℝ) + 4) nW,
    mul_le_mul_of_nonneg_left (min_le_right ((f : ℝ) + 4) nW) hA.le,
    mul_le_mul_of_nonneg_left (by linarith : (ρ : ℝ) ≤ se + 1 - nW) (by positivity : 0 ≤ A + η),
    mul_le_mul_of_nonneg_left hV' hη.le, mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) nW),
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hε₀ hn] : (se : ℝ) ≤ (1 + 1 / A) * n)
      hη.le, congrArg (· * (n : ℝ)) hηB, congrArg (· * (n : ℝ)) hμ,
    mul_nonneg (mul_nonneg hA.le hε₀) hn, le_abs_self C,
    mul_nonneg hA.le (by positivity : (0 : ℝ) ≤ |C| + A + η + 4)]

/-- Expose a linear budget for the logarithm of the side threshold. The uniformity in `t`
allows the number of tests to depend on the circuit at each input size. -/
private theorem eventually_agreement_thresholdTop_le_of_rate {A : ℝ} (hA : 0 < A)
    (hlayout : LayoutBound 3 A) {ε r : ℝ} (hε : 0 < ε)
    (hr : r < A * min ε 1 / (4 * (1 + A))) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (K : ℕ → ℕ)
      (S : ∀ n, Set (Fin n → U)),
      (∀ᶠ n in atTop, Real.logb (Nat.card U) (max (K n) 2 : ℕ) ≤ r * n) →
      ∀ᶠ n in atTop, ∀ (t : ℕ) (b : ℝ), HalfspaceCombBias t (S n) (K n) b →
        ∀ (σ : Signature.{v}) (I : Interpretation σ U) (g : ℕ)
          (p : Program σ n g) (T : ThresholdTop U n g t),
          p.FanInAtMost 2 → (p.innerGates.card : ℝ) ≤ (1 + 1 / A - ε) * n →
            agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b + Real.exp (-(γ * n)) := by
  set ε₀ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε one_pos
  set μ := A * ε₀ / (4 * (1 + A))
  have hμ : 0 < μ := by positivity
  have hμ4 : 4 * (1 + A) * μ = A * ε₀ := by simp only [μ]; field_simp
  have hμ_le : μ ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (min_le_right ε 1) hA.le]
  refine ⟨μ * Real.log 2, by positivity, fun U _ _ K S hK => ?_⟩
  set q := Nat.card U
  have hq1 : 1 < q := Finite.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq1
  set K' : ℕ → ℕ := fun n => max (K n) 2
  -- `η` keeps the layout's linear error `η (se + |V|) ≤ η B n = A ε₀ n / 8`, one eighth of the
  -- saving `A ε₀ n`.
  set B : ℝ := 8 * (1 + 1 / A) + 3
  set η : ℝ := A * ε₀ / 8 / B
  have hη : 0 < η := by positivity
  have hηB : η * B = A * ε₀ / 8 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C, hC⟩ := hlayout.exists_layout_componentwise hη
  set c := |C| + A + η + 4
  -- Spend at most `2 r n` on the side threshold, leaving `2 (μ - r) n` for overhead.
  have herr : (fun n : ℕ => (Real.log q)⁻¹ * Real.log (B * n + 1) + c)
      =o[atTop] fun n => (n : ℝ) :=
    ((isLittleO_log_affine (by positivity) le_rfl).const_mul_left _).add
      (isLittleO_const_id_atTop _).natCast_atTop
  have hbudget : 0 < 2 * (μ - r) := mul_pos two_pos (sub_pos.mpr hr)
  filter_upwards [hK, herr.bound hbudget] with n hKn herrn
  rw [Real.norm_natCast] at herrn
  have htotal : 2 * Real.logb q (K' n) + (Real.log q)⁻¹ * Real.log (B * n + 1) + c ≤
      2 * μ * n := by
    change Real.logb q (K' n) ≤ r * n at hKn
    linarith only [hKn, (le_norm_self _).trans herrn]
  intro t b hbiasn σ I g p T hfan hsize
  replace hsize : (p.innerGates.card : ℝ) ≤ (1 + 1 / A - ε₀) * n :=
    hsize.trans (by gcongr; exact min_le_left _ _)
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have hlogB : 0 ≤ (Real.log q)⁻¹ * Real.log (B * n + 1) :=
    mul_nonneg (inv_nonneg.2 hlogq.le)
      (Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ B * n)]))
  have hS : HalfspaceCombBias t (S n) (K' n) b := hbiasn.mono (le_max_left _ _)
  have hb : 0 ≤ b := hS.nonneg (by positivity) <| by
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
    exact le_pow_half_of_logb hq1 (by positivity) (by
      linarith [mul_le_mul_of_nonneg_right hμ_le hn, abs_nonneg C])
  set lc := liveCircuit p (fun _ => False)
  set L := unitLedger p I
  set Nnet := liveNetwork p (fun _ => False) U
  set V := Nat.card (Compiler.Vertex lc)
  have hfan_lc : lc.FanInAtMost 2 := fanInAtMost_liveCircuit hfan
  obtain ⟨lay, hlay⟩ := hC _ _ (Compiler.graph lc) Compiler.loopless
    (Compiler.maxDegreeLE le_rfl hfan_lc)
  set B₀ := (L.network ()).branchingProgram lay
  have hB₀_unamb : B₀.Unambiguous :=
    (L.network ()).unambiguous_branchingProgram lay fun _ _ _ => Compiler.satisfies_unique
  have hB₀_acc : B₀.accepted = univ := by
    rw [Network.accepted_branchingProgram, Compiler.accepted_network]
    ext x; simp
  -- Every `K' n × K' n` sub-rectangle of `B₀.sweep.peers s x` has bounded signed count.
  set D : Set (Fin n → U) := {x | x ∈ S n ↔ T.eval p I x = true}
  have hpeer : ∀ s ≤ B₀.length, ∀ x ∈ B₀.accepted,
      ∀ (Aset : Set (B₀.revealed s → U)) (Cset : Set (↥(B₀.revealed s)ᶜ → U)),
        K' n ≤ Aset.ncard → K' n ≤ Cset.ncard →
        rectangle (B₀.revealed s) Aset Cset ⊆ B₀.sweep.peers s x →
          |signedCount D (rectangle (B₀.revealed s) Aset Cset)| ≤
            2 * b * (rectangle (B₀.revealed s) Aset Cset).ncard := by
    intro s hs x hx Aset Cset hAset hCset hrect_sub
    by_cases hsV : s ≤ V
    · have hrev_eq : B₀.revealed s = Nnet.readIn (lay.initial s) := ite_eq_left hsV
      have hpath_eq (y : Fin n → U) :=
        unitLedger_path_eq_trace p I lay y
          (show y ∈ B₀.accepted from hB₀_acc.symm ▸ mem_univ y) s hsV
      obtain ⟨fcomb, hfcomb, hfeval⟩ := exists_isHalfspaceComb_on_cut T p I (lay.initial s)
        (B₀.path x s)
      -- Transport across `hrev_eq : B₀.revealed s = Nnet.readIn (lay.initial s)`.
      revert Aset Cset hAset hCset hrect_sub
      rw [hrev_eq]
      intro Aset Cset hAset hCset hrect_sub
      have hon : ∀ y ∈ rectangle (Nnet.readIn (lay.initial s)) Aset Cset,
          T.eval p I y = fcomb ((Nnet.readIn (lay.initial s)).domRestrict y)
            ((Nnet.readIn (lay.initial s))ᶜ.domRestrict y) := fun y hy =>
        hfeval y (by rw [← show B₀.path y s = B₀.path x s from (hrect_sub hy).2, hpath_eq y]; rfl)
      convert hS _ Aset Cset hAset hCset fcomb hfcomb using 2
      exact signedCount_congr fun y hy => by simp only [D, mem_ofPred_eq, hon y hy]
    · -- `s = V + 1`: `B₀.revealed s = univ`, so `(↥univᶜ → U)` has card `1 < 2 ≤ K' n`.
      have hrev_top : B₀.revealed s = univ := by
        rw [show s = V + 1 by change s ≤ V + 1 at hs; omega]
        exact B₀.revealed_length
      have hC1 : Cset.ncard ≤ 1 := (ncard_le_card Cset).trans_eq <| by
        rw [hrev_top, compl_univ, Nat.card_fun, Nat.card_coe_set_eq, ncard_empty, pow_zero]
      have : 2 ≤ K' n := le_max_right _ _
      omega
  have hpeel := abs_signedCount_le_of_root_peers hB₀_unamb rfl rfl (Nat.succ_pos _)
    (fun x hx => ⟨hx, fun _ _ => rfl⟩) D hb hpeer
  rw [hB₀_acc] at hpeel
  set se := p.innerGates.card
  have hV_le : V ≤ 7 * se + 3 * n := card_vertex_liveCircuit_le hfan
  -- Each step `s < V` realizes at most `q ^ min (|frontier s| + 4) |readIn W| ≤ q ^ X` edges.
  set X : ℝ := (1 - 3 * μ) * n + c
  have hstep (s : ℕ) (hs : s < V) : ((B₀.edgeOf s '' univ).ncard : ℝ) ≤ (q : ℝ) ^ X := by
    have hmin := ncard_realizedEdge_le_min p I hfan_lc lay hs
      (union_subset (hlay s hs s le_rfl (by omega)).1 (hlay s hs (s + 1) (by omega) le_rfl).1)
    rw [hB₀_acc, ← (pow_right_mono₀ hq1.le).map_min] at hmin
    have hexp := step_exponent_le hA hε₀.le hη hηB hμ4 hsize hV_le
      (hlay s hs s le_rfl (by omega)).2 (cycleRankOn_component_add_ncard_readIn_le I hfan _)
    calc ((B₀.edgeOf s '' univ).ncard : ℝ) ≤ ((q ^ min _ _ : ℕ) : ℝ) := Nat.cast_le.mpr hmin
      _ ≤ (q : ℝ) ^ X := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hexp)
  -- At the final step `s = V`, `Nnet.read = univ`, so `B₀.edges V` has size `≤ q ^ 0 = 1`.
  have hlast_le : (B₀.edgeOf V '' univ).ncard ≤ 1 := by
    rw [← hB₀_acc]
    refine (ncard_le_ncard (t := B₀.edges V) (image_subset_iff.mpr fun x hx =>
      B₀.edgeOf_mem_edges hx V.lt_succ_self) (toFinite _)).trans
      (((L.network ()).ncard_edges_last_le lay).trans_eq ?_)
    rw [show (L.network ()).read = univ from read_liveNetwork (U := U), compl_univ, ncard_empty,
      pow_zero]
  have hrealized : (realizedSize B₀ : ℝ) ≤ (V + 1) * (q : ℝ) ^ X := by
    rw [realizedSize, show B₀.length = V + 1 from rfl, hB₀_acc, Nat.cast_sum]
    refine (Finset.sum_le_card_nsmul _ _ ((q : ℝ) ^ X) fun s hs => ?_).trans_eq
      (by rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring)
    rcases (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)).lt_or_eq with hs | rfl
    · exact hstep s hs
    · exact (Nat.cast_le_one.mpr hlast_le).trans (Real.one_le_rpow (by linarith)
        (add_nonneg (mul_nonneg (by linarith) hn) (by positivity)))
  -- The residual `(K' - 1)² realizedSize ≤ K'² (V + 1) q ^ X` has `log_q ≤ (1 - μ) n`.
  have hres : (((K' n - 1) ^ 2 * realizedSize B₀ : ℕ) : ℝ) ≤
      Real.exp (-(μ * Real.log 2 * n)) * Nat.card (Fin n → U) := by
    have hlogV : Real.logb q (V + 1) ≤ (Real.log q)⁻¹ * Real.log (B * n + 1) := by
      rw [Real.logb, div_eq_inv_mul]
      gcongr
      simp only [B]
      cast_linarith only [hV_le, hsize, mul_nonneg hε₀.le hn,
        (by positivity : (0 : ℝ) ≤ (1 + 1 / A) * n)]
    have hR : (0 : ℝ) < (K' n : ℝ) ^ 2 * ((V + 1) * (q : ℝ) ^ X) := by positivity
    have h := div_pow_le_exp (n := n) hq2 hR hμ.le (by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity)
        (by positivity), Real.logb_pow, Real.logb_rpow (by positivity) (by linarith)]
      cast_linarith only [hlogV, htotal])
    rw [div_le_iff₀ (by positivity)] at h
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin, Nat.cast_pow,
      Nat.cast_mul]
    refine le_trans ?_ h
    gcongr
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le _ _) 2
  have hN_pos : (0 : ℝ) < Nat.card (Fin n → U) := by exact_mod_cast Nat.card_pos
  have hsc := signedCount_eq_two_mul D univ
  rw [univ_inter, ncard_univ] at hsc
  rw [ncard_univ] at hpeel
  rw [agreement, div_le_iff₀ hN_pos]
  change (D.ncard : ℝ) ≤ _
  linarith [le_abs_self (signedCount D univ), mul_pos (Real.exp_pos (-(μ * Real.log 2 * n))) hN_pos]

/-- **Average-case lower bound for `ThresholdTop` under `LayoutBound 3 A`.** Fix `A > 0` with
`LayoutBound 3 A`. For every `ε > 0` there is `γ > 0` such that for every finite nontrivial
alphabet `U`, every `t : ℕ → ℕ`, `K : ℕ → ℕ` with `log K_n = o(n)`, `b : ℕ → ℝ`, and `S_n ⊆ U^n`
eventually satisfying `HalfspaceCombBias (t n) (S n) (K n) (b n)`, for all large `n`, every
program `p : Program σ n g` of fan-in at most `2` with `(p.innerGates.card : ℝ) ≤ (1 + 1/A - ε) n`
and every `T : ThresholdTop U n g (t n)` (with arbitrary unbounded real weights!) has
`agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b n + exp (-γ n)`. -/
theorem eventually_agreement_thresholdTop_le_of_layoutBound {A : ℝ} (hA : 0 < A)
    (hlayout : LayoutBound 3 A) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (t K : ℕ → ℕ) (b : ℕ → ℝ)
      (S : ∀ n, Set (Fin n → U)),
      (∀ᶠ n in atTop, HalfspaceCombBias (t n) (S n) (K n) (b n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (g : ℕ)
        (p : Program σ n g) (T : ThresholdTop U n g (t n)),
        p.FanInAtMost 2 → (p.innerGates.card : ℝ) ≤ (1 + 1 / A - ε) * n →
          agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b n + Real.exp (-(γ * n)) := by
  let r := A * min ε 1 / (4 * (1 + A)) / 2
  have hr : 0 < r := by
    dsimp only [r]
    positivity
  obtain ⟨γ, hγ, H⟩ := eventually_agreement_thresholdTop_le_of_rate.{u, v} hA hlayout hε
    (r := r) (half_lt_self (by positivity))
  refine ⟨γ, hγ, fun U _ _ t K b S hbias hK => ?_⟩
  have hrate : ∀ᶠ n in atTop, Real.logb (Nat.card U) (max (K n) 2 : ℕ) ≤ r * n := by
    filter_upwards [(isLittleO_logb_max_two hK (Nat.card U)).bound hr] with n hn
    rw [Real.norm_natCast] at hn
    exact (le_norm_self _).trans hn
  filter_upwards [H U K S hrate, hbias] with n hn hb
  exact hn (t n) (b n) hb

end LivePeeling

/-! ### Quartic witnesses at the matched-pair coefficient -/

/-- The budget `0.05432 ε n` covers both `⌈0.0543 ε n⌉` median rounds and an extra
`⌈0.00001 ε n⌉` bits for short sides. -/
private theorem eventually_logb_comparison_threshold {K : ℕ → ℕ}
    (hK : (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      logb (Nat.card Bool) (max (2 ^ (⌈543 / 10000 * ε * n⌉₊ + ⌈ε / 100000 * n⌉₊) *
        max (K n) 2) 2 : ℕ) ≤ 5432 / 100000 * ε * n := by
  have haux : (fun n : ℕ => logb 2 (max (K n) 2 : ℕ) + 2) =o[atTop] (fun n => (n : ℝ)) :=
    (isLittleO_logb_max_two hK 2).add (isLittleO_const_id_atTop _).natCast_atTop
  filter_upwards [haux.bound (by positivity : 0 < ε / 100000)] with n hn
  rw [Real.norm_natCast] at hn
  replace hn := (le_norm_self _).trans hn
  have h2 (k : ℕ) : 2 ≤ 2 ^ k * max (K n) 2 :=
    (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [max_eq_left (h2 _), Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one one_lt_two, mul_one,
    Nat.cast_add]
  have hd := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 543 / 10000 * ε * n)).le
  have he := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε / 100000 * n)).le
  linarith only [hd, he, hn]

/-- **Quartic witnesses against linearly many real thresholds.** For each fixed
`0 < β < 1/2`, a single nonuniform family of degree-at-most-four polynomials over the binary
field has agreement at most `1/2 + (n+1)^(-β) + 3 exp (-γ n)` with every Boolean combination
of up to `ε n / 37` threshold units reading the wires of a fan-in-two program with at most
`(1277773 / 277773 - ε) n` inner gates. The family is independent of `ε` and of the number
of threshold units. -/
theorem exists_quartic_agreement_thresholdTop_le {β : ℝ} (hβ0 : 0 < β) (hβ_half : β < 1 / 2) :
    ∃ f : ∀ n, (Fin n → Bool) → ZMod 2,
      (∀ n, f n ∈ BitString.lowDegree (ZMod 2) (Fin n) 4) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ γ > 0, ∀ᶠ n in atTop, ∀ (t : ℕ), (t : ℝ) ≤ ε * n / 37 →
        ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
          (p : Program σ n g) (T : ThresholdTop Bool n g t),
          p.FanInAtMost 2 → (p.innerGates.card : ℝ) ≤ (1277773 / 277773 - ε) * n →
            agreement {x | f n x = 1} {x | T.eval p I x = true} ≤
              1 / 2 + ((n : ℝ) + 1) ^ (-β) + 3 * exp (-(γ * n)) := by
  have hβ2 : β < (((2 : ℕ) : ℝ) - 1) / 2 := by cast_linarith
  obtain ⟨f, K, hf_deg, hbias, hlogK⟩ :=
    exists_lowDegree_rectangleBias_family (p := 2) le_rfl hβ0 hβ2
  refine ⟨f, by simpa using hf_deg, fun {ε} hε hε' => ?_⟩
  let d (n : ℕ) := ⌈543 / 10000 * ε * n⌉₊
  let e (n : ℕ) := ⌈ε / 100000 * n⌉₊
  let K' (n : ℕ) := 2 ^ (d n + e n) * max (K n) 2
  have hr : 5432 / 100000 * ε < 2 * Gaussian.PairBound.pairBoundCoefficient * min ε 1 /
      (4 * (1 + 2 * Gaussian.PairBound.pairBoundCoefficient)) := by
    rw [min_eq_left hε']
    norm_num [Gaussian.PairBound.pairBoundCoefficient]
    linarith
  obtain ⟨δ, hδ, H⟩ := eventually_agreement_thresholdTop_le_of_rate.{0, v}
    (mul_pos two_pos Gaussian.PairBound.pairBoundCoefficient_pos) layoutBound_pairBound hε hr
  rw [Gaussian.PairBound.one_add_inv_two_mul_pairBoundCoefficient] at H
  let γ := min δ (min (ε / 2000000) (Real.log 2 * (ε / 100000)))
  have hγ : 0 < γ := by unfold γ; positivity
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [H Bool K' (fun n => {x | f n x = 1})
    (eventually_logb_comparison_threshold hlogK hε)] with n hn
  intro t ht σ I g p T hfan hsize
  have hK' : 0 < K' n := by unfold K'; positivity
  have hB := ((hbias n).mono (le_max_left (K n) 2)).halfspaceCombBias_of_tilt
    (by positivity) hK' t (d n) (show (0 : ℝ) ≤ 1 / 200 by norm_num)
  have h := hn t _ hB σ I g p T hfan hsize
  have hn₀ := Nat.cast_nonneg (α := ℝ) n
  have hδ' : exp (-(δ * n)) ≤ exp (-(γ * n)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn₀))
  have hd : 543 / 10000 * ε * n ≤ (d n : ℝ) := Nat.le_ceil _
  have htail : exp (2 * (1 / 200) * t - (1 / 200 - (1 / 200) ^ 2 / 2) * d n) ≤
      exp (-(γ * n)) := by
    rw [exp_le_exp]
    have hγ' : γ ≤ ε / 2000000 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hd, ht, mul_nonneg hε.le hn₀, mul_le_mul_of_nonneg_right hγ' hn₀]
  have hshort : (2 : ℝ) ^ d n * (max (K n) 2 : ℕ) / K' n ≤ exp (-(γ * n)) := by
    have he : ε / 100000 * n ≤ (e n : ℝ) := Nat.le_ceil _
    have hγ' : γ ≤ Real.log 2 * (ε / 100000) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      _ = exp (-(Real.log 2 * e n)) := by
        unfold K'
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add, exp_neg,
          Real.exp_mul_natCast, exp_log (by norm_num), mul_right_comm _ ((2 : ℝ) ^ e n) _,
          ← div_div, div_self (by positivity), one_div]
      _ ≤ exp (-(γ * n)) := by
        rw [exp_le_exp, neg_le_neg_iff]
        exact (mul_le_mul_of_nonneg_right hγ' hn₀).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity))
  linarith only [h, htail, hshort, hδ', exp_pos (-(γ * n))]

/-! ### Unconditional median-switched average-case bounds (`4.575972 n`) -/

/-- **Median-switched average-case bound for `ThresholdTop` (`4.575972 n`).** Below
`(L₃ - ε) n` inner gates, where `L₃ = 1 + 2π / (3 arccos (5 / 6)) ≈ 4.575972`, every fan-in-two
program topped with `t_n` arbitrary-real-weight linear threshold units agrees with any
`HalfspaceCombBias` target `S_n` on at most `1/2 + b_n + exp (-γ n)` of the inputs. -/
theorem eventually_agreement_thresholdTop_le_switched {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (t K : ℕ → ℕ) (b : ℕ → ℝ)
      (S : ∀ n, Set (Fin n → U)),
      (∀ᶠ n in atTop, HalfspaceCombBias (t n) (S n) (K n) (b n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (g : ℕ)
        (p : Program σ n g) (T : ThresholdTop U n g (t n)),
        p.FanInAtMost 2 →
        (p.innerGates.card : ℝ) ≤ (1 + 2 * π / (3 * arccos (5 / 6)) - ε) * n →
          agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b n + Real.exp (-(γ * n)) := by
  have h := eventually_agreement_thresholdTop_le_of_layoutBound.{u, v}
    (mul_pos two_pos Switched.switchedCoefficient_pos) layoutBound_switched hε
  rwa [Switched.one_add_inv_two_mul_switchedCoefficient] at h

/-- **Rational `(4.57597 - ε) n` average-case bound for `ThresholdTop`.** -/
theorem eventually_agreement_thresholdTop_le_457597 {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (U : Type u) [Finite U] [Nontrivial U] (t K : ℕ → ℕ) (b : ℕ → ℝ)
      (S : ∀ n, Set (Fin n → U)),
      (∀ᶠ n in atTop, HalfspaceCombBias (t n) (S n) (K n) (b n)) →
      (fun n => Real.log (K n)) =o[atTop] (fun n => (n : ℝ)) →
      ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ U) (g : ℕ)
        (p : Program σ n g) (T : ThresholdTop U n g (t n)),
        p.FanInAtMost 2 → (p.innerGates.card : ℝ) ≤ (457597 / 100000 - ε) * n →
          agreement (S n) {x | T.eval p I x = true} ≤ 1 / 2 + b n + Real.exp (-(γ * n)) := by
  obtain ⟨γ, hγ, H⟩ := eventually_agreement_thresholdTop_le_switched.{u, v} hε
  refine ⟨γ, hγ, fun U _ _ t K b S hbias hK => ?_⟩
  filter_upwards [H U t K b S hbias hK] with n hn
  intro σ I g p T hfan hsize
  exact hn σ I g p T hfan (hsize.trans (mul_le_mul_of_nonneg_right
    (by linarith [Switched.circuitCoefficient_ge_457597]) (Nat.cast_nonneg n)))

/-! ### Single-cut sign-rank bound and Forster's theorem -/

section SignRankForster

/-- Every `1`-halfspace combination `f : α → β → Bool` admits a rank-`2` real factorization
`U_mat * V_mat` that strictly sign-represents `f` (using integer strict order-ranks shifted by
`1 / 2`, with no topological perturbation). -/
private theorem exists_mul_signRepresents_of_isHalfspaceComb_one {α β : Type*}
    [Finite α] [Finite β] {f : α → β → Bool} (hf : IsHalfspaceComb 1 f) :
    ∃ (U_mat : Matrix α (Fin 2) ℝ) (V_mat : Matrix (Fin 2) β ℝ),
      Communication.SignRepresents (U_mat * V_mat) f := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  obtain ⟨G, φ, ψ, h⟩ := hf
  set rk := strictRank (Sum.elim (φ 0) (-ψ 0))
  -- `(Ucd c d * V₀) a b = c (rk a - rk b + 1/2) + d`; `(c, d)` is read off the truth table of `G`.
  let Ucd (c d : ℝ) : Matrix α (Fin 2) ℝ :=
    fun a i => if i = 0 then c * ((rk (.inl a) : ℝ) + 1 / 2) + d else c
  let V₀ : Matrix (Fin 2) β ℝ := fun i b => if i = 0 then 1 else -(rk (.inr b) : ℝ)
  have hmul (c d : ℝ) (a : α) (b : β) :
      (Ucd c d * V₀) a b = c * ((rk (.inl a) : ℝ) - rk (.inr b) + 1 / 2) + d := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Ucd, V₀, ↓reduceIte, one_ne_zero]
    ring
  have hfab (a : α) (b : β) : f a b = G fun _ => decide (rk (.inl a) < rk (.inr b)) := by
    rw [h a b]
    congr 1 with r
    rw [Fin.eq_zero r]
    exact decide_eq_decide.mpr ((strictRank_lt_iff _ _ _).trans lt_neg_iff_add_neg).symm
  -- Integer ranks put `rk a - rk b + 1/2` at distance `≥ 1/2` from `0`.
  have hrk (a : α) (b : β) :
      rk (.inl a) < rk (.inr b) ∧ ((rk (.inl a) : ℕ) : ℝ) + 1 ≤ (rk (.inr b) : ℕ) ∨
        ¬rk (.inl a) < rk (.inr b) ∧ ((rk (.inr b) : ℕ) : ℝ) ≤ (rk (.inl a) : ℕ) := by
    rcases lt_or_ge (rk (.inl a)) (rk (.inr b)) with h' | h'
    · exact .inl ⟨h', by exact_mod_cast (h' : (rk (.inl a) : ℕ) + 1 ≤ rk (.inr b))⟩
    · exact .inr ⟨not_lt.mpr h', by exact_mod_cast h'⟩
  -- `G` is `const false`, `id`, `not` or `const true`.
  cases hb0 : G (fun _ => false) <;> cases hb1 : G (fun _ => true) <;>
    [refine ⟨Ucd 0 1, V₀, ?_⟩; refine ⟨Ucd 1 0, V₀, ?_⟩; refine ⟨Ucd (-1) 0, V₀, ?_⟩;
      refine ⟨Ucd 0 (-1), V₀, ?_⟩] <;>
  refine Communication.SignRepresents.iff_lt.mpr fun a b => ?_ <;>
  rw [hfab, hmul] <;>
  rcases hrk a b with ⟨hlt, hX⟩ | ⟨hlt, hX⟩ <;>
  simp only [hlt, decide_true, decide_false, hb0, hb1, Bool.false_eq_true, ↓reduceIte] <;>
  linarith

/-- **Sign-rank of a two-party halfspace (`t = 1`).** Every `1`-halfspace combination over finite
domains has sign-rank at most `2`. -/
theorem signRank_le_two_of_isHalfspaceComb_one {α β : Type*} [Finite α] [Finite β]
    {f : α → β → Bool} (hf : IsHalfspaceComb 1 f) :
    Communication.signRank f ≤ 2 := by
  obtain ⟨U_mat, V_mat, hrep⟩ := exists_mul_signRepresents_of_isHalfspaceComb_one hf
  simpa only [Fintype.card_fin] using Communication.signRank_le_card_of_mul hrep

open Classical in
/-- **Single-cut sign-rank bound for `ThresholdTop` (`t = 1`).** Across any vertex cut `P` of
`liveNetwork p (fun _ => False) U`, letting `X = readIn P`, the single-perceptron top
`T : ThresholdTop U n g 1` has communication sign-rank at most `2 * |U| ^ |edgeCut P|` across
`(X, Xᶜ)`. -/
theorem signRank_thresholdTop_le {σ : Signature.{v}} {U : Type u} [Fintype U]
    {n g : ℕ} (T : ThresholdTop U n g 1) (p : Program σ n g) (I : Interpretation σ U)
    (P : Set (Compiler.Vertex (liveCircuit p (fun _ => False)))) :
    Communication.signRank
      (fun (a : (liveNetwork p (fun _ => False) U).readIn P → U)
          (b : ↥((liveNetwork p (fun _ => False) U).readIn P)ᶜ → U) =>
        T.eval p I
          ((Equiv.piEquivPiSubtypeProd
            (· ∈ (liveNetwork p (fun _ => False) U).readIn P) fun _ => U).symm (a, b))) ≤
      2 * Fintype.card U ^ ((liveNetwork p (fun _ => False) U).edgeCut P).ncard := by
  set Nnet := liveNetwork p (fun _ => False) U
  set X := Nnet.readIn P
  set Ecut := Nnet.edgeCut P
  cases nonempty_fintype Ecut
  let glue := (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U).symm
  have hglue_X (a : X → U) (b : ↥Xᶜ → U) : X.domRestrict (glue (a, b)) = a :=
    congrArg Prod.fst ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U).apply_symm_apply (a, b))
  have hglue_Xc (a : X → U) (b : ↥Xᶜ → U) : Xᶜ.domRestrict (glue (a, b)) = b :=
    congrArg Prod.snd ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U).apply_symm_apply (a, b))
  let cutVal (z : Fin n → U) : Ecut → U := fun e => p.trace I z e.val.signal.val
  let Aset (τ : Ecut → U) : Set (X → U) :=
    {a | ∃ x : Fin n → U, X.domRestrict x = a ∧ cutVal x = τ}
  let Bset (τ : Ecut → U) : Set (↥Xᶜ → U) :=
    {b | ∃ y : Fin n → U, Xᶜ.domRestrict y = b ∧ cutVal y = τ}
  -- Rectangle characterization: `(a ∈ Aset τ ∧ b ∈ Bset τ) ↔ cutVal (glue (a, b)) = τ`.
  have hrect_iff (τ : Ecut → U) (a : X → U) (b : ↥Xᶜ → U) :
      (a ∈ Aset τ ∧ b ∈ Bset τ) ↔ cutVal (glue (a, b)) = τ := by
    constructor
    · rintro ⟨⟨x, hxa, hxτ⟩, ⟨y, hyb, hyτ⟩⟩
      have hcut_xy : EqOn (fun e => p.trace I x e.signal.val)
          (fun e => p.trace I y e.signal.val) Ecut :=
        fun e he => (congrFun hxτ ⟨e, he⟩).trans (congrFun hyτ ⟨e, he⟩).symm
      have hzx : EqOn (glue (a, b)) x X :=
        domRestrict_eq_domRestrict_iff.mp ((hglue_X a b).trans hxa.symm)
      have hzy : EqOn (glue (a, b)) y Xᶜ :=
        domRestrict_eq_domRestrict_iff.mp ((hglue_Xc a b).trans hyb.symm)
      have hsp := (unitLedger p I).trace_of_splice (x := x) (y := y) rfl rfl hcut_xy hzx hzy
      ext e
      by_cases hw : e.val.signal.val ∈ wiresIn P
      · exact ((hsp e.val.signal.val).1 hw).trans (congrFun hxτ e)
      · exact ((hsp e.val.signal.val).2 hw).trans (congrFun hyτ e)
    · intro hτ
      exact ⟨⟨glue (a, b), hglue_X a b, hτ⟩, ⟨glue (a, b), hglue_Xc a b, hτ⟩⟩
  -- For each `τ : Ecut → U`, pick a rank-2 sign-representation on the slice of `τ`.
  let τOpt (τ : Ecut → U) : Compiler.Edge (liveCircuit p (fun _ => False)) → Option U :=
    fun e => if he : e ∈ Ecut then some (τ ⟨e, he⟩) else none
  choose f_slice hf_comb hf_eval using fun τ : Ecut → U =>
    exists_isHalfspaceComb_on_cut T p I P (τOpt τ)
  choose U_slice V_slice hrep_slice using fun τ : Ecut → U =>
    exists_mul_signRepresents_of_isHalfspaceComb_one (hf_comb τ)
  let U_big : Matrix (X → U) ((Ecut → U) × Fin 2) ℝ :=
    fun a p_idx => if a ∈ Aset p_idx.1 then U_slice p_idx.1 a p_idx.2 else 0
  let V_big : Matrix ((Ecut → U) × Fin 2) (↥Xᶜ → U) ℝ :=
    fun p_idx b => if b ∈ Bset p_idx.1 then V_slice p_idx.1 p_idx.2 b else 0
  have hrep : Communication.SignRepresents (U_big * V_big)
      (fun a b => T.eval p I (glue (a, b))) := by
    refine Communication.SignRepresents.iff_lt.mpr fun a b => ?_
    set τ₀ := cutVal (glue (a, b))
    have hmul : (U_big * V_big) a b = (U_slice τ₀ * V_slice τ₀) a b := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single τ₀ (fun τ _ hτ => ?_)
        (fun h => absurd (Finset.mem_univ τ₀) h)]
      · obtain ⟨ha, hb⟩ := (hrect_iff τ₀ a b).mpr rfl
        simp only [U_big, V_big, ha, hb, ↓reduceIte, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases ha : a ∈ Aset τ
      · have hb : b ∉ Bset τ := fun hb => hτ ((hrect_iff τ a b).mp ⟨ha, hb⟩).symm
        simp only [U_big, V_big, hb, ↓reduceIte, mul_zero]
      · simp only [U_big, V_big, ha, ↓reduceIte, zero_mul]
    have heval_eq : T.eval p I (glue (a, b)) = f_slice τ₀ a b := by
      have h1 := hf_eval τ₀ (glue (a, b)) (funext fun e => by
        by_cases he : e ∈ Ecut
        · simp only [τOpt, Ecut, Nnet, he, ↓reduceDIte, ↓reduceIte, τ₀, cutVal]
        · simp only [τOpt, Ecut, Nnet, he, ↓reduceDIte, ↓reduceIte])
      rwa [hglue_X, hglue_Xc] at h1
    rw [hmul, heval_eq]
    exact Communication.SignRepresents.iff_lt.mp (hrep_slice τ₀) a b
  have hcard_idx : Fintype.card ((Ecut → U) × Fin 2) = 2 * Fintype.card U ^ Ecut.ncard := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm,
      ← Nat.card_eq_fintype_card (α := Ecut), Nat.card_coe_set_eq]
  exact (Communication.signRank_le_card_of_mul hrep).trans_eq hcard_idx

/-- Complementing a vertex set in `liveNetwork p (fun _ => False) U` complements `readIn`. -/
private theorem readIn_compl_liveNetwork {σ : Signature.{v}} {U : Type u} {n g : ℕ}
    (p : Program σ n g) (P : Set (Compiler.Vertex (liveCircuit p (fun _ => False)))) :
    (liveNetwork p (fun _ => False) U).readIn Pᶜ =
      ((liveNetwork p (fun _ => False) U).readIn P)ᶜ := by
  set lc := liveCircuit p (fun _ => False)
  ext i
  have hreach : Compiler.Reach lc (.input i) := reach_input i
  have hsite := Compiler.site_of_reach hreach
  constructor
  · rintro ⟨v, hvP, hvi⟩ ⟨w, hwP, hwi⟩
    have hv : v = .signal ⟨.input i, hreach⟩ := Option.some_injective _ (hvi.symm.trans hsite)
    have hw : w = .signal ⟨.input i, hreach⟩ := Option.some_injective _ (hwi.symm.trans hsite)
    exact hvP (hv ▸ hw ▸ hwP)
  · intro hi
    refine ⟨.signal ⟨.input i, hreach⟩, fun hP => hi ⟨_, hP, hsite⟩, hsite⟩

open Classical in
private theorem cutRank_hardMatrix_le_of_thresholdTop_eval {σ : Signature.{v}} {n g : ℕ}
    {T : ThresholdTop Bool n g 1} {p : Program σ n g} {I : Interpretation σ Bool}
    (hTeval : ∀ x, T.eval p I x = hardForm n x)
    (P : Set (Compiler.Vertex (liveCircuit p (fun _ => False)))) :
    (hardMatrix n + (hardMatrix n)ᵀ).cutRank ((liveNetwork p (fun _ => False) Bool).readIn P) ≤
      2 * ((liveNetwork p (fun _ => False) Bool).edgeCut P).ncard + 2 := by
  have hsr_up := signRank_thresholdTop_le T p I P
  rw [Fintype.card_bool] at hsr_up
  have heval_eq :
      (fun (a : (liveNetwork p (fun _ => False) Bool).readIn P → Bool)
          (b : ↥((liveNetwork p (fun _ => False) Bool).readIn P)ᶜ → Bool) =>
        T.eval p I
          ((Equiv.piEquivPiSubtypeProd
            (· ∈ (liveNetwork p (fun _ => False) Bool).readIn P) fun _ => Bool).symm (a, b))) =
      (fun (a : (liveNetwork p (fun _ => False) Bool).readIn P → Bool)
          (b : ↥((liveNetwork p (fun _ => False) Bool).readIn P)ᶜ → Bool) =>
        BitString.quadForm (hardMatrix n)
          ((Equiv.piEquivPiSubtypeProd
            (· ∈ (liveNetwork p (fun _ => False) Bool).readIn P) fun _ => Bool).symm (a, b))) :=
    funext fun _ => funext fun _ => hTeval _
  have hsr_lo := Communication.two_pow_cutRank_le_signRank_quadForm_sq (hardMatrix n)
    ((liveNetwork p (fun _ => False) Bool).readIn P)
  rw [← heval_eq] at hsr_lo
  have hsq_up : (2 * 2 ^ ((liveNetwork p (fun _ => False) Bool).edgeCut P).ncard) ^ 2 =
      2 ^ (2 * ((liveNetwork p (fun _ => False) Bool).edgeCut P).ncard + 2) := by
    rw [mul_pow, ← pow_mul, show (2 : ℕ) ^ 2 = 2 ^ 2 from rfl, ← pow_add, add_comm, mul_comm _ 2]
  have hpow := hsr_lo.trans ((Nat.pow_le_pow_left hsr_up 2).trans_eq hsq_up)
  by_contra! hgt
  have := Nat.pow_lt_pow_right one_lt_two hgt
  omega

/-- **Single-cut `hardForm` lower bound for `ThresholdTop` (`t = 1`) under `LayoutBound 3 A`.**
Every fan-in-two program `p` topped with a single arbitrary-real-weight linear threshold unit `T`
(including direct input skip-wires) computing the nonconstructively chosen bilinear form
`hardForm n` (selected via `Classical.choose`) needs more than `(1 + 1 / (4 A) - ε) n` inner
gates. -/
theorem eventually_lt_innerSize_thresholdTop_hardForm_of_layoutBound {A : ℝ} (hA : 0 < A)
    (hlayout : LayoutBound 3 A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
      (p : Program σ n g) (T : ThresholdTop Bool n g 1),
      p.FanInAtMost 2 → (∀ x, T.eval p I x = hardForm n x) →
        (1 + 1 / (4 * A) - ε) * n < p.innerGates.card := by
  -- `η` keeps the layout's linear error `η (se - n + |V|) ≤ η B n = A ε n / 4` (one eighth of
  -- the saving `2 A ε n`), so the doubled bound's `2 η B n` uses one quarter of that saving.
  set B : ℝ := 8 * (1 + 1 / (4 * A)) + 2
  set η : ℝ := A * ε / 4 / B
  have hη : 0 < η := by positivity
  have hηB : η * B = A * ε / 4 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C, hC⟩ := hlayout.exists_layout_componentwise hη
  set defic : ℕ → ℕ := fun n => 2 * (2 * Nat.sqrt (n / 2) + 1) + 1
  have hdefic_o : (fun n : ℕ => ((defic n : ℕ) : ℝ)) =o[atTop] fun n => (n : ℝ) :=
    isLittleO_hardDeficiency
  have herr_o : (fun n : ℕ => (1 + 2 * (A + η)) * (defic n : ℝ) +
      (2 * |C| + 6 * (A + η) + 4)) =o[atTop] fun n => (n : ℝ) :=
    (hdefic_o.const_mul_left _).add (isLittleO_const_id_atTop _).natCast_atTop
  have hsmall_defic : ∀ᶠ n : ℕ in atTop, 4 * (defic n + 2) + 4 ≤ n := by
    filter_upwards [hdefic_o.bound (by norm_num : (0 : ℝ) < 1 / 8), eventually_ge_atTop 24]
      with n hn hn24
    rw [Real.norm_natCast, Real.norm_natCast] at hn
    exact_mod_cast (by cast_linarith only [hn, hn24] : (4 * (defic n + 2) + 4 : ℝ) ≤ n)
  filter_upwards [herr_o.bound (show (0 : ℝ) < A * ε by positivity), hsmall_defic] with n herrn hdn
  rw [Real.norm_natCast] at herrn
  replace herrn := (le_norm_self _).trans herrn
  intro σ I g p T hfan hTeval
  by_contra! hsize
  set lc := liveCircuit p (fun _ => False)
  set Nnet := liveNetwork p (fun _ => False) Bool
  set V := Nat.card (Compiler.Vertex lc)
  set se := p.innerGates.card
  have hfan_lc : lc.FanInAtMost 2 := fanInAtMost_liveCircuit hfan
  obtain ⟨lay, hlay⟩ := hC _ _ (Compiler.graph lc) Compiler.loopless
    (Compiler.maxDegreeLE le_rfl hfan_lc)
  -- For any vertex set `Qset` with `edgeCut Qset = ∅`, either `|readIn Qset| ≤ defic n + 2` or
  -- `|readIn Qset| ≥ n - (defic n + 2)`.
  have hclosed_dichotomy (Qset : Set (Compiler.Vertex lc)) (hQ : Nnet.edgeCut Qset = ∅) :
      (Nnet.readIn Qset).ncard ≤ defic n + 2 ∨
        n - (defic n + 2) ≤ (Nnet.readIn Qset).ncard := by
    have hcut_le (Pset : Set (Compiler.Vertex lc)) (hP : Nnet.edgeCut Pset = ∅)
        (hP_half : (Nnet.readIn Pset).ncard ≤ n / 2) :
        (Nnet.readIn Pset).ncard ≤ defic n + 2 := by
      have hcr_le := cutRank_hardMatrix_le_of_thresholdTop_eval hTeval Pset
      rw [hP, ncard_empty, mul_zero, zero_add] at hcr_le
      have hbis := ncard_le_cutRank_add_of_bisection (e := (defic n : ℝ))
        (fun U hU => by exact_mod_cast half_le_cutRank_hardMatrix n hU) hP_half
      have hXP_r : (((Nnet.readIn Pset).ncard : ℕ) : ℝ) ≤ (defic n + 2 : ℕ) := by
        cast_linarith only [hbis, hcr_le]
      exact_mod_cast hXP_r
    by_cases hhalf : (Nnet.readIn Qset).ncard ≤ n / 2
    · exact Or.inl (hcut_le Qset hQ hhalf)
    · refine Or.inr ?_
      have hQc_cut : Nnet.edgeCut Qsetᶜ = ∅ :=
        (Compiler.graph lc).edgeCut_eq_empty_iff.mpr fun e =>
          not_iff_not.mpr ((Compiler.graph lc).edgeCut_eq_empty_iff.mp hQ e)
      have hQc_eq : Nnet.readIn Qsetᶜ = (Nnet.readIn Qset)ᶜ := readIn_compl_liveNetwork p Qset
      have hsum_n : (Nnet.readIn Qset).ncard + (Nnet.readIn Qsetᶜ).ncard = n := by
        rw [hQc_eq, ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hQc_le := hcut_le Qsetᶜ hQc_cut (by omega)
      omega
  -- Pick the layer `s` where `readIn (lay.initial s)` has size `⌊n / 2⌋`.
  have hread_all : n / 2 ≤ Nnet.read.ncard := by
    rw [read_liveNetwork, ncard_univ, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
    exact Nat.div_le_self n 2
  obtain ⟨s, hsV, hXs⟩ := Nnet.exists_ncard_readIn_initial_eq lay
    (Compiler.ncard_readAt_le (I.withConstants ((unitLedger p I).readout ())) (fun _ => univ))
    hread_all
  have hs_lt : s < V := by
    rcases eq_or_lt_of_le hsV with rfl | hlt
    · rw [lay.initial_of_card_le le_rfl] at hXs
      have hread_n : (Nnet.readIn univ).ncard = n := by
        have hread : Nnet.readIn univ = univ := read_liveNetwork (U := Bool)
        rw [hread, ncard_univ, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
      omega
    · exact hlt
  -- At step `s < V`, let `W` be the component of `lay.symm ⟨s, hs_lt⟩`.
  set W := Nnet.component (lay.symm ⟨s, hs_lt⟩)
  have hW_cut : Nnet.edgeCut W = ∅ := Nnet.edgeCut_component _
  have hfront_W : Nnet.frontier lay s ⊆ Nnet.touching W := (hlay s hs_lt s le_rfl (by omega)).1
  have hfront_le : ((Nnet.frontier lay s).ncard : ℝ) ≤
      (A + η) * (Compiler.graph lc).cycleRankOn W + η * V + C :=
    (hlay s hs_lt s le_rfl (by omega)).2
  -- Show `n - (defic n + 2) ≤ (Nnet.readIn W).ncard`: otherwise `lay.initial s \ W` is closed of
  -- forbidden intermediate size!
  have hW_large : n - (defic n + 2) ≤ (Nnet.readIn W).ncard := by
    rcases hclosed_dichotomy W hW_cut with hW_small | hW_big
    · exfalso
      set Bset := lay.initial s \ W
      have hB_cut : Nnet.edgeCut Bset = ∅ := Multigraph.edgeCut_sdiff_eq_empty hW_cut hfront_W
      have hB_sub : Nnet.readIn Bset ⊆ Nnet.readIn (lay.initial s) :=
        fun _ ⟨v, hv, hi⟩ => ⟨v, hv.1, hi⟩
      have hinit_sub : Nnet.readIn (lay.initial s) ⊆ Nnet.readIn Bset ∪ Nnet.readIn W := by
        rintro i ⟨v, hv, hi⟩
        by_cases hvW : v ∈ W
        · exact Or.inr ⟨v, hvW, hi⟩
        · exact Or.inl ⟨v, ⟨hv, hvW⟩, hi⟩
      have hB_le : (Nnet.readIn Bset).ncard ≤ n / 2 :=
        (ncard_le_ncard hB_sub (toFinite _)).trans_eq hXs
      have hB_ge : n / 2 ≤ (Nnet.readIn Bset).ncard + (Nnet.readIn W).ncard :=
        hXs ▸ (ncard_le_ncard hinit_sub (toFinite _)).trans (ncard_union_le _ _)
      rcases hclosed_dichotomy Bset hB_cut with hB_s | hB_l <;> omega
    · exact hW_big
  -- Combine `hW_large`, `cycleRankOn_add_ncard_readIn_le`, and
  -- `cutRank_hardMatrix_le_of_thresholdTop_eval` at layer `s`.
  have hcr_le : (hardMatrix n + (hardMatrix n)ᵀ).cutRank (Nnet.readIn (lay.initial s)) ≤
      2 * (Nnet.frontier lay s).ncard + 2 :=
    cutRank_hardMatrix_le_of_thresholdTop_eval hTeval (lay.initial s)
  have hbis_s : n / 2 ≤ (hardMatrix n + (hardMatrix n)ᵀ).cutRank (Nnet.readIn (lay.initial s)) +
      defic n := half_le_cutRank_hardMatrix n hXs
  have hhalf_le : n / 2 ≤ 2 * (Nnet.frontier lay s).ncard + 2 + defic n := by omega
  have hρW : ((Compiler.graph lc).cycleRankOn W : ℝ) ≤ se - n + (defic n : ℝ) + 3 := by
    have h : (Compiler.graph lc).cycleRankOn W + (Nnet.readIn W).ncard ≤ se + 1 :=
      cycleRankOn_component_add_ncard_readIn_le I hfan _
    have h_nat : (Compiler.graph lc).cycleRankOn W + n ≤ se + 1 + (defic n + 2) := by omega
    cast_linarith only [h_nat]
  have hV : (V : ℝ) ≤ 7 * se + 3 * n := by exact_mod_cast card_vertex_liveCircuit_le hfan
  have hAse : 2 * A * se ≤ (2 * A + 1 / 2 - 2 * A * ε) * n := by
    have := mul_le_mul_of_nonneg_left hsize (by positivity : (0 : ℝ) ≤ 2 * A)
    rwa [show 2 * A * ((1 + 1 / (4 * A) - ε) * n) = (2 * A + 1 / 2 - 2 * A * ε) * n by
      field_simp; ring] at this
  have hn := Nat.cast_nonneg (α := ℝ) n
  -- `⌊n / 2⌋ ≤ 2 |frontier s| + 2 + defic n` contradicts the layout bound at layer `s`.
  linarith [(by exact_mod_cast hhalf_le :
      ((n / 2 : ℕ) : ℝ) ≤ 2 * ((Nnet.frontier lay s).ncard : ℝ) + 2 + defic n),
    (by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1) : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1),
    mul_le_mul_of_nonneg_left hρW (by positivity : (0 : ℝ) ≤ A + η),
    mul_le_mul_of_nonneg_left hV hη.le, mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg hε.le hn] : (se : ℝ) ≤ (1 + 1 / (4 * A)) * n) hη.le,
    congrArg (· * (n : ℝ)) hηB, mul_nonneg (mul_nonneg hA.le hε.le) hn, le_abs_self C]

/-- **Median-switched `hardForm` lower bound for `ThresholdTop` (`1.893993 n`).** Every fan-in-two
program `p` topped with a single arbitrary-real-weight linear threshold unit `T` (including direct
input skip-wires) computing the nonconstructively chosen bilinear form `hardForm n` needs more than
`(1 + π / (6 * arccos (5 / 6)) - ε) * n` inner gates. -/
theorem eventually_lt_innerSize_thresholdTop_hardForm {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
      (p : Program σ n g) (T : ThresholdTop Bool n g 1),
      p.FanInAtMost 2 → (∀ x, T.eval p I x = hardForm n x) →
        (1 + π / (6 * arccos (5 / 6)) - ε) * n < p.innerGates.card := by
  have h := eventually_lt_innerSize_thresholdTop_hardForm_of_layoutBound.{v}
    (mul_pos two_pos Switched.switchedCoefficient_pos) layoutBound_switched hε
  have hcoef : 1 + 1 / (4 * (2 * Switched.switchedCoefficient)) =
      1 + π / (6 * arccos (5 / 6)) := by
    have h1 := Switched.one_add_inv_two_mul_switchedCoefficient
    have h2 : 1 / (2 * Switched.switchedCoefficient) = 2 * π / (3 * arccos (5 / 6)) := by linarith
    have h3 : 1 / (4 * (2 * Switched.switchedCoefficient)) =
        1 / (2 * Switched.switchedCoefficient) / 4 := by field_simp
    rw [h3, h2]
    ring
  rwa [hcoef] at h

/-- **Rational `(1.89399 - ε) n` lower bound for `ThresholdTop` (`t = 1`) on `hardForm n`.** -/
theorem eventually_lt_innerSize_thresholdTop_hardForm_189399 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
      (p : Program σ n g) (T : ThresholdTop Bool n g 1),
      p.FanInAtMost 2 → (∀ x, T.eval p I x = hardForm n x) →
        (189399 / 100000 - ε) * n < p.innerGates.card := by
  filter_upwards [eventually_lt_innerSize_thresholdTop_hardForm.{v} hε] with n hn
  intro σ I g p T hfan hTeval
  refine lt_of_le_of_lt ?_ (hn σ I g p T hfan hTeval)
  have hge : (189399 / 100000 : ℝ) ≤ 1 + π / (6 * arccos (5 / 6)) := by
    have h45 := Switched.circuitCoefficient_ge_457597
    have hdiv : π / (6 * arccos (5 / 6)) = (2 * π / (3 * arccos (5 / 6))) / 4 := by ring
    linarith
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

end SignRankForster

end Cslib.Circuits.Frontier
