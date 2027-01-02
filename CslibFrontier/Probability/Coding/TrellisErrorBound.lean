/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Foundations.Data.Code.FundamentalCycle
public import CslibFrontier.Probability.Coding.Bhattacharyya

/-!
# Error probability of maximum-likelihood decoding of a convolutional code

A linear state machine generates a path from a stream of tags, and the labels of the path are sent
over a memoryless channel. The decoder returns a likeliest path. This file bounds the probability
that the decoded path is off the sent one at a given time. The bound does not grow with the length
of the transmission.

If the decoded path is off at time `i`, its difference from the sent path contains a fundamental
cycle around `i`: a path from the zero state to itself that starts with a nonzero tag and has no
zero state strictly in between.
A likeliest path is at least as likely with this detour as without it, so the detour alone already
makes the sent path no less likely. The Bhattacharyya bound limits the probability of that for each
detour, and a cycle of length `h` has at most `h` places around `i`.

The source sends a cycle at the zero state over the `q`-ary symmetric channel and first reduces to
the zero word by symmetry of the channel. Here the channel is any memoryless channel with finitely
many outputs, `γ` bounds the Bhattacharyya coefficients of distinct inputs, and the sent path is
arbitrary: it may start in any state, and the decoder knows its first and last state. The labels lie
in any finite ring, and the machine need not be lossless.

## Main definitions

* `Cslib.Code.LinearStateMachine.cycleSum`: the coefficients of the length–weight enumerator in the
  length, with a number substituted for the weight variable.

## Main results

* `Cslib.Code.LinearStateMachine.off_path_le`: the probability of being off the sent path at a given
  time is at most the sum of the length–weight enumerator over the fundamental cycles, each weighted
  by its length. The sum may be infinite. If the enumerator converges, the source writes it as the
  derivative in the length at `(1, γ)`.
* `Cslib.Code.LinearStateMachine.off_tag_le`: the same for a wrong tag, with each cycle weighted by
  its number of nonzero tags.
* `Cslib.Code.LinearStateMachine.tsum_cycleSum_le`: an upper bound on that sum from two
  functions on the states, with one inequality for each at every nonzero state. The source
  inverts a matrix instead.

`CslibFrontier.Probability.Coding.TrellisErrorBoundSevenFive` applies both to a four-state code.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§14.7.1–14.7.2, pp. 486–494,
  and Problem 14.30, p. 515][Roth2006]
-/

public section

namespace Cslib.Code.LinearStateMachine

open Matrix Finset Cslib.Probability MeasureTheory
open scoped ENNReal

variable {F : Type*} {k n m : ℕ} (G : LinearStateMachine F k n m)

open scoped Classical in
/-- The fundamental cycles of length `h`, each counted with weight `γ` to the power of its Hamming
weight: the coefficient of `x ^ h` in the length–weight enumerator `W(x, γ)` of [Roth2006],
§14.7.1. -/
@[expose] noncomputable def cycleSum [Semiring F] [DecidableEq F] [Fintype F]
    (γ : ℝ≥0∞) (h : ℕ) : ℝ≥0∞ :=
  ∑ c : Fin h → Fin k → F with G.IsFundamental c, γ ^ G.pathWeight 0 c

/-! ### The decoder -/

section Decoder

variable [Ring F] [DecidableEq F]

omit [DecidableEq F] in
private theorem output_add_right (s : Fin m → F) (u ψ : ℕ → Fin k → F) (t : ℕ) :
    G.output s (u + ψ) t = G.output s u t + G.output 0 ψ t := by
  simpa only [add_zero] using G.output_add s 0 u ψ t

/-- The word generated in the first `N` steps. -/
local notation "word[" G ", " s ", " u ", " N "]" =>
  concat id (fun t : Fin N => LinearStateMachine.output G s u t)

variable {Y : Type*} [Finite Y] (W : F → PMF Y) (s : Fin m → F) (u : ℕ → Fin k → F) {N : ℕ}

/-- The received word makes the sent path with the detour `c` at time `a` at least as likely as
the sent path. -/
private def Prefers {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) : Set (Fin N × Fin n → Y) :=
  {y | PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, u + burst a c, N]) y}

private theorem prefers_le {γ : ℝ≥0∞}
    (hγ : ∀ x x', x ≠ x' → ENNReal.ofReal (PMF.bhattacharyya (W x) (W x')) ≤ γ)
    {h a : ℕ} (c : Fin h → Fin k → F) (hN : a + h ≤ N) (hc : G.IsFundamental c) :
    (PMF.pi (W ∘ word[G, s, u, N])).toOuterMeasure (G.Prefers W s u a c) ≤
      γ ^ G.pathWeight 0 c := by
  have hb := memoryless_likelihood_le_bhattacharyya W (word[G, s, u, N])
    (word[G, s, u + burst a c, N])
  have hcard : (univ.filter fun p =>
      word[G, s, u, N] p ≠ word[G, s, u + burst a c, N] p).card = G.pathWeight 0 c := by
    refine (hammingDist_concat id _ _).trans ?_
    rw [← G.sum_burst c hN hc, sum_range]
    refine sum_congr rfl fun t _ => ?_
    rw [id, id, output_add_right, hammingDist_eq_hammingNorm, neg_add_cancel_left]
  rw [← hcard, ← prod_const]
  refine (ENNReal.le_ofReal_iff_toReal_le ?_ ?_).mpr hb |>.trans ?_
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top ((OuterMeasure.mono _ (Set.subset_univ _)).trans
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).le)
  · exact prod_nonneg fun _ _ => PMF.bhattacharyya_nonneg _ _
  · rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => PMF.bhattacharyya_nonneg _ _]
    exact prod_le_prod fun p hp => hγ _ _ (mem_filter.mp hp).2

omit [DecidableEq F] in
/-- If the received word `y` is possible and `v` is a likeliest path for it, the sent path is no
likelier than its variant with one detour of `v`. -/
private theorem prefers_of_max {v ψ : ℕ → Fin k → F} {S : ℕ → Prop} [DecidablePred S]
    (hψ : ∀ t, G.output 0 ψ t = if S t then G.output 0 (v - u) t else 0)
    {y : Fin N × Fin n → Y} (hy : PMF.pi (W ∘ word[G, s, u, N]) y ≠ 0)
    (hu : PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y)
    (hv : PMF.pi (W ∘ word[G, s, v - ψ, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y) :
    PMF.pi (W ∘ word[G, s, u, N]) y ≤ PMF.pi (W ∘ word[G, s, u + ψ, N]) y := by
  have ho (t : ℕ) : G.output s v t = G.output s u t + G.output 0 (v - u) t := by
    rw [← sub_self s, output_sub, add_sub_cancel]
  have h₁ (t : ℕ) : G.output s (u + ψ) t = if S t then G.output s v t else G.output s u t := by
    rw [output_add_right, hψ, ho]
    split_ifs <;> simp
  have h₂ (t : ℕ) : G.output s (v - ψ) t = if S t then G.output s u t else G.output s v t := by
    have := G.output_sub s 0 v ψ t
    rw [sub_zero] at this
    rw [this, hψ, ho]
    split_ifs <;> simp
  let f (w : ℕ → Fin k → F) (p : Fin N × Fin n) : ℝ≥0∞ := W (word[G, s, w, N] p) (y p)
  have hf (w : ℕ → Fin k → F) : PMF.pi (W ∘ word[G, s, w, N]) y = ∏ p, f w p := PMF.pi_apply _ _
  have f₁ (p : Fin N × Fin n) : f (u + ψ) p = if S p.1 then f v p else f u p := by
    simp only [f, concat, id, h₁]
    split_ifs <;> rfl
  have f₂ (p : Fin N × Fin n) : f (v - ψ) p = if S p.1 then f u p else f v p := by
    simp only [f, concat, id, h₂]
    split_ifs <;> rfl
  have hpos : PMF.pi (W ∘ word[G, s, v, N]) y ≠ 0 := fun h =>
    hy (nonpos_iff_eq_zero.mp (h ▸ hu))
  simp only [hf, f₁, f₂, prod_ite] at hv hpos ⊢
  rw [← prod_filter_mul_prod_filter_not univ fun p : Fin N × Fin n => S p.1] at hv hpos ⊢
  exact mul_le_mul_left ((ENNReal.mul_le_mul_iff_left (right_ne_zero_of_mul hpos)
    (ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _)).mp hv) _

open scoped Classical in
/-- The decoded path differs from the sent one at time `i` in every word of `A`, and `J` contains
the possible positions of `i` in the cycle around it. -/
private theorem off_le [Fintype F] {γ : ℝ≥0∞}
    (hγ : ∀ x x', x ≠ x' → ENNReal.ofReal (PMF.bhattacharyya (W x) (W x')) ≤ γ)
    (d : (Fin N × Fin n → Y) → ℕ → Fin k → F)
    (hend : ∀ y, G.state s (d y) N = G.state s u N)
    (hd : ∀ y v, G.state s v N = G.state s u N →
      PMF.pi (W ∘ word[G, s, v, N]) y ≤ PMF.pi (W ∘ word[G, s, d y, N]) y) {i : ℕ} (hi : i < N)
    (A : Set (Fin N × Fin n → Y)) (J : ∀ h, (Fin h → Fin k → F) → Finset ℕ)
    (hA : ∀ y ∈ A, (G.state s (d y) i, d y i) ≠ (G.state s u i, u i))
    (hJ : ∀ y ∈ A, ∀ a h, ∀ c : Fin h → Fin k → F, a ≤ i → i < a + h →
      burst a c i = (d y - u) i → i - a ∈ J h c) :
    (PMF.pi (W ∘ word[G, s, u, N])).toOuterMeasure A ≤
      ∑' h, ∑ c : Fin h → Fin k → F with G.IsFundamental c,
        (J h c).card * γ ^ G.pathWeight 0 c := by
  let E (h j : ℕ) (c : Fin h → Fin k → F) : Set (Fin N × Fin n → Y) :=
    if j ≤ i ∧ i - j + h ≤ N then G.Prefers W s u (i - j) c else ∅
  have sub : A ∩ (PMF.pi (W ∘ word[G, s, u, N])).support ⊆
      ⋃ h ∈ range (N + 1), ⋃ c ∈ univ.filter (G.IsFundamental (h := h)), ⋃ j ∈ J h c,
        E h j c := by
    rintro y ⟨hy, hsupp⟩
    have hst (t : ℕ) : G.state s (d y) t = G.state s u t + G.state 0 (d y - u) t := by
      rw [← sub_self s, state_sub, add_sub_cancel]
    obtain ⟨a, h, c, hai, hib, hbN, hc, ho, hz, hci⟩ := G.exists_cycle (e := d y - u) hi
      (by simpa [hend y] using hst N) (by
        intro h0
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj h0
        exact hA y hy (Prod.ext (by rw [hst, h₁, add_zero]) (sub_eq_zero.mp h₂)))
    have hv : G.state s (d y - burst a c) N = G.state s u N := by
      simpa only [sub_zero, hz, hend y] using G.state_sub s 0 (d y) (burst a c) N
    simp only [Set.mem_iUnion]
    refine ⟨h, mem_range.mpr (by omega), c, mem_filter.mpr ⟨mem_univ _, hc⟩, i - a,
      hJ y hy a h c hai hib hci, ?_⟩
    simp only [E, Nat.sub_sub_self hai, show i - a ≤ i ∧ a + h ≤ N from ⟨Nat.sub_le _ _, hbN⟩,
      and_self, ite_true]
    exact G.prefers_of_max W s u ho hsupp (hd y u rfl) (hd y _ hv)
  refine ((PMF.pi _).toOuterMeasure_mono sub).trans ?_
  calc
    _ ≤ ∑ h ∈ range (N + 1), ∑ c ∈ univ.filter (G.IsFundamental (h := h)), ∑ j ∈ J h c,
        (PMF.pi (W ∘ word[G, s, u, N])).toOuterMeasure (E h j c) :=
      (measure_biUnion_finset_le _ _).trans (sum_le_sum fun h _ =>
        (measure_biUnion_finset_le _ _).trans (sum_le_sum fun c _ =>
          measure_biUnion_finset_le _ _))
    _ ≤ ∑ h ∈ range (N + 1), ∑ c : Fin h → Fin k → F with G.IsFundamental c,
        (J h c).card * γ ^ G.pathWeight 0 c := by
      refine sum_le_sum fun h _ => sum_le_sum fun c hc => ?_
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun j _ => ?_
      simp only [E]
      split_ifs with hj
      · exact G.prefers_le W s u hγ c hj.2 (mem_filter.mp hc).2
      · simp
    _ ≤ _ := sum_le_tsum _

/-- **Off the sent path.** The tags `u` are sent from state `s` for `N` steps over a memoryless
channel on which distinct inputs have Bhattacharyya coefficient at most `γ`. A decoder `d` returns a
likeliest path among those with the same end. At any one time, the probability that its state or tag
is wrong is at most the sum over all fundamental cycles of their length times `γ` to the power of
their weight, [Roth2006], §14.7.2, (14.39)–(14.43). The tag alone is wrong at most as often. -/
theorem off_path_le [Fintype F] {γ : ℝ≥0∞}
    (hγ : ∀ x x', x ≠ x' → ENNReal.ofReal (PMF.bhattacharyya (W x) (W x')) ≤ γ)
    (d : (Fin N × Fin n → Y) → ℕ → Fin k → F)
    (hend : ∀ y, G.state s (d y) N = G.state s u N)
    (hd : ∀ y v, G.state s v N = G.state s u N →
      PMF.pi (W ∘ concat id fun t : Fin N => G.output s v t) y ≤
        PMF.pi (W ∘ concat id fun t : Fin N => G.output s (d y) t) y) {i : ℕ} (hi : i < N) :
    (PMF.pi (W ∘ concat id fun t : Fin N => G.output s u t)).toOuterMeasure
        {y | (G.state s (d y) i, d y i) ≠ (G.state s u i, u i)} ≤
      ∑' h, h * G.cycleSum γ h := by
  classical
  refine (G.off_le W s u hγ d hend hd hi _ (fun h _ => range h) (fun _ hy => hy)
    fun y _ a h c _ hib _ => mem_range.mpr (by omega)).trans_eq (tsum_congr fun h => ?_)
  rw [cycleSum, mul_sum, card_range]

open scoped Classical in
/-- [Roth2006], Problem 14.30, part 3, p. 515. The probability that the tag at a given time is wrong
is at most the sum over all fundamental cycles of the number of nonzero tags times `γ` to the power
of the weight. This improves `off_path_le`, which counts every edge of a cycle. -/
theorem off_tag_le [Fintype F] {γ : ℝ≥0∞}
    (hγ : ∀ x x', x ≠ x' → ENNReal.ofReal (PMF.bhattacharyya (W x) (W x')) ≤ γ)
    (d : (Fin N × Fin n → Y) → ℕ → Fin k → F)
    (hend : ∀ y, G.state s (d y) N = G.state s u N)
    (hd : ∀ y v, G.state s v N = G.state s u N →
      PMF.pi (W ∘ concat id fun t : Fin N => G.output s v t) y ≤
        PMF.pi (W ∘ concat id fun t : Fin N => G.output s (d y) t) y) {i : ℕ} (hi : i < N) :
    (PMF.pi (W ∘ concat id fun t : Fin N => G.output s u t)).toOuterMeasure {y | d y i ≠ u i} ≤
      ∑' h, ∑ c : Fin h → Fin k → F with G.IsFundamental c,
        hammingNorm c * γ ^ G.pathWeight 0 c := by
  have hcard {h : ℕ} (c : Fin h → Fin k → F) :
      ((range h).filter fun j => burst 0 c j ≠ 0).card = hammingNorm c := by
    rw [card_filter, sum_range, hammingNorm, card_filter]
    refine sum_congr rfl fun j _ => ?_
    simp [burst]
  refine (G.off_le W s u hγ d hend hd hi _ (fun h c => (range h).filter fun j => burst 0 c j ≠ 0)
    (fun y (hy : d y i ≠ u i) h => hy (Prod.mk.inj h).2)
    fun y hy a h c hai hib hc => ?_).trans_eq ?_
  · refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    have : burst a c i = burst 0 c (i - a) := by
      have h₁ : i - a < h := by omega
      simp [burst, hai, hib, h₁]
    rw [← this, hc]
    exact sub_ne_zero.mpr hy
  · simp only [hcard]

/-- A decoder as in `off_path_le` exists. -/
private example [Finite F] : ∃ d : (Fin N × Fin n → Y) → ℕ → Fin k → F,
    (∀ y, G.state s (d y) N = G.state s u N) ∧
      ∀ y v, G.state s v N = G.state s u N →
        PMF.pi (W ∘ word[G, s, v, N]) y ≤ PMF.pi (W ∘ word[G, s, d y, N]) y := by
  have h (y : Fin N × Fin n → Y) : ∃ v, G.state s v N = G.state s u N ∧
      ∀ w, G.state s w N = G.state s u N →
        PMF.pi (W ∘ word[G, s, w, N]) y ≤ PMF.pi (W ∘ word[G, s, v, N]) y := by
    obtain ⟨_, ⟨v, hv, rfl⟩, hmax⟩ := Set.exists_max_image
      ((fun v => word[G, s, v, N]) '' {v | G.state s v N = G.state s u N})
      (fun w => PMF.pi (W ∘ w) y)
      (Set.toFinite _) ⟨_, u, rfl, rfl⟩
    exact ⟨v, hv, fun w hw => hmax _ ⟨w, hw, rfl⟩⟩
  choose d hd using h
  exact ⟨d, fun y => (hd y).1, fun y => (hd y).2⟩

end Decoder

/-! ### Summing over the fundamental cycles -/

section

variable [Semiring F] [DecidableEq F]

/-- The number `γ` to the power of the Hamming weight of the label on the edge with tag `a` out of
state `s`. -/
@[expose] noncomputable def edgeWeight (γ : ℝ≥0∞) (s : Fin m → F) (a : Fin k → F) : ℝ≥0∞ :=
  γ ^ hammingNorm (G.label s a)

private theorem cycleSum_eq [Fintype F] (γ : ℝ≥0∞) (h : ℕ) :
    G.cycleSum γ h = G.fundamentalSum (G.edgeWeight γ) h := by
  rw [cycleSum, fundamentalSum]
  refine sum_congr rfl fun c _ => ?_
  rw [pathWeight, pathProd, ← prod_pow_eq_pow_sum]
  rfl

/-- **A finite certificate for the enumerator.** The sum over the fundamental cycles, each counted
with its length, is at most a sum over their first edges. `V` bounds the weight of the paths from a
state to zero and `L` the same sum with each path counted once for every edge. It is enough that `V`
is at least one at zero and that each satisfies one inequality at every nonzero state. -/
theorem tsum_cycleSum_le [Fintype F] (γ : ℝ≥0∞) (V L : (Fin m → F) → ℝ≥0∞)
    (hV₀ : 1 ≤ V 0)
    (hV : ∀ s ≠ 0, ∑ a, G.edgeWeight γ s a * V (G.nextState s a) ≤ V s)
    (hL : ∀ s ≠ 0, ∑ a, G.edgeWeight γ s a *
      (V (G.nextState s a) + L (G.nextState s a)) ≤ L s) :
    ∑' h, h * G.cycleSum γ h ≤
      ∑ a : Fin k → F with a ≠ 0,
        G.edgeWeight γ 0 a * (V (G.nextState 0 a) + L (G.nextState 0 a)) := by
  classical
  have zeroV (H : ℕ) : ∑ h ∈ range (H + 1), G.homeSum 0 (G.edgeWeight γ) h = 1 := by
    simp [homeSum_zero_left]
  have zeroL (H : ℕ) : ∑ h ∈ range (H + 1), (h : ℝ≥0∞) * G.homeSum 0 (G.edgeWeight γ) h = 0 := by
    refine sum_eq_zero fun h _ => ?_
    rw [homeSum_zero_left]
    split_ifs with hh <;> simp [hh]
  have boundV (H : ℕ) (s : Fin m → F) : ∑ h ∈ range H, G.homeSum s (G.edgeWeight γ) h ≤ V s := by
    induction H generalizing s with
    | zero => simp
    | succ H ih =>
      by_cases hs : s = 0
      · rw [hs, zeroV]; exact hV₀
      · rw [sum_range_succ', G.homeSum_zero_right (G.edgeWeight γ) hs, add_zero]
        simp only [G.homeSum_succ (G.edgeWeight γ) hs]
        rw [sum_comm]
        simp only [← mul_sum]
        exact (sum_le_sum fun a _ => mul_le_mul_right (ih _) _).trans (hV s hs)
  have first (H : ℕ) (s : Fin m → F) (A : Finset (Fin k → F)) (f : ℕ → ℝ≥0∞)
      (hf : ∀ h, f (h + 1) = ∑ a ∈ A,
        G.edgeWeight γ s a * G.homeSum (G.nextState s a) (G.edgeWeight γ) h)
      (ih : ∀ s, ∑ h ∈ range (H + 1), (h : ℝ≥0∞) * G.homeSum s (G.edgeWeight γ) h ≤ L s) :
      ∑ h ∈ range (H + 1 + 1), (h : ℝ≥0∞) * f h ≤
        ∑ a ∈ A, G.edgeWeight γ s a * (V (G.nextState s a) + L (G.nextState s a)) := by
    rw [sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
    simp only [hf, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    simp only [mul_left_comm _ (G.edgeWeight γ s a), ← mul_sum, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, sum_add_distrib]
    rw [add_comm]
    exact mul_le_mul_right (add_le_add (boundV (H + 1) _) (ih _)) _
  have boundL (H : ℕ) (s : Fin m → F) :
      ∑ h ∈ range (H + 1), (h : ℝ≥0∞) * G.homeSum s (G.edgeWeight γ) h ≤ L s := by
    induction H generalizing s with
    | zero => simp
    | succ H ih =>
      by_cases hs : s = 0
      · rw [hs, zeroL]; exact zero_le
      · exact (first H s univ _ (G.homeSum_succ (G.edgeWeight γ) hs) ih).trans (hL s hs)
  refine ENNReal.tsum_le_of_sum_range_le fun H => ?_
  refine (sum_le_sum_of_subset (range_mono (by omega : H ≤ H + 1 + 1))).trans ?_
  refine first H 0 _ _ (fun h => ?_) (boundL H)
  rw [cycleSum_eq, fundamentalSum_succ]
  congr!

end

end Cslib.Code.LinearStateMachine
