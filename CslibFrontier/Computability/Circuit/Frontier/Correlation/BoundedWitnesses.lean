/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
import CslibFrontier.Computability.Circuit.Frontier.Correlation.WitnessReads
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Tactic.RealLog
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quadratic correlation for circuits with bounded or infrequently large witness counts

Fix `d ≥ 1` and a linear cap `L`. Let a fan-in-two circuit on `n` visible bits and
`k` hidden bits use at most `min (L n) (k + (1 + 1.80002 / d) n)` binary gates.
Constants and unary gates are free. If `a` counts accepting witnesses and the
uniform mean of `(a - 1).choose d` is at most `δ`, absolute correlation with the
nonconstructively chosen `hardForm` is at most `2 δ + 2^(-n / (1000000 d))` for
all sufficiently large `n`. The threshold is independent of `k`. Pointwise
ambiguity at most `d` gives zero charge.

With no fiber of size between one and `d`, the charge bounds the acceptance probability.
Otherwise all but at most `⌊log₂ d⌋` hidden inputs are read, saving almost `k` in the
cycle rank. This also bounds `k` in terms of the gate count, so Boolean normalization
keeps the total vertex count linear even with free unary gates. With many unread visible
inputs their cut suffices. Otherwise a matched-pair layout gives a narrow cut where
the first moment bound on feasible state counts applies.

## Main results

* `abs_correlation_quadForm_le_of_witnessTail` gives the finite cut bound for this mean.
* `eventually_abs_correlation_hardForm_le_of_witnessTail_multiarySize` counts binary gates
  with credit for the length of the hidden suffix.
* `eventually_abs_correlation_hardForm_le_of_witnessTail` gives the inner-gate version.

* `sq_correlation_quadForm_mul_le_of_boundedWitnesses` gives the finite cut obstruction.
* `eventually_abs_correlation_hardForm_le_of_boundedWitnesses` gives the gate bound.

-/

public section

namespace Cslib.Circuits.Frontier

open Set Filter Matrix Asymptotics

universe v

variable {σ : Signature.{v}} {n k d : ℕ}

/-- Every feasible assignment on the cut is induced by some accepting witness, even when
different witnesses give the same assignment. -/
private theorem ncard_feasibleCutStates_le_witnesses (c : Circuit σ (n + k) 1)
    (I : Interpretation σ Bool) (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    (x : Fin n → Bool) :
    ((Compiler.hiddenNetwork c I fun _ => Acc).feasibleCutStates L x).ncard ≤
      {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard := by
  let f (y : Fin k → Bool) := ((Compiler.graph c).edgeCut L).domRestrict
    (fun e => c.program.trace I (Fin.append x y) e.signal.val)
  refine le_trans ?_ (ncard_image_le (f := f) (toFinite _))
  refine ncard_le_ncard ?_ (toFinite _)
  rintro s ⟨α, hα, rfl⟩
  obtain ⟨y, hy⟩ := (Compiler.satisfies_hiddenNetwork_iff c I (fun _ => Acc)).mp hα
  obtain ⟨ho, rfl⟩ := Compiler.satisfies_iff.mp hy
  exact ⟨y, ho 0, rfl⟩

/-- **Bounded ambiguity at a cut.** At most `d` accepting witnesses per visible input
suffice for the degree-`d` correlation bound, irrespective of the witness length. -/
theorem sq_correlation_quadForm_mul_le_of_boundedWitnesses
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (h : ∀ x, {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard ≤ d)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2)) :
    let N := Compiler.hiddenNetwork c I fun _ => Acc
    correlation {x | BitString.quadForm Q x} N.accepted ^ 2 *
        2 ^ (Q + Qᵀ).cutRank (N.readIn L) ≤
      ((2 ^ ((Compiler.graph c).edgeCut L).ncard + d).choose d : ℕ) := by
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hc : (Finset.Icc 1 d).card = d := by simp
  have hD : ∀ x ∈ N.accepted, (N.feasibleCutStates L x).ncard ∈ Finset.Icc 1 d := by
    rintro x ⟨α, hα⟩
    refine Finset.mem_Icc.mpr ⟨?_, (ncard_feasibleCutStates_le_witnesses c I Acc L x).trans (h x)⟩
    exact (ncard_pos (toFinite _)).mpr ⟨_, α, hα, rfl⟩
  have H := N.sq_correlation_quadForm_mul_le_of_cutMultiplicity L Q _ hD
  rw [hc] at H
  exact H

/-- A circuit can have arbitrarily many witnesses on some inputs. The average
of the binomial tail on visible inputs pays for all excess feasible cut states. -/
theorem abs_correlation_quadForm_le_of_witnessTail {σ : Signature} {n k d : ℕ}
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hgap : (2 : ℝ) ^ ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q + Qᵀ).cutRank ((Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤ 2 * δ + r := by
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have he : N.accepted = {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc} := by
    simp only [N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one]
  rw [← he]
  refine N.abs_correlation_le_of_binomialTail L Q hd hr ?_ hgap
  rw [Fintype.card_fin]
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) ht
  exact Nat.cast_le.mpr (Nat.choose_le_choose d
    (Nat.sub_le_sub_right (ncard_feasibleCutStates_le_witnesses c I Acc L x) 1))

/-- Only the cycle rank needs a sharp estimate. The number of vertices may be
any fixed multiple of the visible length. -/
private theorem eventually_narrow_layout (hd : 1 ≤ d) (L : ℕ) {γ : ℝ} (hγ : 0 < γ)
    (hγd : (d : ℝ) * γ = 1 / 1000000) :
    ∀ᶠ n : ℕ in atTop, ∀ (V E : Type) [Finite V] [Finite E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → G.Loopless → G.MaxDegreeLE 3 →
      G.cycleRank + Nat.card V ≤ L * n →
      (d : ℝ) * G.cycleRank ≤ (90001 / 50000 + 21 / 10000000) * n +
        d * (1 + (Nat.log 2 d : ℝ)) →
      ∃ π : Layout V,
        (d : ℝ) + 3 + (((G.width π + 1) * d : ℕ) : ℝ) + γ / 100 * n - ((n / 2 : ℕ) : ℝ) ≤
        -(2 * γ) * n := by
  let η : ℝ := γ / (1000 * (L + 1 : ℝ))
  have hη : 0 < η := div_pos hγ (by positivity)
  obtain ⟨C, hC⟩ := layoutBound_pairBound η hη
  filter_upwards [eventually_const_le_mul
    ((d : ℝ) * (C + 1 + (Nat.log 2 d : ℝ)) + 2 * d + 5)
    (show (0 : ℝ) < 1 / 10000000 by norm_num)] with n hbudget
  intro V E _ _ G hconn hloop hdeg hsize hdβ
  obtain ⟨π, hπ⟩ := hC V E G hconn hloop hdeg
  refine ⟨π, ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hK : (d : ℝ) * η * (L + 1 : ℝ) = 1 / 1000000000 := by
    unfold η
    field_simp
    linarith
  have hv : (G.cycleRank : ℝ) + Nat.card V ≤ (L + 1 : ℝ) * n := by
    exact_mod_cast hsize.trans (Nat.mul_le_mul_right n (Nat.le_succ L))
  have hw : (d : ℝ) * G.width π ≤ 4999977 / 10000000 * n +
      d * (C + 1 + (Nat.log 2 d : ℝ)) := by
    unfold Gaussian.PairBound.pairBoundCoefficient at hπ
    linarith only [mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg d), hdβ, hn,
      mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (d : ℝ) * η),
      congrArg (· * (n : ℝ)) hK, Nat.cast_nonneg (α := ℝ) d,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (Nat.log 2 d))]
  have hhalf : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hγ' : γ ≤ 1 / 1000000 := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith only [hγd, mul_le_mul_of_nonneg_right hd' hγ.le]
  push_cast
  linarith only [hw, hhalf, hbudget, mul_le_mul_of_nonneg_right hγ' hn, hn]

/-- Many unread coordinates already force small correlation, with no ambiguity hypothesis. -/
private theorem small_of_unread {T : Set (Fin n → Bool)} {R : Set (Fin n)}
    (hdep : DependsOn (· ∈ T) R)
    {γ : ℝ} (hγn : 20 ≤ γ * n) {Q : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hQ : ∀ U : Set (Fin n), U.ncard = n / 2 →
      ((n / 2 : ℕ) : ℝ) ≤ (Q + Qᵀ).cutRank U + γ / 100 * n)
    (h : 21 / 10 * γ * n ≤ ((min Rᶜ.ncard (n / 2) : ℕ) : ℝ)) :
    |correlation {x | BitString.quadForm Q x} T| ≤ (2 : ℝ) ^ (-γ * n) := by
  obtain ⟨D, hD, hc⟩ := exists_subset_card_eq (min_le_left Rᶜ.ncard (n / 2))
  have hρ := ncard_le_cutRank_add_of_bisection hQ (D := D) (by omega)
  have H := sq_correlation_quadForm_mul_le_of_dependsOn Q T (D := D)
    (hdep.mono (subset_compl_comm.mp hD))
  apply abs_le_two_rpow_of_sq_le
  have H' : correlation {x | BitString.quadForm Q x} T ^ 2 *
      2 ^ (Q + Qᵀ).cutRank D ≤ 2 * 2 ^ (0 : ℕ) := by simpa using H
  refine (le_rpow_of_mul_two_pow_le H' (r := D.ncard - γ / 100 * n) (by linarith)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [hc, Nat.cast_zero]
  linarith

/-- Extract a bisection from the layout and compare its width with the rank guarantee. -/
private theorem abs_correlation_le_of_narrow_bisection
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (hd : 1 ≤ d) {δ γ : ℝ}
    (ht : (∑ x : Fin n → Bool,
      (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ n)
    (hread : n / 2 ≤ (Compiler.hiddenNetwork c I fun _ => Acc).read.ncard)
    (hQ : ∀ U : Set (Fin n), U.ncard = n / 2 →
      ((n / 2 : ℕ) : ℝ) ≤ (Q + Qᵀ).cutRank U + γ / 100 * n)
    (π : Layout (Compiler.Vertex c))
    (hπ : (d : ℝ) + 3 + ((((Compiler.graph c).width π + 1) * d : ℕ) : ℝ) +
      γ / 100 * n - ((n / 2 : ℕ) : ℝ) ≤ -(2 * γ) * n) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        2 * δ + (2 : ℝ) ^ (-γ * n) := by
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  obtain ⟨t, -, hX⟩ := N.exists_ncard_readIn_initial_eq π
    (Compiler.ncard_readAt_hiddenNetwork_le c I _) hread
  refine abs_correlation_quadForm_le_of_witnessTail c I Acc (π.initial t) Q
    hd (by positivity) ht ?_
  let G := Compiler.graph c
  let m := (G.width π + 1) * d
  let ρ := (Q + Qᵀ).cutRank (N.readIn (π.initial t))
  have hm' : ((N.edgeCut (π.initial t)).ncard + 1) * d ≤ m :=
    Nat.mul_le_mul_right d (Nat.add_le_add_right (G.ncard_frontier_le_width π t) 1)
  have he : (d : ℝ) + 3 + (m : ℝ) - ρ ≤ -(2 * γ) * n := by
    have hr := hQ _ hX
    unfold m ρ
    linarith only [hπ, hr]
  refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.add_le_add_right (Nat.add_le_add_right hm' d) 3)).trans ?_
  change (2 : ℝ) ^ (m + d + 3) ≤ (2 ^ (-γ * n)) ^ 2 * 2 ^ ρ
  real_log [he]

/-- For fixed positive `d`, the effective gate count is the number of binary gates
minus the hidden length. Unary gates are free and the absolute gate count can be
any fixed linear multiple of the visible length. The tail counts raw witnesses. -/
theorem eventually_abs_correlation_hardForm_le_of_witnessTail_multiarySize
    (hd : 1 ≤ d) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      c.multiarySize ≤ L * n →
      (d : ℝ) * ((c.multiarySize : ℝ) - k - n) ≤ 90001 / 50000 * n →
      ∀ δ : ℝ, 0 ≤ δ →
      (∑ x : Fin n → Bool,
        (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
          δ * 2 ^ n →
      |correlation {x | hardForm n x}
        {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
          2 * δ + (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n) := by
  let γ : ℝ := (1 / 1000000) / d
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ : 0 < γ := div_pos (by norm_num) (zero_lt_one.trans_le hd')
  have hγd : (d : ℝ) * γ = 1 / 1000000 :=
    mul_div_cancel₀ _ (ne_of_gt (zero_lt_one.trans_le hd'))
  filter_upwards [eventually_narrow_layout hd (37 * L + 48) hγ hγd,
    isLittleO_hardDeficiency.eventually_le_mul (show 0 < γ / 100 by positivity),
    eventually_const_le_mul 20 hγ, eventually_ge_atTop (Nat.log 2 d + 1)] with
      n hlayout he hn hn'
  intro k σ I Acc C hf hL hsize δ hδ ht
  obtain ⟨c, heval, hf', hmulti, htotal⟩ := C.exists_eval_eq_multiarySize_size_le I
  have hfan := hf' 2 hf
  rw [← heval] at ht ⊢
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hQ (U : Set (Fin n)) (hU : U.ncard = n / 2) :
      ((n / 2 : ℕ) : ℝ) ≤ (hardMatrix n + (hardMatrix n)ᵀ).cutRank U + γ / 100 * n :=
    (half_le_cutRank_hardMatrix_add n U hU).trans (add_le_add_right he _)
  have hhalf : 21 / 10 * γ * n ≤ ((n / 2 : ℕ) : ℝ) := by
    have hh : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have hg : γ ≤ 1 / 1000000 := by
      linarith only [hγd, mul_le_mul_of_nonneg_right hd' hγ.le]
    linarith only [hn, hh, mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg n)]
  rcases correlation_or_cycleRank_of_witnessTail c I Acc hfan {x | hardForm n x} d ht with
    hb | hcycle
  · have hdep : DependsOn (fun x : Fin n → Bool => x ∈ (∅ : Set _)) ∅ := fun _ _ _ => rfl
    have hu := small_of_unread hdep hn hQ (by
      rw [compl_empty, ncard_univ, Nat.card_fin, min_eq_right (Nat.div_le_self _ _)]
      exact hhalf)
    exact hb.trans ((add_le_add hu le_rfl).trans_eq (add_comm _ _))
  by_cases hm : 21 / 10 * γ * n ≤ ((min N.readᶜ.ncard (n / 2) : ℕ) : ℝ)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * δ))
    have hu := small_of_unread N.dependsOn_read hn hQ hm
    simp only [N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one] at hu
    exact hu
  have hlt : N.readᶜ.ncard < n / 2 :=
    lt_of_not_ge fun ha => hm (by rw [min_eq_right ha]; exact hhalf)
  rw [min_eq_left hlt.le] at hm
  have hsum := (ncard_add_ncard_compl N.read).trans (Nat.card_fin n)
  have hread : n / 2 ≤ N.read.ncard := by omega
  have ht' : (N.read.ncard : ℝ) + N.readᶜ.ncard = n := by exact_mod_cast hsum
  replace hcycle : (Compiler.graph c).cycleRank + N.read.ncard + k ≤
      C.multiarySize + 1 + Nat.log 2 d := hcycle.trans (by omega)
  have hV : (Compiler.graph c).cycleRank + Nat.card (Compiler.Vertex c) ≤ (37 * L + 48) * n := by
    have hv := Compiler.card_vertex_le hfan
    have hi := c.innerSize_le_size
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at htotal
    rw [add_mul, mul_assoc]
    omega
  have hβ : ((Compiler.graph c).cycleRank : ℝ) + N.read.ncard + k ≤
      C.multiarySize + 1 + (Nat.log 2 d : ℝ) := by exact_mod_cast hcycle
  have hbound : (d : ℝ) * (Compiler.graph c).cycleRank ≤
      (90001 / 50000 + 21 / 10000000) * n + d * (1 + (Nat.log 2 d : ℝ)) := by
    have hread' : (n : ℝ) - N.read.ncard ≤ 21 / 10 * γ * n := by linarith only [hm, ht']
    linarith only [mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left hread' (Nat.cast_nonneg d), hsize, congrArg (· * (n : ℝ)) hγd]
  obtain ⟨π, hπ⟩ := hlayout _ _ (Compiler.graph c) (Compiler.connected c) Compiler.loopless
    (Compiler.maxDegreeLE le_rfl hfan) hV hbound
  exact abs_correlation_le_of_narrow_bisection c I Acc (hardMatrix n) hd ht hread hQ π hπ

/-- **Average witness tail at a linear gate budget.** For fixed positive `d` and large
visible length and at most `(1 + 1.80002 / d) n` inner gates, bound absolute correlation
by twice the average binomial tail plus the bounded-ambiguity error. The budget `δ` may
depend on the circuit and the length. -/
theorem eventually_abs_correlation_hardForm_le_of_witnessTail (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      (d : ℝ) * ((c.innerSize : ℝ) - n) ≤ 90001 / 50000 * n →
      ∀ δ : ℝ, 0 ≤ δ →
      (∑ x : Fin n → Bool,
        (({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
          δ * 2 ^ n →
      |correlation {x | hardForm n x}
        {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
          2 * δ + (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n) := by
  filter_upwards [eventually_abs_correlation_hardForm_le_of_witnessTail_multiarySize hd 3]
    with n hn
  intro k σ I Acc c hfan hs
  have hm : (c.multiarySize : ℝ) ≤ c.innerSize := Nat.cast_le.mpr c.multiarySize_le_innerSize
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : (c.multiarySize : ℝ) ≤ 3 * (n : ℝ) := by
    rcases le_total (c.innerSize : ℝ) n with h | h
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · linarith only [hm, hs, mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr h),
        Nat.cast_nonneg (α := ℝ) n]
  exact hn k σ I Acc c hfan (by exact_mod_cast hu)
    ((mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (Nat.cast_nonneg d)).trans hs)

/-- **Bounded-witness gate lower bound.** For each fixed positive `d`, every circuit of
fan-in at most two with at most `(1 + 9/(5d)) n` inner gates and at most `d` accepting
witnesses on each visible input has exponentially small absolute correlation with
`hardForm n`. The witness length is arbitrary and the basis may depend on `n`. For `d = 1`
this gives `2.8 n` gates, and for `d = 2` it gives `1.9 n`. -/
theorem eventually_abs_correlation_hardForm_le_of_boundedWitnesses (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      (d : ℝ) * ((c.innerSize : ℝ) - n) ≤ 9 / 5 * n →
      (∀ x, {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard ≤ d) →
      |correlation {x | hardForm n x}
        {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
          (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n) := by
  filter_upwards [eventually_abs_correlation_hardForm_le_of_witnessTail hd] with n hn
  intro k σ I Acc c hfan hsize h
  have ht (x : Fin n → Bool) :
      ({y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d = 0 :=
    Nat.choose_eq_zero_of_lt (by
      have := h x
      omega)
  have hs : (d : ℝ) * ((c.innerSize : ℝ) - n) ≤ 90001 / 50000 * n := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  simpa using hn k σ I Acc c hfan hs 0 le_rfl (by simp [ht])

end Cslib.Circuits.Frontier
