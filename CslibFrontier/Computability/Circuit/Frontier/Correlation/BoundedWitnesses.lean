/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Tactic.RealLog
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exponentially small correlation for circuits with bounded witness ambiguity

For fixed `d ≥ 1`, a Boolean circuit on `n` visible bits and any number of hidden bits may
accept each visible input on at most `d` witnesses. With fan-in at most two and at most
`(1 + 1.8 / d) n` inner gates it has absolute correlation at most `2^(-n / (1000000 d))`
with the library's nonconstructively chosen bilinear form, for all sufficiently large `n`.
In particular, unambiguous nondeterminism permits the coefficient `2.8`.

The circuit graph has cycle rank at most the number of inner gates minus the number of
visible inputs read, plus one. If few inputs are unread, a matched-pair layout makes the
width small. Interpolating the number of feasible states costs at most a factor `d` in the
width exponent. If many inputs are unread we use the cut consisting of unread inputs alone.

## Main results

* `sq_correlation_quadForm_mul_le_of_boundedWitnesses` gives the finite cut obstruction.
* `eventually_abs_correlation_hardForm_le_of_boundedWitnesses` gives the gate bound.

The bounded-ambiguity tradeoff is original to this development.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Filter Matrix Asymptotics

universe v

variable {σ : Signature.{v}} {n k d : ℕ}

/-- Every feasible assignment on the cut is induced by some accepting witness, even when
different witnesses give the same assignment. -/
theorem ncard_feasibleCutStates_le_witnesses (c : Circuit σ (n + k) 1)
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

/-- A convenient exponential relaxation of the number of monomials. -/
private theorem choose_le_width_pow (w d : ℕ) :
    (2 ^ w + d).choose d ≤ 2 ^ ((w + 1) * d) := by
  rw [pow_mul, pow_succ, mul_two]
  have hw : 1 ≤ (2 : ℕ) ^ w := Nat.one_le_pow _ _ (by decide)
  exact (Nat.choose_add_le_add_one_pow _ _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left hw _) _)

/-- The matched-pair coefficient leaves room for the ambiguity cost when fewer than
`5 γ n` visible coordinates are unread. The graph-size error is uniform in the witness length. -/
private theorem eventually_narrow_layout (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    (hγd : (d : ℝ) * γ = 1 / 1000000) :
    ∀ᶠ n : ℕ in atTop, ∀ (V E : Type) [Finite V] [Finite E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → G.Loopless → G.MaxDegreeLE 3 →
      ∀ s r : ℕ, G.cycleRank + r ≤ s + 1 → Nat.card V ≤ 4 * s + 3 →
      (d : ℝ) * (s - (n : ℝ)) ≤ 9 / 5 * n → (n : ℝ) - r ≤ 5 * γ * n →
      ∃ π : Layout V, 3 + (((G.width π + 1) * d : ℕ) : ℝ) + γ * n - ((n / 2 : ℕ) : ℝ) ≤
        -(2 * γ) * n := by
  obtain ⟨C, hC⟩ := layoutBound_pairBound (γ / 100) (by positivity)
  filter_upwards [eventually_const_le_mul ((d : ℝ) * (C + 1) + d + 5)
    (show (0 : ℝ) < 1 / 1000000 by norm_num)] with n hbudget
  intro V E _ _ G hconn hloop hdeg s r hcycle hV hsize hread
  obtain ⟨π, hπ⟩ := hC V E G hconn hloop hdeg
  refine ⟨π, ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs : (s : ℝ) ≤ 3 * n := by
    rcases le_total (s : ℝ) n with h | h
    · linarith
    · linarith only [mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr h), hsize, hn]
  have hβ : (G.cycleRank : ℝ) + r ≤ s + 1 := by exact_mod_cast hcycle
  have hβ' : (G.cycleRank : ℝ) ≤ 3 * n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hv : (Nat.card V : ℝ) ≤ 4 * s + 3 := by exact_mod_cast hV
  have hdβ : (d : ℝ) * G.cycleRank ≤ (9 / 5 + 5 / 1000000) * n + d := by
    linarith only [mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left hread (Nat.cast_nonneg d), hsize,
      congrArg (· * (n : ℝ)) hγd]
  have hw : (d : ℝ) * G.width π ≤ 499994 / 1000000 * n + d * (C + 1) + 1 := by
    unfold Gaussian.PairBound.pairBoundCoefficient at hπ
    linarith only [mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg d), hdβ, hβ', hv,
      hs, hd', hn, congrArg (· * (G.cycleRank : ℝ)) hγd,
      congrArg (· * (Nat.card V : ℝ)) hγd]
  have hhalf : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hγ' : γ ≤ 1 / 1000000 := by
    linarith only [hγd, mul_le_mul_of_nonneg_right hd' hγ.le]
  push_cast
  linarith only [hw, hhalf, hbudget, mul_le_mul_of_nonneg_right hγ' hn, hn]

/-- Many unread coordinates already force small correlation, with no ambiguity hypothesis. -/
private theorem small_of_unread {V E : Type} (N : Network Bool (Fin n) V E)
    {γ : ℝ} (hγn : 1 ≤ γ * n) {Q : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hQ : ∀ U : Set (Fin n), U.ncard = n / 2 →
      ((n / 2 : ℕ) : ℝ) ≤ (Q + Qᵀ).cutRank U + γ * n)
    (h : 5 * γ * n ≤ ((min N.readᶜ.ncard (n / 2) : ℕ) : ℝ)) :
    |correlation {x | BitString.quadForm Q x} N.accepted| ≤ (2 : ℝ) ^ (-γ * n) := by
  obtain ⟨D, hD, hc⟩ := exists_subset_card_eq (min_le_left N.readᶜ.ncard (n / 2))
  have hρ := ncard_le_cutRank_add_of_bisection hQ (D := D) (by omega)
  have H := sq_correlation_quadForm_mul_le_of_dependsOn Q N.accepted (D := D)
    (N.dependsOn_read.mono (subset_compl_comm.mp hD))
  apply abs_le_two_rpow_of_sq_le
  have H' : correlation {x | BitString.quadForm Q x} N.accepted ^ 2 *
      2 ^ (Q + Qᵀ).cutRank D ≤ 2 * 2 ^ (0 : ℕ) := by simpa using H
  refine (le_rpow_of_mul_two_pow_le H' (r := D.ncard - γ * n) (by linarith)).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [hc, Nat.cast_zero]
  linarith

/-- Either the unread visible coordinates alone force low correlation, or there is a
cut whose polar rank pays for degree-`d` interpolation with a factor of eight to spare.
No restriction on the witness count enters the choice of cut. -/
theorem eventually_small_or_exists_rank_gap (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (n + k) 1), c.FanInAtMost 2 →
      (d : ℝ) * ((c.innerSize : ℝ) - n) ≤ 9 / 5 * n →
      let N := Compiler.hiddenNetwork c I fun _ => Acc
      let r := (2 : ℝ) ^ (-((1 / 1000000 : ℝ) / d) * n)
      |correlation {x | hardForm n x} N.accepted| ≤ r ∨
        ∃ L, (2 : ℝ) ^ (((N.edgeCut L).ncard + 1) * d + 3) ≤
          r ^ 2 * 2 ^ (hardMatrix n + (hardMatrix n)ᵀ).cutRank (N.readIn L) := by
  let γ : ℝ := (1 / 1000000) / d
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ : 0 < γ := div_pos (by norm_num) (zero_lt_one.trans_le hd')
  have hγd : (d : ℝ) * γ = 1 / 1000000 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by linarith : (d : ℝ) ≠ 0)
  filter_upwards [eventually_narrow_layout hd hγ hγd, isLittleO_hardDeficiency.eventually_le_mul hγ,
    eventually_const_le_mul 1 hγ] with n hlayout he hn
  intro k σ I Acc c hfan hsize
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hQ (U : Set (Fin n)) (hU : U.ncard = n / 2) :
      ((n / 2 : ℕ) : ℝ) ≤ (hardMatrix n + (hardMatrix n)ᵀ).cutRank U + γ * n :=
    (half_le_cutRank_hardMatrix_add n U hU).trans (add_le_add_right he _)
  by_cases hm : 5 * γ * n ≤ ((min N.readᶜ.ncard (n / 2) : ℕ) : ℝ)
  · exact Or.inl (small_of_unread N hn hQ hm)
  have hhalf : 5 * γ * n ≤ ((n / 2 : ℕ) : ℝ) := by
    have hh : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have hg : γ ≤ 1 / 1000000 := by
      linarith only [hγd, mul_le_mul_of_nonneg_right hd' hγ.le]
    linarith only [hn, hh, mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg n)]
  have hlt : N.readᶜ.ncard < n / 2 :=
    lt_of_not_ge fun ha => hm (by rw [min_eq_right ha]; exact hhalf)
  rw [min_eq_left hlt.le] at hm
  have ht : N.readᶜ.ncard + N.read.ncard = n := by
    rw [add_comm, ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hread : n / 2 ≤ N.read.ncard := by omega
  have ht' : (N.readᶜ.ncard : ℝ) + N.read.ncard = n := by exact_mod_cast ht
  have hcycle := Compiler.cycleRank_add_ncard_read_hiddenNetwork_le c I (fun _ => Acc) hfan
    (Compiler.connected c)
  obtain ⟨π, hπ⟩ := hlayout _ _ (Compiler.graph c) (Compiler.connected c) Compiler.loopless
    (Compiler.maxDegreeLE le_rfl hfan) c.innerSize N.read.ncard
    (by simpa only [Nat.add_one_sub_one, one_mul] using hcycle)
    (Compiler.card_vertex_le hfan) hsize (by linarith only [hm, ht'])
  obtain ⟨t, -, hX⟩ := N.exists_ncard_readIn_initial_eq π
    (Compiler.ncard_readAt_hiddenNetwork_le c I _) hread
  refine Or.inr ⟨π.initial t, ?_⟩
  let G := Compiler.graph c
  let m := (G.width π + 1) * d
  let ρ := (hardMatrix n + (hardMatrix n)ᵀ).cutRank (N.readIn (π.initial t))
  have hm' : ((N.edgeCut (π.initial t)).ncard + 1) * d ≤ m :=
    Nat.mul_le_mul_right d (Nat.add_le_add_right (G.ncard_frontier_le_width π t) 1)
  have he : 3 + (m : ℝ) - ρ ≤ -(2 * γ) * n := by
    have hr := hQ _ hX
    unfold m ρ
    linarith only [hπ, hr]
  refine (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hm' 3)).trans ?_
  change (2 : ℝ) ^ (m + 3) ≤ (2 ^ (-γ * n)) ^ 2 * 2 ^ ρ
  real_log [he]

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
  filter_upwards [eventually_small_or_exists_rank_gap hd] with n hcut
  intro k σ I Acc c hfan hsize h
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hacc : N.accepted = {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc} := by
    simp only [N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one]
  rw [← hacc]
  rcases hcut k σ I Acc c hfan hsize with hs | ⟨L, hL⟩
  · exact hs
  have H := sq_correlation_quadForm_mul_le_of_boundedWitnesses c I Acc h L (hardMatrix n)
  apply abs_le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity :
    (0 : ℝ) < 2 ^ (hardMatrix n + (hardMatrix n)ᵀ).cutRank (N.readIn L))
  refine H.trans (le_trans ?_ hL)
  exact_mod_cast (choose_le_width_pow (N.edgeCut L).ncard d).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ 3))

end Cslib.Circuits.Frontier
