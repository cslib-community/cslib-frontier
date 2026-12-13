/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.ShiftedHankelWitnessTail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Frontier.Correlation.Circuit
import CslibFrontier.Computability.Circuit.Frontier.Correlation.WitnessReads
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit shifted Hankel forms against existential circuits

For fixed positive degree `d`, choose the column count so that the visible seed overhead,
even after multiplication by `d`, is a small fraction of the data length. The preliminary
choice `24 + 2 ⌈log₂ d⌉` is an upper bound on the required shift bits. Using that bound
to size the seed lets us round the sufficient column count up to a power of two just once,
reducing it from quadratic to order `d (1 + log d)`. One layout then
works for the entire distribution of visible inputs. The proof pays for the mean binomial
tail of the number of accepting witnesses. A circuit missing many data coordinates is
handled by a cut of unread coordinates, without charging for its witnesses.

If every accepting input has more than `d` witnesses, the same argument applied to the
empty set controls the bias. In the other case, the witness-read bound charges all but
`⌊log₂ d⌋` hidden bits against cycle rank. After eliminating redundant unary chains, the
fixed linear cap on binary gates then bounds the graph order uniformly in the hidden length.

## Main results

* `Cslib.Circuits.Frontier.eventually_abs_correlation_shiftedHankelWitnessFamily_le_best`
  gives the pointwise best residual bound at every sufficiently large input length for the
  explicit family, under the exact gate coefficient `1 + 9 / (5d)`.
-/

public section

namespace Cslib.Circuits.Frontier

open Asymptotics Filter Matrix Set

universe v

private theorem eventually_witness_width {d : ℕ} (hd : 1 ≤ d) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (V E : Type) [Finite V] [Finite E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → G.Loopless → G.MaxDegreeLE 3 →
      ∀ s N a w : ℕ, G.cycleRank + n + w ≤ s + 1 + Nat.log 2 d + a →
      G.cycleRank + Nat.card V ≤ L * n →
      (d : ℝ) * ((s : ℝ) - w - N) ≤ 90001 / 50000 * N →
      (d : ℝ) * ((N : ℝ) - n) ≤ (n : ℝ) / 600000 →
      (d : ℝ) * a ≤ (n : ℝ) / 600000 →
      ∃ π : Layout V, ((G.width π + 1) * d + d + 3 : ℕ) ≤ (4999989 / 10000000 : ℝ) * n := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let η : ℝ := (1 / 1000000000) / d / (L + 1 : ℝ)
  have hη : 0 < η := div_pos (div_pos (by norm_num) (zero_lt_one.trans_le hd')) (by positivity)
  have hηd : (d : ℝ) * η * (L + 1 : ℝ) = 1 / 1000000000 := by
    unfold η
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]
    exact div_mul_cancel₀ _ (by linarith : (d : ℝ) ≠ 0)
  obtain ⟨C, hC⟩ := layoutBound_pairBound η hη
  filter_upwards [eventually_const_le_mul ((d : ℝ) * (C + 1 + (Nat.log 2 d : ℝ)) + 2 * d + 5)
    (show (0 : ℝ) < 1 / 10000000 by norm_num)] with n hbudget
  intro V E _ _ G hconn hloop hdeg s N a w hcycle hV hsize hseed ha
  obtain ⟨π, hπ⟩ := hC V E G hconn hloop hdeg
  refine ⟨π, ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hN : (N : ℝ) ≤ n + (n : ℝ) / 600000 := by
    rcases le_total (N : ℝ) n with h | h
    · linarith
    · linarith only [mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr h), hseed]
  have hc : (G.cycleRank : ℝ) + n + w ≤ s + 1 + (Nat.log 2 d : ℝ) + a := by
    exact_mod_cast hcycle
  have hv : (G.cycleRank : ℝ) + Nat.card V ≤ (L + 1 : ℝ) * n := by
    exact_mod_cast hV.trans (Nat.mul_le_mul_right n (Nat.le_succ L))
  have hβ : (d : ℝ) * G.cycleRank ≤
      18000264 / 10000000 * n + d * (1 + (Nat.log 2 d : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d), ha, hseed, hN, hsize, hn]
  unfold Gaussian.PairBound.pairBoundCoefficient at hπ
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg d), hβ, hd', hn, hbudget,
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (d : ℝ) * η),
    congrArg (· * (n : ℝ)) hηd, mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (Nat.cast_nonneg (Nat.log 2 d))]

private theorem shiftedHankel_of_badSeeds {m b u : ℕ}
    {T : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))) → Bool)}
    {R : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    (hdep : DependsOn (· ∈ T) R) (X : Set (Fin (m * 2 ^ b)))
    (hx : X ⊆ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' R)ᶜ)
    {ε E : ℝ} (hε : 0 ≤ ε) (r : ℕ)
    (hgap : 2 ≤ ε ^ 2 * 2 ^ (2 ^ b * r))
    (hb : ({z | (shiftedHankelMatrix m b u z + (shiftedHankelMatrix m b u z)ᵀ).cutRank X <
      2 ^ b * r}.ncard : ℝ) ≤ (2 : ℝ) ^ (m * b + (m + m - 1 + u)) * E) :
    |correlation (shiftedHankelTarget m b u) T| ≤ ε + E := by
  let Q := shiftedHankelMatrix m b u
  let B := {z | (Q z + (Q z)ᵀ).cutRank X < 2 ^ b * r}
  refine (abs_correlation_le_of_append_of_average (shiftedHankelTarget m b u) T B
    (fun _ => 0) (ε := 0) (fun _ => le_rfl) hε (by simp) ?_).trans ?_
  · intro z hz
    simp only [zero_add, mem_shiftedHankelTarget_append_iff]
    apply abs_le_of_sq_le_sq _ hε
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ (Q z + (Q z)ᵀ).cutRank X)
    refine (sq_correlation_quadForm_mul_le_of_dependsOn (Q z) _ (D := X) ?_).trans
      (hgap.trans ?_)
    · intro x y hxy
      exact hdep (eqOn_append_right_of_eqOn_preimage z
        (fun i hi => hxy i (fun hiX => hx hiX hi)))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_gt hz))
        (sq_nonneg _)
  · rw [zero_add]
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity), mul_comm (_ : ℝ) ((2 : ℝ) ^ (m * b + (m + m - 1 + u)))]
    exact hb

private theorem shiftedHankel_unread {m b u : ℕ}
    {T : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))) → Bool)}
    {R : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    (hdep : DependsOn (· ∈ T) R)
    {γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (r t d : ℕ)
    (hd : d ≤ m * 2 ^ b / 2)
    (hunread : d ≤ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' R)ᶜ.ncard)
    (hsize : (↑(r + t) + m * γ) * (2 : ℝ) ^ b ≤ d)
    (hgap : 2 ≤ ε ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u) T| ≤
      ε + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ t)⁻¹) := by
  obtain ⟨X, hx, he⟩ := exists_subset_card_eq hunread
  have hc : X.ncard + Xᶜ.ncard = m * 2 ^ b := (ncard_add_ncard_compl X).trans (Nat.card_fin _)
  have hb := ncard_bad_shiftedHankel_seeds_le (u := u) X hγ r t (he.symm ▸ hsize)
    (hsize.trans (Nat.cast_le.mpr (by omega)))
  exact shiftedHankel_of_badSeeds hdep X hx hε r hgap hb

private theorem shiftedHankel_unread_mul {m b u : ℕ}
    {T : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))) → Bool)}
    {R : Set (Fin (m * 2 ^ b + (m * b + (m + m - 1 + u))))}
    (hdep : DependsOn (· ∈ T) R) {ε : ℝ} (hε : 0 ≤ ε) (r t d : ℕ)
    (hd : d ≤ m * 2 ^ b / 2)
    (hunread : d ≤ (Fin.castAdd (m * b + (m + m - 1 + u)) ⁻¹' R)ᶜ.ncard)
    (hsize : (2 * (r + t) : ℝ) * (2 : ℝ) ^ b ≤ d)
    (hgap : 2 ≤ ε ^ 2 * 2 ^ (2 ^ b * r)) :
    |correlation (shiftedHankelTarget m b u) T| ≤
      ε + 2 ^ b * (2 * Real.exp (-((r + t : ℕ) : ℝ) / 4) + (2 ^ t)⁻¹) := by
  obtain ⟨X, hx, he⟩ := exists_subset_card_eq hunread
  have hc : X.ncard + Xᶜ.ncard = m * 2 ^ b := (ncard_add_ncard_compl X).trans (Nat.card_fin _)
  have hsize' : 2 * (r + t) * 2 ^ b ≤ d := by exact_mod_cast hsize
  have hb := ncard_bad_shiftedHankel_seeds_mul_le (u := u) X r t (he.symm ▸ hsize')
    (hsize'.trans (by omega))
  exact shiftedHankel_of_badSeeds hdep X hx hε r hgap hb

private theorem exists_data_bisection {n k w r : ℕ} {σ : Signature}
    (c : Circuit σ ((n + k) + w) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (π : Layout (Compiler.Vertex c))
    (hr : r ≤ (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).read).ncard) :
    ∃ L : Set (Compiler.Vertex c),
      (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L).ncard = r ∧
      ((Compiler.graph c).edgeCut L).ncard ≤ (Compiler.graph c).width π := by
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  let D : Network Bool (Fin n) (Compiler.Vertex c) (Compiler.Edge c) :=
    (N.reindex finSumFinEquiv.symm).hide
  have hsite (v) : (D.readAt v).ncard ≤ 1 := by
    refine (Network.ncard_readAt_hide_le _ v).trans ?_
    rw [Network.ncard_readAt_reindex]
    exact Compiler.ncard_readAt_hiddenNetwork_le c I (fun _ => Acc) v
  obtain ⟨t, -, ht⟩ := D.exists_ncard_readIn_initial_eq π hsite (k := r) hr
  exact ⟨π.initial t, ht, (Compiler.graph c).ncard_frontier_le_width π t⟩

private theorem exists_rows_of_le {b N M : ℕ}
    (hN : (2 ^ b + b + 2) * (M + (2 ^ b + b + 2)) ≤ N) :
    let m := N / (2 ^ b + b + 2)
    let u := N - (m * 2 ^ b + (m * b + (m + m - 1)))
    M ≤ m ∧ u ≤ m := by
  intro m u
  have hp : 0 < 2 ^ b + b + 2 := Nat.succ_pos _
  rw [Nat.mul_comm] at hN
  have hm : M + (2 ^ b + b + 2) ≤ m := (Nat.le_div_iff_mul_le hp).mpr hN
  have ht := Nat.mod_lt N hp
  have he : m * (2 ^ b + b + 2) + N % (2 ^ b + b + 2) = N := Nat.div_add_mod' _ _
  rw [Nat.mul_add, Nat.mul_add] at he
  omega


private theorem shift_bits_suffice {d p : ℕ} (hd : d ≤ 2 ^ p) :
    600000 * d * ((24 + 2 * p) + 3) ≤ 2 ^ (24 + 2 * p) := by
  have hb : (24 + 2 * p) + 3 ≤ 27 * 2 ^ p := by
    have : p < 2 ^ p := Nat.lt_two_pow_self
    omega
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 600000 hd) hb) ?_
  rw [Nat.pow_add, Nat.two_mul, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_right_comm 600000,
    Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide : 600000 * 27 ≤ 2 ^ 24)

private theorem witness_rank_budget {l m B w : ℕ} (hm : 100000000 ≤ m)
    (hB : 600000 ≤ B) (hl : 3000000 * l ≤ m)
    (hw : (w : ℝ) ≤ 4999989 / 10000000 * ((m * B : ℕ) : ℝ)) :
    w + 2 * l ≤ B * (m / 2 - 3 * l) := by
  have hr : m ≤ 2 * (m / 2 - 3 * l) + 6 * l + 1 := by omega
  have h : 10000000 * w ≤ 4999989 * (m * B) := by
    exact_mod_cast (show (10000000 : ℝ) * w ≤ 4999989 * ((m * B : ℕ) : ℝ) by linarith)
  linarith only [h, Nat.mul_le_mul_right B hr, Nat.mul_le_mul_right B hl,
    Nat.mul_le_mul_right B hm, Nat.mul_le_mul_right l hB, Nat.zero_le B]

private theorem witness_rank_budget_split {l m B w : ℕ} (hm : 100000000 ≤ m)
    (hB : 600000 ≤ B) (hl : 3000000 * l ≤ m)
    (hw : (w : ℝ) ≤ 4999989 / 10000000 * ((m * B : ℕ) : ℝ)) :
    w + 2 * l ≤ B * (m / 2 - 3 * l - (m / 100000000 + 1)) := by
  let q := m / 100000000 + 1
  have hq : 100000000 * q ≤ m + 100000000 := by
    unfold q
    have := Nat.div_mul_le_self m 100000000
    omega
  have hr : m ≤ 2 * (m / 2 - 3 * l - q) + 6 * l + 2 * q + 1 := by omega
  have h : 10000000 * w ≤ 4999989 * (m * B) := by
    exact_mod_cast (show (10000000 : ℝ) * w ≤ 4999989 * ((m * B : ℕ) : ℝ) by linarith)
  linarith only [h, Nat.mul_le_mul_right B hr, Nat.mul_le_mul_right B hl,
    Nat.mul_le_mul_right B hm, Nat.mul_le_mul_right l hB,
    Nat.mul_le_mul_right B hq, Nat.zero_le B]

private theorem witness_sizes {m l b : ℕ} {γ : ℝ}
    (hl : 3000000 * l ≤ m) (hu : m * γ ≤ 2 * (l : ℝ)) :
    5 * l * 2 ^ b ≤ m * 2 ^ b / 2 ∧
    (↑(2 * l + l) + m * γ) * (2 : ℝ) ^ b ≤ (↑(5 * l * 2 ^ b : ℕ) : ℝ) ∧
    (↑(m / 2 - 3 * l + l) + m * γ) * (2 : ℝ) ^ b ≤ (↑(m * 2 ^ b / 2 : ℕ) : ℝ) := by
  have hh : m / 2 * 2 ^ b ≤ m * 2 ^ b / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  refine ⟨(Nat.mul_le_mul_right _ (show 5 * l ≤ m / 2 by omega)).trans hh, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine le_trans ?_ (Nat.cast_le.mpr hh)
    have he : ((m / 2 - 3 * l + l : ℕ) : ℝ) + 2 * l = ((m / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show m / 2 - 3 * l + l + 2 * l = m / 2 by omega)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (le_trans (add_le_add_right hu _) he.le) (by positivity)

private theorem witness_sizes_split {m l b : ℕ} (hm : 100000000 ≤ m)
    (hl : 3000000 * l ≤ m) :
    let q := m / 100000000 + 1
    5 * l * 2 ^ b ≤ m * 2 ^ b / 2 ∧
    (2 * (l + l) : ℝ) * (2 : ℝ) ^ b ≤ (↑(5 * l * 2 ^ b : ℕ) : ℝ) ∧
    (↑(m / 2 - 3 * l - q + l) + m * (1 / 100000000 : ℝ)) * (2 : ℝ) ^ b ≤
      (↑(m * 2 ^ b / 2 : ℕ) : ℝ) := by
  intro q
  have hq : 100000000 * q ≤ m + 100000000 := by
    unfold q
    have := Nat.div_mul_le_self m 100000000
    omega
  have hq' : (m : ℝ) / 100000000 < q := by
    unfold q
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 100000000)]
    exact_mod_cast (show m < (m / 100000000 + 1) * 100000000 by
      have := Nat.mod_lt m (by decide : 0 < 100000000)
      omega)
  have hsub : 3 * l + q ≤ m / 2 := by omega
  have hh : m / 2 * 2 ^ b ≤ m * 2 ^ b / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  refine ⟨(Nat.mul_le_mul_right _ (show 5 * l ≤ m / 2 by omega)).trans hh, ?_, ?_⟩
  · push_cast
    ring_nf
    nlinarith only [show 0 ≤ (l : ℝ) * (2 : ℝ) ^ b by positivity]
  · refine le_trans ?_ (Nat.cast_le.mpr hh)
    have he : (m / 2 - 3 * l - q + l : ℕ) + 2 * l + q = m / 2 := by omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have he' : ((m / 2 - 3 * l - q + l : ℕ) : ℝ) + 2 * l + q = (m / 2 : ℕ) := by
      exact_mod_cast he
    linarith

private theorem two_rpow_shift_mul (b c : ℕ) (y : ℝ) :
    (2 : ℝ) ^ (y - (b + c : ℝ)) * ((2 : ℝ) ^ b * (2 : ℝ) ^ c) = 2 ^ y := by
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_natCast, Real.rpow_natCast, div_mul_cancel₀ _ (by positivity)]

private theorem inv_two_pow_le_mul (b l : ℕ) :
    (2 ^ l : ℝ)⁻¹ ≤ 2 ^ b * (2 ^ l : ℝ)⁻¹ :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

private theorem inv_two_pow_le_rpow {l : ℕ} {z : ℝ} (h : -(l : ℝ) ≤ z) :
    (2 ^ l : ℝ)⁻¹ ≤ (2 : ℝ) ^ z := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem witness_error {m b N l : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 4)
    (hl : m * γ ≤ 2 * (l : ℝ)) (hm : 2 * (b + 2 : ℝ) ≤ γ ^ 2 * m)
    (hN : (N : ℝ) ≤ 3 / 2 * ((2 : ℝ) ^ b * m)) :
    (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp (-2 * m * γ ^ 2) + (2 ^ l)⁻¹) ≤
      (2 : ℝ) ^ (-(γ ^ 2 / 2 ^ b) * N) := by
  let y : ℝ := -(γ ^ 2 / 2 ^ b) * N
  have hy : -(3 / 2 * (γ ^ 2 * m)) ≤ y := by
    unfold y
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hN (sq_nonneg γ)]
  have hz : y - ((b : ℝ) + 2) ≤ 0 := by
    unfold y
    rw [neg_mul]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  have ha := inv_two_pow_le_rpow (l := l) (z := y - (b + 2 : ℝ)) (by
    linarith only [hm, hy, hl, mul_le_mul_of_nonneg_right hγ' (show 0 ≤ γ * m by positivity)])
  have hb : Real.exp (-2 * m * γ ^ 2) ≤ (2 : ℝ) ^ (y - (b + 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    linarith only [hy, hm, mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)) hz]
  have he : (2 : ℝ) ^ (y - (b + 2 : ℝ)) * (2 ^ b * 2 ^ 2) = 2 ^ y := by
    simpa using two_rpow_shift_mul b 2 y
  change _ ≤ (2 : ℝ) ^ y
  have htop := inv_two_pow_le_mul b l
  linarith only [htop, he, mul_le_mul_of_nonneg_left ha (show 0 ≤ (2 : ℝ) ^ b by positivity),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (2 : ℝ) ^ b by positivity)]

private theorem witness_error_split {m b N l : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hγmax : γ ≤ 1 / 3000000) (hl : m * γ ≤ 2 * (l : ℝ))
    (hsparse : 5 * (b + 3 : ℝ) ≤ γ * m)
    (hbalanced : 2 * (b + 3 : ℝ) ≤ (1 / 100000000 : ℝ) ^ 2 * m)
    (hN : (N : ℝ) ≤ 3 / 2 * ((2 : ℝ) ^ b * m)) :
    (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp (-(l : ℝ) / 2) + (2 ^ l)⁻¹ +
      2 * Real.exp (-2 * m * (1 / 100000000 : ℝ) ^ 2)) ≤
        (2 : ℝ) ^ (-((γ / 10000000000) / 2 ^ b) * N) := by
  let y : ℝ := -((γ / 10000000000) / 2 ^ b) * N
  have hy : -(γ * m / 5000000000) ≤ y := by
    unfold y
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hN (show 0 ≤ γ / 10000000000 by positivity)
    ring_nf at h ⊢
    nlinarith only [h, (show 0 ≤ γ * (m : ℝ) * (2 : ℝ) ^ b by positivity)]
  have hz : y - ((b : ℝ) + 3) ≤ 0 := by
    unfold y
    rw [neg_mul]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  have ha := inv_two_pow_le_rpow (l := l) (z := y - (b + 3 : ℝ)) (by linarith)
  have hu : Real.exp (-(l : ℝ) / 2) ≤ (2 : ℝ) ^ (y - (b + 3 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    have hlog := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)) hz
    linarith
  have hb : Real.exp (-2 * m * (1 / 100000000 : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (y - (b + 3 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp]
    have hlog := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)) hz
    nlinarith
  have he : (2 : ℝ) ^ (y - (b + 3 : ℝ)) * (2 ^ b * 2 ^ 3) = 2 ^ y := by
    simpa using two_rpow_shift_mul b 3 y
  change _ ≤ (2 : ℝ) ^ y
  have htop := inv_two_pow_le_mul b l
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ (2 : ℝ) ^ b by positivity)
  have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ (2 : ℝ) ^ b by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ (2 : ℝ) ^ b by positivity)
  calc
    _ ≤ 2 ^ b * (2 ^ l : ℝ)⁻¹ + 2 ^ b *
        (2 * Real.exp (-(l : ℝ) / 2) + (2 ^ l)⁻¹ +
          2 * Real.exp (-2 * m * (1 / 100000000 : ℝ) ^ 2)) := by
            simpa only [add_comm] using add_le_add_right htop
              (2 ^ b * (2 * Real.exp (-(l : ℝ) / 2) + (2 ^ l)⁻¹ +
                2 * Real.exp (-2 * m * (1 / 100000000 : ℝ) ^ 2)))
    _ = 2 * (2 ^ b * (2 ^ l : ℝ)⁻¹) +
        2 * (2 ^ b * Real.exp (-(l : ℝ) / 2)) +
        2 * (2 ^ b * Real.exp (-2 * m * (1 / 100000000 : ℝ) ^ 2)) := by ring
    _ ≤ 6 * (2 ^ b * (2 : ℝ) ^ (y - (b + 3 : ℝ))) := by linarith
    _ ≤ 8 * (2 ^ b * (2 : ℝ) ^ (y - (b + 3 : ℝ))) := by
      nlinarith only [show 0 ≤ 2 ^ b * (2 : ℝ) ^ (y - (b + 3 : ℝ)) by positivity]
    _ = (2 : ℝ) ^ (y - (b + 3 : ℝ)) * (2 ^ b * 2 ^ 3) := by ring
    _ = 2 ^ y := he

private theorem eventually_witness_cut {d : ℕ} (hd : 1 ≤ d) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (k w a s : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ ((n + k) + w) 1), c.FanInAtMost 2 →
      s ≤ K * (n + k) → c.size ≤ s + 2 + (s + ((n + k) + w)) * 4 →
      (Compiler.graph c).cycleRank + (Compiler.hiddenNetwork c I fun _ => Acc).read.ncard + w ≤
        s + 1 + Nat.log 2 d →
      (d : ℝ) * ((s : ℝ) - w - ↑(n + k : ℕ)) ≤ 90001 / 50000 * ↑(n + k : ℕ) →
      600000 * d * k ≤ n → (d : ℝ) * a ≤ (n : ℝ) / 600000 → a ≤ n / 2 →
      (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).read)ᶜ.ncard < a →
      ∃ L : Set (Compiler.Vertex c),
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L).ncard = n / 2 ∧
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3 : ℕ) ≤
          (4999989 / 10000000 : ℝ) * n := by
  filter_upwards [eventually_witness_width hd (2 * (37 * K + 48)),
    eventually_ge_atTop (Nat.log 2 d + 1)] with n hw hn
  intro k w a s σ I Acc c hfan hK ht hc hs hk ha hhalf hmiss
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  let R := Fin.castAdd k ⁻¹' N.read
  have hi : R.ncard ≤ N.read.ncard := Set.ncard_le_ncard_of_injOn (Fin.castAdd k)
    (fun _ h => h) (Fin.castAdd_injective n k).injOn
  have hr : R.ncard + Rᶜ.ncard = n := (ncard_add_ncard_compl R).trans (Nat.card_fin _)
  change Rᶜ.ncard < a at hmiss
  change (Compiler.graph c).cycleRank + N.read.ncard + w ≤ s + 1 + Nat.log 2 d at hc
  have hV : (Compiler.graph c).cycleRank + Nat.card (Compiler.Vertex c) ≤
      2 * (37 * K + 48) * n := by
    have hk0 := Nat.mul_le_mul_right k (show 1 ≤ 600000 * d by omega)
    rw [mul_comm 2, mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left (37 * K + 48) (show n + k ≤ 2 * n by omega))
    have hv := Compiler.card_vertex_le hfan
    have hi := c.innerSize_le_size
    rw [add_mul, mul_assoc]
    omega
  have hk' : (d : ℝ) * (↑(n + k : ℕ) - (n : ℝ)) ≤ (n : ℝ) / 600000 := by
    have ht : (600000 : ℝ) * d * k ≤ n := by exact_mod_cast hk
    rw [Nat.cast_add]
    linarith
  obtain ⟨π, hπ⟩ := hw _ _ (Compiler.graph c) (Compiler.connected c) Compiler.loopless
    (Compiler.maxDegreeLE le_rfl hfan) s (n + k) a w (by omega) hV hs hk' ha
  obtain ⟨L, hl, hw'⟩ := exists_data_bisection c I Acc π (r := n / 2) (by
    change n / 2 ≤ R.ncard
    omega)
  exact ⟨L, hl, le_trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right d (Nat.add_le_add_right hw' 1)) d) 3)) hπ⟩

private theorem witness_seed_budget {m b u d : ℕ} (hu : u ≤ m)
    (hb : 600000 * d * (b + 3) ≤ 2 ^ b) :
    600000 * d * (m * b + (m + m - 1 + u)) ≤ m * 2 ^ b := by
  have h : m * b + (m + m - 1 + u) ≤ m * (b + 3) := by rw [Nat.mul_add]; omega
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hb

private theorem witness_gap {w r l : ℕ} (hw : w + 2 * l ≤ r) :
    (2 : ℝ) ^ w ≤ ((2 ^ l : ℝ)⁻¹) ^ 2 * 2 ^ r := by
  rw [inv_pow, ← pow_mul, inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add, mul_comm l]
  exact pow_le_pow_right₀ (by norm_num) hw

private theorem witness_scale {m b d : ℕ} {γ : ℝ} (hd : 1 ≤ d) (hγ : 0 < γ)
    (he : (d : ℝ) * γ = 1 / 3000000) (hm : 2 ≤ γ * m) :
    let l := ⌊γ * m⌋₊
    1 ≤ l ∧ 3000000 * l ≤ m ∧ m * γ ≤ 2 * (l : ℝ) ∧
      (d : ℝ) * ↑(5 * l * 2 ^ b : ℕ) ≤ (↑(m * 2 ^ b : ℕ) : ℝ) / 600000 := by
  intro l
  have hlo : (l : ℝ) ≤ γ * m := Nat.floor_le (mul_nonneg hγ.le (Nat.cast_nonneg m))
  have hhi : γ * m < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdl : (d : ℝ) * l ≤ (m : ℝ) / 3000000 := by
    linarith only [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg d),
      congrArg (· * (m : ℝ)) he]
  refine ⟨?_, ?_, by linarith only [hhi, hm], ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ l by linarith only [hhi, hm])
  · exact_mod_cast (show (3000000 : ℝ) * l ≤ m by
      linarith only [hdl, mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg l)])
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right hdl (show 0 ≤ (2 : ℝ) ^ b by positivity)]

private theorem witness_row_setup {d b m u N : ℕ} {γ : ℝ} (hd : 1 ≤ d)
    (hb : 600000 * d * (b + 3) ≤ 2 ^ b) (hu : u ≤ m)
    (hNdef : N = m * 2 ^ b + (m * b + (m + m - 1 + u)))
    (hγ : 0 < γ) (he : (d : ℝ) * γ = 1 / 3000000) (hmγ : 2 ≤ γ * m) :
    let l := ⌊γ * m⌋₊
    let k := m * b + (m + m - 1 + u)
    600000 * d * k ≤ m * 2 ^ b ∧ 600000 ≤ 2 ^ b ∧
      (N : ℝ) ≤ 3 / 2 * ((2 : ℝ) ^ b * m) ∧
      1 ≤ l ∧ 3000000 * l ≤ m ∧ m * γ ≤ 2 * (l : ℝ) ∧
        (d : ℝ) * ↑(5 * l * 2 ^ b : ℕ) ≤ (↑(m * 2 ^ b : ℕ) : ℝ) / 600000 := by
  dsimp only
  let k := m * b + (m + m - 1 + u)
  have hk : 600000 * d * k ≤ m * 2 ^ b := witness_seed_budget hu hb
  have hB : 600000 ≤ 2 ^ b := by
    have h := Nat.mul_le_mul_left 600000 hd
    exact le_trans (by omega) ((Nat.le_mul_of_pos_right _ (by omega : 0 < b + 3)).trans hb)
  have hN : (N : ℝ) ≤ 3 / 2 * ((2 : ℝ) ^ b * m) := by
    have hk' : 2 * k ≤ m * 2 ^ b := (Nat.mul_le_mul_right k (by omega)).trans hk
    have hr : (2 : ℝ) * k ≤ m * (2 : ℝ) ^ b := by exact_mod_cast hk'
    rw [hNdef]
    change (↑(m * 2 ^ b + k : ℕ) : ℝ) ≤ _
    push_cast
    linarith
  exact ⟨hk, hB, hN, witness_scale (b := b) hd hγ he hmγ⟩

private theorem eventually_witness_rows {d b : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (hb : 600000 * d * (b + 3) ≤ 2 ^ b) :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℕ, u ≤ m →
      let N := m * 2 ^ b + (m * b + (m + m - 1 + u))
      ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
        (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
        c.multiarySize ≤ K * N →
        (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
        ∀ δ : ℝ,
        (∑ x : Fin N → Bool,
          (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
            δ * 2 ^ N →
        |correlation (shiftedHankelTarget m b u)
          {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
            2 * δ + (2 : ℝ) ^ (-(((1 / 3000000 : ℝ) / d) ^ 2 / 2 ^ b) * N) := by
  let γ : ℝ := (1 / 3000000) / d
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ : 0 < γ := div_pos (by norm_num) (zero_lt_one.trans_le hd')
  have he : (d : ℝ) * γ = 1 / 3000000 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by linarith : (d : ℝ) ≠ 0)
  have hγ' : γ ≤ 1 / 4 := by linarith only [he, mul_le_mul_of_nonneg_right hd' hγ.le]
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_witness_cut.{v} hd K)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 100000000,
    eventually_const_le_mul 2 hγ, eventually_const_le_mul (2 * (b + 2 : ℝ))
      (show 0 < γ ^ 2 by positivity)] with m hm hm' hmγ hmγ'
  intro u hu N w σ I Acc C hf hK hs δ ht
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).trans ht) (by positivity)
  obtain ⟨c, heval, hf', hmulti, htotal⟩ := C.exists_eval_eq_multiarySize_size_le I
  have hfan := hf' 2 hf
  rw [← heval] at ht ⊢
  let l := ⌊γ * m⌋₊
  let k := m * b + (m + m - 1 + u)
  obtain ⟨hk, hB, hN, hl, hlow, hu', ha⟩ :=
    witness_row_setup hd hb hu rfl hγ he hmγ
  obtain ⟨hhalf, hsmall, hlarge⟩ := witness_sizes (b := b) hlow hu'
  have hq : 0 ≤ (2 ^ l : ℝ)⁻¹ := by positivity
  refine le_trans ?_ (add_le_add le_rfl (witness_error hγ hγ' hu' hmγ' hN))
  let A := Compiler.hiddenNetwork c I fun _ => Acc
  have hg := witness_gap (w := 1) (l := l) (r := 2 ^ b * (2 * l)) (by
    have hh := Nat.mul_le_mul_right (2 * l) hB
    change 1 ≤ l at hl
    omega)
  rcases correlation_or_cycleRank_of_witnessTail c I Acc hfan (shiftedHankelTarget m b u) d hd ht
    with hbias | hcycle
  · have hdep : DependsOn (fun x : Fin N → Bool => x ∈ (∅ : Set _)) ∅ := fun _ _ _ => rfl
    have H := shiftedHankel_unread (m := m) (b := b) (u := u) hdep hγ.le hq (2 * l) l _
      hhalf (by simpa using hhalf.trans (Nat.div_le_self _ _)) hsmall (by simpa using hg)
    exact hbias.trans ((add_le_add H le_rfl).trans_eq (add_comm _ _))
  by_cases hr : 5 * l * 2 ^ b ≤ (Fin.castAdd k ⁻¹' A.read)ᶜ.ncard
  · have H := shiftedHankel_unread (m := m) (b := b) (u := u) A.dependsOn_read
      hγ.le hq (2 * l) l _ hhalf hr hsmall (by simpa using hg)
    simp only [A, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one] at H
    exact H.trans (le_add_of_nonneg_left (by positivity))
  have hmB : M ≤ m * 2 ^ b := hm.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at htotal
  obtain ⟨L, hL, hw⟩ := hM _ hmB k w _ C.multiarySize σ I Acc c hfan hK htotal
    (hcycle.trans (by omega)) hs hk ha hhalf (lt_of_not_ge hr)
  let D := Fin.castAdd k ⁻¹' A.readIn L
  have hc : D.ncard + Dᶜ.ncard = m * 2 ^ b := (ncard_add_ncard_compl D).trans (Nat.card_fin _)
  change D.ncard = m * 2 ^ b / 2 at hL
  rw [← add_assoc (2 * δ)]
  exact abs_correlation_shiftedHankelTarget_le_of_witnessTail_atCut c I Acc L hγ.le hq
    (m / 2 - 3 * l) l hd (hlarge.trans (Nat.cast_le.mpr hL.ge))
    (hlarge.trans (Nat.cast_le.mpr (show m * 2 ^ b / 2 ≤ Dᶜ.ncard by omega))) ht
    (witness_gap (witness_rank_budget hm' hB hlow hw))


private theorem eventually_witness_rows_linearDegreeRate {d b : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (hb : 600000 * d * (b + 3) ≤ 2 ^ b) :
    ∀ᶠ m : ℕ in atTop, ∀ u : ℕ, u ≤ m →
      let N := m * 2 ^ b + (m * b + (m + m - 1 + u))
      ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
        (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
        c.multiarySize ≤ K * N →
        (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
        ∀ δ : ℝ,
        (∑ x : Fin N → Bool,
          (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
            δ * 2 ^ N →
        |correlation (shiftedHankelTarget m b u)
          {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
            2 * δ + (2 : ℝ) ^
              ((-((((1 / 3000000 : ℝ) / d) / 10000000000) / 2 ^ b)) * N) := by
  let γ : ℝ := (1 / 3000000) / d
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hγ : 0 < γ := div_pos (by norm_num) (zero_lt_one.trans_le hd')
  have he : (d : ℝ) * γ = 1 / 3000000 := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by linarith : (d : ℝ) ≠ 0)
  have hγmax : γ ≤ 1 / 3000000 := by
    linarith only [he, mul_le_mul_of_nonneg_right hd' hγ.le]
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_witness_cut.{v} hd K)
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop 100000000,
    eventually_const_le_mul 2 hγ, eventually_const_le_mul (5 * (b + 3 : ℝ)) hγ,
    eventually_const_le_mul (2 * (b + 3 : ℝ))
      (show 0 < (1 / 100000000 : ℝ) ^ 2 by positivity)] with m hm hm' hmγ hmsparse hmbalanced
  intro u hu N w σ I Acc C hf hK hs δ ht
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).trans ht) (by positivity)
  obtain ⟨c, heval, hf', hmulti, htotal⟩ := C.exists_eval_eq_multiarySize_size_le I
  have hfan := hf' 2 hf
  rw [← heval] at ht ⊢
  let l := ⌊γ * m⌋₊
  let k := m * b + (m + m - 1 + u)
  obtain ⟨hk, hB, hN, hl, hlow, hu', ha⟩ :=
    witness_row_setup hd hb hu rfl hγ he hmγ
  obtain ⟨hhalf, hsmall, hlarge⟩ := witness_sizes_split (b := b) hm' hlow
  have hq : 0 ≤ (2 ^ l : ℝ)⁻¹ := by positivity
  refine le_trans ?_ (add_le_add le_rfl
    (witness_error_split hγ hγmax hu' hmsparse hmbalanced hN))
  let A := Compiler.hiddenNetwork c I fun _ => Acc
  have hg := witness_gap (w := 1) (l := l) (r := 2 ^ b * l) (by
    have hh := Nat.mul_le_mul_right l hB
    change 1 ≤ l at hl
    omega)
  have hmul : (2 ^ l : ℝ)⁻¹ + 2 ^ b *
      (2 * Real.exp (-((l + l : ℕ) : ℝ) / 4) + (2 ^ l)⁻¹) ≤
      (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp (-(l : ℝ) / 2) + (2 ^ l)⁻¹ +
        2 * Real.exp (-2 * m * (1 / 100000000 : ℝ) ^ 2)) := by
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : -((l + l : ℕ) : ℝ) / 4 = -(l : ℝ) / 2 := by
      push_cast
      ring
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hbal : (2 ^ l : ℝ)⁻¹ + 2 ^ b *
      (2 * Real.exp (-2 * m * (1 / 100000000 : ℝ) ^ 2) + (2 ^ l)⁻¹) ≤
      (2 ^ l : ℝ)⁻¹ + 2 ^ b * (2 * Real.exp (-(l : ℝ) / 2) + (2 ^ l)⁻¹ +
        2 * Real.exp (-2 * m * (1 / 100000000 : ℝ) ^ 2)) := by
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith only [show 0 ≤ 2 * Real.exp (-(l : ℝ) / 2) by positivity]
  rcases correlation_or_cycleRank_of_witnessTail c I Acc hfan (shiftedHankelTarget m b u) d hd ht
    with hbias | hcycle
  · have hdep : DependsOn (fun x : Fin N → Bool => x ∈ (∅ : Set _)) ∅ := fun _ _ _ => rfl
    have H := shiftedHankel_unread_mul (m := m) (b := b) (u := u) hdep hq l l _
      hhalf (by simpa using hhalf.trans (Nat.div_le_self _ _)) hsmall (by simpa using hg)
    exact hbias.trans ((add_le_add (H.trans hmul) le_rfl).trans_eq (add_comm _ _))
  by_cases hr : 5 * l * 2 ^ b ≤ (Fin.castAdd k ⁻¹' A.read)ᶜ.ncard
  · have H := shiftedHankel_unread_mul (m := m) (b := b) (u := u) A.dependsOn_read
      hq l l _ hhalf hr hsmall (by simpa using hg)
    simp only [A, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one] at H
    exact (H.trans hmul).trans (le_add_of_nonneg_left (by positivity))
  have hmB : M ≤ m * 2 ^ b := hm.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at htotal
  obtain ⟨L, hL, hw⟩ := hM _ hmB k w _ C.multiarySize σ I Acc c hfan hK htotal
    (hcycle.trans (by omega)) hs hk ha hhalf (lt_of_not_ge hr)
  let D := Fin.castAdd k ⁻¹' A.readIn L
  let q := m / 100000000 + 1
  have hc : D.ncard + Dᶜ.ncard = m * 2 ^ b := (ncard_add_ncard_compl D).trans (Nat.card_fin _)
  change D.ncard = m * 2 ^ b / 2 at hL
  have H := abs_correlation_shiftedHankelTarget_le_of_witnessTail_atCut c I Acc L
    (by norm_num : (0 : ℝ) ≤ 1 / 100000000) hq
    (m / 2 - 3 * l - q) l hd (hlarge.trans (Nat.cast_le.mpr hL.ge))
    (hlarge.trans (Nat.cast_le.mpr (show m * 2 ^ b / 2 ≤ Dᶜ.ncard by omega))) ht
    (witness_gap (witness_rank_budget_split hm' hB hlow hw))
  exact H.trans (by linarith only [hbal])

/-- Number of shift bits per row for the explicit target at witness degree `d`.
The column count rounds `600000 d (27 + 2 ⌈log₂ d⌉)` up to a power of two for positive `d`. -/
@[expose] def witnessShiftBits (d : ℕ) : ℕ :=
  Nat.clog 2 (600000 * d * (24 + 2 * Nat.clog 2 d + 3))

private theorem witnessShiftBits_budget (d : ℕ) :
    600000 * d * (witnessShiftBits d + 3) ≤ 2 ^ witnessShiftBits d := by
  have h : witnessShiftBits d ≤ 24 + 2 * Nat.clog 2 d :=
    Nat.clog_le_of_le_pow (shift_bits_suffice (Nat.le_pow_clog (by decide : 1 < 2) d))
  exact (Nat.mul_le_mul_left (600000 * d) (Nat.add_le_add_right h 3)).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _)

/-- The visible target for degree `d`. Fill every complete row, then pad the suffix. -/
@[expose] def shiftedHankelWitnessFamily (d N : ℕ) : Set (BitString N) :=
  let b := witnessShiftBits d
  let m := N / (2 ^ b + b + 2)
  let u := N - (m * 2 ^ b + (m * b + (m + m - 1)))
  let h : m * 2 ^ b + (m * b + (m + m - 1 + u)) = N := by
    have ht : m * (2 ^ b + b + 2) ≤ N := Nat.div_mul_le_self _ _
    rw [Nat.mul_add, Nat.mul_add] at ht
    omega
  {x | x ∘ Fin.cast h ∈ shiftedHankelTarget m b u}

private theorem eventually_witness_family_of_rows {d b : ℕ} (hd : b = witnessShiftBits d)
    (K : ℕ) (R : ℕ → ℝ)
    (hrows : ∀ᶠ m : ℕ in atTop, ∀ u : ℕ, u ≤ m →
      let N := m * 2 ^ b + (m * b + (m + m - 1 + u))
      ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool) (Acc : Set Bool)
        (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
        c.multiarySize ≤ K * N →
        (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
        ∀ δ : ℝ,
        (∑ x : Fin N → Bool,
          (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
            δ * 2 ^ N →
        |correlation (shiftedHankelTarget m b u)
          {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤ 2 * δ + R N) :
    ∀ᶠ N : ℕ in atTop, ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
      c.multiarySize ≤ K * N →
      (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
      ∀ δ : ℝ,
      (∑ x : Fin N → Bool,
        (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
          δ * 2 ^ N →
      |correlation (shiftedHankelWitnessFamily d N)
        {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤ 2 * δ + R N := by
  subst b
  let b := witnessShiftBits d
  obtain ⟨M, hM⟩ := eventually_atTop.1 hrows
  filter_upwards [eventually_ge_atTop ((2 ^ b + b + 2) * (M + (2 ^ b + b + 2)))] with N hN
  obtain ⟨hm, hu⟩ := exists_rows_of_le hN
  suffices ∀ m u : ℕ, M ≤ m → u ≤ m → ∀ N : ℕ,
      ∀ h : m * 2 ^ b + (m * b + (m + m - 1 + u)) = N,
      ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
        (Acc : Set Bool) (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
        c.multiarySize ≤ K * N →
        (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
        ∀ δ : ℝ,
        (∑ x : Fin N → Bool,
          (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
            δ * 2 ^ N →
        |correlation {x | x ∘ Fin.cast h ∈ shiftedHankelTarget m b u}
          {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤ 2 * δ + R N by
    exact this _ _ hm hu N _
  intro m u hM' hu' n h
  subst n
  simp only [Fin.cast_refl, Function.comp_id, Set.ofPred_mem_eq]
  exact hM m hM' u hu'

/-- For every fixed positive `d`, on all sufficiently large visible lengths, fan-in-two
circuits with at most `min (K N) (w + (1 + 1.80002/d) N)` binary gates have small absolute uniform
correlation after existentially hiding any number of inputs, provided the mean of
`choose (a - 1) d` is small. Here `a` counts accepting witnesses and subtraction saturates
at zero. The mean vanishes for pointwise ambiguity at most `d`. The explicit target depends
on `d`. The linear cap `K` is fixed, the hidden length `w` is arbitrary and unary gates are free. -/
private theorem eventually_abs_correlation_shiftedHankelWitnessFamily_le
    {d : ℕ} (hd : 1 ≤ d) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
      c.multiarySize ≤ K * N →
      (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
      ∀ δ : ℝ,
      (∑ x : Fin N → Bool,
        (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
          δ * 2 ^ N →
      |correlation (shiftedHankelWitnessFamily d N)
        {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        2 * δ + (2 : ℝ) ^ (-(((1 / 3000000 : ℝ) / d) ^ 2 / 2 ^ witnessShiftBits d) * N) := by
  let b := witnessShiftBits d
  have hb : 600000 * d * (b + 3) ≤ 2 ^ b := witnessShiftBits_budget d
  exact eventually_witness_family_of_rows rfl K
    (fun N => (2 : ℝ) ^ (-(((1 / 3000000 : ℝ) / d) ^ 2 / 2 ^ b) * N))
    (eventually_witness_rows hd K hb)

/-- The same explicit witness-family theorem with residual exponent linear rather than quadratic
in `d` before accounting for the shift width. Its exact constant improves the preceding residual
bound for `3334 ≤ d`; the two estimates are combined pointwise below. -/
private theorem eventually_abs_correlation_shiftedHankelWitnessFamily_le_linearDegreeRate
    {d : ℕ} (hd : 1 ≤ d) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
      c.multiarySize ≤ K * N →
      (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N →
      ∀ δ : ℝ,
      (∑ x : Fin N → Bool,
        (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
          δ * 2 ^ N →
      |correlation (shiftedHankelWitnessFamily d N)
        {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        2 * δ + (2 : ℝ) ^ ((-((((1 / 3000000 : ℝ) / d) / 10000000000) /
          2 ^ witnessShiftBits d)) * N) := by
  let b := witnessShiftBits d
  have hb : 600000 * d * (b + 3) ≤ 2 ^ b := witnessShiftBits_budget d
  exact eventually_witness_family_of_rows rfl K
    (fun N => (2 : ℝ) ^
      ((-((((1 / 3000000 : ℝ) / d) / 10000000000) / 2 ^ b)) * N))
    (eventually_witness_rows_linearDegreeRate hd K hb)

/-- The pointwise best of the quadratic- and linear-in-`d` residual estimates for the explicit
witness family. Thus the established small-`d` rate is retained while the asymptotic exponent
improves from order `N / (d^3 log d)` to order `N / (d^2 log d)`. The headline endpoint uses
the exact gate coefficient `1 + 9 / (5d)`; the internal estimates retain a harmless fixed slack. -/
theorem eventually_abs_correlation_shiftedHankelWitnessFamily_le_best
    {d : ℕ} (hd : 1 ≤ d) (K : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (w : ℕ) (σ : Signature.{v}) (I : Interpretation σ Bool)
      (Acc : Set Bool) (c : Circuit σ (N + w) 1), c.FanInAtMost 2 →
      c.multiarySize ≤ K * N →
      (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 9 / 5 * N →
      ∀ δ : ℝ,
      (∑ x : Fin N → Bool,
        (({y : Fin w → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
          δ * 2 ^ N →
      |correlation (shiftedHankelWitnessFamily d N)
        {x | ∃ y : Fin w → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        min
          (2 * δ + (2 : ℝ) ^
            (-(((1 / 3000000 : ℝ) / d) ^ 2 / 2 ^ witnessShiftBits d) * N))
          (2 * δ + (2 : ℝ) ^
            ((-((((1 / 3000000 : ℝ) / d) / 10000000000) /
              2 ^ witnessShiftBits d)) * N)) := by
  filter_upwards [eventually_abs_correlation_shiftedHankelWitnessFamily_le hd K,
    eventually_abs_correlation_shiftedHankelWitnessFamily_le_linearDegreeRate hd K]
      with N hquadratic hlinear
  intro w σ I Acc c hf hK hs δ ht
  have hs' : (d : ℝ) * ((c.multiarySize : ℝ) - w - N) ≤ 90001 / 50000 * N := by
    linarith [Nat.cast_nonneg (α := ℝ) N]
  exact le_min (hquadratic w σ I Acc c hf hK hs' δ ht)
    (hlinear w σ I Acc c hf hK hs' δ ht)

end Cslib.Circuits.Frontier
