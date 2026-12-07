/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `AC⁰` lower bound for `k`-clique (after Rossman 2008)

This module completes the formalization of Rossman's unconditional constant-depth circuit lower
bound for `k`-clique [Rossman2008], assembling the multi-layer `SignedPairDNF` approximation from
`Approximation.lean` with:

1. **Elementary asymptotic helpers** (`exists_rpow_neg_le`, `exists_rpow_exp_neg_le`) and
   asymptotic parameter instantiation (`exists_paramsLayerBudget`) showing that every condition in
   `ParamsLayerBudget` holds uniformly for all sufficiently large `n` and all circuits of size at
   most `n ^ ((k + 1) / 4 - η)`.
2. **Vertex-subsample weight concentration** (`bernProb_card_dev_ge`, `weight_concentrates`):
   under `U_d ~ Bernoulli(Q)` with `Q = n ^ (-d * βStep)` (`d * βStep < 1`), the normalized
   `k`-subset weight `(#U_d).choose k / (n.choose k * Q ^ k)` concentrates in `L¹` around `1`.
3. **Final `SignedPairDNF` indistinguishability and main lower bounds**:
   * `rossman_avg_distinguish_le`: average-case indistinguishability on `G(n, n ^ (-2 / (k - 1)))`
     versus `G(n, n ^ (-2 / (k - 1))) ∪ K_k` for any depth-`d` `Unbounded.signature` circuit of
     size `≤ n ^ ((k + 1) / 4 - η)`.
   * `clique_size_lower_bound`: unconditional worst-case size lower bound
     `(n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) < (C.size : ℝ)` for `k ≥ 3`, `d : ℕ`, `η > 0`, and
     sufficiently large `n`.
   * `cliqueTwoCircuit` / `clique_two_depth_one_size_one`: concrete 1-gate, AND/OR-depth-1 circuit
     computing `clique n 2`, establishing sharpness of the `k ≥ 3` threshold.

## Model and conventions

Formalization after [Rossman2008]:

* **Circuit model & size**: canonical unbounded fan-in Boolean DAGs
  `Circuit Unbounded.signature (edgeCount n) 1` (`Cslib.Circuits.Boolean.Unbounded`), with
  `C.size` counting all internal gates (AND, OR, NOT).
* **Depth measure**: `C.depthWith Unbounded.andOrCost` (counting AND/OR layers while charging
  `NOT` gates `0`).
* **Graph encoding & distributions**: `n`-vertex simple graphs encoded as `BitString (edgeCount n)`
  via `toBitString` / `toBitString_edgeEquiv`; `G(n, n ^ (-2 / (k - 1)))` via `bernProb univ` /
  `bernExpect univ` (`BernoulliSubset`) at `p = n ^ (-cliqueAlpha k)`, and planted `k`-clique via
  `sliceProb univ k` over `plantClique G X`.
* **Parameter schedules**: width schedules (`widthAt`, `rRaw`, `rPosMax`), subsampling/spread
  exponents (`βStep`, `ε_γ`, `ε_sh`, `δ`, `s`, `m` in `ParamSetup`), and asymptotic thresholds
  (`∀ᶠ n in Filter.atTop`) are constructed for arbitrary `k ≥ 3`, `d : ℕ`, `η > 0`, `ε > 0`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.cliqueTwoCircuit`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.rossman_avg_distinguish_le`.
* `Cslib.Circuits.Boolean.RossmanClique.clique_size_lower_bound`.
* `Cslib.Circuits.Boolean.RossmanClique.clique_two_depth_one_size_one`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Filter Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean

/-! ### Section 1: Elementary asymptotic and binomial helpers -/

/-- For any `C ≥ 0`, `a > 0`, `t > 0`, `C * n ^ (-a) ≤ t` for all sufficiently large `n`. -/
private theorem exists_rpow_neg_le {C a t : ℝ} (_hC : 0 ≤ C) (ha : 0 < a) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ (-a) ≤ t := by
  set M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨Nat.ceil ((M / t) ^ (1 / a)) + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hceil : (M / t) ^ (1 / a) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((M / t) ^ (1 / a)) ≤ n))
  have hpow : M / t ≤ (n : ℝ) ^ a := by
    have h1 := Real.rpow_le_rpow (by positivity) hceil ha.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one] at h1
    exact h1
  have hmul : M ≤ t * (n : ℝ) ^ a := by rw [mul_comm]; exact (div_le_iff₀ ht).mp hpow
  have hinv : (n : ℝ) ^ a * (n : ℝ) ^ (-a) = 1 := by
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  calc C * (n : ℝ) ^ (-a) ≤ M * (n : ℝ) ^ (-a) :=
        mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg hn_pos.le _)
    _ ≤ (t * (n : ℝ) ^ a) * (n : ℝ) ^ (-a) :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le _)
    _ = t * ((n : ℝ) ^ a * (n : ℝ) ^ (-a)) := by ring
    _ = t := by rw [hinv, mul_one]

/-- For any `M` and `a > 0`, `M ≤ n ^ a` for all sufficiently large `n`. -/
private theorem exists_rpow_pos_ge (M : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ (n : ℝ) ^ a := by
  obtain ⟨N, hN⟩ := exists_rpow_neg_le (C := max M 1) (le_trans zero_le_one (le_max_right M 1)) ha
    zero_lt_one
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1 := hN n (le_of_max_le_left hn)
  have hinv : (n : ℝ) ^ (-a) * (n : ℝ) ^ a = 1 := by
    rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
  calc M ≤ max M 1 := le_max_left M 1
    _ = max M 1 * ((n : ℝ) ^ (-a) * (n : ℝ) ^ a) := by rw [hinv, mul_one]
    _ = (max M 1 * (n : ℝ) ^ (-a)) * (n : ℝ) ^ a := by ring
    _ ≤ 1 * (n : ℝ) ^ a := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ a := one_mul _

/-- For `y > 0` and any `K : ℕ`, `exp (-y) ≤ K! / y ^ K`. -/
private theorem exp_neg_le_factorial_div_pow {y : ℝ} (hy : 0 < y) (K : ℕ) :
    Real.exp (-y) ≤ (K.factorial : ℝ) / y ^ K := by
  have hsum : y ^ K / (K.factorial : ℝ) ≤ Real.exp y := by
    calc y ^ K / (K.factorial : ℝ)
        ≤ ∑ i ∈ range (K + 1), y ^ i / (i.factorial : ℝ) :=
          single_le_sum (f := fun i => y ^ i / (i.factorial : ℝ)) (fun _ _ => by positivity)
            (mem_range.mpr (Nat.lt_succ_self K))
      _ ≤ Real.exp y := Real.sum_le_exp_of_nonneg hy.le (K + 1)
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hy K)]
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr (Real.exp_pos y)).le
  rw [inv_mul_cancel₀ (Real.exp_ne_zero y)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_pos.mpr (Nat.factorial_pos K)).le
  have hfac : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  have hrew : (Real.exp y)⁻¹ * (y ^ K / (K.factorial : ℝ)) * (K.factorial : ℝ) =
      (Real.exp y)⁻¹ * y ^ K := by field_simp [hfac]
  linarith

/-- For `C ≥ 0`, `c₁ > 0`, `a > 0`, `t > 0`, `C * n ^ b * exp (-c₁ * n ^ a) ≤ t` eventually. -/
private theorem exists_rpow_exp_neg_le {C b c₁ a t : ℝ} (hC : 0 ≤ C) (hc₁ : 0 < c₁)
    (ha : 0 < a) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * (n : ℝ) ^ b * Real.exp (-c₁ * (n : ℝ) ^ a) ≤ t := by
  set K : ℕ := Nat.ceil ((max b 0 + 1) / a) + 1
  have hKa : 1 ≤ (K : ℝ) * a - b := by
    have h1 : (max b 0 + 1) / a ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 : max b 0 + 1 ≤ (K : ℝ) * a := (div_le_iff₀ ha).mp h1
    have h3 : b ≤ max b 0 := le_max_left b 0
    linarith
  set C' : ℝ := C * (K.factorial : ℝ) / c₁ ^ K
  obtain ⟨N, hN⟩ := exists_rpow_neg_le (C := C') (a := (K : ℝ) * a - b) (t := t)
    (by positivity) (by linarith) ht
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_pos : 0 < c₁ * (n : ℝ) ^ a := mul_pos hc₁ (Real.rpow_pos_of_pos hn_pos a)
  have hexp := exp_neg_le_factorial_div_pow hy_pos K
  rw [neg_mul]
  have hpow : (c₁ * (n : ℝ) ^ a) ^ K = c₁ ^ K * (n : ℝ) ^ ((K : ℝ) * a) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ a), ← Real.rpow_mul hn_pos.le, mul_comm a]
  calc C * (n : ℝ) ^ b * Real.exp (-(c₁ * (n : ℝ) ^ a))
      ≤ C * (n : ℝ) ^ b * ((K.factorial : ℝ) / (c₁ * (n : ℝ) ^ a) ^ K) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = C' * (n : ℝ) ^ (-((K : ℝ) * a - b)) := by
        rw [hpow, show -((K : ℝ) * a - b) = b - (K : ℝ) * a by ring, Real.rpow_sub hn_pos]
        dsimp only [C']; ring
    _ ≤ t := hN n (le_of_max_le_left hn)

/-- Lower bound on `(m.choose k : ℝ)` via `m.descFactorial k ≥ (m - k) ^ k`. -/
private theorem choose_ge_sub_pow_div_factorial {m k : ℕ} (hkm : k ≤ m) :
    ((m - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) ≤ (m.choose k : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hfac]
  have hnat : (m - k) ^ k ≤ m.choose k * k.factorial := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    clear hfac
    induction k generalizing m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.descFactorial_succ]
      have h1 : m - (k + 1) ≤ m - k := by omega
      have h2 : (m - (k + 1)) ^ k ≤ (m - k) ^ k := Nat.pow_le_pow_left h1 k
      have h3 : (m - k) ^ k ≤ m.descFactorial k := ih (by omega)
      exact Nat.mul_le_mul h1 (h2.trans h3)
  exact_mod_cast hnat

/-- Upper bound on `(m.choose k : ℝ)` via `m.descFactorial k ≤ m ^ k`. -/
private theorem choose_le_pow_div_factorial (m k : ℕ) :
    (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hfac]
  have hnat : m.choose k * k.factorial ≤ m ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m k
  exact_mod_cast hnat

/-- Monotonicity of `rRaw s (widthAt s ℓ)` in the layer index `ℓ ≤ d`. -/
private theorem rRaw_widthAt_le {s ℓ d : ℕ} (hs : 1 ≤ s) (hℓ : ℓ ≤ d) :
    rRaw s (widthAt s ℓ) ≤ rRaw s (widthAt s d) := by
  have hr : widthAt s ℓ ≤ widthAt s d := widthAt_mono hs hℓ
  have h1 := Nat.mul_le_mul_left s hr
  have h2 := Nat.mul_le_mul_left (s + 1) hr
  have h3 := Nat.mul_le_mul_left s
    (show (s + 1) * widthAt s ℓ + widthAt s ℓ ≤ (s + 1) * widthAt s d + widthAt s d by omega)
  unfold rRaw; omega

/-- Helper: `(n ^ 2 + 1) ^ t ≤ 2 ^ u * n ^ (2 * u)` for `n ≥ 1` and `t ≤ u`. -/
private theorem sq_add_one_pow_le {n t u : ℕ} (hn : 1 ≤ n) (htu : t ≤ u) :
    ((n ^ 2 + 1 : ℝ) ^ t) ≤ (2 : ℝ) ^ u * (n : ℝ) ^ (2 * (u : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn_one
  calc (n ^ 2 + 1 : ℝ) ^ t ≤ (2 * (n : ℝ) ^ 2) ^ t :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (2 * (n : ℝ) ^ 2) ^ u := pow_le_pow_right₀ (by linarith) htu
    _ = (2 : ℝ) ^ u * (n : ℝ) ^ (2 * (u : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ 2), ← Real.rpow_natCast (n : ℝ),
          ← Real.rpow_mul hn_pos.le]; push_cast; ring

/-- Every element of a list of naturals is bounded by its `foldr max 0`. -/
private theorem le_foldr_max {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases ha
  | cons b bs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

/-! ### Section 2: Asymptotic parameter instantiation (`exists_paramsLayerBudget`) -/

/-- Explicit parameter constructor for `n` vertices given fixed exponents and depth/moment
constants. -/
private noncomputable def mkApproxParams (k d s m : ℕ) (βStep ε_γ ε_sh δ : ℝ) (n : ℕ) :
    ApproxParams where
  k := k
  d := d
  s := s
  p := (n : ℝ) ^ (-cliqueAlpha k)
  q := (n : ℝ) ^ (-βStep)
  γ := (n : ℝ) ^ (-ε_γ)
  γShrunk := (n : ℝ) ^ (-ε_sh)
  τ := (n : ℝ) ^ (-(δ / 2))
  L := (n : ℝ) ^ δ
  βStep := βStep
  m := m

/-- Bundled fixed exponents and width/moment constants for the asymptotic `ParamsLayerBudget`
instantiation. -/
private structure ParamSetup (k d : ℕ) (η ε : ℝ) where
  s : ℕ
  m : ℕ
  η₀ : ℝ
  βStep : ℝ
  ε_γ : ℝ
  ε_sh : ℝ
  δ : ℝ
  hk : 3 ≤ k
  hε : 0 < ε
  hη₀_pos : 0 < η₀
  hη₀_le : η₀ ≤ η
  hη₀_half : η₀ ≤ 1 / 2
  hs1 : 1 ≤ s
  hβ_pos : 0 < βStep
  hβ_eta : ((d + 1 : ℕ) : ℝ) * βStep * (k : ℝ) ≤ η₀ / 16
  hβ_alpha : βStep ≤ cliqueAlpha k / 16
  hβ_quarter : ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 8
  hεγ_eq : ε_γ = βStep / 8
  hεsh_eq : ε_sh = βStep / 2
  hs_γ : (k : ℝ) + 4 ≤ (s : ℝ) * (ε_γ / 2)
  hδ_pos : 0 < δ
  hδ_γ : ((s * rPosMax s d ^ 2 + rPosMax s d : ℕ) : ℝ) * δ ≤ ε_γ / 4
  hδ_β : ((s * rPosMax s d ^ 2 : ℕ) : ℝ) * δ ≤ βStep / 16
  hδ_η : ((s * rPosMax s d ^ 2 : ℕ) : ℝ) * δ ≤ η₀ / 16
  hm_gap : 3 * (k : ℝ) + 4 * (rRaw s (widthAt s d) : ℝ) + 4 * (rPosMax s d : ℝ) + 10 ≤
    (m : ℝ) * min (δ / 2) (βStep / 4)

private noncomputable def ParamSetup.mkP {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) (n : ℕ) :
    ApproxParams :=
  mkApproxParams k d S.s S.m S.βStep S.ε_γ S.ε_sh S.δ n

private noncomputable def ParamSetup.C_M {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) : ℝ :=
  (rPosMax S.s d : ℝ) * ((2 : ℝ) ^ (rPosMax S.s d + 4)) ^ rPosMax S.s d

/-- Intermediate bounds on `cleanSpreadBound`, `D0W`, and `W` across all layers `ℓ < d`. -/
private theorem ParamSetup.exists_M_D0W_W {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let P := S.mkP n
      (∀ ℓ < d, cleanSpreadBound ((S.s + 1) * widthAt S.s ℓ) (P.thresh 0 + 1) ≤
        S.C_M * (n : ℝ) ^ (((rPosMax S.s d ^ 2 : ℕ) : ℝ) * S.δ)) ∧
      (∀ ℓ < d, 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * widthAt S.s ℓ + 1)) ^ S.s ≤ 2) ∧
      (∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos ≤
          (n : ℝ) ^ (-(S.ε_γ / 2))) := by
  rcases S with ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, _hε, _hη₀_pos, _hη₀_le, _hη₀_half, hs1,
    hβ_pos, _hβ_eta, _hβ_alpha, _hβ_quarter, hεγ_eq, _hεsh_eq, _hs_γ, hδ_pos, hδ_γ, _hδ_β, _hδ_η,
    _hm_gap⟩
  have hεγ_pos : 0 < ε_γ := by rw [hεγ_eq]; positivity
  set R_d : ℕ := widthAt s d; set R_pos : ℕ := rPosMax s d; set R_raw : ℕ := rRaw s R_d
  set C_M : ℝ := (R_pos : ℝ) * ((2 : ℝ) ^ (R_pos + 4)) ^ R_pos
  set C_W : ℝ := (1 + C_M) * (2 : ℝ) ^ (R_raw + R_pos)
  obtain ⟨N₈, hN₈⟩ := exists_rpow_neg_le (C := C_W) (a := ε_γ / 4) (t := 1)
    (by positivity) (by positivity) zero_lt_one
  obtain ⟨N₉, hN₉⟩ := exists_rpow_neg_le (C := ((2 : ℝ) ^ (2 * s * R_d + 1)) ^ s) (a := ε_γ)
    (t := 1) (by positivity) hεγ_pos zero_lt_one
  let Ns : List ℕ := [1, N₈, N₉]
  refine ⟨Ns.foldr max 0, fun n hn => ?_⟩
  dsimp only [ParamSetup.mkP, ParamSetup.C_M]
  have hn1 : 1 ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge8 : N₈ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge9 : N₉ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  change (∀ ℓ < d, _ ≤ C_M * _) ∧ _ ∧ _
  have hτ_inv : P.τ⁻¹ = (n : ℝ) ^ (δ / 2) := by
    simp only [P, mkApproxParams, ← Real.rpow_neg hn_pos.le, neg_neg]
  have hM_bound : ∀ ℓ < d,
      cleanSpreadBound ((s + 1) * widthAt s ℓ) (P.thresh 0 + 1) ≤
        C_M * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
    intro ℓ hℓ
    have hr_le : widthAt s ℓ ≤ R_d := widthAt_mono hs1 hℓ.le
    have hrp_le : (s + 1) * widthAt s ℓ ≤ R_pos := Nat.mul_le_mul_left (s + 1) hr_le
    have hth0 : P.thresh 0 = (n : ℝ) ^ ((R_pos : ℝ) * δ) := by
      simp only [ApproxParams.thresh, P, mkApproxParams, Nat.sub_zero,
        ← Real.rpow_natCast ((n : ℝ) ^ δ), ← Real.rpow_mul hn_pos.le, mul_comm δ]
      rfl
    have hth1 : P.thresh 0 + 1 ≤ 2 * (n : ℝ) ^ ((R_pos : ℝ) * δ) := by
      rw [hth0]
      have : (1 : ℝ) ≤ (n : ℝ) ^ ((R_pos : ℝ) * δ) := Real.one_le_rpow hn_one (by positivity)
      linarith
    unfold cleanSpreadBound
    calc (((s + 1) * widthAt s ℓ : ℕ) : ℝ) *
            ((2 : ℝ) ^ ((s + 1) * widthAt s ℓ + 3) * (P.thresh 0 + 1)) ^
              ((s + 1) * widthAt s ℓ)
        ≤ (R_pos : ℝ) * ((2 : ℝ) ^ (R_pos + 3) * (2 * (n : ℝ) ^ ((R_pos : ℝ) * δ))) ^ R_pos := by
            have hth0_nn : 0 ≤ P.thresh 0 + 1 := by
              linarith [P.thresh_nonneg (Real.one_le_rpow hn_one hδ_pos.le) 0]
            have hbase_le : (2 : ℝ) ^ ((s + 1) * widthAt s ℓ + 3) * (P.thresh 0 + 1) ≤
                (2 : ℝ) ^ (R_pos + 3) * (2 * (n : ℝ) ^ ((R_pos : ℝ) * δ)) :=
              mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hth1 hth0_nn (by positivity)
            have hbase1 : 1 ≤ (2 : ℝ) ^ (R_pos + 3) * (2 * (n : ℝ) ^ ((R_pos : ℝ) * δ)) := by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (R_pos + 3) := one_le_pow₀ (by norm_num)
              have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((R_pos : ℝ) * δ) :=
                Real.one_le_rpow hn_one (by positivity)
              nlinarith
            refine mul_le_mul (by exact_mod_cast hrp_le) ?_ (by positivity) (by positivity)
            exact (pow_le_pow_left₀ (by positivity) hbase_le _).trans
              (pow_le_pow_right₀ hbase1 hrp_le)
      _ = C_M * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
            have h2eq : (2 : ℝ) ^ (R_pos + 3) * (2 * (n : ℝ) ^ ((R_pos : ℝ) * δ)) =
                (2 : ℝ) ^ (R_pos + 4) * (n : ℝ) ^ ((R_pos : ℝ) * δ) := by
              rw [show R_pos + 4 = (R_pos + 3) + 1 by omega, pow_succ]; ring
            rw [h2eq, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((R_pos : ℝ) * δ)),
              ← Real.rpow_mul hn_pos.le]
            dsimp only [C_M]
            have hexp : (R_pos : ℝ) * δ * (R_pos : ℝ) = ((R_pos ^ 2 : ℕ) : ℝ) * δ := by
              push_cast; ring
            rw [hexp]; ring
  have hD0W_le2 : ∀ ℓ < d,
      1 + P.γ * ((2 : ℝ) ^ (2 * s * widthAt s ℓ + 1)) ^ s ≤ 2 := by
    intro ℓ hℓ
    have hr_le : widthAt s ℓ ≤ R_d := widthAt_mono hs1 hℓ.le
    have h1 := hN₉ n hge9
    have h2 : P.γ * ((2 : ℝ) ^ (2 * s * widthAt s ℓ + 1)) ^ s ≤
        ((2 : ℝ) ^ (2 * s * R_d + 1)) ^ s * (n : ℝ) ^ (-ε_γ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by have := Nat.mul_le_mul_left (2 * s) hr_le; omega)) s)
        (Real.rpow_nonneg hn_pos.le _)
    linarith
  have hW_bound : ∀ ℓ < d,
      let r := widthAt s ℓ
      let rPos := (s + 1) * r
      let M := cleanSpreadBound rPos (P.thresh 0 + 1)
      (1 + M) * (2 : ℝ) ^ (s * r + s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos ≤
        (n : ℝ) ^ (-(ε_γ / 2)) := by
    intro ℓ hℓ r rPos M
    have hr_le : r ≤ R_d := widthAt_mono hs1 hℓ.le
    have hrp_le : rPos ≤ R_pos := Nat.mul_le_mul_left (s + 1) hr_le
    have hrraw_le : s * r + s * (rPos + r) ≤ R_raw := by
      have h1 : s * r ≤ s * R_d := Nat.mul_le_mul_left s hr_le
      have h2 : s * (rPos + r) ≤ s * (R_pos + R_d) := Nat.mul_le_mul_left s (by omega)
      have : R_raw = s * R_d + s * (R_pos + R_d) := rfl
      omega
    have h1M : 1 + M ≤ (1 + C_M) * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
      have hM := hM_bound ℓ hℓ
      have h1n : (1 : ℝ) ≤ (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) :=
        Real.one_le_rpow hn_one (by positivity)
      linarith
    have hτp : P.τ⁻¹ ^ rPos ≤ (n : ℝ) ^ ((R_pos : ℝ) * (δ / 2)) := by
      rw [hτ_inv, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)), ← Real.rpow_mul hn_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hn_one ?_
      rw [mul_comm (δ / 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrp_le) (by positivity)
    have hexp_le : ((R_pos ^ 2 : ℕ) : ℝ) * δ + (-ε_γ) + (R_pos : ℝ) * (δ / 2) ≤
        -(ε_γ / 4) - ε_γ / 2 := by
      have h1 : ((R_pos ^ 2 : ℕ) : ℝ) * δ ≤ ((s * R_pos ^ 2 : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left (R_pos ^ 2) hs1)
          hδ_pos.le
      have h2 : ((s * R_pos ^ 2 : ℕ) : ℝ) * δ + (R_pos : ℝ) * δ =
          ((s * R_pos ^ 2 + R_pos : ℕ) : ℝ) * δ := by push_cast; ring
      have h3 : 0 ≤ (R_pos : ℝ) * δ := by positivity
      linarith [hδ_γ]
    calc (1 + M) * (2 : ℝ) ^ (s * r + s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
        ≤ ((1 + C_M) * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ)) *
            (2 : ℝ) ^ (R_raw + R_pos) * (n : ℝ) ^ (-ε_γ) * (n : ℝ) ^ ((R_pos : ℝ) * (δ / 2)) := by
            have h2p : (2 : ℝ) ^ (s * r + s * (rPos + r) + rPos) ≤ (2 : ℝ) ^ (R_raw + R_pos) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos
              (by linarith [P.thresh_nonneg (Real.one_le_rpow hn_one hδ_pos.le) 0])
            have hγ0 : 0 ≤ P.γ := Real.rpow_nonneg hn_pos.le _
            have hτi0 : 0 ≤ P.τ⁻¹ := by rw [hτ_inv]; exact Real.rpow_nonneg hn_pos.le _
            have hγeq : P.γ = (n : ℝ) ^ (-ε_γ) := rfl
            rw [hγeq]
            gcongr
      _ = C_W * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ + (-ε_γ) + (R_pos : ℝ) * (δ / 2)) := by
            dsimp only [C_W]
            rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring
      _ ≤ C_W * (n : ℝ) ^ (-(ε_γ / 4) + -(ε_γ / 2)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
              (by dsimp only [C_W, C_M]; positivity)
      _ = (C_W * (n : ℝ) ^ (-(ε_γ / 4))) * (n : ℝ) ^ (-(ε_γ / 2)) := by
            rw [Real.rpow_add hn_pos]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(ε_γ / 2)) :=
            mul_le_mul_of_nonneg_right (hN₈ n hge8) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(ε_γ / 2)) := one_mul _
  exact ⟨hM_bound, hD0W_le2, hW_bound⟩

/-- Core asymptotic bounds: `ParamsStepOK`, vertex-size bounds, batch-parameter bounds, and final
output-DNF error bounds. -/
private theorem ParamSetup.exists_stepOK_core {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let P := S.mkP n
      let δ_layer := ε / (8 * ((d + 1 : ℕ) : ℝ))
      ParamsStepOK n P ∧
      (2 : ℝ) * (4 : ℝ) ^ d ≤ (n : ℝ) ^ S.βStep ∧
      4 * (k : ℝ) ≤ sizeThresh n S.βStep d ∧
      8 / (sizeThresh n S.βStep d * P.q) ≤ δ_layer / 12 ∧
      (∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        (rPos : ℝ) ≤ P.τ * P.L ∧ (2 : ℝ) ^ (rOut + rPos) * P.γ * P.τ⁻¹ ^ rPos ≤ P.τ) ∧
      P.γ ≤ ε / 16 ∧
      (2 : ℝ) ^ widthAt S.s d * (2 * (k : ℝ)) ^ k *
        (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * S.βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16 := by
  rcases S with ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, hε, _hη₀_pos, _hη₀_le, hη₀_half, hs1,
    hβ_pos, hβ_eta, hβ_alpha, hβ_quarter, hεγ_eq, hεsh_eq, _hs_γ, hδ_pos, hδ_γ, _hδ_β, _hδ_η,
    _hm_gap⟩
  have hα_pos : 0 < cliqueAlpha k := cliqueAlpha_pos (by omega)
  have hεγ_pos : 0 < ε_γ := by rw [hεγ_eq]; positivity
  have hεsh_pos : 0 < ε_sh := by rw [hεsh_eq]; positivity
  set δ_layer : ℝ := ε / (8 * ((d + 1 : ℕ) : ℝ))
  have hδl_pos : 0 < δ_layer := by positivity
  set R_d : ℕ := widthAt s d; set R_pos : ℕ := rPosMax s d
  set R_raw : ℕ := rRaw s R_d; set R_next : ℕ := widthAt s (d + 1)
  have hRd_pos : 1 ≤ R_d := widthAt_pos hs1 d
  have hRpos_pos : 1 ≤ R_pos := Nat.mul_pos (Nat.succ_pos s) hRd_pos
  have hδ_half_le_γ : δ / 2 ≤ ε_γ / 4 := by
    have h1 : (1 : ℝ) ≤ ((s * R_pos ^ 2 + R_pos : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ s * R_pos ^ 2 + R_pos)
    nlinarith
  obtain ⟨N₁, hN₁⟩ := exists_rpow_pos_ge ((2 : ℝ) * (4 : ℝ) ^ d) hβ_pos
  obtain ⟨N₂, hN₂⟩ := exists_rpow_pos_ge (4 * (k : ℝ) * (4 : ℝ) ^ d)
    (show 0 < 1 - (d : ℝ) * βStep by
      have : (d : ℝ) * βStep ≤ ((d + 1 : ℕ) : ℝ) * βStep := by push_cast; nlinarith
      linarith)
  obtain ⟨N₃, hN₃⟩ := exists_rpow_neg_le (C := 8 * (4 : ℝ) ^ d)
    (a := 1 - ((d + 1 : ℕ) : ℝ) * βStep) (t := δ_layer / 12) (by positivity) (by linarith)
    (by positivity)
  set C_clean : ℝ := (2 : ℝ) ^ (R_raw + R_pos)
  obtain ⟨N₄, hN₄⟩ := exists_rpow_neg_le (C := C_clean) (a := ε_γ / 2) (t := 1)
    (by positivity) (by positivity) zero_lt_one
  set C_sh1 : ℝ := ((2 : ℝ) ^ (2 * s * R_raw + 1)) ^ s
  set C_sh2 : ℝ := C_sh1 * ((2 : ℝ) ^ (2 * R_next + 2)) ^ (s + 1)
  obtain ⟨N₅, hN₅⟩ := exists_rpow_neg_le (C := C_sh2) (a := ε_sh - ε_γ) (t := 1)
    (by positivity) (by rw [hεsh_eq, hεγ_eq]; linarith) zero_lt_one
  obtain ⟨N₆, hN₆⟩ := exists_rpow_pos_ge (R_pos : ℝ) (show 0 < δ / 2 by positivity)
  obtain ⟨N₇, hN₇⟩ := exists_rpow_neg_le (C := (2 : ℝ) ^ (R_raw + R_pos)) (a := ε_γ / 2)
    (t := 1) (by positivity) (by positivity) zero_lt_one
  obtain ⟨N₁₁, hN₁₁⟩ := exists_rpow_neg_le (C := C_sh1) (a := ε_sh / 2) (t := 1)
    (by positivity) (by positivity) zero_lt_one
  obtain ⟨N₂₂, hN₂₂⟩ := exists_rpow_neg_le (C := 1) (a := ε_γ) (t := ε / 16)
    zero_le_one hεγ_pos (by positivity)
  set C_fin1 : ℝ := (2 : ℝ) ^ R_d * (2 * (k : ℝ)) ^ k
  obtain ⟨N₂₃, hN₂₃⟩ := exists_rpow_neg_le (C := C_fin1) (a := 1 / 2) (t := ε / 16)
    (by positivity) (by norm_num) (by positivity)
  let Ns : List ℕ := [2 * k, N₁, N₂, N₃, N₄, N₅, N₆, N₇, N₁₁, N₂₂, N₂₃]
  refine ⟨Ns.foldr max 0, fun n hn => ?_⟩
  dsimp only [ParamSetup.mkP]
  have h2k : 2 * k ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  change ParamsStepOK n P ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have hge1 : N₁ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge2 : N₂ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge3 : N₃ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge4 : N₄ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge5 : N₅ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge6 : N₆ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge7 : N₇ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge11 : N₁₁ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge22 : N₂₂ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge23 : N₂₃ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hτ_inv : P.τ⁻¹ = (n : ℝ) ^ (δ / 2) := by
    simp only [P, mkApproxParams, ← Real.rpow_neg hn_pos.le, neg_neg]
  have hrpow_le_one : ∀ {x : ℝ}, x ≤ 0 → (n : ℝ) ^ x ≤ 1 := fun hx =>
    Real.rpow_le_one_of_one_le_of_nonpos hn_one hx
  have hStepOK : ParamsStepOK n P := by
    refine ⟨hk, hs1, show k ≤ n by omega, Real.rpow_nonneg hn_pos.le _, hrpow_le_one (by linarith),
      Real.rpow_nonneg hn_pos.le _, hrpow_le_one (by linarith),
      Real.rpow_nonneg hn_pos.le _, hrpow_le_one (by linarith),
      Real.rpow_le_rpow_of_exponent_le hn_one (by linarith only [hεγ_eq, hβ_alpha, hβ_pos]),
      Real.rpow_pos_of_pos hn_pos _, Real.rpow_pos_of_pos hn_pos _,
      hrpow_le_one (by linarith), Real.one_le_rpow hn_one hδ_pos.le, hβ_pos.le, ?_, ?_, ?_⟩
    · intro ℓ hℓ
      have hr_le : widthAt s ℓ ≤ R_d := widthAt_mono hs1 hℓ.le
      have hrp_le : (s + 1) * widthAt s ℓ ≤ R_pos := Nat.mul_le_mul_left (s + 1) hr_le
      have hrraw_le : s * widthAt s ℓ + s * ((s + 1) * widthAt s ℓ + widthAt s ℓ) ≤ R_raw :=
        rRaw_widthAt_le hs1 hℓ.le
      have hτp : P.τ⁻¹ ^ ((s + 1) * widthAt s ℓ) ≤ (n : ℝ) ^ ((R_pos : ℝ) * (δ / 2)) := by
        rw [hτ_inv, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)), ← Real.rpow_mul hn_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hn_one ?_
        rw [mul_comm (δ / 2)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrp_le) (by positivity)
      calc _ ≤ C_clean * (n : ℝ) ^ (-ε_γ) * (n : ℝ) ^ ((R_pos : ℝ) * (δ / 2)) := by
              have h2p : (2 : ℝ) ^ (s * widthAt s ℓ + s * ((s + 1) * widthAt s ℓ + widthAt s ℓ) +
                  (s + 1) * widthAt s ℓ) ≤ C_clean :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hγeq : P.γ = (n : ℝ) ^ (-ε_γ) := rfl
              have hτi0 : 0 ≤ P.τ⁻¹ := by rw [hτ_inv]; exact Real.rpow_nonneg hn_pos.le _
              rw [hγeq]
              gcongr
              · exact h2p
              · exact hτp
        _ = C_clean * (n : ℝ) ^ (-ε_γ + (R_pos : ℝ) * (δ / 2)) := by
              rw [Real.rpow_add hn_pos]; ring
        _ ≤ C_clean * (n : ℝ) ^ (-(ε_γ / 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one ?_)
                (by dsimp only [C_clean]; positivity)
              have h1 : (R_pos : ℝ) * δ ≤ ((s * R_pos ^ 2 + R_pos : ℕ) : ℝ) * δ :=
                mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Nat.le_add_left R_pos (s * R_pos ^ 2)) hδ_pos.le
              have h2 : (R_pos : ℝ) * (δ / 2) = ((R_pos : ℝ) * δ) / 2 := by ring
              have h3 : 0 ≤ (R_pos : ℝ) * δ := by positivity
              linarith only [h1, h2, h3, hδ_γ]
        _ ≤ 1 := hN₄ n hge4
    · intro ℓ hℓ
      have hrraw_le : rRaw s (widthAt s ℓ) ≤ R_raw := rRaw_widthAt_le hs1 hℓ.le
      calc P.γShrunk * ((2 : ℝ) ^ (2 * s * rRaw s (widthAt s ℓ) + 1)) ^ s
          ≤ C_sh1 * (n : ℝ) ^ (-ε_sh) := by
              rw [mul_comm]
              refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
                (pow_le_pow_right₀ (by norm_num) (by
                  have := Nat.mul_le_mul_left (2 * s) hrraw_le; omega)) s)
                (Real.rpow_nonneg hn_pos.le _)
        _ ≤ C_sh1 * (n : ℝ) ^ (-(ε_sh / 2)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
                (by dsimp only [C_sh1]; positivity)
        _ ≤ 1 := hN₁₁ n hge11
    · intro ℓ hℓ
      have hrraw_le : rRaw s (widthAt s ℓ) ≤ R_raw := rRaw_widthAt_le hs1 hℓ.le
      have hrnext_le : (s + 1) * (s * rRaw s (widthAt s ℓ)) ≤ R_next :=
        Nat.mul_le_mul_left (s + 1) (Nat.mul_le_mul_left s hrraw_le)
      calc P.γShrunk * ((2 : ℝ) ^ (2 * s * rRaw s (widthAt s ℓ) + 1)) ^ s *
              ((2 : ℝ) ^ (2 * ((s + 1) * (s * rRaw s (widthAt s ℓ))) + 2)) ^ (s + 1)
          ≤ C_sh2 * (n : ℝ) ^ (-ε_sh) := by
              dsimp only [C_sh2, C_sh1]
              have h1 : ((2 : ℝ) ^ (2 * s * rRaw s (widthAt s ℓ) + 1)) ^ s ≤
                  ((2 : ℝ) ^ (2 * s * R_raw + 1)) ^ s :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
                  (by have := Nat.mul_le_mul_left (2 * s) hrraw_le; omega)) s
              have h2 : ((2 : ℝ) ^ (2 * ((s + 1) * (s * rRaw s (widthAt s ℓ))) + 2)) ^ (s + 1) ≤
                  ((2 : ℝ) ^ (2 * R_next + 2)) ^ (s + 1) :=
                pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)) _
              have hprod : ((2 : ℝ) ^ (2 * s * rRaw s (widthAt s ℓ) + 1)) ^ s *
                  ((2 : ℝ) ^ (2 * ((s + 1) * (s * rRaw s (widthAt s ℓ))) + 2)) ^ (s + 1) ≤
                  ((2 : ℝ) ^ (2 * s * R_raw + 1)) ^ s * ((2 : ℝ) ^ (2 * R_next + 2)) ^ (s + 1) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
              dsimp only [P, mkApproxParams]
              rw [mul_assoc, mul_comm ((n : ℝ) ^ (-ε_sh))]
              exact mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hn_pos.le _)
        _ = (C_sh2 * (n : ℝ) ^ (-(ε_sh - ε_γ))) * P.γ := by
              dsimp only [P, mkApproxParams, C_sh2]
              rw [mul_assoc (C_sh1 * _), ← Real.rpow_add hn_pos,
                show -(ε_sh - ε_γ) + -ε_γ = -ε_sh by ring]
        _ ≤ 1 * P.γ := mul_le_mul_of_nonneg_right (hN₅ n hge5) (Real.rpow_nonneg hn_pos.le _)
        _ = P.γ := one_mul _
  refine ⟨hStepOK, hN₁ n hge1, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hk_small`
    unfold sizeThresh
    have h1 := hN₂ n hge2
    rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    exact h1
  · -- `hsize_tail`
    unfold sizeThresh
    have h1 := hN₃ n hge3
    have hrew : 8 / ((1 / 4 : ℝ) ^ d * (n : ℝ) ^ (1 - (d : ℝ) * βStep) * (n : ℝ) ^ (-βStep)) =
        (8 * (4 : ℝ) ^ d) * (n : ℝ) ^ (-(1 - ((d + 1 : ℕ) : ℝ) * βStep)) := by
      rw [one_div_pow, mul_assoc, ← Real.rpow_add hn_pos,
        show (1 - (d : ℝ) * βStep) + (-βStep) = 1 - ((d + 1 : ℕ) : ℝ) * βStep by push_cast; ring,
        Real.rpow_neg hn_pos.le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hn_pos _),
        ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 4) d)]
    dsimp only [P, mkApproxParams]
    rw [hrew]
    exact h1
  · -- `hbatch_params`
    intro ℓ hℓ
    have hr_le : widthAt s ℓ ≤ R_d := widthAt_mono hs1 hℓ.le
    have hrp_le : (s + 1) * widthAt s ℓ ≤ R_pos := Nat.mul_le_mul_left (s + 1) hr_le
    have hrraw_le : rRaw s (widthAt s ℓ) ≤ R_raw := rRaw_widthAt_le hs1 hℓ.le
    constructor
    · calc (((s + 1) * widthAt s ℓ : ℕ) : ℝ) ≤ (R_pos : ℝ) := by exact_mod_cast hrp_le
        _ ≤ (n : ℝ) ^ (δ / 2) := hN₆ n hge6
        _ = P.τ * P.L := by
            dsimp only [P, mkApproxParams]
            rw [← Real.rpow_add hn_pos]; congr 1; ring
    · have hτp : P.τ⁻¹ ^ ((s + 1) * widthAt s ℓ) ≤ (n : ℝ) ^ ((R_pos : ℝ) * (δ / 2)) := by
        rw [hτ_inv, ← Real.rpow_natCast ((n : ℝ) ^ (δ / 2)), ← Real.rpow_mul hn_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le hn_one ?_
        rw [mul_comm (δ / 2)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrp_le) (by positivity)
      calc (2 : ℝ) ^ (rRaw s (widthAt s ℓ) + (s + 1) * widthAt s ℓ) * P.γ *
              P.τ⁻¹ ^ ((s + 1) * widthAt s ℓ)
          ≤ (2 : ℝ) ^ (R_raw + R_pos) * (n : ℝ) ^ (-ε_γ) * (n : ℝ) ^ ((R_pos : ℝ) * (δ / 2)) := by
              have h2p : (2 : ℝ) ^ (rRaw s (widthAt s ℓ) + (s + 1) * widthAt s ℓ) ≤
                  (2 : ℝ) ^ (R_raw + R_pos) := pow_le_pow_right₀ (by norm_num) (by omega)
              have hγeq : P.γ = (n : ℝ) ^ (-ε_γ) := rfl
              have hτi0 : 0 ≤ P.τ⁻¹ := by rw [hτ_inv]; exact Real.rpow_nonneg hn_pos.le _
              rw [hγeq]; gcongr
        _ = (2 : ℝ) ^ (R_raw + R_pos) * (n : ℝ) ^ (-ε_γ + (R_pos : ℝ) * (δ / 2)) := by
              rw [Real.rpow_add hn_pos]; ring
        _ ≤ (2 : ℝ) ^ (R_raw + R_pos) * (n : ℝ) ^ (-(ε_γ / 2) + -(δ / 2)) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one ?_)
                (by positivity)
              have h1 : (R_pos : ℝ) * δ ≤ ((s * R_pos ^ 2 + R_pos : ℕ) : ℝ) * δ :=
                mul_le_mul_of_nonneg_right
                  (by exact_mod_cast Nat.le_add_left R_pos (s * R_pos ^ 2)) hδ_pos.le
              have h2 : (R_pos : ℝ) * (δ / 2) = ((R_pos : ℝ) * δ) / 2 := by ring
              have h3 : 0 ≤ (R_pos : ℝ) * δ := by positivity
              linarith only [h1, h2, h3, hδ_γ, hδ_half_le_γ]
        _ = ((2 : ℝ) ^ (R_raw + R_pos) * (n : ℝ) ^ (-(ε_γ / 2))) * P.τ := by
              dsimp only [P, mkApproxParams]; rw [Real.rpow_add hn_pos]; ring
        _ ≤ 1 * P.τ := mul_le_mul_of_nonneg_right (hN₇ n hge7) (Real.rpow_nonneg hn_pos.le _)
        _ = P.τ := one_mul _
  · simpa [P, mkApproxParams] using hN₂₂ n hge22
  · have hexp : (((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1 ≤ -(1 / 2 : ℝ) := by
      linarith [hβ_eta, hη₀_half]
    calc (2 : ℝ) ^ R_d * (2 * (k : ℝ)) ^ k *
            (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1) * P.γ
        ≤ C_fin1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hn_one hexp) (by positivity))
              hStepOK.hγ1 (Real.rpow_nonneg hn_pos.le _) (by positivity)
      _ = C_fin1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := mul_one _
      _ ≤ ε / 16 := hN₂₃ n hge23

/-- Asymptotic shrinkage-failure error bound (`hshrink_err`). -/
private theorem ParamSetup.exists_shrink_err {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      let δ_layer := ε / (8 * ((d + 1 : ℕ) : ℝ))
      ParamsStepOK n P →
      (∀ ℓ < d, cleanSpreadBound ((S.s + 1) * widthAt S.s ℓ) (P.thresh 0 + 1) ≤
        S.C_M * (n : ℝ) ^ (((rPosMax S.s d ^ 2 : ℕ) : ℝ) * S.δ)) →
      (∀ ℓ < d, 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * widthAt S.s ℓ + 1)) ^ S.s ≤ 2) →
      ∀ ℓ < d,
        let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * r + 1)) ^ S.s
        let M_both := max (max P.γ (((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ S.s *
          ((2 : ℝ) ^ rOut * D0W))) (max P.γ M)
        let shProb := (g : ℝ) * (1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) * ((n ^ 2 + 1 : ℝ) ^ rOut) *
          (shrinkConst S.m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ S.m
        shProb ≤ δ_layer / 12 ∧
          (n : ℝ) ^ k * shProb ≤ (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by
  rcases S with ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, hε, hη₀_pos, hη₀_le, _hη₀_half, hs1,
    hβ_pos, hβ_eta, hβ_alpha, _hβ_quarter, _hεγ_eq, hεsh_eq, _hs_γ, hδ_pos, _hδ_γ, hδ_β, _hδ_η,
    hm_gap⟩
  set δ_layer : ℝ := ε / (8 * ((d + 1 : ℕ) : ℝ))
  have hδl_pos : 0 < δ_layer := by positivity
  set R_d : ℕ := widthAt s d; set R_pos : ℕ := rPosMax s d; set R_raw : ℕ := rRaw s R_d
  set C_M : ℝ := (R_pos : ℝ) * ((2 : ℝ) ^ (R_pos + 4)) ^ R_pos
  set C_Mraw : ℝ := ((2 : ℝ) ^ (2 * (2 * R_raw) + 2) * (1 + C_M)) ^ s * ((2 : ℝ) ^ R_raw * 2)
  set C_Mboth : ℝ := max (max 1 C_Mraw) (max 1 C_M)
  have hCMb_ge1 : 1 ≤ C_Mboth := le_trans (le_max_left 1 C_Mraw) (le_max_left _ _)
  have hCMb_nn : 0 ≤ C_Mboth := by linarith
  set C_shIn : ℝ := shrinkConst m R_raw * (3 * C_Mboth)
  obtain ⟨N₁₃, hN₁₃⟩ := exists_rpow_neg_le (C := C_shIn) (a := βStep / 8) (t := 1)
    (by dsimp only [C_shIn, shrinkConst]; positivity) (by positivity) zero_lt_one
  set C_shFin : ℝ := ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
    (2 * ((2 : ℝ) ^ R_raw) * ((2 : ℝ) ^ R_raw))
  obtain ⟨N₁₄, hN₁₄⟩ := exists_rpow_neg_le (C := C_shFin) (a := 1) (t := δ_layer / 12)
    (by positivity) zero_lt_one (by positivity)
  let Ns : List ℕ := [2 * k, N₁₃, N₁₄]
  refine ⟨Ns.foldr max 0, fun n hn g hg hStepOK hM_bound hD0W_le2 ℓ hℓ => ?_⟩
  dsimp only [ParamSetup.mkP, ParamSetup.C_M] at hStepOK hM_bound hD0W_le2 ⊢
  have h2k : 2 * k ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge13 : N₁₃ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge14 : N₁₄ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  change _ ≤ δ_layer / 12 ∧ _ ≤ (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ))
  have hγ0 : 0 ≤ P.γ := hStepOK.hγ0
  have hp0 : 0 ≤ P.p := hStepOK.hp0
  have hq0 : 0 ≤ P.q := hStepOK.hq0
  have hγsh0 : 0 < P.γShrunk := hStepOK.hγsh0
  have hg_η₀ : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η₀) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
  have hrraw_le : rRaw s (widthAt s ℓ) ≤ R_raw := rRaw_widthAt_le hs1 hℓ.le
  set r := widthAt s ℓ
  set rPos := (s + 1) * r
  set rOut := rRaw s r
  set M := cleanSpreadBound rPos (P.thresh 0 + 1)
  set D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s
  set M_both := max (max P.γ (((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ s *
    ((2 : ℝ) ^ rOut * D0W))) (max P.γ M)
  have hMb_le : M_both ≤ C_Mboth * (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
    have hM_le := hM_bound ℓ hℓ
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) :=
      Real.one_le_rpow hn_one (by positivity)
    have hsn : (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) ≤
        (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ) :=
      Real.rpow_le_rpow_of_exponent_le hn_one (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_mul_of_pos_left (R_pos ^ 2) hs1) hδ_pos.le)
    have h1n_s : (1 : ℝ) ≤ (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := h1n.trans hsn
    have hγ_le : P.γ ≤ 1 * (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ) :=
      (hStepOK.hγ1).trans (by linarith)
    have hdom_le : ((2 : ℝ) ^ (2 * (2 * rOut) + 2) * (1 + M)) ^ s * ((2 : ℝ) ^ rOut * D0W) ≤
        C_Mraw * (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
      have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos
        (by linarith [P.thresh_nonneg hStepOK.hL1 0])
      have hD0_nn : 0 ≤ D0W := by dsimp only [D0W]; positivity
      have h1M : 1 + M ≤ (1 + C_M) * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by linarith
      have hD0 : D0W ≤ 2 := hD0W_le2 ℓ hℓ
      have h2a : (2 : ℝ) ^ (2 * (2 * rOut) + 2) ≤ (2 : ℝ) ^ (2 * (2 * R_raw) + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2b : (2 : ℝ) ^ rOut ≤ (2 : ℝ) ^ R_raw := pow_le_pow_right₀ (by norm_num) hrraw_le
      calc _ ≤ ((2 : ℝ) ^ (2 * (2 * R_raw) + 2) *
              ((1 + C_M) * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ))) ^ s *
              ((2 : ℝ) ^ R_raw * 2) := by gcongr
        _ = C_Mraw * (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
              rw [show (2 : ℝ) ^ (2 * (2 * R_raw) + 2) *
                  ((1 + C_M) * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ)) =
                  ((2 : ℝ) ^ (2 * (2 * R_raw) + 2) * (1 + C_M)) *
                  (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) by ring,
                mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ)),
                ← Real.rpow_mul hn_pos.le]
              dsimp only [C_Mraw]
              have hexp : ((R_pos ^ 2 : ℕ) : ℝ) * δ * (s : ℝ) =
                  ((s * R_pos ^ 2 : ℕ) : ℝ) * δ := by push_cast; ring
              rw [hexp]; ring
    dsimp only [M_both, C_Mboth]
    refine max_le (max_le (hγ_le.trans ?_) (hdom_le.trans ?_))
      (max_le (hγ_le.trans ?_)
        ((hM_le.trans (mul_le_mul_of_nonneg_left hsn (by positivity))).trans ?_))
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)
    · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
  have hinner : shrinkConst m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk ≤
      (n : ℝ) ^ (-(βStep / 4)) := by
    have hsc : shrinkConst m rOut ≤ shrinkConst m R_raw := by
      unfold shrinkConst
      have h1 : (2 : ℝ) ^ (m * rOut + rOut) ≤ (2 : ℝ) ^ (m * R_raw + R_raw) :=
        pow_le_pow_right₀ (by norm_num) (by have := Nat.mul_le_mul_left m hrraw_le; omega)
      have h2 : ((2 * (m + 1) * rOut).choose 2 : ℝ) ≤ ((2 * (m + 1) * R_raw).choose 2 : ℝ) := by
        exact_mod_cast Nat.choose_le_choose 2 (Nat.mul_le_mul_left (2 * (m + 1)) hrraw_le)
      gcongr
    have h1n : (1 : ℝ) ≤ C_Mboth * (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
      have h1 := Real.one_le_rpow hn_one (show 0 ≤ ((s * R_pos ^ 2 : ℕ) : ℝ) * δ by positivity)
      nlinarith
    have hp_le_q : P.p ≤ P.q :=
      Real.rpow_le_rpow_of_exponent_le hn_one (by linarith)
    have hsum_le : P.q * M_both + P.p * (1 + M_both) ≤
        3 * C_Mboth * (n : ℝ) ^ (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
      have h1 : P.q * M_both ≤ C_Mboth * (n : ℝ) ^ (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
        calc P.q * M_both
            ≤ (n : ℝ) ^ (-βStep) * (C_Mboth * (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ)) :=
              mul_le_mul_of_nonneg_left hMb_le (Real.rpow_nonneg hn_pos.le _)
          _ = C_Mboth * (n : ℝ) ^ (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
              rw [Real.rpow_add hn_pos]; ring
      have h2 : P.p * (1 + M_both) ≤
          2 * C_Mboth * (n : ℝ) ^ (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
        have h1M : 1 + M_both ≤ 2 * C_Mboth * (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
          linarith
        have hMb0 : 0 ≤ M_both :=
          hStepOK.hγ0.trans ((le_max_left P.γ M).trans (le_max_right _ _))
        have hpq : P.p * (1 + M_both) ≤ P.q * (1 + M_both) :=
          mul_le_mul_of_nonneg_right hp_le_q (by linarith)
        calc P.p * (1 + M_both) ≤ P.q * (1 + M_both) := hpq
          _ ≤ (n : ℝ) ^ (-βStep) * (2 * C_Mboth * (n : ℝ) ^ (((s * R_pos ^ 2 : ℕ) : ℝ) * δ)) :=
              mul_le_mul_of_nonneg_left h1M (Real.rpow_nonneg hn_pos.le _)
          _ = 2 * C_Mboth * (n : ℝ) ^ (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ) := by
              rw [Real.rpow_add hn_pos]; ring
      linarith
    have hdiv : shrinkConst m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk ≤
        C_shIn * (n : ℝ) ^ (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ + ε_sh) := by
      dsimp only [P, mkApproxParams, C_shIn]
      rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg]
      calc shrinkConst m rOut * (P.q * M_both + P.p * (1 + M_both)) * (n : ℝ) ^ ε_sh
          ≤ shrinkConst m R_raw *
              (3 * C_Mboth * (n : ℝ) ^ (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ)) *
              (n : ℝ) ^ ε_sh := by
              have hsc0 : 0 ≤ shrinkConst m rOut := by unfold shrinkConst; positivity
              have hscR0 : 0 ≤ shrinkConst m R_raw := by unfold shrinkConst; positivity
              gcongr
        _ = _ := by
              rw [Real.rpow_add hn_pos (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ) ε_sh]; ring
    refine hdiv.trans ?_
    have hexp : -βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ + ε_sh ≤ -(βStep / 8) - βStep / 4 := by
      rw [hεsh_eq]; linarith [hδ_β]
    calc C_shIn * (n : ℝ) ^ (-βStep + ((s * R_pos ^ 2 : ℕ) : ℝ) * δ + ε_sh)
        ≤ C_shIn * (n : ℝ) ^ (-(βStep / 8) + -(βStep / 4)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
            (by dsimp only [C_shIn, shrinkConst]; positivity)
      _ = (C_shIn * (n : ℝ) ^ (-(βStep / 8))) * (n : ℝ) ^ (-(βStep / 4)) := by
          rw [Real.rpow_add hn_pos]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(βStep / 4)) :=
          mul_le_mul_of_nonneg_right (hN₁₃ n hge13) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(βStep / 4)) := one_mul _
  have hsq_le : ((n ^ 2 + 1 : ℝ) ^ rOut) ≤ (2 : ℝ) ^ R_raw * (n : ℝ) ^ (2 * (R_raw : ℝ)) :=
    sq_add_one_pow_le hn1 hrraw_le
  have hsh_raw : (g : ℝ) * (1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) * ((n ^ 2 + 1 : ℝ) ^ rOut) *
      (shrinkConst m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ m ≤
      (2 * (2 : ℝ) ^ R_raw * (2 : ℝ) ^ R_raw) *
        (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (R_raw : ℝ) - (m : ℝ) * (βStep / 4)) := by
    have h1p : 1 + ((n ^ 2 + 1 : ℝ) ^ rOut) ≤
        2 * ((2 : ℝ) ^ R_raw * (n : ℝ) ^ (2 * (R_raw : ℝ))) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ R_raw * (n : ℝ) ^ (2 * (R_raw : ℝ)) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (Real.one_le_rpow hn_one (by positivity))
      linarith
    have hpow_m : (shrinkConst m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ m ≤
        (n : ℝ) ^ (-((m : ℝ) * (βStep / 4))) := by
      refine (pow_le_pow_left₀ (by unfold shrinkConst; positivity) hinner m).trans_eq ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(βStep / 4))), ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    have hg1 : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) :=
      hg_η₀.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
    calc _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) *
            (2 * ((2 : ℝ) ^ R_raw * (n : ℝ) ^ (2 * (R_raw : ℝ)))) *
            ((2 : ℝ) ^ R_raw * (n : ℝ) ^ (2 * (R_raw : ℝ))) *
            (n : ℝ) ^ (-((m : ℝ) * (βStep / 4))) := by
            have : 0 ≤ shrinkConst m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk := by
              unfold shrinkConst; positivity
            gcongr
      _ = (2 * (2 : ℝ) ^ R_raw * (2 : ℝ) ^ R_raw) *
            (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (R_raw : ℝ) - (m : ℝ) * (βStep / 4)) := by
            rw [show ((k : ℝ) + 1) / 4 + 4 * (R_raw : ℝ) - (m : ℝ) * (βStep / 4) =
                (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_raw : ℝ)) +
                  (-((m : ℝ) * (βStep / 4))) by ring,
              Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_add hn_pos]
            ring
  have hch_lo : (n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ (n.choose k : ℝ) := by
    have hsub : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : k ≤ n)]; have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
      linarith
    calc (n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))
        = ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) := by rw [div_pow, div_div]
      _ ≤ ((n - k : ℕ) : ℝ) ^ k / (k.factorial : ℝ) := by gcongr
      _ ≤ (n.choose k : ℝ) := choose_ge_sub_pow_div_factorial (by omega)
  have hqkd : (P.q ^ k) ^ d = (n : ℝ) ^ (-((d : ℝ) * βStep * (k : ℝ))) := by
    dsimp only [P, mkApproxParams]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-βStep)), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hexp_sh : ((d : ℝ) * βStep * (k : ℝ)) + (((k : ℝ) + 1) / 4 + 4 * (R_raw : ℝ) -
      (m : ℝ) * (βStep / 4)) ≤ -1 := by
    have hm1 : 3 * (k : ℝ) + 4 * (R_raw : ℝ) + 4 * (R_pos : ℝ) + 10 ≤ (m : ℝ) * (βStep / 4) :=
      hm_gap.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m))
    have hd1 : (d : ℝ) * βStep * (k : ℝ) ≤ η₀ / 16 :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ d) hβ_pos.le)
        (Nat.cast_nonneg k)).trans hβ_eta
    linarith only [hm1, hd1, hη₀_pos, hβ_pos, _hη₀_half, hk]
  have hplanted : (n : ℝ) ^ k * ((g : ℝ) * (1 + ((n ^ 2 + 1 : ℝ) ^ rOut)) *
      ((n ^ 2 + 1 : ℝ) ^ rOut) *
      (shrinkConst m rOut * (P.q * M_both + P.p * (1 + M_both)) / P.γShrunk) ^ m) ≤
      (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by
    have h1 := hN₁₄ n hge14
    have hmul := mul_le_mul_of_nonneg_left hsh_raw (pow_nonneg hn_pos.le k)
    have h2 : C_shFin * (n : ℝ) ^ (-1 : ℝ) ≤ δ_layer / 12 := h1
    have h3 : (n : ℝ) ^ k * ((2 * (2 : ℝ) ^ R_raw * (2 : ℝ) ^ R_raw) *
          (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (R_raw : ℝ) - (m : ℝ) * (βStep / 4))) ≤
        (C_shFin * (n : ℝ) ^ (-1 : ℝ)) * ((P.q ^ k) ^ d * ((n : ℝ) ^ k /
          ((2 : ℝ) ^ k * (k.factorial : ℝ)))) := by
      rw [hqkd]
      have hrew : (C_shFin * (n : ℝ) ^ (-1 : ℝ)) * ((n : ℝ) ^ (-((d : ℝ) * βStep * (k : ℝ))) *
          ((n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)))) =
          (n : ℝ) ^ k * ((2 * (2 : ℝ) ^ R_raw * (2 : ℝ) ^ R_raw) *
            (n : ℝ) ^ (-1 - (d : ℝ) * βStep * (k : ℝ))) := by
        dsimp only [C_shFin]
        rw [show (-1 : ℝ) - (d : ℝ) * βStep * (k : ℝ) = (-1 : ℝ) + -((d : ℝ) * βStep * (k : ℝ))
            by ring, Real.rpow_add hn_pos]
        have hfac : (2 : ℝ) ^ k * (k.factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfac]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith)) (by positivity)) (by positivity)
    calc _ ≤ (n : ℝ) ^ k * ((2 * (2 : ℝ) ^ R_raw * (2 : ℝ) ^ R_raw) *
            (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 4 * (R_raw : ℝ) - (m : ℝ) * (βStep / 4))) := hmul
      _ ≤ (C_shFin * (n : ℝ) ^ (-1 : ℝ)) * ((P.q ^ k) ^ d * ((n : ℝ) ^ k /
            ((2 : ℝ) ^ k * (k.factorial : ℝ)))) := h3
      _ ≤ (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left hch_lo (by positivity))
            (by positivity) (by positivity)
  refine ⟨?_, hplanted⟩
  have hqle : (P.q ^ k) ^ d * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
    have h1 : (P.q ^ k) ^ d ≤ 1 := pow_le_one₀ (pow_nonneg hStepOK.hq0 _)
      (pow_le_one₀ hStepOK.hq0 hStepOK.hq1)
    have h2 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
      have hch := choose_le_pow_div_factorial n k
      have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      exact hch.trans (div_le_self (by positivity) hfac)
    exact (mul_le_mul h1 h2 (Nat.cast_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hnk_pos : (0 : ℝ) < (n : ℝ) ^ k := pow_pos hn_pos k
  have : (n : ℝ) ^ k * _ ≤ (n : ℝ) ^ k * (δ_layer / 12) :=
    hplanted.trans
      (by rw [mul_comm ((n : ℝ) ^ k)]; exact mul_le_mul_of_nonneg_left hqle (by positivity))
  exact le_of_mul_le_mul_left this hnk_pos

/-- Asymptotic raw-gate evaluation and batch-failure error bound (`hraw_eval_err`). -/
private theorem ParamSetup.exists_raw_eval_err {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      let δ_layer := ε / (8 * ((d + 1 : ℕ) : ℝ))
      ParamsStepOK n P →
      (∀ ℓ < d, 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * widthAt S.s ℓ + 1)) ^ S.s ≤ 2) →
      (∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos ≤
          (n : ℝ) ^ (-(S.ε_γ / 2))) →
      ∀ ℓ < d,
        let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * r + 1)) ^ S.s
        let W := (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
        let β_max := ((d + 1 : ℕ) : ℝ) * S.βStep
        let trW := P.γ * ((2 : ℝ) ^ ((S.s + 1) * r) * P.γ) ^ S.s +
          ((2 : ℝ) ^ (S.s * r) * P.γ) ^ S.s + D0W * W ^ S.s
        let bCnt := ((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)
        let bErr := 2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) +
          ((2 : ℝ) ^ (2 * (S.m * (rPos + r) + k.choose 2) + 4) * P.τ) ^ S.m +
          ((n ^ 2 + 1 : ℝ) ^ r) *
            Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))
        (g : ℝ) * (2 : ℝ) ^ rOut * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β_max * (k : ℝ)) * trW +
          (g : ℝ) * bCnt * bErr ≤ δ_layer / 12 := by
  rcases S with ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, hε, hη₀_pos, hη₀_le, hη₀_half, hs1,
    hβ_pos, hβ_eta, _hβ_alpha, _hβ_quarter, hεγ_eq, _hεsh_eq, hs_γ, hδ_pos, _hδ_γ, _hδ_β, _hδ_η,
    hm_gap⟩
  have hεγ_pos : 0 < ε_γ := by rw [hεγ_eq]; positivity
  set δ_layer : ℝ := ε / (8 * ((d + 1 : ℕ) : ℝ))
  have hδl_pos : 0 < δ_layer := by positivity
  set R_d : ℕ := widthAt s d; set R_pos : ℕ := rPosMax s d; set R_raw : ℕ := rRaw s R_d
  have hRd_pos : 1 ≤ R_d := widthAt_pos hs1 d
  have hRpos_pos : 1 ≤ R_pos := Nat.mul_pos (Nat.succ_pos s) hRd_pos
  set C_clean : ℝ := (2 : ℝ) ^ (R_raw + R_pos)
  obtain ⟨N₄, hN₄⟩ := exists_rpow_neg_le (C := C_clean) (a := ε_γ / 2) (t := 1)
    (by positivity) (by positivity) zero_lt_one
  set C_rawTr : ℝ := (2 : ℝ) ^ R_raw * (2 * (k : ℝ)) ^ k * 4
  obtain ⟨N₁₅, hN₁₅⟩ := exists_rpow_neg_le (C := C_rawTr) (a := 1) (t := δ_layer / 24)
    (by positivity) zero_lt_one (by positivity)
  set C_bCnt : ℝ := (2 : ℝ) ^ (R_raw + R_pos)
  set c_exp : ℝ := 1 / (8 * (R_pos : ℝ) * (1 + (2 : ℝ) ^ R_pos))
  obtain ⟨N₁₆, hN₁₆⟩ := exists_rpow_exp_neg_le (C := 2 * C_bCnt)
    (b := ((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ)) (c₁ := c_exp) (a := δ)
    (t := δ_layer / 72) (by positivity) (by positivity) hδ_pos (by positivity)
  obtain ⟨N₁₇, hN₁₇⟩ := exists_rpow_exp_neg_le (C := C_bCnt * (2 : ℝ) ^ R_d)
    (b := ((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ) + 2 * (R_d : ℝ))
    (c₁ := c_exp) (a := δ / 2) (t := δ_layer / 72) (by positivity) (by positivity)
    (by positivity) (by positivity)
  set C_bMom : ℝ := C_bCnt * ((2 : ℝ) ^ (2 * (m * (R_pos + R_d) + k.choose 2) + 4)) ^ m
  obtain ⟨N₁₈, hN₁₈⟩ := exists_rpow_neg_le (C := C_bMom) (a := 1) (t := δ_layer / 72)
    (by positivity) zero_lt_one (by positivity)
  let Ns : List ℕ := [1, N₄, N₁₅, N₁₆, N₁₇, N₁₈]
  refine ⟨Ns.foldr max 0, fun n hn g hg hStepOK hD0W_le2 hW_bound ℓ hℓ => ?_⟩
  dsimp only [ParamSetup.mkP] at hStepOK hD0W_le2 hW_bound ⊢
  have hn1 : 1 ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge4 : N₄ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge15 : N₁₅ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge16 : N₁₆ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge17 : N₁₇ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge18 : N₁₈ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  change _ ≤ δ_layer / 12
  have hγ0 : 0 ≤ P.γ := hStepOK.hγ0
  have hτ0 : 0 < P.τ := hStepOK.hτ0
  have hg_η₀ : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η₀) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
  have hr_le : widthAt s ℓ ≤ R_d := widthAt_mono hs1 hℓ.le
  have hrp_le : (s + 1) * widthAt s ℓ ≤ R_pos := Nat.mul_le_mul_left (s + 1) hr_le
  have hrraw_le : rRaw s (widthAt s ℓ) ≤ R_raw := rRaw_widthAt_le hs1 hℓ.le
  set r := widthAt s ℓ
  set rPos := (s + 1) * r
  set rOut := rRaw s r
  set M := cleanSpreadBound rPos (P.thresh 0 + 1)
  set D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s
  set W := (1 + M) * (2 : ℝ) ^ (s * r + s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
  set β_max := ((d + 1 : ℕ) : ℝ) * βStep
  have htrW_le : P.γ * ((2 : ℝ) ^ ((s + 1) * r) * P.γ) ^ s +
      ((2 : ℝ) ^ (s * r) * P.γ) ^ s + D0W * W ^ s ≤ 4 * (n : ℝ) ^ (-((k : ℝ) + 4)) := by
    have h2p1 : (2 : ℝ) ^ ((s + 1) * r) * P.γ ≤ (n : ℝ) ^ (-(ε_γ / 2)) := by
      have h1 : (2 : ℝ) ^ ((s + 1) * r) ≤ C_clean :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ ((s + 1) * r) * P.γ
          ≤ C_clean * (n : ℝ) ^ (-ε_γ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le _)
        _ = (C_clean * (n : ℝ) ^ (-(ε_γ / 2))) * (n : ℝ) ^ (-(ε_γ / 2)) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
        _ ≤ 1 * (n : ℝ) ^ (-(ε_γ / 2)) :=
            mul_le_mul_of_nonneg_right (hN₄ n hge4) (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-(ε_γ / 2)) := one_mul _
    have h2p2 : (2 : ℝ) ^ (s * r) * P.γ ≤ (n : ℝ) ^ (-(ε_γ / 2)) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_right r (Nat.le_succ s))) (Real.rpow_nonneg hn_pos.le _)) h2p1
    have hpow_s : ((n : ℝ) ^ (-(ε_γ / 2))) ^ s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-(ε_γ / 2))), ← Real.rpow_mul hn_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hn_one (by linarith)
    have ht1 : P.γ * ((2 : ℝ) ^ ((s + 1) * r) * P.γ) ^ s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by
      calc _ ≤ 1 * ((n : ℝ) ^ (-(ε_γ / 2))) ^ s :=
            mul_le_mul hStepOK.hγ1 (pow_le_pow_left₀ (by positivity) h2p1 s)
              (by positivity) zero_le_one
        _ ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by rw [one_mul]; exact hpow_s
    have ht2 : ((2 : ℝ) ^ (s * r) * P.γ) ^ s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) :=
      (pow_le_pow_left₀ (by positivity) h2p2 s).trans hpow_s
    have ht3 : D0W * W ^ s ≤ 2 * (n : ℝ) ^ (-((k : ℝ) + 4)) := by
      have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos
        (by linarith [P.thresh_nonneg hStepOK.hL1 0])
      have hW0 : 0 ≤ W := by dsimp only [W]; positivity
      exact mul_le_mul (hD0W_le2 ℓ hℓ)
        ((pow_le_pow_left₀ hW0 (hW_bound ℓ hℓ) s).trans hpow_s) (by positivity) (by norm_num)
    linarith
  have hPart1 : (g : ℝ) * (2 : ℝ) ^ rOut * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β_max * (k : ℝ)) *
      (P.γ * ((2 : ℝ) ^ ((s + 1) * r) * P.γ) ^ s + ((2 : ℝ) ^ (s * r) * P.γ) ^ s +
        D0W * W ^ s) ≤ δ_layer / 24 := by
    have hg1 : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) :=
      hg_η₀.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
    have hexp : ((k : ℝ) + 1) / 4 + β_max * (k : ℝ) - ((k : ℝ) + 4) ≤ -1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [hβ_eta, hη₀_half]
    calc _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) * (2 : ℝ) ^ R_raw * (2 * (k : ℝ)) ^ k *
            (n : ℝ) ^ (β_max * (k : ℝ)) * (4 * (n : ℝ) ^ (-((k : ℝ) + 4))) := by
            have h2r : (2 : ℝ) ^ rOut ≤ (2 : ℝ) ^ R_raw := pow_le_pow_right₀ (by norm_num) hrraw_le
            have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos
              (by linarith [P.thresh_nonneg hStepOK.hL1 0])
            have hW0 : 0 ≤ W := by dsimp only [W]; positivity
            gcongr
      _ = C_rawTr * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + β_max * (k : ℝ) - ((k : ℝ) + 4)) := by
            dsimp only [C_rawTr]
            rw [show ((k : ℝ) + 1) / 4 + β_max * (k : ℝ) - ((k : ℝ) + 4) =
                (((k : ℝ) + 1) / 4 + β_max * (k : ℝ)) + (-((k : ℝ) + 4)) by ring,
              Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring
      _ ≤ C_rawTr * (n : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one hexp)
              (by dsimp only [C_rawTr]; positivity)
      _ ≤ δ_layer / 24 := hN₁₅ n hge15
  have hPart2 : (g : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)) *
      (2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) +
        ((2 : ℝ) ^ (2 * (m * (rPos + r) + k.choose 2) + 4) * P.τ) ^ m +
        ((n ^ 2 + 1 : ℝ) ^ r) *
          Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))) ≤
      δ_layer / 24 := by
    have hg1 : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) :=
      hg_η₀.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
    have hsq : ∀ t u : ℕ, t ≤ u →
        ((n ^ 2 + 1 : ℝ) ^ t) ≤ (2 : ℝ) ^ u * (n : ℝ) ^ (2 * (u : ℝ)) :=
      fun _ _ htu => sq_add_one_pow_le hn1 htu
    have hgbCnt : (g : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)) ≤
        C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ)) := by
      calc _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) *
              (((2 : ℝ) ^ R_raw * (n : ℝ) ^ (2 * (R_raw : ℝ))) *
               ((2 : ℝ) ^ R_pos * (n : ℝ) ^ (2 * (R_pos : ℝ)))) := by
              have h1 := hsq rOut R_raw hrraw_le
              have h2 := hsq rPos R_pos hrp_le
              gcongr
        _ = C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ)) := by
              dsimp only [C_bCnt]
              rw [pow_add, Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring
    have hden_le : 8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos) ≤
        8 * (R_pos : ℝ) * (1 + (2 : ℝ) ^ R_pos) := by
      have h1 : (rPos : ℝ) ≤ (R_pos : ℝ) := by exact_mod_cast hrp_le
      have h2 : (2 : ℝ) ^ rPos ≤ (2 : ℝ) ^ R_pos := pow_le_pow_right₀ (by norm_num) hrp_le
      gcongr
    have hrp_pos : 0 < (rPos : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos s) (widthAt_pos hs1 ℓ))
    have hb1 : (g : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)) *
        (2 * Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))) ≤ δ_layer / 72 := by
      have hexp : Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) ≤
          Real.exp (-c_exp * (n : ℝ) ^ δ) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, show -c_exp * (n : ℝ) ^ δ = -((n : ℝ) ^ δ /
            (8 * (R_pos : ℝ) * (1 + (2 : ℝ) ^ R_pos))) by dsimp only [c_exp]; ring]
        exact neg_le_neg (div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _)
          (by positivity) hden_le)
      calc _ ≤ (C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ))) *
              (2 * Real.exp (-c_exp * (n : ℝ) ^ δ)) :=
            mul_le_mul hgbCnt (mul_le_mul_of_nonneg_left hexp (by norm_num))
              (by positivity) (by positivity)
        _ = (2 * C_bCnt) * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ)) *
              Real.exp (-c_exp * (n : ℝ) ^ δ) := by ring
        _ ≤ δ_layer / 72 := hN₁₆ n hge16
    have hb2 : (g : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)) *
        ((2 : ℝ) ^ (2 * (m * (rPos + r) + k.choose 2) + 4) * P.τ) ^ m ≤ δ_layer / 72 := by
      have hpow_le : ((2 : ℝ) ^ (2 * (m * (rPos + r) + k.choose 2) + 4) * P.τ) ^ m ≤
          ((2 : ℝ) ^ (2 * (m * (R_pos + R_d) + k.choose 2) + 4)) ^ m *
            (n : ℝ) ^ (-((m : ℝ) * (δ / 2))) := by
        rw [mul_pow]
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
          (by have := Nat.mul_le_mul_left m (show rPos + r ≤ R_pos + R_d by omega); omega)) m)
          ?_ (by positivity) (by positivity)
        dsimp only [P, mkApproxParams]
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(δ / 2))), ← Real.rpow_mul hn_pos.le]
        exact le_of_eq (by congr 1; ring)
      have hexp : ((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ) - (m : ℝ) * (δ / 2) ≤
          -1 := by
        have hm1 : 3 * (k : ℝ) + 4 * (R_raw : ℝ) + 4 * (R_pos : ℝ) + 10 ≤ (m : ℝ) * (δ / 2) :=
          hm_gap.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg m))
        linarith
      calc _ ≤ (C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ))) *
              (((2 : ℝ) ^ (2 * (m * (R_pos + R_d) + k.choose 2) + 4)) ^ m *
                (n : ℝ) ^ (-((m : ℝ) * (δ / 2)))) :=
            mul_le_mul hgbCnt hpow_le (by positivity) (by positivity)
        _ = C_bMom * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ) -
              (m : ℝ) * (δ / 2)) := by
            dsimp only [C_bMom]
            rw [show ((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ) - (m : ℝ) * (δ / 2) =
                (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ)) +
                  (-((m : ℝ) * (δ / 2))) by ring,
              Real.rpow_add hn_pos (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ))
                (-((m : ℝ) * (δ / 2)))]; ring
        _ ≤ C_bMom * (n : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one hexp)
              (by dsimp only [C_bMom]; positivity)
        _ ≤ δ_layer / 72 := hN₁₈ n hge18
    have hb3 : (g : ℝ) * (((n ^ 2 + 1 : ℝ) ^ rOut) * ((n ^ 2 + 1 : ℝ) ^ rPos)) *
        (((n ^ 2 + 1 : ℝ) ^ r) *
          Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)))) ≤ δ_layer / 72 := by
      have hτL : P.τ * P.L = (n : ℝ) ^ (δ / 2) := by
        dsimp only [P, mkApproxParams]; rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hexp : Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) ≤
          Real.exp (-c_exp * (n : ℝ) ^ (δ / 2)) := by
        apply Real.exp_le_exp.mpr
        rw [hτL, neg_div, show -c_exp * (n : ℝ) ^ (δ / 2) = -((n : ℝ) ^ (δ / 2) /
            (8 * (R_pos : ℝ) * (1 + (2 : ℝ) ^ R_pos))) by dsimp only [c_exp]; ring]
        exact neg_le_neg (div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _)
          (by positivity) hden_le)
      calc _ ≤ (C_bCnt * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ))) *
              (((2 : ℝ) ^ R_d * (n : ℝ) ^ (2 * (R_d : ℝ))) *
                Real.exp (-c_exp * (n : ℝ) ^ (δ / 2))) :=
            mul_le_mul hgbCnt (mul_le_mul (hsq r R_d hr_le) hexp (Real.exp_pos _).le
              (by positivity)) (by positivity) (by positivity)
        _ = (C_bCnt * (2 : ℝ) ^ R_d) *
              (n : ℝ) ^ (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ) + 2 * (R_d : ℝ)) *
              Real.exp (-c_exp * (n : ℝ) ^ (δ / 2)) := by
            rw [Real.rpow_add hn_pos (((k : ℝ) + 1) / 4 + 2 * (R_raw : ℝ) + 2 * (R_pos : ℝ))
              (2 * (R_d : ℝ))]; ring
        _ ≤ δ_layer / 72 := hN₁₇ n hge17
    linarith
  exact (add_le_add hPart1 hPart2).trans (by linarith)

/-- Asymptotic restriction-eval error bound (`hrestr_eval_err`). -/
private theorem ParamSetup.exists_restr_eval_err {k d : ℕ} {η ε : ℝ}
    (S : ParamSetup k d η ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      let δ_layer := ε / (8 * ((d + 1 : ℕ) : ℝ))
      ParamsStepOK n P →
      ∀ ℓ < d,
        let rOut := rRaw S.s (widthAt S.s ℓ); let rNext := widthAt S.s (ℓ + 1)
        let γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s
        let β_max := ((d + 1 : ℕ) : ℝ) * S.βStep
        let trW := P.γShrunk * ((2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s +
          ((2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s + γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ S.s
        (g : ℝ) * (2 : ℝ) ^ rNext * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β_max * (k : ℝ)) * trW ≤
          δ_layer / 12 := by
  rcases S with ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, hε, hη₀_pos, hη₀_le, hη₀_half, hs1,
    hβ_pos, hβ_eta, _hβ_alpha, _hβ_quarter, hεγ_eq, hεsh_eq, hs_γ, _hδ_pos, _hδ_γ, _hδ_β, _hδ_η,
    _hm_gap⟩
  have hεsh_pos : 0 < ε_sh := by rw [hεsh_eq]; positivity
  set δ_layer : ℝ := ε / (8 * ((d + 1 : ℕ) : ℝ))
  have hδl_pos : 0 < δ_layer := by positivity
  set R_d : ℕ := widthAt s d; set R_raw : ℕ := rRaw s R_d; set R_next : ℕ := widthAt s (d + 1)
  set C_sh1 : ℝ := ((2 : ℝ) ^ (2 * s * R_raw + 1)) ^ s
  obtain ⟨N₁₂, hN₁₂⟩ := exists_rpow_neg_le (C := (2 : ℝ) ^ R_next * C_sh1) (a := ε_sh / 4) (t := 1)
    (by positivity) (by positivity) zero_lt_one
  set C_restrTr : ℝ := (2 : ℝ) ^ R_next * (2 * (k : ℝ)) ^ k * 3
  obtain ⟨N₁₉, hN₁₉⟩ := exists_rpow_neg_le (C := C_restrTr) (a := 1) (t := δ_layer / 12)
    (by positivity) zero_lt_one (by positivity)
  let Ns : List ℕ := [1, N₁₂, N₁₉]
  refine ⟨Ns.foldr max 0, fun n hn g hg hStepOK ℓ hℓ => ?_⟩
  dsimp only [ParamSetup.mkP] at hStepOK ⊢
  have hn1 : 1 ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge12 : N₁₂ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge19 : N₁₉ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  change _ ≤ δ_layer / 12
  have hγsh0 : 0 < P.γShrunk := hStepOK.hγsh0
  have hg_η₀ : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η₀) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
  have hrpow_le_one : ∀ {x : ℝ}, x ≤ 0 → (n : ℝ) ^ x ≤ 1 := fun hx =>
    Real.rpow_le_one_of_one_le_of_nonpos hn_one hx
  have hrraw_le : rRaw s (widthAt s ℓ) ≤ R_raw := rRaw_widthAt_le hs1 hℓ.le
  have hrnext_le : widthAt s (ℓ + 1) ≤ R_next := widthAt_mono hs1 (Nat.succ_le_succ hℓ.le)
  set rOut := rRaw s (widthAt s ℓ)
  set rNext := widthAt s (ℓ + 1)
  set γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s
  set β_max := ((d + 1 : ℕ) : ℝ) * βStep
  have hγ₁_le1 : γ₁ ≤ 1 := hStepOK.hγ_sh_sm ℓ hℓ
  have h2γ₁ : (2 : ℝ) ^ rNext * γ₁ ≤ (n : ℝ) ^ (-(ε_sh / 4)) := by
    have h1 : ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s ≤ C_sh1 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by have := Nat.mul_le_mul_left (2 * s) hrraw_le; omega)) s
    have h2 : (2 : ℝ) ^ rNext ≤ (2 : ℝ) ^ R_next := pow_le_pow_right₀ (by norm_num) hrnext_le
    calc (2 : ℝ) ^ rNext * γ₁
        ≤ ((2 : ℝ) ^ R_next * C_sh1) * (n : ℝ) ^ (-ε_sh) := by
          dsimp only [γ₁, P, mkApproxParams]
          have : (2 : ℝ) ^ rNext * ((n : ℝ) ^ (-ε_sh) * ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s) =
              ((2 : ℝ) ^ rNext * ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s) * (n : ℝ) ^ (-ε_sh) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity))
            (Real.rpow_nonneg hn_pos.le _)
      _ ≤ ((2 : ℝ) ^ R_next * C_sh1) * (n : ℝ) ^ (-(ε_sh / 4) + -(ε_sh / 4)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
            (by positivity)
      _ = (((2 : ℝ) ^ R_next * C_sh1) * (n : ℝ) ^ (-(ε_sh / 4))) * (n : ℝ) ^ (-(ε_sh / 4)) := by
          rw [Real.rpow_add hn_pos]; ring
      _ ≤ 1 * (n : ℝ) ^ (-(ε_sh / 4)) :=
          mul_le_mul_of_nonneg_right (hN₁₂ n hge12) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-(ε_sh / 4)) := one_mul _
  have h2γsh : (2 : ℝ) ^ (s * rOut) * P.γShrunk ≤ (n : ℝ) ^ (-(ε_sh / 4)) := by
    have h1 : (2 : ℝ) ^ (s * rOut) ≤ (2 : ℝ) ^ rNext :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
    have h2 : P.γShrunk ≤ γ₁ := by
      dsimp only [γ₁]
      have : (1 : ℝ) ≤ ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s :=
        one_le_pow₀ (one_le_pow₀ (by norm_num))
      nlinarith [hγsh0]
    exact (mul_le_mul h1 h2 hγsh0.le (by positivity)).trans h2γ₁
  have hpow_s : ((n : ℝ) ^ (-(ε_sh / 4))) ^ s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-(ε_sh / 4))), ← Real.rpow_mul hn_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hn_one ?_
    have : ε_γ / 2 ≤ ε_sh / 4 := by rw [hεγ_eq, hεsh_eq]; linarith
    nlinarith [hs_γ]
  have htrW : P.γShrunk * ((2 : ℝ) ^ (s * rOut) * P.γShrunk) ^ s +
      ((2 : ℝ) ^ (s * rOut) * P.γShrunk) ^ s + γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ s ≤
      3 * (n : ℝ) ^ (-((k : ℝ) + 4)) := by
    have hγsh1 : P.γShrunk ≤ 1 := hrpow_le_one (by linarith)
    have ht1 : P.γShrunk * ((2 : ℝ) ^ (s * rOut) * P.γShrunk) ^ s ≤
        (n : ℝ) ^ (-((k : ℝ) + 4)) := by
      calc _ ≤ 1 * ((n : ℝ) ^ (-(ε_sh / 4))) ^ s :=
            mul_le_mul hγsh1 (pow_le_pow_left₀ (by positivity) h2γsh s) (by positivity) zero_le_one
        _ ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by rw [one_mul]; exact hpow_s
    have ht2 : ((2 : ℝ) ^ (s * rOut) * P.γShrunk) ^ s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) :=
      (pow_le_pow_left₀ (by positivity) h2γsh s).trans hpow_s
    have ht3 : γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ s ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by
      calc _ ≤ 1 * ((n : ℝ) ^ (-(ε_sh / 4))) ^ s :=
            mul_le_mul hγ₁_le1 (pow_le_pow_left₀ (by dsimp only [γ₁]; positivity) h2γ₁ s)
              (by dsimp only [γ₁]; positivity) zero_le_one
        _ ≤ (n : ℝ) ^ (-((k : ℝ) + 4)) := by rw [one_mul]; exact hpow_s
    linarith
  have hg1 : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) :=
    hg_η₀.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
  have hexp : ((k : ℝ) + 1) / 4 + β_max * (k : ℝ) - ((k : ℝ) + 4) ≤ -1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [hβ_eta, hη₀_half]
  calc _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4) * (2 : ℝ) ^ R_next * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (β_max * (k : ℝ)) * (3 * (n : ℝ) ^ (-((k : ℝ) + 4))) := by
          have h2r : (2 : ℝ) ^ rNext ≤ (2 : ℝ) ^ R_next := pow_le_pow_right₀ (by norm_num) hrnext_le
          have hγ₁0 : 0 ≤ γ₁ := by dsimp only [γ₁]; positivity
          gcongr
    _ = C_restrTr * (n : ℝ) ^ (((k : ℝ) + 1) / 4 + β_max * (k : ℝ) - ((k : ℝ) + 4)) := by
          dsimp only [C_restrTr]
          rw [show ((k : ℝ) + 1) / 4 + β_max * (k : ℝ) - ((k : ℝ) + 4) =
              (((k : ℝ) + 1) / 4 + β_max * (k : ℝ)) + (-((k : ℝ) + 4)) by ring,
            Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring
    _ ≤ C_restrTr * (n : ℝ) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one hexp)
            (by dsimp only [C_restrTr]; positivity)
    _ ≤ δ_layer / 12 := hN₁₉ n hge19

/-- Asymptotic raw and restricted smallness error bounds (`hraw_small_err`, `hrestr_small_err`). -/
private theorem ParamSetup.exists_small_err {k d : ℕ} {η ε : ℝ} (S : ParamSetup k d η ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
      let P := S.mkP n
      let δ_layer := ε / (8 * ((d + 1 : ℕ) : ℝ))
      ParamsStepOK n P →
      (∀ ℓ < d, cleanSpreadBound ((S.s + 1) * widthAt S.s ℓ) (P.thresh 0 + 1) ≤
        S.C_M * (n : ℝ) ^ (((rPosMax S.s d ^ 2 : ℕ) : ℝ) * S.δ)) →
      (∀ ℓ < d, 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * widthAt S.s ℓ + 1)) ^ S.s ≤ 2) →
      (∀ ℓ < d, let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos ≤
          (n : ℝ) ^ (-(S.ε_γ / 2))) →
      (∀ ℓ < d,
        let r := widthAt S.s ℓ; let rPos := (S.s + 1) * r; let rOut := rRaw S.s r
        let M := cleanSpreadBound rPos (P.thresh 0 + 1)
        let D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * S.s * r + 1)) ^ S.s
        let W := (1 + M) * (2 : ℝ) ^ (S.s * r + S.s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
        let β_max := ((d + 1 : ℕ) : ℝ) * S.βStep
        let ndW := P.γ * (1 + (2 : ℝ) ^ ((S.s + 1) * r) * P.γ) ^ S.s +
          (1 + (2 : ℝ) ^ (S.s * r) * P.γ) ^ S.s + D0W * ((1 + M) * (1 + W) ^ S.s)
        (g : ℝ) * (2 : ℝ) ^ rOut * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) * ndW ≤ δ_layer / 12) ∧
      (∀ ℓ < d,
        let rOut := rRaw S.s (widthAt S.s ℓ); let rNext := widthAt S.s (ℓ + 1)
        let γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * S.s * rOut + 1)) ^ S.s
        let β_max := ((d + 1 : ℕ) : ℝ) * S.βStep
        let ndW := P.γShrunk * (1 + (2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s +
          (1 + (2 : ℝ) ^ (S.s * rOut) * P.γShrunk) ^ S.s +
          γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ S.s
        (g : ℝ) * (2 : ℝ) ^ rNext * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) * ndW ≤ δ_layer / 12) := by
  rcases S with ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, hε, hη₀_pos, hη₀_le, _hη₀_half, hs1,
    hβ_pos, hβ_eta, _hβ_alpha, _hβ_quarter, hεγ_eq, hεsh_eq, _hs_γ, hδ_pos, _hδ_γ, _hδ_β, hδ_η,
    _hm_gap⟩
  have hεγ_pos : 0 < ε_γ := by rw [hεγ_eq]; positivity
  have hεsh_pos : 0 < ε_sh := by rw [hεsh_eq]; positivity
  set δ_layer : ℝ := ε / (8 * ((d + 1 : ℕ) : ℝ))
  have hδl_pos : 0 < δ_layer := by positivity
  set R_d : ℕ := widthAt s d; set R_pos : ℕ := rPosMax s d
  set R_raw : ℕ := rRaw s R_d; set R_next : ℕ := widthAt s (d + 1)
  set C_M : ℝ := (R_pos : ℝ) * ((2 : ℝ) ^ (R_pos + 4)) ^ R_pos
  set C_sh1 : ℝ := ((2 : ℝ) ^ (2 * s * R_raw + 1)) ^ s
  obtain ⟨N₁₀, hN₁₀⟩ := exists_rpow_neg_le (C := (2 : ℝ) ^ R_pos) (a := ε_γ) (t := 1)
    (by positivity) hεγ_pos zero_lt_one
  obtain ⟨N₁₂, hN₁₂⟩ := exists_rpow_neg_le (C := (2 : ℝ) ^ R_next * C_sh1) (a := ε_sh / 4) (t := 1)
    (by positivity) (by positivity) zero_lt_one
  set C_rawNd : ℝ := (2 : ℝ) ^ R_raw * (2 * (k : ℝ)) ^ k *
    ((2 : ℝ) ^ s + (2 : ℝ) ^ s + 2 * (1 + C_M) * (2 : ℝ) ^ s)
  obtain ⟨N₂₀, hN₂₀⟩ := exists_rpow_neg_le (C := C_rawNd) (a := η₀ / 2) (t := δ_layer / 12)
    (by positivity) (by positivity) (by positivity)
  set C_restrNd : ℝ := (2 : ℝ) ^ R_next * (2 * (k : ℝ)) ^ k * (3 * (2 : ℝ) ^ s)
  obtain ⟨N₂₁, hN₂₁⟩ := exists_rpow_neg_le (C := C_restrNd) (a := η₀ / 2) (t := δ_layer / 12)
    (by positivity) (by positivity) (by positivity)
  let Ns : List ℕ := [1, N₁₀, N₁₂, N₂₀, N₂₁]
  refine ⟨Ns.foldr max 0, fun n hn g hg hStepOK hM_bound hD0W_le2 hW_bound => ?_⟩
  dsimp only [ParamSetup.mkP, ParamSetup.C_M] at hStepOK hM_bound hD0W_le2 hW_bound ⊢
  have hn1 : 1 ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge10 : N₁₀ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge12 : N₁₂ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge20 : N₂₀ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hge21 : N₂₁ ≤ n := (le_foldr_max (by simp [Ns])).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  change (∀ ℓ < d, _ ≤ δ_layer / 12) ∧ (∀ ℓ < d, _ ≤ δ_layer / 12)
  have hγ0 : 0 ≤ P.γ := hStepOK.hγ0
  have hγsh0 : 0 < P.γShrunk := hStepOK.hγsh0
  have hτ0 : 0 < P.τ := hStepOK.hτ0
  have hg_η₀ : (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η₀) :=
    hg.trans (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
  have hrpow_le_one : ∀ {x : ℝ}, x ≤ 0 → (n : ℝ) ^ x ≤ 1 := fun hx =>
    Real.rpow_le_one_of_one_le_of_nonpos hn_one hx
  refine ⟨?_, ?_⟩
  · -- `hraw_small_err`
    intro ℓ hℓ
    have hr_le : widthAt s ℓ ≤ R_d := widthAt_mono hs1 hℓ.le
    have hrp_le : (s + 1) * widthAt s ℓ ≤ R_pos := Nat.mul_le_mul_left (s + 1) hr_le
    have hrraw_le : rRaw s (widthAt s ℓ) ≤ R_raw := rRaw_widthAt_le hs1 hℓ.le
    set r := widthAt s ℓ
    set rPos := (s + 1) * r
    set rOut := rRaw s r
    set M := cleanSpreadBound rPos (P.thresh 0 + 1)
    set D0W := 1 + P.γ * ((2 : ℝ) ^ (2 * s * r + 1)) ^ s
    set W := (1 + M) * (2 : ℝ) ^ (s * r + s * (rPos + r) + rPos) * P.γ * P.τ⁻¹ ^ rPos
    set β_max := ((d + 1 : ℕ) : ℝ) * βStep
    have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [P.thresh_nonneg hStepOK.hL1 0])
    have hW1 : W ≤ 1 := (hW_bound ℓ hℓ).trans (hrpow_le_one (by linarith))
    have h2γ1 : (2 : ℝ) ^ ((s + 1) * r) * P.γ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hrp_le)
        (Real.rpow_nonneg hn_pos.le _)).trans (hN₁₀ n hge10)
    have h2γ2 : (2 : ℝ) ^ (s * r) * P.γ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (Nat.mul_le_mul_right r (Nat.le_succ s))) (Real.rpow_nonneg hn_pos.le _)).trans h2γ1
    have h1n : (1 : ℝ) ≤ (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) :=
      Real.one_le_rpow hn_one (by positivity)
    have hndW : P.γ * (1 + (2 : ℝ) ^ ((s + 1) * r) * P.γ) ^ s +
        (1 + (2 : ℝ) ^ (s * r) * P.γ) ^ s + D0W * ((1 + M) * (1 + W) ^ s) ≤
        ((2 : ℝ) ^ s + (2 : ℝ) ^ s + 2 * (1 + C_M) * (2 : ℝ) ^ s) *
          (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
      have ht1 : P.γ * (1 + (2 : ℝ) ^ ((s + 1) * r) * P.γ) ^ s ≤
          (2 : ℝ) ^ s * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
        have h1 : P.γ * (1 + (2 : ℝ) ^ ((s + 1) * r) * P.γ) ^ s ≤ 1 * (2 : ℝ) ^ s :=
          mul_le_mul hStepOK.hγ1 (pow_le_pow_left₀ (by positivity) (by linarith) s)
            (by positivity) zero_le_one
        exact h1.trans (by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) h1n)
      have ht2 : (1 + (2 : ℝ) ^ (s * r) * P.γ) ^ s ≤
          (2 : ℝ) ^ s * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
        have h1 : (1 + (2 : ℝ) ^ (s * r) * P.γ) ^ s ≤ (2 : ℝ) ^ s :=
          pow_le_pow_left₀ (by positivity) (by linarith) s
        exact h1.trans (le_mul_of_one_le_right (by positivity) h1n)
      have ht3 : D0W * ((1 + M) * (1 + W) ^ s) ≤
          2 * (1 + C_M) * (2 : ℝ) ^ s * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
        have h1M : 1 + M ≤ (1 + C_M) * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
          have hM := hM_bound ℓ hℓ
          have hCM0 : 0 ≤ C_M := by dsimp only [C_M]; positivity
          linarith only [hM, h1n, hCM0]
        have h1W : (1 + W) ^ s ≤ (2 : ℝ) ^ s :=
          pow_le_pow_left₀ (by dsimp only [W]; positivity) (by linarith only [hW1]) s
        calc D0W * ((1 + M) * (1 + W) ^ s)
            ≤ 2 * (((1 + C_M) * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ)) * (2 : ℝ) ^ s) := by
              have hW0 : 0 ≤ W := by dsimp only [W]; positivity
              gcongr; exact hD0W_le2 ℓ hℓ
          _ = 2 * (1 + C_M) * (2 : ℝ) ^ s * (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ) := by ring
      linarith only [ht1, ht2, ht3]
    have hexp : (((k : ℝ) + 1) / 4 - η₀) + (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) +
        ((R_pos ^ 2 : ℕ) : ℝ) * δ ≤ -(η₀ / 2) := by
      have h2 : ((R_pos ^ 2 : ℕ) : ℝ) * δ ≤ η₀ / 16 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left (R_pos ^ 2) hs1)
          hδ_pos.le).trans hδ_η
      linarith only [h2, hβ_eta, hη₀_pos]
    calc _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η₀) * (2 : ℝ) ^ R_raw * (2 * (k : ℝ)) ^ k *
            (n : ℝ) ^ (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) *
            (((2 : ℝ) ^ s + (2 : ℝ) ^ s + 2 * (1 + C_M) * (2 : ℝ) ^ s) *
              (n : ℝ) ^ (((R_pos ^ 2 : ℕ) : ℝ) * δ)) := by
            have h2r : (2 : ℝ) ^ rOut ≤ (2 : ℝ) ^ R_raw := pow_le_pow_right₀ (by norm_num) hrraw_le
            have hW0 : 0 ≤ W := by dsimp only [W]; positivity
            have hγ0 := hStepOK.hγ0
            gcongr
      _ = C_rawNd * (n : ℝ) ^ ((((k : ℝ) + 1) / 4 - η₀) +
            (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) + ((R_pos ^ 2 : ℕ) : ℝ) * δ) := by
            dsimp only [C_rawNd]; rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]; ring
      _ ≤ C_rawNd * (n : ℝ) ^ (-(η₀ / 2)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one hexp)
              (by dsimp only [C_rawNd, C_M]; positivity)
      _ ≤ δ_layer / 12 := hN₂₀ n hge20
  · -- `hrestr_small_err`
    intro ℓ hℓ
    have hrraw_le : rRaw s (widthAt s ℓ) ≤ R_raw := rRaw_widthAt_le hs1 hℓ.le
    have hrnext_le : widthAt s (ℓ + 1) ≤ R_next := widthAt_mono hs1 (Nat.succ_le_succ hℓ.le)
    set rOut := rRaw s (widthAt s ℓ)
    set rNext := widthAt s (ℓ + 1)
    set γ₁ := P.γShrunk * ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s
    set β_max := ((d + 1 : ℕ) : ℝ) * βStep
    have hγ₁_le1 : γ₁ ≤ 1 := hStepOK.hγ_sh_sm ℓ hℓ
    have hγsh1 : P.γShrunk ≤ 1 := hrpow_le_one (by linarith)
    have h2γ₁ : (2 : ℝ) ^ rNext * γ₁ ≤ 1 := by
      have h1 : ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s ≤ C_sh1 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num)
          (by have := Nat.mul_le_mul_left (2 * s) hrraw_le; omega)) s
      have h2 : (2 : ℝ) ^ rNext ≤ (2 : ℝ) ^ R_next := pow_le_pow_right₀ (by norm_num) hrnext_le
      calc (2 : ℝ) ^ rNext * γ₁
          ≤ ((2 : ℝ) ^ R_next * C_sh1) * (n : ℝ) ^ (-ε_sh) := by
            dsimp only [γ₁, P, mkApproxParams]
            have : (2 : ℝ) ^ rNext * ((n : ℝ) ^ (-ε_sh) * ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s) =
                ((2 : ℝ) ^ rNext * ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s) * (n : ℝ) ^ (-ε_sh) := by
              ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity))
              (Real.rpow_nonneg hn_pos.le _)
        _ ≤ ((2 : ℝ) ^ R_next * C_sh1) * (n : ℝ) ^ (-(ε_sh / 4)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one (by linarith))
              (by positivity)
        _ ≤ 1 := hN₁₂ n hge12
    have h2γsh : (2 : ℝ) ^ (s * rOut) * P.γShrunk ≤ 1 := by
      have h1 : (2 : ℝ) ^ (s * rOut) ≤ (2 : ℝ) ^ rNext :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ (Nat.succ_pos s))
      have h2 : P.γShrunk ≤ γ₁ := by
        dsimp only [γ₁]
        have : (1 : ℝ) ≤ ((2 : ℝ) ^ (2 * s * rOut + 1)) ^ s :=
          one_le_pow₀ (one_le_pow₀ (by norm_num))
        nlinarith [hStepOK.hγsh0]
      exact (mul_le_mul h1 h2 hStepOK.hγsh0.le (by positivity)).trans h2γ₁
    have hndW : P.γShrunk * (1 + (2 : ℝ) ^ (s * rOut) * P.γShrunk) ^ s +
        (1 + (2 : ℝ) ^ (s * rOut) * P.γShrunk) ^ s + γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ s ≤
        3 * (2 : ℝ) ^ s := by
      have hγsh0 := hStepOK.hγsh0
      have ht1 : P.γShrunk * (1 + (2 : ℝ) ^ (s * rOut) * P.γShrunk) ^ s ≤ (2 : ℝ) ^ s := by
        calc _ ≤ 1 * (2 : ℝ) ^ s := mul_le_mul hγsh1
              (pow_le_pow_left₀ (by positivity) (by linarith) s) (by positivity) zero_le_one
          _ = (2 : ℝ) ^ s := one_mul _
      have ht2 : (1 + (2 : ℝ) ^ (s * rOut) * P.γShrunk) ^ s ≤ (2 : ℝ) ^ s :=
        pow_le_pow_left₀ (by positivity) (by linarith) s
      have ht3 : γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ s ≤ (2 : ℝ) ^ s := by
        calc _ ≤ 1 * (2 : ℝ) ^ s := mul_le_mul hγ₁_le1
              (pow_le_pow_left₀ (by dsimp only [γ₁]; positivity) (by linarith) s)
              (by dsimp only [γ₁]; positivity) zero_le_one
          _ = (2 : ℝ) ^ s := one_mul _
      linarith
    have hexp : (((k : ℝ) + 1) / 4 - η₀) + (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) ≤ -(η₀ / 2) := by
      linarith [hβ_eta]
    calc _ ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η₀) * (2 : ℝ) ^ R_next * (2 * (k : ℝ)) ^ k *
            (n : ℝ) ^ (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4) * (3 * (2 : ℝ) ^ s) := by
            have h2r : (2 : ℝ) ^ rNext ≤ (2 : ℝ) ^ R_next :=
              pow_le_pow_right₀ (by norm_num) hrnext_le
            have hγ₁0 : 0 ≤ γ₁ := by dsimp only [γ₁]; positivity
            have hγsh0 := hStepOK.hγsh0
            gcongr
      _ = C_restrNd * (n : ℝ) ^ ((((k : ℝ) + 1) / 4 - η₀) +
            (β_max * (k : ℝ) - ((k : ℝ) + 1) / 4)) := by
            dsimp only [C_restrNd]; rw [Real.rpow_add hn_pos]; ring
      _ ≤ C_restrNd * (n : ℝ) ^ (-(η₀ / 2)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_one hexp)
              (by dsimp only [C_restrNd]; positivity)
      _ ≤ δ_layer / 12 := hN₂₁ n hge21

/-- Asymptotic instantiation of `ParamsLayerBudget` together with the final output-DNF error
bounds for all sufficiently large `n` and all gate counts `g ≤ n ^ ((k + 1) / 4 - η)`. -/
private theorem exists_paramsLayerBudget {k d : ℕ} {η ε : ℝ}
    (hk : 3 ≤ k) (hη : 0 < η) (hε : 0 < ε) :
    ∃ (s m : ℕ) (βStep ε_γ ε_sh δ : ℝ) (N : ℕ),
      0 < βStep ∧ ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 4 ∧
      ∀ n : ℕ, N ≤ n → ∀ g : ℕ, (g : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
        let P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
        ParamsLayerBudget n g P (ε / (8 * ((d + 1 : ℕ) : ℝ))) ∧
        P.γ ≤ ε / 16 ∧
        (2 : ℝ) ^ widthAt s d * (2 * (k : ℝ)) ^ k *
          (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1) * P.γ ≤ ε / 16 := by
  have hα_pos : 0 < cliqueAlpha k := cliqueAlpha_pos (by omega)
  set η₀ : ℝ := min η (1 / 2)
  have hη₀_pos : 0 < η₀ := lt_min hη (by norm_num)
  set βStep : ℝ := min (η₀ / (16 * ((d + 1 : ℕ) : ℝ) * (k : ℝ)))
    (min (cliqueAlpha k / 16) (1 / (8 * ((d + 1 : ℕ) : ℝ))))
  have hβ_pos : 0 < βStep := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hβ_eta : ((d + 1 : ℕ) : ℝ) * βStep * (k : ℝ) ≤ η₀ / 16 := by
    have h1 : βStep ≤ η₀ / (16 * ((d + 1 : ℕ) : ℝ) * (k : ℝ)) := min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * ((d + 1 : ℕ) : ℝ) * (k : ℝ))).mp h1
    linarith
  have hβ_quarter : ((d + 1 : ℕ) : ℝ) * βStep ≤ 1 / 8 := by
    have h1 : βStep ≤ 1 / (8 * ((d + 1 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((d + 1 : ℕ) : ℝ))).mp h1
    linarith
  set ε_γ : ℝ := βStep / 8
  set ε_sh : ℝ := βStep / 2
  set s : ℕ := Nat.ceil (((k : ℝ) + 4) / (ε_γ / 2)) + 1
  have hs1 : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le _)
  have hs_γ : (k : ℝ) + 4 ≤ (s : ℝ) * (ε_γ / 2) :=
    (div_le_iff₀ (by positivity)).mp
      ((Nat.le_ceil _).trans (by dsimp only [s]; exact_mod_cast Nat.le_succ _))
  set R_pos : ℕ := rPosMax s d
  set R_raw : ℕ := rRaw s (widthAt s d)
  set denom1 : ℝ := ((s * R_pos ^ 2 + R_pos + 1 : ℕ) : ℝ)
  set δ : ℝ := min (min (ε_γ / (4 * denom1)) (βStep / (16 * denom1))) (η₀ / (16 * denom1))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_γ : ((s * R_pos ^ 2 + R_pos : ℕ) : ℝ) * δ ≤ ε_γ / 4 := by
    have h1 : δ ≤ ε_γ / (4 * denom1) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * denom1)).mp h1
    have h3 : ((s * R_pos ^ 2 + R_pos : ℕ) : ℝ) ≤ denom1 := by
      dsimp only [denom1]; exact_mod_cast Nat.le_succ _
    nlinarith
  have hδ_β : ((s * R_pos ^ 2 : ℕ) : ℝ) * δ ≤ βStep / 16 := by
    have h1 : δ ≤ βStep / (16 * denom1) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * denom1)).mp h1
    have h3 : ((s * R_pos ^ 2 : ℕ) : ℝ) ≤ denom1 := by
      dsimp only [denom1]; exact_mod_cast (by omega : s * R_pos ^ 2 ≤ s * R_pos ^ 2 + R_pos + 1)
    nlinarith
  have hδ_η : ((s * R_pos ^ 2 : ℕ) : ℝ) * δ ≤ η₀ / 16 := by
    have h1 : δ ≤ η₀ / (16 * denom1) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * denom1)).mp h1
    have h3 : ((s * R_pos ^ 2 : ℕ) : ℝ) ≤ denom1 := by
      dsimp only [denom1]; exact_mod_cast (by omega : s * R_pos ^ 2 ≤ s * R_pos ^ 2 + R_pos + 1)
    nlinarith
  set m : ℕ := Nat.ceil ((3 * (k : ℝ) + 4 * (R_raw : ℝ) + 4 * (R_pos : ℝ) + 10) /
    min (δ / 2) (βStep / 4)) + 1
  have hm_gap : 3 * (k : ℝ) + 4 * (R_raw : ℝ) + 4 * (R_pos : ℝ) + 10 ≤
      (m : ℝ) * min (δ / 2) (βStep / 4) := by
    have hmin_pos : 0 < min (δ / 2) (βStep / 4) := lt_min (by positivity) (by positivity)
    exact (div_le_iff₀ hmin_pos).mp
      ((Nat.le_ceil _).trans (by dsimp only [m]; exact_mod_cast Nat.le_succ _))
  let S : ParamSetup k d η ε :=
    ⟨s, m, η₀, βStep, ε_γ, ε_sh, δ, hk, hε, hη₀_pos, min_le_left _ _, min_le_right _ _,
     hs1, hβ_pos, hβ_eta, (min_le_right _ _).trans (min_le_left _ _), hβ_quarter,
     rfl, rfl, hs_γ, hδ_pos, hδ_γ, hδ_β, hδ_η, hm_gap⟩
  obtain ⟨N_0, h0⟩ := S.exists_M_D0W_W
  obtain ⟨N_a, hA⟩ := S.exists_stepOK_core
  obtain ⟨N_b, hB⟩ := S.exists_shrink_err
  obtain ⟨N_c, hC⟩ := S.exists_raw_eval_err
  obtain ⟨N_d, hD⟩ := S.exists_restr_eval_err
  obtain ⟨N_e, hE⟩ := S.exists_small_err
  let Ns : List ℕ := [N_0, N_a, N_b, N_c, N_d, N_e]
  refine ⟨s, m, βStep, ε_γ, ε_sh, δ, Ns.foldr max 0, hβ_pos, by linarith, fun n hn g hg => ?_⟩
  obtain ⟨hM, hD0, hW⟩ := h0 n ((le_foldr_max (by simp [Ns])).trans hn)
  obtain ⟨hStepOK, hsz, hk_sm, htail, hbat, hγ_eps, hfin⟩ :=
    hA n ((le_foldr_max (by simp [Ns])).trans hn)
  have hsh := hB n ((le_foldr_max (by simp [Ns])).trans hn) g hg hStepOK hM hD0
  have hre := hC n ((le_foldr_max (by simp [Ns])).trans hn) g hg hStepOK hD0 hW
  have hres_e := hD n ((le_foldr_max (by simp [Ns])).trans hn) g hg hStepOK
  obtain ⟨hraw_s, hres_s⟩ :=
    hE n ((le_foldr_max (by simp [Ns])).trans hn) g hg hStepOK hM hD0 hW
  exact ⟨⟨hStepOK, rfl, rfl, by positivity, hsz, hk_sm, htail, hbat, hsh, hre, hres_e, hraw_s,
    hres_s⟩, hγ_eps, hfin⟩

/-! ### Section 3: Vertex-subsample weight concentration (`weight_concentrates`) -/

/-- Two-sided Chebyshev deviation bound for Bernoulli(`q`) subset cardinality. -/
private theorem bernProb_card_dev_ge {U : Type*} (s : Finset U) {q t : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 < t) :
    bernProb s q (fun G => t ≤ |(G.card : ℝ) - (s.card : ℝ) * q|) ≤
      (s.card : ℝ) * q / t ^ 2 := by
  classical
  have hmean : ∀ s : Finset U, bernExpect s q (fun G => (G.card : ℝ)) = (s.card : ℝ) * q := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert u s hu ih =>
      rw [bernExpect_insert hu, ih]
      have hc : bernExpect s q (fun G => ((insert u G).card : ℝ)) = (s.card : ℝ) * q + 1 := by
        rw [bernExpect_congr fun G hG => by
          rw [card_insert_of_notMem (fun hm => hu (hG hm)), Nat.cast_add, Nat.cast_one],
          bernExpect_add, ih, bernExpect_const]
      rw [hc, card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]; ring
  have hvar : ∀ s : Finset U,
      bernExpect s q (fun G => ((G.card : ℝ) - (s.card : ℝ) * q) ^ 2) =
        (s.card : ℝ) * q * (1 - q) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert u s hu ih =>
      rw [bernExpect_insert hu, card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]
      have h0 : bernExpect s q (fun G => ((G.card : ℝ) - ((s.card : ℝ) + 1) * q) ^ 2) =
          (s.card : ℝ) * q * (1 - q) + q ^ 2 := by
        have hrew : ∀ G : Finset U, ((G.card : ℝ) - ((s.card : ℝ) + 1) * q) ^ 2 =
            ((G.card : ℝ) - (s.card : ℝ) * q) ^ 2 + (-2 * q) * (G.card : ℝ) +
              (2 * (s.card : ℝ) * q ^ 2 + q ^ 2) := fun _ => by ring
        rw [bernExpect_congr fun G _ => hrew G, bernExpect_add, bernExpect_add,
          bernExpect_mul_const, bernExpect_const, ih, hmean s]; ring
      have h1 : bernExpect s q
          (fun G => (((insert u G).card : ℝ) - ((s.card : ℝ) + 1) * q) ^ 2) =
          (s.card : ℝ) * q * (1 - q) + (1 - q) ^ 2 := by
        have hrew : ∀ G, G ⊆ s → (((insert u G).card : ℝ) - ((s.card : ℝ) + 1) * q) ^ 2 =
            ((G.card : ℝ) - (s.card : ℝ) * q) ^ 2 + (2 * (1 - q)) * (G.card : ℝ) +
              (-2 * (1 - q) * (s.card : ℝ) * q + (1 - q) ^ 2) := by
          intro G hG
          rw [card_insert_of_notMem (fun hm => hu (hG hm)), Nat.cast_add, Nat.cast_one]; ring
        rw [bernExpect_congr hrew, bernExpect_add, bernExpect_add,
          bernExpect_mul_const, bernExpect_const, ih, hmean s]; ring
      rw [h0, h1]; ring
  have h1 := bernProb_markov (s := s) (p := q) (t := t ^ 2) hq0 hq1 (sq_pos_of_pos ht)
    (f := fun G => ((G.card : ℝ) - (s.card : ℝ) * q) ^ 2) (fun _ _ => sq_nonneg _)
  have h2 : bernProb s q (fun G => t ≤ |(G.card : ℝ) - (s.card : ℝ) * q|) ≤
      bernProb s q (fun G => t ^ 2 ≤ ((G.card : ℝ) - (s.card : ℝ) * q) ^ 2) :=
    bernProb_mono hq0 hq1 fun G _ hG => by
      have : t ^ 2 ≤ |(G.card : ℝ) - (s.card : ℝ) * q| ^ 2 := pow_le_pow_left₀ ht.le hG 2
      rwa [sq_abs] at this
  refine h2.trans (h1.trans ?_)
  rw [hvar s]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
  have h1q : 1 - q ≤ 1 := by linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg s.card) hq0]

/-- Elementary Bernoulli inequality: `1 - k * x ≤ (1 - x) ^ k` for `x ≤ 1`. -/
private theorem one_sub_mul_le_pow_sub {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : (1 - ((k + 1 : ℕ) : ℝ) * x) ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]
    linarith

/-- On the good cardinality event `|m - n * Q| < δ * (n * Q)`, the normalized `k`-subset ratio
`m.choose k / (n.choose k * Q ^ k)` is within `ε / 8` of `1`. -/
private theorem abs_one_sub_choose_ratio_le {n m k : ℕ} {Q δ ε : ℝ}
    (hn1 : 1 ≤ n) (hkn : k ≤ n) (hQ0 : 0 < Q) (hδ0 : 0 < δ)
    (hδ_8k : 8 * (k : ℝ) * δ ≤ 1) (hδ_eps : 128 * (k : ℝ) * δ ≤ ε) (hδ_half : δ ≤ 1 / 8)
    (hk_le_half : (k : ℝ) ≤ (δ / 2) * ((n : ℝ) * Q)) (hk_le_n : (k : ℝ) ≤ δ * (n : ℝ))
    (habs_lt : |(m : ℝ) - (n : ℝ) * Q| < δ * ((n : ℝ) * Q)) :
    |1 - (m.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)| ≤ ε / 8 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1d_pos : 0 < 1 - δ := by linarith
  have h12d_pos : 0 < 1 - 2 * δ := by linarith
  have habs := abs_lt.mp habs_lt
  have hlo : (1 - δ) * ((n : ℝ) * Q) ≤ (m : ℝ) := by linarith
  have hhi : (m : ℝ) ≤ (1 + δ) * ((n : ℝ) * Q) := by linarith
  have hkm : k ≤ m := by
    have h1 : (k : ℝ) ≤ (1 - δ) * ((n : ℝ) * Q) := by nlinarith [mul_pos hn_pos hQ0]
    exact_mod_cast h1.trans hlo
  have hmsub : (1 - 2 * δ) * ((n : ℝ) * Q) ≤ ((m - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkm]; linarith
  have hnsub : (1 - δ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkn]; linarith
  set w : ℝ := (m.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)
  have hw_lo : (1 - 2 * δ) ^ k ≤ w := by
    have hnum : ((1 - 2 * δ) * ((n : ℝ) * Q)) ^ k / (k.factorial : ℝ) ≤ (m.choose k : ℝ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by nlinarith [mul_pos hn_pos hQ0]) hmsub k)
        hfac_pos.le).trans (choose_ge_sub_pow_div_factorial hkm)
    have hden : (n.choose k : ℝ) * Q ^ k ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * Q ^ k :=
      mul_le_mul_of_nonneg_right (choose_le_pow_div_factorial n k) (pow_nonneg hQ0.le k)
    rw [le_div_iff₀ (mul_pos hch_pos (pow_pos hQ0 k))]
    calc (1 - 2 * δ) ^ k * ((n.choose k : ℝ) * Q ^ k)
        ≤ (1 - 2 * δ) ^ k * (((n : ℝ) ^ k / (k.factorial : ℝ)) * Q ^ k) :=
          mul_le_mul_of_nonneg_left hden (pow_nonneg h12d_pos.le k)
      _ = ((1 - 2 * δ) * ((n : ℝ) * Q)) ^ k / (k.factorial : ℝ) := by rw [mul_pow, mul_pow]; ring
      _ ≤ (m.choose k : ℝ) := hnum
  have hw_hi : w ≤ ((1 + δ) / (1 - δ)) ^ k := by
    have hnum : (m.choose k : ℝ) ≤ ((1 + δ) * ((n : ℝ) * Q)) ^ k / (k.factorial : ℝ) :=
      (choose_le_pow_div_factorial m k).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hhi k) hfac_pos.le)
    have hden : (((1 - δ) * (n : ℝ)) ^ k / (k.factorial : ℝ)) * Q ^ k ≤
        (n.choose k : ℝ) * Q ^ k :=
      mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by nlinarith) hnsub k) hfac_pos.le).trans
          (choose_ge_sub_pow_div_factorial hkn)) (pow_nonneg hQ0.le k)
    rw [div_le_iff₀ (mul_pos hch_pos (pow_pos hQ0 k))]
    calc (m.choose k : ℝ)
        ≤ ((1 + δ) * ((n : ℝ) * Q)) ^ k / (k.factorial : ℝ) := hnum
      _ = ((1 + δ) / (1 - δ)) ^ k * ((((1 - δ) * (n : ℝ)) ^ k / (k.factorial : ℝ)) * Q ^ k) := by
          rw [div_pow, mul_pow, mul_pow, mul_pow]
          have h1d : (1 - δ) ^ k ≠ 0 := pow_ne_zero k h1d_pos.ne'
          field_simp [h1d]
      _ ≤ ((1 + δ) / (1 - δ)) ^ k * ((n.choose k : ℝ) * Q ^ k) :=
          mul_le_mul_of_nonneg_left hden (pow_nonneg (div_nonneg (by linarith) h1d_pos.le) k)
  have hlow_eps : 1 - ε / 8 ≤ w := by
    have hb := one_sub_mul_le_pow_sub (x := 2 * δ) (by linarith) k
    have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ0.le
    linarith [show (k : ℝ) * (2 * δ) = 2 * (k : ℝ) * δ by ring]
  have hhi_eps : w ≤ 1 + ε / 8 := by
    have hrat : (1 + δ) / (1 - δ) ≤ (1 - 3 * δ)⁻¹ := by
      rw [div_le_iff₀ h1d_pos, le_inv_mul_iff₀ (by linarith)]
      nlinarith [sq_nonneg δ]
    have hpow_hi : ((1 + δ) / (1 - δ)) ^ k ≤ ((1 - 3 * δ) ^ k)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (div_nonneg (by linarith) h1d_pos.le) hrat k
    have hb := one_sub_mul_le_pow_sub (x := 3 * δ) (by linarith) k
    have hinv_le : ((1 - 3 * δ) ^ k)⁻¹ ≤ 1 + 6 * (k : ℝ) * δ := by
      have hpos1 : (1 / 2 : ℝ) ≤ 1 - (k : ℝ) * (3 * δ) := by
        linarith [show (k : ℝ) * (3 * δ) = 3 * (k : ℝ) * δ by ring]
      have hpos2 : 0 < (1 - 3 * δ) ^ k := lt_of_lt_of_le (by norm_num) (hpos1.trans hb)
      rw [inv_le_iff_one_le_mul₀ hpos2, mul_comm]
      have hprod : 0 ≤ (k : ℝ) * δ * (1 - 6 * (k : ℝ) * δ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hδ0.le) (by linarith)
      calc (1 : ℝ) ≤ (1 - (k : ℝ) * (3 * δ)) * (1 + 6 * (k : ℝ) * δ) := by linarith
        _ ≤ (1 - 3 * δ) ^ k * (1 + 6 * (k : ℝ) * δ) :=
            mul_le_mul_of_nonneg_right hb (by positivity)
    linarith
  rw [abs_le]; constructor <;> linarith

/-- `L¹` concentration of the normalized `k`-subset weight
`w(U') = (#U').choose k / (n.choose k * Q ^ k)` around `1` under `U' ~ Bernoulli(Q)` with
`Q = n ^ (-β_tot)` (`0 ≤ β_tot < 1`). -/
private theorem weight_concentrates {k : ℕ} {β_tot ε : ℝ} (hk : 2 ≤ k) (hβ0 : 0 ≤ β_tot)
    (hβ1 : β_tot < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let Q : ℝ := (n : ℝ) ^ (-β_tot)
      bernExpect (univ : Finset (Fin n)) Q (fun U' =>
        |1 - (U'.card.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)|) ≤ ε / 4 := by
  classical
  set δ : ℝ := min (1 / (8 * (k : ℝ))) (ε / (128 * (k : ℝ)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_8k : 8 * (k : ℝ) * δ ≤ 1 := by
    have h1 : δ ≤ 1 / (8 * (k : ℝ)) := min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (k : ℝ))).mp h1
    linarith
  have hδ_eps : 128 * (k : ℝ) * δ ≤ ε := by
    have h1 : δ ≤ ε / (128 * (k : ℝ)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * (k : ℝ))).mp h1
    linarith
  have hδ_half : δ ≤ 1 / 8 := by
    have h1 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  obtain ⟨N₁, hN₁⟩ := exists_rpow_pos_ge (2 * (k : ℝ) / δ) (show 0 < 1 - β_tot by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_rpow_neg_le (C := 5 / δ ^ 2) (a := 1 - β_tot) (t := ε / 8)
    (by positivity) (by linarith) (by positivity)
  refine ⟨max (max (2 * k) N₁) N₂, fun n hn => ?_⟩
  have h2k : 2 * k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set Q : ℝ := (n : ℝ) ^ (-β_tot)
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hn_pos _
  have hQ1 : Q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one (by linarith)
  have hnQ_eq : (n : ℝ) * Q = (n : ℝ) ^ (1 - β_tot) := by
    dsimp only [Q]; rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one]
  have hnQ_ge : 2 * (k : ℝ) / δ ≤ (n : ℝ) * Q := hnQ_eq ▸ hN₁ n (by omega)
  have hk_le_half : (k : ℝ) ≤ (δ / 2) * ((n : ℝ) * Q) := by
    have h1 : 2 * (k : ℝ) ≤ ((n : ℝ) * Q) * δ := (div_le_iff₀ hδ_pos).mp hnQ_ge
    linarith
  have hk_le_n : (k : ℝ) ≤ δ * (n : ℝ) := by
    have h1 : (n : ℝ) * Q ≤ (n : ℝ) := by nlinarith
    nlinarith
  let Good : Finset (Fin n) → Prop := fun U' =>
    |(U'.card : ℝ) - (n : ℝ) * Q| < δ * ((n : ℝ) * Q)
  let w : Finset (Fin n) → ℝ := fun U' =>
    (U'.card.choose k : ℝ) / ((n.choose k : ℝ) * Q ^ k)
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hw_nn : ∀ U', 0 ≤ w U' := fun U' => by dsimp only [w]; positivity
  have hgood_bound : ∀ U', Good U' → |1 - w U'| ≤ ε / 8 := fun U' hG =>
    abs_one_sub_choose_ratio_le hn1 (by omega) hQ0 hδ_pos hδ_8k hδ_eps hδ_half hk_le_half hk_le_n hG
  -- Split expectation into `Good` and `¬Good`
  have hpt : ∀ U', |1 - w U'| ≤ (ε / 8) + (if ¬Good U' then (1 : ℝ) else 0) +
      (if ¬Good U' then w U' else 0) := by
    intro U'
    by_cases hG : Good U'
    · simp only [hG, not_true_eq_false, ↓reduceIte, add_zero]
      exact hgood_bound U' hG
    · simp only [hG, not_false_eq_true, ↓reduceIte]
      have h1 : |1 - w U'| ≤ 1 + w U' := by
        rw [abs_le]; constructor <;> linarith [hw_nn U']
      linarith
  have h1 : bernExpect (univ : Finset (Fin n)) Q (fun U' => |1 - w U'|) ≤
      ε / 8 + bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') +
        bernExpect (univ : Finset (Fin n)) Q (fun U' => if ¬Good U' then w U' else 0) := by
    refine (bernExpect_le_bernExpect hQ0.le hQ1 fun U' _ => hpt U').trans (le_of_eq ?_)
    rw [bernExpect_add, bernExpect_add, bernExpect_const,
      show bernExpect (univ : Finset (Fin n)) Q (fun U' => if ¬Good U' then (1 : ℝ) else 0) =
        bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') by
        rw [bernProb]; exact bernExpect_congr fun _ _ => by split_ifs <;> rfl]
  -- Bound `Pr[¬Good]`
  have hBad1 : bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') ≤
      1 / (δ ^ 2 * ((n : ℝ) * Q)) := by
    have hmono : bernProb (univ : Finset (Fin n)) Q (fun U' => ¬Good U') ≤
        bernProb (univ : Finset (Fin n)) Q (fun U' =>
          δ * ((n : ℝ) * Q) ≤ |(U'.card : ℝ) - ((univ : Finset (Fin n)).card : ℝ) * Q|) :=
      bernProb_mono hQ0.le hQ1 fun U' _ hng => by
        simp only [Good, not_lt] at hng
        simpa using hng
    refine hmono.trans ((bernProb_card_dev_ge univ hQ0.le hQ1 (by positivity)).trans_eq ?_)
    simp only [card_univ, Fintype.card_fin]
    have hne : (n : ℝ) * Q ≠ 0 := (mul_pos hn_pos hQ0).ne'
    field_simp [hne]
  -- Bound `E[w(U') * 1_{¬Good}]`
  have hBad2 : bernExpect (univ : Finset (Fin n)) Q (fun U' => if ¬Good U' then w U' else 0) ≤
      4 / (δ ^ 2 * ((n : ℝ) * Q)) := by
    have hrew : ∀ U' : Finset (Fin n), (if ¬Good U' then w U' else 0) =
        ((n.choose k : ℝ) * Q ^ k)⁻¹ *
          ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
            if X ⊆ U' then (if ¬Good U' then (1 : ℝ) else 0) else 0 := by
      intro U'
      rw [← sum_filter]
      have hflt : ((univ : Finset (Fin n)).powersetCard k).filter (· ⊆ U') = U'.powersetCard k := by
        ext X; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; exact and_comm
      rw [hflt, sum_const, card_powersetCard, nsmul_eq_mul]
      dsimp only [w]
      split_ifs <;> ring
    rw [bernExpect_congr fun U' _ => hrew U', bernExpect_mul_const, bernExpect_sum]
    calc ((n.choose k : ℝ) * Q ^ k)⁻¹ *
            ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
              bernExpect (univ : Finset (Fin n)) Q
                (fun U' => if X ⊆ U' then (if ¬Good U' then (1 : ℝ) else 0) else 0)
        ≤ ((n.choose k : ℝ) * Q ^ k)⁻¹ *
            ∑ _X ∈ (univ : Finset (Fin n)).powersetCard k,
              (Q ^ k * (4 / (δ ^ 2 * ((n : ℝ) * Q)))) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun X hX => ?_) (by positivity)
            have hXk : X.card = k := (mem_powersetCard.mp hX).2
            rw [bernExpect_mul_ind_subset (subset_univ X), hXk]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hQ0.le k)
            have hcard_c : (((univ : Finset (Fin n)) \ X).card : ℝ) = (n : ℝ) - (k : ℝ) := by
              rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin, hXk,
                Nat.cast_sub (by omega : k ≤ n)]
            have hmono : bernProb ((univ : Finset (Fin n)) \ X) Q (fun V' => ¬Good (X ∪ V')) ≤
                bernProb ((univ : Finset (Fin n)) \ X) Q (fun V' =>
                  (δ / 2) * ((n : ℝ) * Q) ≤
                    |(V'.card : ℝ) - (((univ : Finset (Fin n)) \ X).card : ℝ) * Q|) := by
              refine bernProb_mono hQ0.le hQ1 fun V' hV' hng => ?_
              have hdisj : Disjoint X V' := disjoint_of_subset_right hV' disjoint_sdiff_self_right
              have huc : ((X ∪ V').card : ℝ) = (k : ℝ) + (V'.card : ℝ) := by
                rw [card_union_of_disjoint hdisj, hXk, Nat.cast_add]
              simp only [Good, not_lt] at hng
              rw [huc] at hng
              rw [hcard_c]
              have hdiff : ((k : ℝ) + (V'.card : ℝ)) - (n : ℝ) * Q =
                  ((V'.card : ℝ) - ((n : ℝ) - (k : ℝ)) * Q) + (k : ℝ) * (1 - Q) := by ring
              have hkQ : |(k : ℝ) * (1 - Q)| ≤ (δ / 2) * ((n : ℝ) * Q) := by
                rw [abs_of_nonneg (mul_nonneg hk_pos.le (by linarith))]
                nlinarith
              have htri := abs_add_le ((V'.card : ℝ) - ((n : ℝ) - (k : ℝ)) * Q) ((k : ℝ) * (1 - Q))
              rw [← hdiff] at htri
              linarith
            have hcongr : bernExpect ((univ : Finset (Fin n)) \ X) Q
                (fun V' => if ¬Good (X ∪ V') then (1 : ℝ) else 0) =
                bernProb ((univ : Finset (Fin n)) \ X) Q (fun V' => ¬Good (X ∪ V')) := by
              rw [bernProb]
              exact bernExpect_congr fun _ _ => by split_ifs <;> rfl
            rw [hcongr]
            refine hmono.trans ((bernProb_card_dev_ge _ hQ0.le hQ1 (by positivity)).trans ?_)
            rw [hcard_c]
            have hnum : ((n : ℝ) - (k : ℝ)) * Q ≤ (n : ℝ) * Q := by nlinarith
            calc ((n : ℝ) - (k : ℝ)) * Q / ((δ / 2) * ((n : ℝ) * Q)) ^ 2
                ≤ ((n : ℝ) * Q) / ((δ / 2) * ((n : ℝ) * Q)) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = 4 / (δ ^ 2 * ((n : ℝ) * Q)) := by
                  have hne : (n : ℝ) * Q ≠ 0 := (mul_pos hn_pos hQ0).ne'
                  field_simp [hne, hδ_pos.ne']; ring
      _ = 4 / (δ ^ 2 * ((n : ℝ) * Q)) := by
            rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hne : (n.choose k : ℝ) * Q ^ k ≠ 0 := (mul_pos hch_pos (pow_pos hQ0 k)).ne'
            field_simp [hne]
  have htail : 1 / (δ ^ 2 * ((n : ℝ) * Q)) + 4 / (δ ^ 2 * ((n : ℝ) * Q)) ≤ ε / 8 := by
    have hrew : 1 / (δ ^ 2 * ((n : ℝ) * Q)) + 4 / (δ ^ 2 * ((n : ℝ) * Q)) =
        (5 / δ ^ 2) * (n : ℝ) ^ (-(1 - β_tot)) := by
      rw [hnQ_eq, Real.rpow_neg hn_pos.le]; ring
    rw [hrew]
    exact hN₂ n (by omega)
  linarith

/-! ### Section 4: Main theorems (`rossman_avg_distinguish_le`, `clique_size_lower_bound`) -/

/-- Average-case indistinguishability for constant-depth `k`-clique circuits [Rossman2008]: for
every clique size `k ≥ 3`, depth `d : ℕ`, exponent slack `η > 0`, and accuracy `ε > 0`, every
sufficiently large `n` satisfies that no `Unbounded.signature` circuit of AND/OR depth at most `d`
and size at most `n ^ ((k + 1) / 4 - η)` can distinguish `G(n, n ^ (-2 / (k - 1)))` from the
planted clique distribution `G(n, n ^ (-2 / (k - 1))) ∪ K_k` with advantage exceeding `ε`. -/
theorem rossman_avg_distinguish_le {k d : ℕ} {η ε : ℝ}
    (hk : 3 ≤ k) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.depthWith Unbounded.andOrCost ≤ d →
        (C.size : ℝ) ≤ (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) →
        |bernProb (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha k))
            (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) -
          bernExpect (univ : Finset (Edge n)) ((n : ℝ) ^ (-cliqueAlpha k))
            (fun G => sliceProb (univ : Finset (Fin n)) k
              (fun X => C.eval Unbounded.interpretation
                (toBitString (plantClique G X)) 0 = true))| ≤ ε := by
  classical
  obtain ⟨s, m, βStep, ε_γ, ε_sh, δ, N₁, hβ_pos, hβ_le, hParams⟩ :=
    exists_paramsLayerBudget (d := d) hk hη hε
  have hβtot0 : 0 ≤ (d : ℝ) * βStep := mul_nonneg (Nat.cast_nonneg d) hβ_pos.le
  have hβtot1 : (d : ℝ) * βStep < 1 := by
    have : (d : ℝ) * βStep ≤ ((d + 1 : ℕ) : ℝ) * βStep := by push_cast; nlinarith
    linarith
  obtain ⟨N₂, hWeight⟩ := weight_concentrates (k := k) (β_tot := (d : ℝ) * βStep) (ε := ε)
    (by omega) hβtot0 hβtot1 hε
  rw [Filter.eventually_atTop]
  refine ⟨max (max N₁ N₂) (max k 1), fun n hn C hCd hCs => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set P := mkApproxParams k d s m βStep ε_γ ε_sh δ n
  set δ_layer : ℝ := ε / (8 * ((d + 1 : ℕ) : ℝ))
  obtain ⟨hB, hγ_eps, hfin_plant⟩ := hParams n (by omega) C.size hCs
  set step := stepApproxState C.program P
  set a₀ := baseApproxState C.program
  set pol : ApproxState n C.size → Bool := fun st => (st.wireApprox (C.outputs 0)).pol
  have hout_dep : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ d :=
    (C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hCd
  have hbase := baseApproxState_valid_agree_small C.program hB.toParamsStepOK
  have hQ_eq : P.q ^ d = (n : ℝ) ^ (-((d : ℝ) * βStep)) := by
    dsimp only [P, mkApproxParams]
    rw [← Real.rpow_natCast ((n : ℝ) ^ (-βStep)), ← Real.rpow_mul hn_pos.le]
    congr 1; ring
  have hQ_pos : 0 < P.q ^ d := by
    rw [hQ_eq]; exact Real.rpow_pos_of_pos hn_pos _
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hden_pos : 0 < (P.q ^ k) ^ d * (n.choose k : ℝ) := by
    have : (P.q ^ k) ^ d = (P.q ^ d) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [this]; exact mul_pos (pow_pos hQ_pos k) hch_pos
  -- Rewrite `Unplanted` and `Planted` via `layerExpect`
  have hUnp_eq : bernProb (univ : Finset (Edge n)) P.p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) =
      layerExpect step d P.p P.q univ ∅ a₀ (fun U_d G_ext _ =>
        bernProb (cliqueEdges U_d) P.p (fun G_in =>
          C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true)) := by
    have hcl : cliqueEdges (univ : Finset (Fin n)) = univ := by ext e; simp
    have h1 := layerExpect_unplanted step d P.p P.q univ ∅ a₀
      (fun G => if C.eval Unbounded.interpretation (toBitString G) 0 = true then (1 : ℝ) else 0)
    simp only [empty_union, hcl] at h1
    simp only [bernProb]
    calc bernExpect (univ : Finset (Edge n)) P.p _
        = bernExpect (univ : Finset (Edge n)) P.p
            (fun G => if C.eval Unbounded.interpretation (toBitString G) 0 = true
              then (1 : ℝ) else 0) :=
          bernExpect_congr fun _ _ => by split_ifs <;> rfl
      _ = layerExpect step d P.p P.q univ ∅ a₀ (fun U' G' _ =>
            bernExpect (cliqueEdges U') P.p (fun G_in =>
              if C.eval Unbounded.interpretation (toBitString (G' ∪ G_in)) 0 = true
              then (1 : ℝ) else 0)) := h1.symm
      _ = _ := by
          congr 1; funext U_d G_ext _
          exact bernExpect_congr fun _ _ => by split_ifs <;> rfl
  have hPl_eq : bernExpect (univ : Finset (Edge n)) P.p (fun G =>
      sliceProb (univ : Finset (Fin n)) k
      (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) =
      ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ * layerExpect step d P.p P.q univ ∅ a₀
        (fun U_d G_ext _ => bernExpect (cliqueEdges U_d) P.p (fun G_in =>
          ∑ X ∈ U_d.powersetCard k,
            if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
            then (1 : ℝ) else 0)) := by
    have hcl : cliqueEdges (univ : Finset (Fin n)) = univ := by ext e; simp
    have h1 := layerExpect_planted step d k P.p P.q univ ∅ a₀
      (fun G X => if C.eval Unbounded.interpretation
        (toBitString (G ∪ cliqueEdges X)) 0 = true then (1 : ℝ) else 0)
    simp only [empty_union, hcl] at h1
    rw [h1, eq_comm, inv_mul_eq_iff_eq_mul₀ hden_pos.ne']
    have hrew : ∀ G : Finset (Edge n), sliceProb (univ : Finset (Fin n)) k
        (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true) =
        (n.choose k : ℝ)⁻¹ * ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
          if C.eval Unbounded.interpretation (toBitString (G ∪ cliqueEdges X)) 0 = true
          then (1 : ℝ) else 0 := by
      intro G
      unfold sliceProb plantClique
      rw [card_univ, Fintype.card_fin, div_eq_inv_mul, card_filter, Nat.cast_sum]
      congr 1; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [bernExpect_congr fun G _ => hrew G, bernExpect_mul_const]
    have hne : (n.choose k : ℝ) ≠ 0 := hch_pos.ne'
    field_simp [hne]
  set Mid₁ : ℝ := layerExpect step d P.p P.q univ ∅ a₀ (fun _ _ st_d => if pol st_d then 1 else 0)
  set Mid₂ : ℝ := ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
    layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ st_d =>
      (U_d.card.choose k : ℝ) * if pol st_d then 1 else 0)
  -- Helper: track `StateValid` along `layerExpect`
  have hvalid_expect : ∀ (m : ℕ) (U : Finset (Fin n)) (G_ext : Finset (Edge n))
      (st : ApproxState n C.size)
      (f g : Finset (Fin n) → Finset (Edge n) → ApproxState n C.size → ℝ),
      StateValid C.program P U G_ext st → st.level + m ≤ d →
      (∀ U_f G_f st_f, StateValid C.program P U_f G_f st_f → st_f.level = st.level + m →
        f U_f G_f st_f ≤ g U_f G_f st_f) →
      layerExpect step m P.p P.q U G_ext st f ≤ layerExpect step m P.p P.q U G_ext st g := by
    intro m'
    induction m' with
    | zero =>
      intro U G_ext st f g hval _ hfg
      exact hfg U G_ext st hval (by simp)
    | succ m' ih =>
      intro U G_ext st f g hval hm' hfg
      refine bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' hU' =>
        bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step hGstep => ?_
      exact ih U' (G_ext ∪ G_step) (step U U' G_ext G_step st) f g
        (stepApproxState_valid C.program hB.toParamsStepOK hU' hGstep hval
          (by change st.level < d; omega))
        (by simp only [step, stepApproxState_level]; omega)
        (fun U_f G_f st_f hv hl =>
          hfg U_f G_f st_f hv (by simp only [step, stepApproxState_level] at hl; omega))
  -- 1. `|Unplanted - Mid₁| ≤ ε / 4`
  have hDiff1 : |bernProb (univ : Finset (Edge n)) P.p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) - Mid₁| ≤ ε / 4 := by
    rw [hUnp_eq]
    refine (layerExpect_abs_sub_le step d hB.hp0 hB.hp1 hB.hq0 hB.hq1 univ ∅ a₀ _ _).trans ?_
    have hpt : ∀ U_d G_ext st_d, StateValid C.program P U_d G_ext st_d → st_d.level = d →
        |bernProb (cliqueEdges U_d) P.p (fun G_in =>
            C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true) -
          (if pol st_d then 1 else 0)| ≤
        bernProb (cliqueEdges U_d) P.p (fun G_in => BadUnplanted C.program G_ext G_in st_d) +
          ε / 16 := by
      intro U_d G_ext st_d hval hlev
      have htri : |bernProb (cliqueEdges U_d) P.p (fun G_in =>
            C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true) -
          (if pol st_d then 1 else 0)| ≤
          bernProb (cliqueEdges U_d) P.p (fun G_in =>
            C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol st_d) := by
        have hbp1 : bernProb (cliqueEdges U_d) P.p (fun G_in =>
            C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true) =
            bernExpect (cliqueEdges U_d) P.p (fun G_in =>
              if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true
              then (1 : ℝ) else 0) := by
          rw [bernProb]; exact bernExpect_congr fun _ _ => by split_ifs <;> rfl
        have hbp2 : bernProb (cliqueEdges U_d) P.p (fun G_in =>
            C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol st_d) =
            bernExpect (cliqueEdges U_d) P.p (fun G_in =>
              if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol st_d
              then (1 : ℝ) else 0) := by
          rw [bernProb]; exact bernExpect_congr fun _ _ => by split_ifs <;> rfl
        rw [hbp1, hbp2]
        rw [show (if pol st_d then (1 : ℝ) else 0) =
            bernExpect (cliqueEdges U_d) P.p (fun _ => if pol st_d then 1 else 0) from
            (bernExpect_const _ _ _).symm]
        rw [abs_le]
        constructor
        · have := bernExpect_le_bernExpect hB.hp0 hB.hp1 (s := cliqueEdges U_d)
            (f := fun _ => if pol st_d then (1 : ℝ) else 0)
            (g := fun G_in =>
              (if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true
              then (1 : ℝ) else 0) +
              (if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol st_d
              then (1 : ℝ) else 0))
            (fun G_in _ => by
              cases C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 <;>
                cases pol st_d <;> simp)
          rw [bernExpect_add] at this; linarith
        · have := bernExpect_le_bernExpect hB.hp0 hB.hp1 (s := cliqueEdges U_d)
            (f := fun G_in =>
              if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 = true
              then (1 : ℝ) else 0)
            (g := fun G_in => (if pol st_d then (1 : ℝ) else 0) +
              (if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol st_d
              then (1 : ℝ) else 0))
            (fun G_in _ => by
              cases C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 <;>
                cases pol st_d <;> simp)
          rw [bernExpect_add] at this; linarith
      refine htri.trans ?_
      by_cases hgood : st_d.allGood = true
      · set F := st_d.wireApprox (C.outputs 0)
        have hwf := (hval.2.2.2 hgood).2.2 (C.outputs 0) (hlev.symm ▸ hout_dep)
        have hcov : ∀ G_in ⊆ cliqueEdges U_d,
            C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol st_d →
            BadUnplanted C.program G_ext G_in st_d ∨ F.body.dom.eval G_in := by
          intro G_in _ hne
          by_cases ha : AllAgree C.program G_ext G_in ∅ st_d
          · right
            have hag := ha (C.outputs 0) (hlev.symm ▸ hout_dep)
            simp only [union_empty] at hag
            have hce : C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 =
                F.eval G_in := by
              change C.program.trace Unbounded.interpretation (toBitString (G_ext ∪ G_in))
                (C.outputs 0) = _; exact hag.symm
            rw [hce] at hne
            have hbody : F.body.eval G_in := by
              by_contra hnb
              apply hne
              simp [pol, F, SignedPairDNF.eval, hnb]
            obtain ⟨A, hA, hAG, _⟩ := hbody
            exact ⟨A, hA, hAG⟩
          · exact Or.inl (Or.inr ha)
        have h1 := bernProb_mono hB.hp0 hB.hp1 hcov
        have h2 := bernProb_or_le (cliqueEdges U_d) hB.hp0 hB.hp1
          (fun G_in => BadUnplanted C.program G_ext G_in st_d) (fun G_in => F.body.dom.eval G_in)
        have h3 := (bernProb_posDNF_eval_le hB.hp0 hB.hp1 fun A hA => (hwf.1 A hA).2.2).trans
          ((weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1).trans hγ_eps)
        linarith
      · have hgoodf : st_d.allGood = false := Bool.eq_false_iff.mpr hgood
        have h1 : bernProb (cliqueEdges U_d) P.p
            (fun G_in => BadUnplanted C.program G_ext G_in st_d) = 1 := by
          unfold bernProb
          rw [bernExpect_congr (g := fun _ => 1) fun _ _ => by simp [BadUnplanted, hgoodf],
            bernExpect_const]
        rw [h1]
        linarith [bernProb_le_one (cliqueEdges U_d) hB.hp0 hB.hp1
          (fun G_in => C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in)) 0 ≠ pol st_d)]
    have hle := hvalid_expect d univ ∅ a₀ _ _ (hbase ∅ ∅).1 (by simp [a₀])
      (fun U_d G_ext st_d hv hl => hpt U_d G_ext st_d hv (by simpa [a₀] using hl))
    rw [layerExpect_add, layerExpect_const] at hle
    have hms := multiStep_unplanted_le C.program hB d (hbase ∅ ∅).1 (by simp [mkApproxParams])
    have hbase0 : bernProb (cliqueEdges (univ : Finset (Fin n))) P.p
        (fun G_in => BadUnplanted C.program ∅ G_in a₀) = 0 := by
      unfold bernProb
      rw [bernExpect_congr (g := fun _ => 0) fun G_in _ => by
        rw [ite_eq_right_iff]
        rintro (h | h)
        · simp [a₀] at h
        · exact absurd (hbase G_in ∅).2.1 h, bernExpect_const]
    rw [hbase0, zero_add] at hms
    have hd_le : (d : ℝ) * (δ_layer / 3) ≤ ε / 8 := by
      dsimp only [δ_layer]
      have h1 : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hden : (0 : ℝ) < 8 * ((d + 1 : ℕ) : ℝ) := by positivity
      calc (d : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / 3)
          ≤ ((d + 1 : ℕ) : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / 3) := by gcongr
        _ = ε / 24 := by field_simp [show ((d + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring
        _ ≤ ε / 8 := by linarith
    linarith
  -- 2. `|Planted - Mid₂| ≤ ε / 4`
  have hDiff2 : |bernExpect (univ : Finset (Edge n)) P.p (fun G =>
      sliceProb (univ : Finset (Fin n)) k
      (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) -
      Mid₂| ≤ ε / 4 := by
    rw [hPl_eq]
    dsimp only [Mid₂]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
    refine (mul_le_mul_of_nonneg_left
      (layerExpect_abs_sub_le step d hB.hp0 hB.hp1 hB.hq0 hB.hq1 univ ∅ a₀ _ _)
      (inv_pos.mpr hden_pos).le).trans ?_
    have hpt : ∀ U_d G_ext st_d, StateValid C.program P U_d G_ext st_d → st_d.level = d →
        |bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
            then (1 : ℝ) else 0) -
          (U_d.card.choose k : ℝ) * (if pol st_d then 1 else 0)| ≤
        bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
          if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) +
        (ε / 8) * (U_d.card.choose k : ℝ) := by
      intro U_d G_ext st_d hval hlev
      have htri : |bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
            then (1 : ℝ) else 0) -
          (U_d.card.choose k : ℝ) * (if pol st_d then 1 else 0)| ≤
          bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠
              pol st_d then (1 : ℝ) else 0) := by
        have hconst : (U_d.card.choose k : ℝ) * (if pol st_d then 1 else 0) =
            bernExpect (cliqueEdges U_d) P.p (fun _ =>
              ∑ _X ∈ U_d.powersetCard k, if pol st_d then (1 : ℝ) else 0) := by
          rw [bernExpect_const, sum_const, card_powersetCard, nsmul_eq_mul]
        rw [hconst, abs_le]
        constructor
        · have := bernExpect_le_bernExpect hB.hp0 hB.hp1 (s := cliqueEdges U_d)
            (f := fun _ => ∑ _X ∈ U_d.powersetCard k, if pol st_d then (1 : ℝ) else 0)
            (g := fun G_in => (∑ X ∈ U_d.powersetCard k,
              if C.eval Unbounded.interpretation
                  (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
              then (1 : ℝ) else 0) + (∑ X ∈ U_d.powersetCard k,
              if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠
                pol st_d then (1 : ℝ) else 0))
            (fun G_in _ => by
              rw [← sum_add_distrib]
              refine sum_le_sum fun X _ => ?_
              cases C.eval Unbounded.interpretation
                  (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 <;>
                cases pol st_d <;> simp)
          rw [bernExpect_add] at this; linarith
        · have := bernExpect_le_bernExpect hB.hp0 hB.hp1 (s := cliqueEdges U_d)
            (f := fun G_in => ∑ X ∈ U_d.powersetCard k,
              if C.eval Unbounded.interpretation
                  (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
              then (1 : ℝ) else 0)
            (g := fun G_in => (∑ _X ∈ U_d.powersetCard k, if pol st_d then (1 : ℝ) else 0) +
              (∑ X ∈ U_d.powersetCard k,
              if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠
                pol st_d then (1 : ℝ) else 0))
            (fun G_in _ => by
              rw [← sum_add_distrib]
              refine sum_le_sum fun X _ => ?_
              cases C.eval Unbounded.interpretation
                  (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 <;>
                cases pol st_d <;> simp)
          rw [bernExpect_add] at this; linarith
      refine htri.trans ?_
      by_cases hgood : st_d.allGood = true
      · set F := st_d.wireApprox (C.outputs 0)
        have hwf := (hval.2.2.2 hgood).2.2 (C.outputs 0) (hlev.symm ▸ hout_dep)
        have hkUd : k ≤ U_d.card := (hval.2.2.2 hgood).2.1
        have hUd_sz : sizeThresh n βStep d ≤ (U_d.card : ℝ) := hlev ▸ (hval.2.2.2 hgood).1
        have hUd_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ((d + 1 : ℕ) : ℝ) * βStep) ≤ (U_d.card : ℝ) :=
          (half_rpow_le_sizeThresh hn1 hβ_pos.le le_rfl hB.hsize_beta).trans hUd_sz
        -- Bound `F.body.eval (G_in ∪ cliqueEdges X)` on good `(G_in, X)` (all depths uniformly)
        have hF_bound : bernExpect (cliqueEdges U_d) P.p (fun G_in =>
            ∑ X ∈ U_d.powersetCard k,
              if ¬BadPlanted C.program k G_ext G_in X st_d ∧
                F.body.eval (G_in ∪ cliqueEdges X) then (1 : ℝ) else 0) ≤
            (ε / 8) * (U_d.card.choose k : ℝ) := by
          let cond : Finset (Edge n) → Finset (Edge n) → Prop := fun A B =>
            B.Nonempty ∧ (RossmanClique.Small k B ∨ ∃ e : Edge n, A = {e})
          have hpot1 : ∀ A ∈ F.body.dom, ∀ B ⊆ A, (verts B).card ≤ k → cond A B →
              (1 : ℝ) ≤ potential k B := by
            intro A _ B hBA _ ⟨hBne, hsm⟩
            rcases hsm with hsmB | ⟨e, rfl⟩
            · exact potential_ge_one_of_nonempty_small hk hBne hsmB
            · have hBeq : B = {e} := eq_of_subset_of_card_le hBA
                (by rw [card_singleton]; exact card_pos.mpr hBne)
              rw [hBeq]
              by_cases hse : RossmanClique.Small k ({e} : Finset (Edge n))
              · exact potential_ge_one_of_nonempty_small hk (singleton_nonempty e) hse
              · have hge := potential_singleton_ge_of_not_small hk e hse
                have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                linarith
          have hcov2 : ∀ G_in : Finset (Edge n),
              ∑ X ∈ U_d.powersetCard k,
                (if ¬BadPlanted C.program k G_ext G_in X st_d ∧
                    F.body.eval (G_in ∪ cliqueEdges X) then (1 : ℝ) else 0) ≤
              (U_d.card.choose k : ℝ) * (if F.body.dom.eval G_in then (1 : ℝ) else 0) +
              (U_d.card.choose k : ℝ) * ∑ A ∈ F.body.dom,
                sliceProb U_d k (fun X =>
                  A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) := by
            intro G_in
            have hch_ne : (U_d.card.choose k : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos hkUd).ne'
            have hsum_eq : (U_d.card.choose k : ℝ) * ∑ A ∈ F.body.dom,
                sliceProb U_d k (fun X =>
                  A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) =
                ∑ X ∈ U_d.powersetCard k, ∑ A ∈ F.body.dom,
                  if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)
                  then (1 : ℝ) else 0 := by
              rw [mul_sum]
              calc ∑ A ∈ F.body.dom, (U_d.card.choose k : ℝ) * sliceProb U_d k
                    (fun X => A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X))
                  = ∑ A ∈ F.body.dom, ∑ X ∈ U_d.powersetCard k,
                      if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)
                      then (1 : ℝ) else 0 := by
                      refine sum_congr rfl fun A _ => ?_
                      unfold sliceProb
                      rw [mul_div_cancel₀ _ hch_ne, card_filter, Nat.cast_sum]
                      exact sum_congr rfl fun _ _ => by split_ifs <;> simp
                _ = _ := sum_comm
            rw [hsum_eq,
              show (U_d.card.choose k : ℝ) * (if F.body.dom.eval G_in then (1 : ℝ) else 0) =
                ∑ _X ∈ U_d.powersetCard k, if F.body.dom.eval G_in then (1 : ℝ) else 0 by
                rw [sum_const, card_powersetCard, nsmul_eq_mul], ← sum_add_distrib]
            refine sum_le_sum fun X _ => ?_
            have hnn : 0 ≤ ∑ A ∈ F.body.dom,
                if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X) then (1 : ℝ) else 0 :=
              sum_nonneg fun _ _ => by split_ifs <;> norm_num
            split_ifs with h1 h2
            · linarith
            · rw [zero_add]
              obtain ⟨A, hA, hAG, _⟩ := h1.2
              have hne : (A ∩ cliqueEdges X).Nonempty := by
                by_contra hemp
                rw [not_nonempty_iff_eq_empty] at hemp
                have hAG' : A ⊆ G_in := fun e he => by
                  rcases mem_union.mp (hAG he) with hG | hE
                  · exact hG
                  · exact absurd (mem_inter.mpr ⟨he, hE⟩) (by rw [hemp]; exact notMem_empty e)
                exact h2 ⟨A, hA, hAG'⟩
              have hsm_all : AllSmall C.program k G_in (cliqueEdges X) st_d := by
                by_contra hc; exact h1.1 (Or.inr (Or.inr hc))
              have hcondA : cond A (A ∩ cliqueEdges X) := by
                refine ⟨hne, ?_⟩
                rcases (hsm_all (C.outputs 0) (hlev.symm ▸ hout_dep)).1 with hsmF | hlit
                · exact Or.inl (hsmF.1 A hA hAG)
                · exact Or.inr (hlit A hA).1
              have hle := single_le_sum (f := fun A =>
                if A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X) then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hA
              simpa [hAG, hcondA] using hle
            · linarith
            · linarith
          refine (bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in _ => hcov2 G_in).trans ?_
          rw [bernExpect_add, bernExpect_mul_const, bernExpect_mul_const,
            bernExpect_sum]
          have hT1 : bernProb (cliqueEdges U_d) P.p (fun G_in => F.body.dom.eval G_in) ≤
              ε / 16 :=
            (bernProb_posDNF_eval_le hB.hp0 hB.hp1 fun A hA => (hwf.1 A hA).2.2).trans
              ((weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1).trans hγ_eps)
          have hT2 : ∑ A ∈ F.body.dom, bernExpect (cliqueEdges U_d) P.p (fun G_in =>
              sliceProb U_d k fun X =>
                A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) ≤ ε / 16 := by
            calc _ ≤ ∑ A ∈ F.body.dom, (2 : ℝ) ^ widthAt s d * (2 * (k : ℝ)) ^ k *
                    (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1) * P.p ^ A.card := by
                  refine sum_le_sum fun A hA => ?_
                  have h1 := prob_subset_plant_le_of_potential (V := U_d) (U := U_d) (k := k)
                    (β := ((d + 1 : ℕ) : ℝ) * βStep) (Φ₀ := 1) hn1 (by omega)
                    (mul_nonneg (Nat.cast_nonneg _) hβ_pos.le) hkUd hUd_ge (hwf.1 A hA).2.2
                    (cond A) (hpot1 A hA)
                  refine h1.trans ?_
                  have h2p : (2 : ℝ) ^ A.card ≤ (2 : ℝ) ^ widthAt s d :=
                    pow_le_pow_right₀ (by norm_num) (hlev ▸ (hwf.1 A hA).2.1)
                  dsimp only [P, mkApproxParams]; gcongr
              _ = (2 : ℝ) ^ widthAt s d * (2 * (k : ℝ)) ^ k *
                    (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1) *
                    weightSum P.p F.body.dom := by rw [← mul_sum, weightSum]
              _ ≤ (2 : ℝ) ^ widthAt s d * (2 * (k : ℝ)) ^ k *
                    (n : ℝ) ^ ((((d + 1 : ℕ) : ℝ) * βStep) * (k : ℝ) - 1) * P.γ :=
                  mul_le_mul_of_nonneg_left
                    (weightSum_le_of_isSpread (fun A hA => (hwf.1 A hA).1) hwf.2.1)
                    (by positivity)
              _ ≤ ε / 16 := hfin_plant
          have hT1' : bernExpect (cliqueEdges U_d) P.p
              (fun G_in => if F.body.dom.eval G_in then (1 : ℝ) else 0) ≤ ε / 16 := by
            rw [bernProb] at hT1
            exact (bernExpect_congr fun _ _ => by split_ifs <;> rfl).trans_le hT1
          change (U_d.card.choose k : ℝ) *
              bernExpect (cliqueEdges U_d) P.p
                (fun G_in => if F.body.dom.eval G_in then (1 : ℝ) else 0) +
            (U_d.card.choose k : ℝ) * ∑ A ∈ F.body.dom,
              bernExpect (cliqueEdges U_d) P.p (fun G_in =>
                sliceProb U_d k fun X =>
                  A ⊆ G_in ∪ cliqueEdges X ∧ cond A (A ∩ cliqueEdges X)) ≤
            (ε / 8) * (U_d.card.choose k : ℝ)
          nlinarith [Nat.cast_nonneg (α := ℝ) (U_d.card.choose k)]
        -- Pointwise split `C ≠ pol → BadPlanted ∨ (¬BadPlanted ∧ F.body.eval)`
        have hpt_split : bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠
              pol st_d then (1 : ℝ) else 0) ≤
            bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
              if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) +
            bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
              if ¬BadPlanted C.program k G_ext G_in X st_d ∧ F.body.eval (G_in ∪ cliqueEdges X)
              then (1 : ℝ) else 0) := by
          rw [← bernExpect_add]
          refine bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in _ => ?_
          rw [← sum_add_distrib]
          refine sum_le_sum fun X _ => ?_
          by_cases h1 : C.eval Unbounded.interpretation
              (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠ pol st_d
          · by_cases h2 : BadPlanted C.program k G_ext G_in X st_d
            · simp only [h2, not_true_eq_false, false_and, ↓reduceIte, add_zero]
              split_ifs; norm_num
            · have ha : AllAgree C.program G_ext G_in (cliqueEdges X) st_d := by
                by_contra hc; exact h2 (Or.inr (Or.inl hc))
              have hag := ha (C.outputs 0) (hlev.symm ▸ hout_dep)
              have hce : C.eval Unbounded.interpretation
                  (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 =
                  F.eval (G_in ∪ cliqueEdges X) := by
                change C.program.trace Unbounded.interpretation
                  (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) (C.outputs 0) = _
                exact hag.symm
              rw [hce] at h1
              have hbody : F.body.eval (G_in ∪ cliqueEdges X) := by
                by_contra hnb; apply h1; simp [pol, F, SignedPairDNF.eval, hnb]
              simp only [h2, not_false_eq_true, hbody, and_self, ↓reduceIte, zero_add]
              split_ifs <;> norm_num
          · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
        linarith
      · have hgoodf : st_d.allGood = false := Bool.eq_false_iff.mpr hgood
        have h1 : bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if BadPlanted C.program k G_ext G_in X st_d then (1 : ℝ) else 0) =
            (U_d.card.choose k : ℝ) := by
          rw [bernExpect_congr (g := fun _ => (U_d.card.choose k : ℝ)) fun _ _ => by
            simp [BadPlanted, hgoodf], bernExpect_const]
        have h2 : bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 ≠
              pol st_d then (1 : ℝ) else 0) ≤ (U_d.card.choose k : ℝ) := by
          calc _ ≤ bernExpect (cliqueEdges U_d) P.p (fun _ => (U_d.card.choose k : ℝ)) :=
                bernExpect_le_bernExpect hB.hp0 hB.hp1 fun _ _ => by
                  calc _ ≤ ∑ _X ∈ U_d.powersetCard k, (1 : ℝ) :=
                          sum_le_sum fun _ _ => by split_ifs <;> norm_num
                    _ = (U_d.card.choose k : ℝ) := by
                          rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one]
            _ = (U_d.card.choose k : ℝ) := bernExpect_const _ _ _
        rw [h1]
        nlinarith [Nat.cast_nonneg (α := ℝ) (U_d.card.choose k)]
    have hle := hvalid_expect d univ ∅ a₀ _ _ (hbase ∅ ∅).1 (by simp [a₀])
      (fun U_d G_ext st_d hv hl => hpt U_d G_ext st_d hv (by simpa [a₀] using hl))
    rw [layerExpect_add, layerExpect_mul_const, layerExpect_vertexOnly] at hle
    have hch_exp : bernExpect (univ : Finset (Fin n)) (P.q ^ d)
        (fun U_d => (U_d.card.choose k : ℝ)) = (P.q ^ k) ^ d * (n.choose k : ℝ) := by
      rw [bernExpect_choose, card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, mul_comm d k]
    rw [hch_exp] at hle
    have hms := multiStep_planted_le C.program hB d (hbase ∅ ∅).1 (by simp [mkApproxParams])
    change layerExpect step d P.p P.q univ ∅ a₀ (fun U_f G_f st_f =>
        bernExpect (cliqueEdges U_f) P.p (fun G_in =>
          ∑ X ∈ U_f.powersetCard k,
            if BadPlanted C.program k G_f G_in X st_f then (1 : ℝ) else 0)) ≤
      (P.q ^ k) ^ d * bernExpect (cliqueEdges univ) P.p (fun G_in =>
          ∑ X ∈ univ.powersetCard k,
            if BadPlanted C.program k ∅ G_in X a₀ then (1 : ℝ) else 0) +
        (d : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ k) ^ d * (univ.card.choose k : ℝ)) +
          (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ))) at hms
    have hbase0 : bernExpect (cliqueEdges (univ : Finset (Fin n))) P.p (fun G_in =>
        ∑ X ∈ (univ : Finset (Fin n)).powersetCard k,
          if BadPlanted C.program k ∅ G_in X a₀ then (1 : ℝ) else 0) = 0 := by
      rw [bernExpect_congr (g := fun _ => 0) fun G_in _ => by
        refine sum_eq_zero fun X _ => ?_
        rw [ite_eq_right_iff]
        rintro (h | h | h)
        · simp [a₀] at h
        · exact absurd (hbase G_in (cliqueEdges X)).2.1 h
        · exact absurd (hbase G_in (cliqueEdges X)).2.2 h, bernExpect_const]
    rw [hbase0, mul_zero, zero_add, card_univ, Fintype.card_fin] at hms
    have hcomb : (d : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) +
        (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ))) ≤
        (ε / 8) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by
      have hsum : (d : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) +
          (δ_layer / 12) * ((P.q ^ k) ^ d * (n.choose k : ℝ))) =
          ((d : ℝ) * (δ_layer / 2)) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by ring
      rw [hsum]
      refine mul_le_mul_of_nonneg_right ?_ hden_pos.le
      dsimp only [δ_layer]
      have h1 : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc (d : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / 2)
          ≤ ((d + 1 : ℕ) : ℝ) * (ε / (8 * ((d + 1 : ℕ) : ℝ)) / 2) := by gcongr
        _ = ε / 16 := by field_simp [show ((d + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring
        _ ≤ ε / 8 := by linarith
    have htot : layerExpect step d P.p P.q univ ∅ a₀ (fun U_d G_ext st_d =>
        |bernExpect (cliqueEdges U_d) P.p (fun G_in => ∑ X ∈ U_d.powersetCard k,
            if C.eval Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ cliqueEdges X)) 0 = true
            then (1 : ℝ) else 0) -
          (U_d.card.choose k : ℝ) * (if pol st_d then 1 else 0)|) ≤
        (ε / 4) * ((P.q ^ k) ^ d * (n.choose k : ℝ)) := by linarith
    calc ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ * _
        ≤ ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ * ((ε / 4) * ((P.q ^ k) ^ d * (n.choose k : ℝ))) :=
          mul_le_mul_of_nonneg_left htot (inv_pos.mpr hden_pos).le
      _ = ε / 4 := by
          rw [← mul_assoc, mul_comm _ (ε / 4), mul_assoc, inv_mul_cancel₀ hden_pos.ne', mul_one]
  -- 3. `|Mid₁ - Mid₂| ≤ ε / 4` via `layerExpect_vertexOnly` + `weight_concentrates`
  have hDiff3 : |Mid₁ - Mid₂| ≤ ε / 4 := by
    dsimp only [Mid₁, Mid₂]
    rw [← layerExpect_mul_const]
    refine (layerExpect_abs_sub_le step d hB.hp0 hB.hp1 hB.hq0 hB.hq1 univ ∅ a₀ _ _).trans ?_
    have hle : layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ st_d =>
        |(if pol st_d then (1 : ℝ) else 0) -
          ((P.q ^ k) ^ d * (n.choose k : ℝ))⁻¹ *
            ((U_d.card.choose k : ℝ) * if pol st_d then 1 else 0)|) ≤
        layerExpect step d P.p P.q univ ∅ a₀ (fun U_d _ _ =>
          |1 - (U_d.card.choose k : ℝ) / ((n.choose k : ℝ) * (P.q ^ d) ^ k)|) := by
      refine layerExpect_le step d hB.hp0 hB.hp1 hB.hq0 hB.hq1 fun U_d _ st_d => ?_
      have hpow_comm : (P.q ^ k) ^ d = (P.q ^ d) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      cases pol st_d
      · simp
      · simp only [↓reduceIte, mul_one, hpow_comm]
        rw [show ((P.q ^ d) ^ k * (n.choose k : ℝ))⁻¹ * (U_d.card.choose k : ℝ) =
          (U_d.card.choose k : ℝ) / ((n.choose k : ℝ) * (P.q ^ d) ^ k) by ring]
    refine hle.trans ?_
    rw [layerExpect_vertexOnly, hQ_eq]
    exact hWeight n (by omega)
  -- Combine all three bounds by triangle inequality
  have htri1 := abs_sub_le
    (bernProb (univ : Finset (Edge n)) P.p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true))
    Mid₁
    (bernExpect (univ : Finset (Edge n)) P.p (fun G => sliceProb (univ : Finset (Fin n)) k
      (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)))
  have htri2 := abs_sub_le Mid₁ Mid₂
    (bernExpect (univ : Finset (Edge n)) P.p (fun G => sliceProb (univ : Finset (Fin n)) k
      (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)))
  rw [abs_sub_comm Mid₂] at htri2
  change |bernProb (univ : Finset (Edge n)) P.p _ -
    bernExpect (univ : Finset (Edge n)) P.p _| ≤ ε
  linarith

/-- Unconditional `AC⁰` size lower bound for `k`-clique [Rossman2008]: for every `k ≥ 3`,
depth `d : ℕ`, and `η > 0`, every sufficiently large `n` satisfies that every
`Unbounded.signature` circuit computing `Cslib.Circuits.clique n k` with AND/OR depth at most `d`
has size strictly exceeding `n ^ ((k + 1) / 4 - η)`. -/
theorem clique_size_lower_bound {k d : ℕ} {η : ℝ} (hk : 3 ≤ k) (hη : 0 < η) :
    ∀ᶠ n in Filter.atTop,
      ∀ C : Circuit Unbounded.signature (edgeCount n) 1,
        C.Computes Unbounded.interpretation (single (clique n k)) →
        C.depthWith Unbounded.andOrCost ≤ d →
        (n : ℝ) ^ (((k : ℝ) + 1) / 4 - η) < (C.size : ℝ) := by
  have havg := rossman_avg_distinguish_le (k := k) (d := d) (η := η) (ε := 1 / 2) hk hη
    (by norm_num)
  rw [Filter.eventually_atTop] at havg ⊢
  obtain ⟨N, hN⟩ := havg
  refine ⟨max N (max k 1), fun n hn C hComp hCd => ?_⟩
  by_contra! hle
  have hdist := hN n (by omega) C hCd hle
  have hn1 : 1 ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set p : ℝ := (n : ℝ) ^ (-cliqueAlpha k)
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn_pos.le _
  have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_one
    (neg_nonpos.mpr (cliqueAlpha_pos (by omega)).le)
  have hUnp : bernProb (univ : Finset (Edge n)) p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) ≤ 1 / 6 := by
    have hcongr : bernProb (univ : Finset (Edge n)) p
        (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) =
        bernProb (univ : Finset (Edge n)) p (fun G => clique n k (toBitString G) = true) := by
      unfold bernProb
      exact bernExpect_congr fun G _ => by
        dsimp only
        simp only [congrFun (hComp (toBitString G)) 0, single_apply]
        split_ifs <;> rfl
    rw [hcongr]
    refine (fullBernProb_clique_le (by omega) hn1).trans ?_
    have hfac : (6 : ℝ) ≤ (k.factorial : ℝ) := by
      have : 6 ≤ k.factorial := by
        calc 6 = Nat.factorial 3 := by decide
          _ ≤ k.factorial := Nat.factorial_le hk
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) hfac
  have hPl : bernExpect (univ : Finset (Edge n)) p (fun G => sliceProb (univ : Finset (Fin n)) k
      (fun X => C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true)) = 1 := by
    have hinner : ∀ G : Finset (Edge n), sliceProb (univ : Finset (Fin n)) k (fun X =>
        C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true) = 1 := by
      intro G
      unfold sliceProb
      have hflt : ((univ : Finset (Fin n)).powersetCard k).filter (fun X =>
          C.eval Unbounded.interpretation (toBitString (plantClique G X)) 0 = true) =
          (univ : Finset (Fin n)).powersetCard k := by
        rw [filter_eq_self]
        intro X hX
        rw [congrFun (hComp (toBitString (plantClique G X))) 0, single_apply]
        exact clique_toBitString_plantClique G (mem_powersetCard.mp hX).2
      rw [hflt, card_powersetCard, card_univ, Fintype.card_fin]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')
    rw [bernExpect_congr fun G _ => hinner G, bernExpect_const]
  rw [hPl] at hdist
  have hlow : 5 / 6 ≤ |bernProb (univ : Finset (Edge n)) p
      (fun G => C.eval Unbounded.interpretation (toBitString G) 0 = true) - 1| := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  linarith

/-! ### Section 5: Sharp `k = 2` boundary witness (1-gate depth-1 circuit) -/

/-- Concrete 1-gate, AND/OR-depth-1 `Unbounded.signature` circuit computing `2`-clique on `n`
vertices (a single unbounded disjunction over all `edgeCount n` input edges). -/
@[expose] def cliqueTwoCircuit (n : ℕ) : Circuit Unbounded.signature (edgeCount n) 1 where
  size := 1
  program := Program.empty.gate ⟨.or (edgeCount n), fun j => .input j⟩
  outputs := fun _ => .gate 0

/-- `cliqueTwoCircuit n` has size `1`, AND/OR depth `1`, and computes `clique n 2` for every `n`,
witnessing that the `k ≥ 3` hypothesis of `clique_size_lower_bound` is sharp. -/
theorem clique_two_depth_one_size_one (n : ℕ) :
    (cliqueTwoCircuit n).size = 1 ∧
      (cliqueTwoCircuit n).depthWith Unbounded.andOrCost = 1 ∧
      (cliqueTwoCircuit n).Computes Unbounded.interpretation (single (clique n 2)) := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [Circuit.depthWith_eq_sup]
    have h0 : (cliqueTwoCircuit n).program.wireDepthsWith Unbounded.andOrCost
        ((cliqueTwoCircuit n).outputs 0) = 1 := by
      change ((Program.empty (σ := Unbounded.signature)).gate
        ⟨.or (edgeCount n), fun j => .input j⟩).depthsWith
        Unbounded.andOrCost (Fin.last 0) = 1
      rw [Program.depthsWith_gate_last, Line.depthWith_eq_cost _ _ fun _ => rfl]
      rfl
    have hsup : Finset.univ.sup (fun j : Fin 1 =>
        (cliqueTwoCircuit n).program.wireDepthsWith Unbounded.andOrCost
          ((cliqueTwoCircuit n).outputs j)) = 1 := by
      refine le_antisymm (Finset.sup_le fun j _ => by rw [Fin.eq_zero j]; exact h0.le) ?_
      exact h0.symm.trans_le (Finset.le_sup (f := fun j : Fin 1 =>
        (cliqueTwoCircuit n).program.wireDepthsWith Unbounded.andOrCost
          ((cliqueTwoCircuit n).outputs j)) (mem_univ 0))
    exact hsup
  · intro x
    funext i
    rw [Fin.eq_zero i, single_apply]
    change ((Program.empty (σ := Unbounded.signature)).gate
      ⟨.or (edgeCount n), fun j => .input j⟩).eval
      Unbounded.interpretation x (Fin.last 0) = clique n 2 x
    rw [Program.eval_gate_last]
    change decide (∃ j : Fin (edgeCount n), x j = true) = clique n 2 x
    rw [Bool.eq_iff_iff, decide_eq_true_iff, clique, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      set e := (edgeEquiv n).symm j
      refine ⟨e.val.toFinset, card_toFinset_edge e, fun e' he' => ?_⟩
      have heq : e' = e := by
        have hsub : e'.val.toFinset = e.val.toFinset :=
          eq_of_subset_of_card_le he' (by rw [card_toFinset_edge, card_toFinset_edge])
        rcases e with ⟨z₁, hz₁⟩; rcases e' with ⟨z₂, hz₂⟩
        apply Subtype.ext
        induction z₁ using Sym2.ind with
        | mk u₁ v₁ =>
          induction z₂ using Sym2.ind with
          | mk u₂ v₂ =>
            have hne₁ : u₁ ≠ v₁ := by simpa using hz₁
            have hne₂ : u₂ ≠ v₂ := by simpa using hz₂
            simp only [Sym2.toFinset_mk_eq] at hsub
            have hu₂ : u₂ = u₁ ∨ u₂ = v₁ := by
              have := Finset.ext_iff.mp hsub u₂; simpa using this.mp (by simp)
            have hv₂ : v₂ = u₁ ∨ v₂ = v₁ := by
              have := Finset.ext_iff.mp hsub v₂; simpa using this.mp (by simp)
            rcases hu₂ with rfl | rfl <;> rcases hv₂ with rfl | rfl
            · exact absurd rfl hne₂
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl hne₂
      rw [heq]; simpa [e] using hj
    · rintro ⟨s, hs, hcont⟩
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hs
      refine ⟨edgeEquiv n (edge huv), hcont (edge huv) (by simp)⟩

end Cslib.Circuits.Boolean.RossmanClique
