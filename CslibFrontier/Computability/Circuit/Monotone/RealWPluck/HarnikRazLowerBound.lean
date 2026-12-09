/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazDefs
public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.TriangleDAG
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Bernoulli
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazApprox
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazInterpolation
import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.HarnikRazParams
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Advantage, Expectation, Randomized, and Size Lower Bounds for Harnik–Raz

Defines the explicit `k`-dependent Harnik–Raz monotone Boolean function family `harnikRazFn k N`
and uniform polynomial expectation `hrPolyExpect`, and proves non-asymptotic monotone real circuit
lower bounds [HarnikRaz2000], [AlweissLovettWuZhang2021], [CavalarKumarRossman2022],
[HrubesPudlak2018], [Pudlak1997], [Razborov1985]:

1. **Harnik–Raz monotone family (`harnikRazFn`, `harnikRazFn_mono`, `harnikRazFn_padToN_hrGraph`,
   `not_harnikRazFn_empty`):** explicit monotone Boolean predicate accepting padded inputs that
   contain a degree-`< hrD k ℓ` polynomial graph `hrGraph k ℓ P`.
2. **Pointwise threshold advantage (`harnikRaz_pointwise_advantage_kary`):** every fan-in-`k`
   monotone real circuit `C` of size `S` satisfies
   `Pr_P[C(Γ(P), 0) ≥ τ] - Pr_Y[C(Y, 0) ≥ τ] ≤ S · 4^{-ℓ}` at every real threshold `τ`.
3. **Expectation gap and randomized mixtures (`harnikRaz_expectation_gap`,
   `harnikRaz_randomized_advantage`):** via exact finite-image telescoping, any `[a, b]`-bounded
   circuit has expectation gap at most `(b - a) S · 4^{-ℓ}`, and any finite discrete mixture over
   circuits of size `≤ S` has threshold advantage at most `S · 4^{-ℓ}`.
4. **Exact and weak-advantage size lower bounds (`harnikRaz_advantage_size_lb`,
   `harnikRaz_exact_size_lb`, `harnikRaz_weak_advantage_size_lb`):** advantage `δ` forces
   `S ≥ δ · 4^ℓ`; exact computation of `harnikRazFn k N` forces
   `S ≥ (1 - q_k^{-kℓ}) 4^ℓ ≥ (1 - 2^{-20}) 4^ℓ`; weak advantage `2^{-ℓ}` forces `S ≥ 2^ℓ`.
5. **`MonRealDAG` bridge corollary (`monRealDAG_harnikRaz_exact_size_lb`):** transfers the exact
   fan-in-2 lower bound directly to `Cslib.Logic.PL.CuttingPlanes.MonRealDAG N ℝ` [Pudlak1997].

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.hrPolyExpect`: uniform expectation over degree-`< hrD k ℓ`
  polynomials `P`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRazFn`: explicit `k`-dependent Harnik–Raz monotone
  Boolean function family on `Finset (Fin N)`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.harnikRazFn_mono`,
  `Cslib.Circuits.Monotone.RealWPluck.harnikRazFn_padToN_hrGraph`,
  `Cslib.Circuits.Monotone.RealWPluck.not_harnikRazFn_empty`: monotonicity and YES/NO membership
  properties of `harnikRazFn`.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_pointwise_advantage_kary`: pointwise threshold
  advantage bound `≤ S · 4^{-ℓ}` for fan-in-`k` monotone real circuits.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_expectation_gap`,
  `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_randomized_advantage`: bounded-range expectation
  gap and randomized monotone real circuit advantage bounds.
* `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_advantage_size_lb`,
  `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_exact_size_lb`,
  `Cslib.Circuits.Monotone.RealWPluck.harnikRaz_weak_advantage_size_lb`: non-asymptotic advantage,
  exact-computation, and exponentially-weak-advantage size lower bounds.
* `Cslib.Circuits.Monotone.RealWPluck.monRealDAG_harnikRaz_exact_size_lb`: exact size lower bound
  for `Cslib.Logic.PL.CuttingPlanes.MonRealDAG N ℝ` computing `harnikRazFn 2 N`.

## References

* [R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [D. Harnik and R. Raz, *Higher lower bounds on monotone size*][HarnikRaz2000]
* [P. Hrubeš and P. Pudlák, *A note on monotone real circuits*][HrubesPudlak2018]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds for the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Uniform Polynomial Expectation and Explicit Harnik–Raz Monotone Function -/

/-- Uniform expectation of `g` over degree-`< hrD k ℓ` polynomials
`P : Fin (hrD k ℓ) → Fin (hrQ k ℓ)`. -/
@[expose] noncomputable def hrPolyExpect (k ℓ : ℕ)
    (g : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → ℝ) : ℝ :=
  (∑ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), g P) / ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))

/-- Explicit `k`-dependent Harnik–Raz monotone Boolean function family on `N` variables: accepts
`x : Finset (Fin N)` iff `k ≥ 2`, `N ≥ hrN k (max 10 k)`, and `x` contains the padded graph
`padToN N (hrGraph k (hrEll k N) P)` of some degree-`< hrD k (hrEll k N)` polynomial `P`
[HarnikRaz2000]. -/
@[expose] def harnikRazFn (k N : ℕ) (x : Finset (Fin N)) : Prop :=
  if 2 ≤ k ∧ hrN k (max 10 k) ≤ N then
    ∃ P : Fin (hrD k (hrEll k N)) → Fin (hrQ k (hrEll k N)),
      padToN N (hrGraph k (hrEll k N) P) ⊆ x
  else False

/-- `harnikRazFn k N` is monotone with respect to subset inclusion. -/
theorem harnikRazFn_mono {k N : ℕ} {x y : Finset (Fin N)} (hxy : x ⊆ y)
    (hx : harnikRazFn k N x) : harnikRazFn k N y := by
  unfold harnikRazFn at hx ⊢
  split_ifs at hx ⊢ with h
  · rcases hx with ⟨P, hP⟩
    exact ⟨P, hP.trans hxy⟩

/-- Every padded polynomial graph `padToN N (hrGraph k (hrEll k N) P)` is a YES input of
`harnikRazFn k N` in the active regime `2 ≤ k`, `hrN k (max 10 k) ≤ N`. -/
theorem harnikRazFn_padToN_hrGraph {k N : ℕ} (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N)
    (P : Fin (hrD k (hrEll k N)) → Fin (hrQ k (hrEll k N))) :
    harnikRazFn k N (padToN N (hrGraph k (hrEll k N) P)) := by
  unfold harnikRazFn
  simp only [hk, hN, and_self, ↓reduceIte]
  exact ⟨P, Finset.Subset.rfl⟩

/-- The empty input `∅` is always a NO input of `harnikRazFn k N`. -/
theorem not_harnikRazFn_empty (k N : ℕ) : ¬ harnikRazFn k N ∅ := by
  unfold harnikRazFn
  split_ifs with h
  · rintro ⟨P, hsub⟩
    obtain ⟨hℓ_ge, hN_ℓ_le, _⟩ := hrEll_spec h.1 h.2
    have hcard_pos : 0 < (hrGraph k (hrEll k N) P).card := by
      rw [hrGraph_card]
      have hk_pos : 0 < k := by omega
      have hℓ_pos : 0 < hrEll k N := by omega
      unfold hrCol hrBits
      positivity
    obtain ⟨e, he⟩ := padToN_nonempty (N := N) hN_ℓ_le (Finset.card_pos.mp hcard_pos)
    exact Finset.notMem_empty e (hsub he)
  · exact id

/-! ### Output Approximator Advantage Bound -/

private theorem hrPolyProb_unspread_le_geom {k ℓ s₀ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ)
    {F_out : WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ))}
    (hU : IsUnspread (hrR k ℓ : ℝ) ℓ F_out.dom)
    (hV : ∀ T ∈ F_out.dom, IsValid T)
    {D_out : Finset (Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))}
    (hDsub : D_out ⊆ F_out.dom) (hmin : ∀ T ∈ D_out, s₀ ≤ T.card) (hs₀ : 1 ≤ s₀) :
    hrPolyProb k ℓ (fun P => ∃ T ∈ D_out, T ⊆ hrGraph k ℓ P) ≤ ((1 : ℝ) / 4) ^ s₀ := by
  classical
  have hmq : hrCol k ℓ < hrQ k ℓ := hrCol_lt_hrQ hk hℓ
  have hrq_8 : (hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ) ≤ (1 : ℝ) / 8 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (hrQ_pos k ℓ))]
    have hnat : 8 * hrR k ℓ ≤ hrQ k ℓ := hrQ_ge_eight_mul_hrR (ℓ := ℓ) hk
    cast_linarith [hnat]
  have hP_ub :
      hrPolyProb k ℓ (fun P => ∃ T ∈ D_out, T ⊆ hrGraph k ℓ P) ≤
      ∑ s ∈ Finset.Icc s₀ ℓ, ((1 : ℝ) / 8) ^ s := by
    have h1 :
        hrPolyProb k ℓ (fun P => ∃ T ∈ D_out, T ⊆ hrGraph k ℓ P) ≤
        ∑ s ∈ Finset.Icc s₀ ℓ,
          ∑ T ∈ sizeLayer D_out s, hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) :=
      calc hrPolyProb k ℓ (fun P => ∃ T ∈ D_out, T ⊆ hrGraph k ℓ P)
          ≤ hrPolyProb k ℓ (fun P => ∃ s ∈ Finset.Icc s₀ ℓ,
              ∃ T ∈ sizeLayer D_out s, T ⊆ hrGraph k ℓ P) :=
            hrPolyProb_mono k ℓ fun _ ⟨T, hT, hsub⟩ =>
              ⟨T.card, Finset.mem_Icc.mpr ⟨hmin T hT, hU.left T (hDsub hT)⟩,
                T, Finset.mem_filter.mpr ⟨hT, rfl⟩, hsub⟩
        _ ≤ ∑ s ∈ Finset.Icc s₀ ℓ,
              hrPolyProb k ℓ (fun P => ∃ T ∈ sizeLayer D_out s, T ⊆ hrGraph k ℓ P) :=
            hrPolyProb_exists_finset_le k ℓ _ _
        _ ≤ ∑ s ∈ Finset.Icc s₀ ℓ,
              ∑ T ∈ sizeLayer D_out s, hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) :=
            Finset.sum_le_sum fun _ _ => hrPolyProb_exists_finset_le k ℓ _ _
    refine h1.trans (Finset.sum_le_sum fun s hs => ?_)
    obtain ⟨hs_ge, hs_le⟩ := Finset.mem_Icc.mp hs
    have heach : ∀ T ∈ sizeLayer D_out s,
        hrPolyProb k ℓ (fun P => T ⊆ hrGraph k ℓ P) = ((hrQ k ℓ : ℝ) ^ s)⁻¹ := fun T hT => by
      rw [sizeLayer, Finset.mem_filter] at hT
      have hcard_d : T.card ≤ hrD k ℓ := by
        unfold hrD
        exact le_trans (hT.right ▸ hs_le) (by nlinarith only [hk])
      rw [hrPolyProb_subset_hrGraph hmq.le T (hV T (hDsub hT.left)) hcard_d, hT.right]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hsub_layer : sizeLayer D_out s ⊆
        F_out.dom.filter (fun T => T.card = s ∧ ∅ ⊆ T) := fun T hT => by
      rw [sizeLayer, Finset.mem_filter] at hT
      exact Finset.mem_filter.mpr ⟨hDsub hT.left, hT.right, Finset.empty_subset T⟩
    have hcard_lt : ((sizeLayer D_out s).card : ℝ) < (hrR k ℓ : ℝ) ^ s := by
      have hle_c : ((sizeLayer D_out s).card : ℝ) ≤
          ((F_out.dom.filter (fun T => T.card = s ∧ ∅ ⊆ T)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_layer
      have hun := hU.right ∅ s (by simp only [Finset.card_empty]; omega) hs_le
      simpa only [Finset.card_empty, Nat.sub_zero] using lt_of_le_of_lt hle_c hun
    calc ((sizeLayer D_out s).card : ℝ) * ((hrQ k ℓ : ℝ) ^ s)⁻¹
        ≤ (hrR k ℓ : ℝ) ^ s * ((hrQ k ℓ : ℝ) ^ s)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_of_lt hcard_lt) (by positivity)
      _ = ((hrR k ℓ : ℝ) / (hrQ k ℓ : ℝ)) ^ s := by rw [div_pow, div_eq_mul_inv]
      _ ≤ ((1 : ℝ) / 8) ^ s := pow_le_pow_left₀ (by positivity) hrq_8 s
  have hgeom_sum : ∑ j ∈ Finset.range (ℓ + 1 - s₀), ((1 : ℝ) / 8) ^ j ≤ (8 : ℝ) / 7 := by
    rw [geom_sum_eq (by norm_num : ((1 : ℝ) / 8) ≠ 1)]
    have hnonneg : (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ (ℓ + 1 - s₀) := by positivity
    have hden : ((1 : ℝ) / 8) - 1 = -(7 : ℝ) / 8 := by norm_num
    rw [hden]
    linarith
  have hgeom :
      ∑ s ∈ Finset.Icc s₀ ℓ, ((1 : ℝ) / 8) ^ s ≤ ((1 : ℝ) / 8) ^ s₀ * ((8 : ℝ) / 7) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Order.succ_eq_add_one,
      show ∑ j ∈ Finset.range (ℓ + 1 - s₀), ((1 : ℝ) / 8) ^ (s₀ + j) =
        ((1 : ℝ) / 8) ^ s₀ * ∑ j ∈ Finset.range (ℓ + 1 - s₀), ((1 : ℝ) / 8) ^ j by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => pow_add _ _ _]
    exact mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
  have hcmp : ((1 : ℝ) / 8) ^ s₀ * ((8 : ℝ) / 7) ≤ ((1 : ℝ) / 4) ^ s₀ := by
    have hhalf : ((1 : ℝ) / 2) ^ s₀ ≤ (1 : ℝ) / 2 := by
      simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num) (by norm_num) hs₀
    rw [show ((1 : ℝ) / 8) ^ s₀ = ((1 : ℝ) / 2) ^ s₀ * ((1 : ℝ) / 4) ^ s₀ by
      rw [← mul_pow]
      norm_num]
    have hpos4 : (0 : ℝ) < ((1 : ℝ) / 4) ^ s₀ := by positivity
    calc ((1 : ℝ) / 2) ^ s₀ * ((1 : ℝ) / 4) ^ s₀ * ((8 : ℝ) / 7)
        ≤ ((1 : ℝ) / 2) * ((1 : ℝ) / 4) ^ s₀ * ((8 : ℝ) / 7) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhalf (le_of_lt hpos4))
            (by norm_num)
      _ ≤ ((1 : ℝ) / 4) ^ s₀ := by linarith only [hpos4]
  exact hP_ub.trans (hgeom.trans hcmp)

private theorem output_advantage_nonpos {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : max 10 k ≤ ℓ)
    (F_out : WeightedFamily (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)))
    (hU : IsUnspread (hrR k ℓ : ℝ) ℓ F_out.dom)
    (hV : ∀ T ∈ F_out.dom, IsValid T) (τ : ℝ) :
    hrPolyProb k ℓ (fun P => τ ≤ F_out.eval (hrGraph k ℓ P)) -
    bernoulliProb ((1 : ℝ) / 4) (fun Y => τ ≤ F_out.eval Y) ≤ 0 := by
  classical
  let D_out := F_out.dom.filter (fun T => τ ≤ F_out.weight T)
  have heval_iff : ∀ z : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)),
      τ ≤ F_out.eval z ↔ ∃ T ∈ D_out, T ⊆ z := fun z => by
    unfold WeightedFamily.eval
    constructor
    · intro hle
      obtain ⟨T, hT, hTeq⟩ := Finset.exists_mem_eq_sup'
        (s := F_out.dom.filter (fun T => T ⊆ z))
        ⟨∅, Finset.mem_filter.mpr ⟨F_out.empty_mem, Finset.empty_subset z⟩⟩ F_out.weight
      rw [Finset.mem_filter] at hT
      exact ⟨T, Finset.mem_filter.mpr ⟨hT.left, by linarith⟩, hT.right⟩
    · rintro ⟨T, hT, hsub⟩
      rw [Finset.mem_filter] at hT
      exact le_trans hT.right (Finset.le_sup' F_out.weight (Finset.mem_filter.mpr ⟨hT.left, hsub⟩))
  rw [show (fun P => τ ≤ F_out.eval (hrGraph k ℓ P)) =
        (fun P => ∃ T ∈ D_out, T ⊆ hrGraph k ℓ P) from funext fun _ => propext (heval_iff _),
      show (fun Y => τ ≤ F_out.eval Y) =
        (fun Y => ∃ T ∈ D_out, T ⊆ Y) from funext fun _ => propext (heval_iff _)]
  by_cases hDe : D_out = ∅
  · simp only [hDe, Finset.notMem_empty, false_and, exists_false, hrPolyProb_false,
      bernoulliProb_false, sub_self, le_rfl]
  · by_cases h0 : ∅ ∈ D_out
    · rw [show (fun P => ∃ T ∈ D_out, T ⊆ hrGraph k ℓ P) = (fun _ => True) from
            funext fun _ => propext ⟨fun _ => trivial, fun _ => ⟨∅, h0, Finset.empty_subset _⟩⟩,
          show (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) => ∃ T ∈ D_out, T ⊆ Y) =
            (fun _ => True) from
            funext fun _ => propext ⟨fun _ => trivial, fun _ => ⟨∅, h0, Finset.empty_subset _⟩⟩,
          hrPolyProb_true, bernoulliProb_true, sub_self]
    · obtain ⟨T₀, hT₀, hT₀_min⟩ :=
        Finset.exists_min_image D_out Finset.card (Finset.ne_empty_iff_nonempty.mp hDe)
      set s₀ := T₀.card
      have hs₀_pos : 1 ≤ s₀ :=
        Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp fun h => h0 (h ▸ hT₀))
      have hY_lb : ((1 : ℝ) / 4) ^ s₀ ≤
          bernoulliProb ((1 : ℝ) / 4) (fun Y => ∃ T ∈ D_out, T ⊆ Y) := by
        rw [← bernoulliProb_subset ((1 : ℝ) / 4) T₀]
        exact bernoulliProb_mono_event (by norm_num) (by norm_num) fun Y hsub => ⟨T₀, hT₀, hsub⟩
      have hP_ub := hrPolyProb_unspread_le_geom hk hℓ hU hV (Finset.filter_subset _ _)
        hT₀_min hs₀_pos
      linarith only [hY_lb, hP_ub]

/-- **Pointwise Advantage Bound for Fan-In-`k` Monotone Real Circuits**
[HarnikRaz2000], [CavalarKumarRossman2022], [Pudlak1997].
For every `k ≥ 2`, `N ≥ n_k(max(10, k))` (with `ℓ = ℓ_k(N)`), every fan-in-`k` monotone real
circuit `C` of size `S` on `N` variables, and every threshold `τ ∈ ℝ`:
`Pr_P[C(Γ(P), 0) ≥ τ] - Pr_Y[C(Y, 0) ≥ τ] ≤ S · 4^{-ℓ}`. -/
theorem harnikRaz_pointwise_advantage_kary {k N S : ℕ}
    (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N)
    (C : MonotoneRealCircuit k N S) (τ : ℝ) :
    let ℓ := hrEll k N
    hrPolyProb k ℓ (fun P => τ ≤ C.eval (padToN N (hrGraph k ℓ P))) -
    bernoulliProb ((1 : ℝ) / 4)
      (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) => τ ≤ C.eval (padToN N Y)) ≤
    (S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
  intro ℓ
  have hℓ : max 10 k ≤ ℓ := (hrEll_spec hk hN).left
  have hℓ1 : 1 ≤ ℓ := by omega
  have hr1 : (1 : ℝ) < (hrR k ℓ : ℝ) := by
    have hnat : 2 ≤ hrR k ℓ := hrR_ge_two hℓ1
    cast_linarith [hnat]
  obtain ⟨F, E_yes, E_no, hU, hV, hPyes, hPno, hEvalYes, hEvalNo⟩ :=
    circuit_pref_approx hk hN C S le_rfl
  let F_out := approxWire F C.out
  have hU_out : IsUnspread (hrR k ℓ : ℝ) ℓ F_out.dom := approxWire_unspread hℓ1 hr1 hU C.out
  have hV_out : ∀ T ∈ F_out.dom, IsValid T := approxWire_valid hV C.out
  have hout_yes : ∀ P, ¬ E_yes P →
      C.eval (padToN N (hrGraph k ℓ P)) ≤ F_out.eval (hrGraph k ℓ P) := fun P hnot =>
    approxWire_rel_evalWire (R := (· ≤ ·)) (fun _ => le_rfl) C F (hrGraph k ℓ P) le_rfl C.out
      (hEvalYes P hnot)
  have hout_no : ∀ Y, ¬ E_no Y → F_out.eval Y ≤ C.eval (padToN N Y) := fun Y hnot =>
    approxWire_rel_evalWire (R := (· ≥ ·)) (fun _ => le_rfl) C F Y le_rfl C.out (hEvalNo Y hnot)
  have hP_bound :
      hrPolyProb k ℓ (fun P => τ ≤ C.eval (padToN N (hrGraph k ℓ P))) ≤
      hrPolyProb k ℓ (fun P => τ ≤ F_out.eval (hrGraph k ℓ P)) +
        (S : ℝ) * ((1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) := by
    have himp : ∀ P, τ ≤ C.eval (padToN N (hrGraph k ℓ P)) →
        τ ≤ F_out.eval (hrGraph k ℓ P) ∨ E_yes P := fun P hτ => by
      by_cases hE : E_yes P
      · exact Or.inr hE
      · exact Or.inl (le_trans hτ (hout_yes P hE))
    exact (hrPolyProb_mono k ℓ himp).trans
      ((hrPolyProb_or_le k ℓ _ _).trans (add_le_add le_rfl hPyes))
  have hY_bound :
      bernoulliProb ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) => τ ≤ F_out.eval Y) ≤
      bernoulliProb ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) => τ ≤ C.eval (padToN N Y)) +
        (S : ℝ) * ((1 / 2 : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) := by
    have himp : ∀ Y, τ ≤ F_out.eval Y → τ ≤ C.eval (padToN N Y) ∨ E_no Y := fun Y hτ => by
      by_cases hE : E_no Y
      · exact Or.inr hE
      · exact Or.inl (le_trans hτ (hout_no Y hE))
    exact (bernoulliProb_mono_event (by norm_num) (by norm_num) himp).trans
      ((bernoulliProb_or_le (by norm_num) (by norm_num) _ _).trans (add_le_add le_rfl hPno))
  have hadv := output_advantage_nonpos hk hℓ F_out hU_out hV_out τ
  linarith

/-! ### Finite-Image Telescoping, Expectation Gap, and Randomized Mixtures -/

private theorem weightedSum_telescoping {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∑ x : α, w x = 1)
    (a : ℝ) (M : ℕ) (t : ℕ → ℝ) (g : α → ℝ)
    (htel : ∀ x : α, g x = a + ∑ j ∈ Finset.range M,
      (t (j + 1) - t j) * (open Classical in if t (j + 1) ≤ g x then (1 : ℝ) else 0)) :
    (∑ x : α, w x * g x) =
      a + ∑ j ∈ Finset.range M,
        (t (j + 1) - t j) *
          (open Classical in ∑ x : α, if t (j + 1) ≤ g x then w x else 0) := by
  classical
  calc (∑ x : α, w x * g x)
      = ∑ x : α, (w x * a + ∑ j ∈ Finset.range M,
          (t (j + 1) - t j) * (if t (j + 1) ≤ g x then w x else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_lhs => rw [htel x]
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = (∑ x : α, w x) * a + ∑ j ∈ Finset.range M,
          (t (j + 1) - t j) * (∑ x : α, if t (j + 1) ≤ g x then w x else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ = a + ∑ j ∈ Finset.range M,
          (t (j + 1) - t j) * (∑ x : α, if t (j + 1) ≤ g x then w x else 0) := by
        rw [hw, one_mul]

private theorem bernoulliExpect_telescoping {U : Type*} [Fintype U]
    (p a : ℝ) (M : ℕ) (t : ℕ → ℝ) (g : Finset U → ℝ)
    (htel : ∀ Y : Finset U, g Y = a + ∑ j ∈ Finset.range M,
      (t (j + 1) - t j) * (open Classical in if t (j + 1) ≤ g Y then (1 : ℝ) else 0)) :
    bernoulliExpect p g =
      a + ∑ j ∈ Finset.range M,
        (t (j + 1) - t j) * bernoulliProb p (fun Y => t (j + 1) ≤ g Y) :=
  weightedSum_telescoping (bernoulliWeight p) (sum_bernoulliWeight p) a M t g htel

private theorem hrPolyExpect_telescoping (k ℓ : ℕ) (a : ℝ) (M : ℕ) (t : ℕ → ℝ)
    (g : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → ℝ)
    (htel : ∀ P, g P = a + ∑ j ∈ Finset.range M,
      (t (j + 1) - t j) * (open Classical in if t (j + 1) ≤ g P then (1 : ℝ) else 0)) :
    hrPolyExpect k ℓ g =
      a + ∑ j ∈ Finset.range M,
        (t (j + 1) - t j) * hrPolyProb k ℓ (fun P => t (j + 1) ≤ g P) := by
  classical
  let w : (Fin (hrD k ℓ) → Fin (hrQ k ℓ)) → ℝ := fun _ => ((hrQ k ℓ : ℝ) ^ hrD k ℓ)⁻¹
  have hw : ∑ P, w P = 1 := by
    have hpos : (0 : ℝ) < (hrQ k ℓ : ℝ) := Nat.cast_pos.mpr (hrQ_pos k ℓ)
    have hne : (hrQ k ℓ : ℝ) ^ hrD k ℓ ≠ 0 := by positivity
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ hne]
  have hL : hrPolyExpect k ℓ g = ∑ P, w P * g P := by
    unfold hrPolyExpect; rw [div_eq_inv_mul, Finset.mul_sum]
  have hR : ∀ j, hrPolyProb k ℓ (fun P => t (j + 1) ≤ g P) =
      ∑ P, if t (j + 1) ≤ g P then w P else 0 := fun j => by
    unfold hrPolyProb; rw [div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> ring
  rw [hL, weightedSum_telescoping w hw a M t g htel]
  exact congrArg (a + ·) (Finset.sum_congr rfl fun j _ => by rw [hR j])

private theorem bounded_fn_telescoping {α : Type*} [Finite α] [Nonempty α]
    (f : α → ℝ) (a b : ℝ) (hbound : ∀ x : α, a ≤ f x ∧ f x ≤ b) :
    ∃ (M : ℕ) (t : ℕ → ℝ),
      t 0 = a ∧ t M = b ∧
      (∀ j < M, t j ≤ t (j + 1)) ∧
      ∀ x : α,
        f x = a + ∑ j ∈ Finset.range M,
          (t (j + 1) - t j) * (open Classical in if t (j + 1) ≤ f x then (1 : ℝ) else 0) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let vals : Finset ℝ := insert a (insert b (Finset.univ.image f))
  have ha_mem : a ∈ vals := Finset.mem_insert_self a _
  have hb_mem : b ∈ vals := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hab : a ≤ b :=
    let ⟨x₀⟩ := ‹Nonempty α›
    le_trans (hbound x₀).left (hbound x₀).right
  have hval_bounds : ∀ v ∈ vals, a ≤ v ∧ v ≤ b := fun v hv => by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact ⟨le_rfl, hab⟩
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · exact ⟨hab, le_rfl⟩
      · rcases Finset.mem_image.mp hv'' with ⟨x, _, rfl⟩
        exact hbound x
  set n := vals.card
  have hn_pos : 0 < n := Finset.card_pos.mpr ⟨a, ha_mem⟩
  let emb : Fin n ↪o ℝ := vals.orderEmbOfFin rfl
  let t : ℕ → ℝ := fun i => if h : i < n then emb ⟨i, h⟩ else b
  have ht_mem : ∀ i (hi : i < n), t i ∈ vals := fun i hi => by
    simp only [t, hi, ↓reduceDIte]
    exact vals.orderEmbOfFin_mem rfl ⟨i, hi⟩
  have hrange : ∀ v ∈ vals, ∃ i : Fin n, emb i = v := fun v hv => by
    change v ∈ Set.range emb
    rw [Finset.range_orderEmbOfFin]
    exact hv
  have ht0 : t 0 = a := by
    obtain ⟨i, hi⟩ := hrange a ha_mem
    have hle : t 0 ≤ a := by
      simp only [t, hn_pos, ↓reduceDIte]
      rw [← hi]
      exact emb.monotone (show (⟨0, hn_pos⟩ : Fin n) ≤ i from Nat.zero_le i.val)
    exact le_antisymm hle (hval_bounds _ (ht_mem 0 hn_pos)).left
  have htlast : t (n - 1) = b := by
    have hlt : n - 1 < n := by omega
    obtain ⟨i, hi⟩ := hrange b hb_mem
    have hge : b ≤ t (n - 1) := by
      simp only [t, hlt, ↓reduceDIte]
      rw [← hi]
      exact emb.monotone (show i ≤ ⟨n - 1, hlt⟩ from Nat.le_sub_one_of_lt i.isLt)
    exact le_antisymm (hval_bounds _ (ht_mem (n - 1) hlt)).right hge
  refine ⟨n - 1, t, ht0, htlast, fun j hj => ?_, fun x => ?_⟩
  · have hj1 : j < n := by omega
    have hj2 : j + 1 < n := by omega
    simp only [t, hj1, hj2, ↓reduceDIte]
    exact emb.monotone (Nat.le_succ j)
  · obtain ⟨idx, hidx⟩ := hrange (f x)
      (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ x))))
    have hidx_le : idx.val ≤ n - 1 := Nat.le_sub_one_of_lt idx.isLt
    have hiff : ∀ j ∈ Finset.range (n - 1), t (j + 1) ≤ f x ↔ j < idx.val := fun j hj => by
      have hj2 : j + 1 < n := by
        rw [Finset.mem_range] at hj
        omega
      simp only [t, hj2, ↓reduceDIte]
      rw [← hidx, emb.le_iff_le]
      exact Nat.succ_le_iff
    have hsum_eq :
        (∑ j ∈ Finset.range (n - 1),
          (t (j + 1) - t j) * (if t (j + 1) ≤ f x then (1 : ℝ) else 0)) =
        ∑ j ∈ Finset.range idx.val, (t (j + 1) - t j) := by
      rw [show Finset.range idx.val = (Finset.range (n - 1)).filter (fun j => j < idx.val) by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range]
            omega,
          Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hlt : j < idx.val
      · simp only [hlt, (hiff j hj).mpr hlt, ↓reduceIte, mul_one]
      · simp only [hlt, mt (hiff j hj).mp hlt, ↓reduceIte, mul_zero]
    rw [hsum_eq, Finset.sum_range_sub t idx.val, ht0,
      show t idx.val = f x by
        simp only [t, idx.isLt, ↓reduceDIte]
        exact hidx]
    ring

/-- **Bounded-Range Expectation Gap for Fan-In-`k` Monotone Real Circuits**
[HarnikRaz2000], [CavalarKumarRossman2022].
Every fan-in-`k` monotone real circuit `C` of size `S` with values in `[a, b]` has expectation gap
`E_P[C(Γ(P), 0)] - E_Y[C(Y, 0)] ≤ (b - a) S · 4^{-ℓ}`. -/
theorem harnikRaz_expectation_gap {k N S : ℕ}
    (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N)
    (C : MonotoneRealCircuit k N S) (a b : ℝ)
    (hbound : ∀ x : Finset (Fin N), a ≤ C.eval x ∧ C.eval x ≤ b) :
    let ℓ := hrEll k N
    hrPolyExpect k ℓ (fun P => C.eval (padToN N (hrGraph k ℓ P))) -
    bernoulliExpect ((1 : ℝ) / 4)
      (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) => C.eval (padToN N Y)) ≤
    (b - a) * (S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
  intro ℓ
  obtain ⟨M, t, ht0, htM, htmono, htel⟩ := bounded_fn_telescoping C.eval a b hbound
  have hP_eq := hrPolyExpect_telescoping k ℓ a M t
    (fun P => C.eval (padToN N (hrGraph k ℓ P))) (fun P => htel _)
  have hY_eq := bernoulliExpect_telescoping ((1 : ℝ) / 4) a M t
    (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) => C.eval (padToN N Y)) (fun Y => htel _)
  rw [hP_eq, hY_eq, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc ∑ j ∈ Finset.range M,
        ((t (j + 1) - t j) *
          hrPolyProb k ℓ (fun P => t (j + 1) ≤ C.eval (padToN N (hrGraph k ℓ P))) -
         (t (j + 1) - t j) *
          bernoulliProb ((1 : ℝ) / 4)
            (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) =>
              t (j + 1) ≤ C.eval (padToN N Y)))
      ≤ ∑ j ∈ Finset.range M, (t (j + 1) - t j) * ((S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left
          (harnikRaz_pointwise_advantage_kary hk hN C (t (j + 1)))
          (sub_nonneg.mpr (htmono j (Finset.mem_range.mp hj)))
    _ = (∑ j ∈ Finset.range M, (t (j + 1) - t j)) * ((S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) :=
        (Finset.sum_mul _ _ _).symm
    _ = (b - a) * (S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
        rw [Finset.sum_range_sub t M, htM, ht0, mul_assoc]

/-- **Randomized Monotone Real Circuit Advantage Bound**
[HarnikRaz2000], [CavalarKumarRossman2022].
Any finite discrete probability mixture `ν` over fan-in-`k` monotone real circuits of size at most
`S` has threshold advantage at most `S · 4^{-ℓ}` at every real threshold `τ`. -/
theorem harnikRaz_randomized_advantage {k N S : ℕ}
    (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N)
    {Ω : Type*} [Fintype Ω] (ν : Ω → ℝ)
    (hν_nonneg : ∀ ω, 0 ≤ ν ω) (hν_sum : ∑ ω : Ω, ν ω = 1)
    (S_of : Ω → ℕ) (hS_le : ∀ ω, S_of ω ≤ S)
    (C_of : ∀ ω, MonotoneRealCircuit k N (S_of ω)) (τ : ℝ) :
    let ℓ := hrEll k N
    (∑ ω : Ω, ν ω *
      hrPolyProb k ℓ (fun P => τ ≤ (C_of ω).eval (padToN N (hrGraph k ℓ P)))) -
    (∑ ω : Ω, ν ω *
      bernoulliProb ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) =>
          τ ≤ (C_of ω).eval (padToN N Y))) ≤
    (S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by
  intro ℓ
  rw [← Finset.sum_sub_distrib]
  calc ∑ ω : Ω,
        (ν ω * hrPolyProb k ℓ (fun P => τ ≤ (C_of ω).eval (padToN N (hrGraph k ℓ P))) -
         ν ω * bernoulliProb ((1 : ℝ) / 4)
          (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) =>
            τ ≤ (C_of ω).eval (padToN N Y)))
      ≤ ∑ ω : Ω, ν ω * ((S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        rw [← mul_sub]
        have hSle : (S_of ω : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ ≤ (S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS_le ω) (by positivity)
        exact mul_le_mul_of_nonneg_left
          (le_trans (harnikRaz_pointwise_advantage_kary hk hN (C_of ω) τ) hSle) (hν_nonneg ω)
    _ = (∑ ω : Ω, ν ω) * ((S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹) := (Finset.sum_mul _ _ _).symm
    _ = (S : ℝ) * ((4 : ℝ) ^ ℓ)⁻¹ := by rw [hν_sum, one_mul]

/-! ### Exact and Weak-Advantage Size Lower Bounds and `MonRealDAG` Corollary -/

/-- Any fan-in-`k` monotone real circuit achieving threshold advantage `≥ δ` on the Harnik–Raz
distributions has size `S ≥ δ · 4^ℓ` [HarnikRaz2000], [CavalarKumarRossman2022]. -/
theorem harnikRaz_advantage_size_lb {k N S : ℕ}
    (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N)
    (C : MonotoneRealCircuit k N S) {τ δ : ℝ}
    (hδ : δ ≤ hrPolyProb k (hrEll k N) (fun P => τ ≤ C.eval (padToN N (hrGraph k (hrEll k N) P))) -
      bernoulliProb ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol k (hrEll k N)) × Fin (hrQ k (hrEll k N))) =>
          τ ≤ C.eval (padToN N Y))) :
    δ * (4 : ℝ) ^ hrEll k N ≤ (S : ℝ) := by
  have hle : δ ≤ (S : ℝ) * ((4 : ℝ) ^ hrEll k N)⁻¹ :=
    le_trans hδ (harnikRaz_pointwise_advantage_kary hk hN C τ)
  have hpos : (0 : ℝ) < (4 : ℝ) ^ hrEll k N := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
  rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul

/-- Exact computation of `harnikRazFn k N` by a fan-in-`k` monotone real circuit requires size
`S ≥ (1 - q_k^{-kℓ}) · 4^ℓ ≥ (1 - 2^{-20}) · 4^ℓ` [HarnikRaz2000], [CavalarKumarRossman2022]. -/
theorem harnikRaz_exact_size_lb {k N S : ℕ}
    (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N)
    (C : MonotoneRealCircuit k N S) (hcomp : ComputesBoolFn C (harnikRazFn k N)) :
    let ℓ := hrEll k N
    (1 - ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹) * (4 : ℝ) ^ ℓ ≤ (S : ℝ) ∧
    (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ ℓ ≤ (S : ℝ) := by
  intro ℓ
  obtain ⟨hℓ_ge, hN_ℓ_le, _⟩ := hrEll_spec hk hN
  have hP1 : hrPolyProb k ℓ (fun P => 1 ≤ C.eval (padToN N (hrGraph k ℓ P))) = 1 := by
    have hev : (fun P => (1 : ℝ) ≤ C.eval (padToN N (hrGraph k ℓ P))) = (fun _ => True) := by
      funext P
      exact propext ⟨fun _ => trivial, fun _ =>
        (hcomp _).left (harnikRazFn_padToN_hrGraph hk hN P)⟩
    rw [hev, hrPolyProb_true]
  have hY_le :
      bernoulliProb ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)) => 1 ≤ C.eval (padToN N Y)) ≤
      ((hrQ k ℓ : ℝ) ^ (hrD k ℓ))⁻¹ := by
    have himp : ∀ Y : Finset (Fin (hrCol k ℓ) × Fin (hrQ k ℓ)),
        1 ≤ C.eval (padToN N Y) → ∃ P : Fin (hrD k ℓ) → Fin (hrQ k ℓ), hrGraph k ℓ P ⊆ Y := by
      intro Y h1
      have hfn : harnikRazFn k N (padToN N Y) := by
        by_contra hnot
        have hlt := (hcomp _).right hnot
        linarith only [h1, hlt]
      unfold harnikRazFn at hfn
      simp only [hk, hN, and_self, ↓reduceIte] at hfn
      rcases hfn with ⟨P, hsub⟩
      exact ⟨P, (padToN_subset_iff (hrQ_pos k ℓ) hN_ℓ_le _ _).mp hsub⟩
    exact (bernoulliProb_mono_event (by norm_num) (by norm_num) himp).trans
      (hrP2_no_sound hk (le_trans (le_max_left 10 k) hℓ_ge)).left
  have h20 := (hrP2_no_sound hk (le_trans (le_max_left 10 k) hℓ_ge)).right
  exact ⟨harnikRaz_advantage_size_lb hk hN C (by rw [hP1]; linarith only [hY_le]),
         harnikRaz_advantage_size_lb hk hN C (by rw [hP1]; linarith only [hY_le, h20])⟩

/-- Exponentially weak threshold advantage `2^{-ℓ}` on the Harnik–Raz distributions forces
fan-in-`k` monotone real circuit size `S ≥ 2^ℓ` [HarnikRaz2000], [CavalarKumarRossman2022]. -/
theorem harnikRaz_weak_advantage_size_lb {k N S : ℕ}
    (hk : 2 ≤ k) (hN : hrN k (max 10 k) ≤ N)
    (C : MonotoneRealCircuit k N S) {τ : ℝ}
    (hτ : ((2 : ℝ) ^ hrEll k N)⁻¹ ≤
      hrPolyProb k (hrEll k N) (fun P => τ ≤ C.eval (padToN N (hrGraph k (hrEll k N) P))) -
      bernoulliProb ((1 : ℝ) / 4)
        (fun Y : Finset (Fin (hrCol k (hrEll k N)) × Fin (hrQ k (hrEll k N))) =>
          τ ≤ C.eval (padToN N Y))) :
    (2 : ℝ) ^ hrEll k N ≤ (S : ℝ) := by
  have h := harnikRaz_advantage_size_lb hk hN C hτ
  have h4 : (4 : ℝ) ^ hrEll k N = (2 : ℝ) ^ hrEll k N * (2 : ℝ) ^ hrEll k N := by
    rw [← mul_pow]
    norm_num
  rw [h4, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h
  exact h

/-- Direct exact size lower bound for Pudlák's `Cslib.Logic.PL.CuttingPlanes.MonRealDAG N ℝ`
[Pudlak1997] computing the fan-in-2 Harnik–Raz function `harnikRazFn 2 N` at threshold `1`. -/
theorem monRealDAG_harnikRaz_exact_size_lb {N : ℕ} (hN : hrN 2 10 ≤ N)
    (D : Cslib.Logic.PL.CuttingPlanes.MonRealDAG N ℝ)
    (hD : ∀ x : Finset (Fin N),
      (harnikRazFn 2 N x → 1 ≤ D.eval (fun i => decide (i ∈ x))) ∧
      (¬ harnikRazFn 2 N x → D.eval (fun i => decide (i ∈ x)) < 1)) :
    let ℓ := hrEll 2 N
    (1 - ((hrQ 2 ℓ : ℝ) ^ (hrD 2 ℓ))⁻¹) * (4 : ℝ) ^ ℓ ≤ (D.size : ℝ) ∧
    (1 - (2 : ℝ) ^ (-(20 : ℤ))) * (4 : ℝ) ^ ℓ ≤ (D.size : ℝ) := by
  have hcomp : ComputesBoolFn (circuitOfMonRealDAG D) (harnikRazFn 2 N) := fun x => by
    rw [eval_circuitOfMonRealDAG]
    exact hD x
  exact harnikRaz_exact_size_lb (k := 2) (by norm_num) hN (circuitOfMonRealDAG D) hcomp

end Cslib.Circuits.Monotone.RealWPluck
