/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.StaticLocalPRG
public import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Support
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.TwoLocal
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.BooleanAnalysis.Subcube
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local PRGs, `NC⁰_t-Avoid`, and Restricted Static Cell-Probe Lower Bounds

This module formalizes semantic `t`-local maps, Fourier-resilience degree bounds (Siegenthaler),
the Mossel–Shpilka–Trevisan linear distinguisher barrier for `t`-local PRGs at stretch
`O_t(n ^ ⌊t / 2⌋)`, low-weight `NC⁰_t-Avoid` existence bounds, and a restricted even-`t = 2k`
static cell-probe lower bound for `(k - 1)`-Fourier-resilient `w = 1` non-adaptive decoders. It
reuses `RangeAvoidanceData.IsKLocal` and `RangeAvoidanceInstance.dependsOn_of_isKLocal` from
`CslibFrontier.Computability.Complexity.Problems.RangeAvoidance.{Basic,TwoLocal}`,
`Cslib.CellProbe` from `CslibFrontier.Computability.CellProbe.StaticLocalPRG`, and the shared
Boolean analysis / bit-string APIs in
`CslibFrontier.Foundations.Data.BitString.{Sign,Parity,Support}` and
`CslibFrontier.Foundations.BooleanAnalysis.{Fourier,Mobius,LowDegree,LowDegreeGranularity,Subcube}`:

1. **Semantic `t`-local maps (`LocalMap`):**
   * Bridges syntactic `RangeAvoidanceData.IsKLocal t` (`Basic.lean`/`TwoLocal.lean`), semantic
     `LocalMap n m t`, `Cslib.CellProbe.IsWordLocal` at `w = 1`, and 1-bit
     `NonAdaptiveStaticScheme`.
2. **Fourier resilience (`IsFourierResilient`), local granularity, and Siegenthaler's Theorem:**
   * `IsFourierResilient f r` requires `BitString.fourierCoeff (signVal ∘ f) A = 0` for all
     `A.card ≤ r` (named distinctly from `Cslib.BitString.IsResilient` in
     `CslibFrontier.Probability.Resilience`).
   * `abs_fourierCoeff_ge_of_dependsOn` derives `|f̂(A)| ≥ 1 / 2 ^ t` for nonzero Fourier
     coefficients of `t`-local Boolean functions via
     `BitString.exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree`.
   * `subcube_sum_signVal_eq_zero_of_isFourierResilient` derives codimension-`≤ r` subcube balance
     via Plancherel (`BitString.expect_mul_eq_sum_fourierCoeff_mul`) and
     `BitString.fourierCoeff_ite_forall_mem_eq`.
   * **Siegenthaler's Theorem** (`siegenthaler_anf_degree_le`, after [Siegenthaler1984]): any
     `r`-Fourier-resilient (`r < t`) `t`-local Boolean function lies in
     `BitString.lowDegree (ZMod 2) (Fin n) (max 1 (t - r - 1))`.
3. **Unconditional Local PRG linear-distinguisher barrier at stretch `O_t(n ^ ⌊t / 2⌋)`:**
   * `localPRG_linear_distinguisher_barrier` ([MosselShpilkaTrevisan2006],
     [KortenPitassiImpagliazzo2025]): for every `t ≥ 2` and every `G : LocalMap n m t` with
     `m > monomialCount n (t / 2) + 2 ^ (2 * t + 1) * nonemptySubsetCount n ((t - 1) / 2)`,
     there exists a non-empty XOR test `J : Finset (Fin m)` with
     `linearTestBias G.toFun J ≥ 1 / 2 ^ (2 * t + 1)`.
   * Specializations: `t = 3` linear stretch (`m > 129 * n + 1`) and `t = 4` quadratic stretch
     (`m > 1 + 513 * n + n.choose 2`).
4. **`NC⁰_t-Avoid` (deterministic `FP` at `t = 2` and low-weight combinatorial avoidance):**
   * **Deterministic `FP` at `t = 2` (`exists_kLocal_two_avoid_computableInPolyTime`):** bridged
     directly from `exists_twoLocal_avoid_computableInPolyTime` for all `m > n`.
   * **Weight-1 avoidance for `(k - 1)`-Fourier-resilient `2 * k`-local maps
     (`exists_evenLocal_resilient_avoid`)** at `m > monomialCount n k` and for arbitrary `t`-local
     maps (`exists_kLocal_degree_avoid`) at `m > monomialCount n t`.
   * **Low-weight multi-branch avoidance (`exists_avoid_of_branch_nullspaces`,
     `hittingSet_linear_avoid`, `oddLocal_oneVar_restriction_avoid`):** guarantees an avoided
     string of Hamming weight at most `B` (yielding weight `≤ 2 ^ H.card` and weight `≤ 2`, which
     cannot be obtained by range-size pigeonhole when `2 ^ n` exceeds the weight-`≤ B` Hamming
     ball).
5. **Restricted even-`t = 2k` static cell-probe lower bound for `(k - 1)`-Fourier-resilient `w = 1`
   non-adaptive decoders:**
   * `static_cellProbe_resilient_quadratic_break_lb`: for even `t = 2 * k` (`k ≥ 1`), any
     **`(k - 1)`-Fourier-resilient**, `w = 1`, **non-adaptive** `2 * k`-probe `StaticScheme`
     solving a problem with full `𝔽₂`-affine span (such as `pointQueryProblem N`, which has only
     `N + 1` databases) must satisfy `N ≤ monomialCount S k ≤ (S + 1) ^ k` (via Siegenthaler 1984
     and degree-`k` `𝔽₂`-linearization).
   * **Scope note:** this bound requires the `(k - 1)`-Fourier-resilience assumption on the `w = 1`
     non-adaptive decoders (unrestricted `2 * k`-conjunctions solve `pointQueryProblem N` in
     `S = O(N ^ (1 / (2 * k)))`). Unrestricted `t ≥ 4` and general word-size `w ≥ 2` static
     cell-probe lower bounds from [KortenPitassiImpagliazzo2025] remain open/unformalized here.

## References

* [V. Guruswami, X. Lyu, X. Wang, *Range Avoidance for Low-Depth Circuits and Connections to
  Pseudorandomness*][GuruswamiLyuWang2022]
* [O. Korten, *The Hardest Explicit Construction*][Korten2021]
* [O. Korten, T. Pitassi, R. Impagliazzo, *Stronger Cell Probe Lower Bounds via Local
  PRGs*][KortenPitassiImpagliazzo2025]
* [E. Mossel, A. Shpilka, L. Trevisan, *On ε-Biased Generators in
  NC⁰*][MosselShpilkaTrevisan2006]
* [T. Siegenthaler, *Correlation-immunity of nonlinear combining functions for cryptographic
  applications*][Siegenthaler1984]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.CellProbe Cslib.Circuits Cslib.Circuits.Boolean
open Finset Turing.MultiTapeTM
open scoped BigOperators

/-! ### Part 1: Semantic `t`-local maps (`LocalMap`) -/

/-- Semantic `t`-local Boolean map `BitString n → BitString m`: each output bit `j : Fin m`
depends on an explicit dependency set `deps j : Finset (Fin n)` of cardinality at most `t`. -/
structure LocalMap (n m t : ℕ) where
  /-- Underlying Boolean map `BitString n → BitString m`. -/
  toFun : BitString n → BitString m
  /-- Explicit dependency set of each output bit. -/
  deps : Fin m → Finset (Fin n)
  /-- Cardinality bound `|deps j| ≤ t` on every output bit. -/
  card_deps_le : ∀ j : Fin m, (deps j).card ≤ t
  /-- Semantic locality: output `j` depends only on input coordinates in `deps j`. -/
  dependsOn : ∀ j : Fin m, DependsOn (fun x => toFun x j) (deps j : Set (Fin n))

namespace LocalMap

/-- View a `LocalMap n m t` as a `t`-local 1-bit cell-probe map `Mem n 1 → BitString m`. -/
@[expose] def toWordMap {n m t : ℕ} (G : LocalMap n m t) : Mem n 1 → BitString m :=
  fun mem => G.toFun (memToBool mem)

theorem isWordLocal_toWordMap {n m t : ℕ} (G : LocalMap n m t) :
    IsWordLocal G.toWordMap t := by
  rw [isWordLocal_one_iff_bitString]
  intro j
  refine ⟨G.deps j, G.card_deps_le j, ?_⟩
  simpa [toWordMap] using G.dependsOn j

/-- Convert any admitted `IsKLocal t` `RangeAvoidanceInstance` into a semantic `LocalMap`. -/
noncomputable def ofRangeAvoidanceInstance {t : ℕ} (a : RangeAvoidanceInstance)
    (ht : a.val.IsKLocal t) : LocalMap a.val.inputLen a.val.outputLen t where
  toFun x j := (evalCircuitOutputs a.val.code (List.ofFn x)).getD j.val false
  deps j := (a.dependsOn_of_isKLocal ht j).choose
  card_deps_le j := (a.dependsOn_of_isKLocal ht j).choose_spec.1
  dependsOn j := (a.dependsOn_of_isKLocal ht j).choose_spec.2

theorem rangeAvoidance_of_notMem_range_ofRangeAvoidanceInstance {t : ℕ}
    (a : RangeAvoidanceInstance) (ht : a.val.IsKLocal t) {y : BitString a.val.outputLen}
    (hy : y ∉ Set.range (ofRangeAvoidanceInstance a ht).toFun) :
    RangeAvoidance a (List.ofFn y) := by
  rw [RangeAvoidance_iff_evalCircuitOutputs]
  refine ⟨List.length_ofFn, fun x hx => hy ⟨x, ?_⟩⟩
  funext j
  dsimp only [ofRangeAvoidanceInstance]
  rw [hx, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]

/-- Convert any 1-bit `NonAdaptiveStaticScheme D (Fin m) Bool n 1 t` into a `LocalMap n m t`. -/
@[expose] def ofNonAdaptiveStaticScheme {D : Type} {n m t : ℕ}
    (P : NonAdaptiveStaticScheme D (Fin m) Bool n 1 t) : LocalMap n m t where
  toFun x := P.tableMap (boolToMem x)
  deps j := Finset.univ.image (P.cells j)
  card_deps_le j := Finset.card_image_le.trans (by simp)
  dependsOn j x₁ x₂ hagree := by
    dsimp only [NonAdaptiveStaticScheme.tableMap]
    congr 1
    funext i
    simp only [boolToMem, hagree (P.cells j i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end LocalMap

/-! ### Part 2: Fourier resilience, local granularity, and Siegenthaler's Theorem -/

/-- A Boolean function `f : BitString n → Bool` is `r`-Fourier-resilient
(`IsFourierResilient f r`) if its Walsh–Fourier coefficients `BitString.fourierCoeff` vanish on
all subsets of cardinality at most `r` (in particular, `f` is balanced and uncorrelated with all
parities of weight `1, …, r`). Named distinctly from `Cslib.BitString.IsResilient`. -/
@[expose] def IsFourierResilient {n : ℕ} (f : BitString n → Bool) (r : ℕ) : Prop :=
  ∀ A : Finset (Fin n), A.card ≤ r → BitString.fourierCoeff (fun x => signVal (f x)) A = 0

/-- Subset-Möbius monomial expansion restricted to a dependency set `S`. -/
private theorem eq_sum_subsetMobius_smul_monomial_of_dependsOn {R : Type*} [CommRing R] {n : ℕ}
    {g : BitString n → R} {S : Finset (Fin n)} (hdep : DependsOn g (S : Set (Fin n))) :
    g = ∑ U ∈ S.powerset,
      subsetMobius (fun T => g fun v => decide (v ∈ T)) U • monomial R U := by
  funext x
  rw [eq_sum_subsetMobius_of_local (I := S) (fun _ _ h => hdep h) x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial_apply]
  exact Finset.sum_congr rfl fun _ _ => by congr 1; split_ifs <;> rfl

/-- Every function on `BitString n` depending only on `S` (`S.card ≤ t`) lies in
`BitString.lowDegree R (Fin n) t`. -/
theorem mem_lowDegree_of_dependsOn {R : Type*} [CommRing R] {n t : ℕ} {g : BitString n → R}
    {S : Finset (Fin n)} (hdep : DependsOn g (S : Set (Fin n))) (hSt : S.card ≤ t) :
    g ∈ lowDegree R (Fin n) t := by
  rw [eq_sum_subsetMobius_smul_monomial_of_dependsOn hdep]
  refine Submodule.sum_mem _ fun U hU => Submodule.smul_mem _ _ (monomial_mem_lowDegree ?_)
  exact (Finset.card_le_card (Finset.mem_powerset.mp hU)).trans hSt

/-- Locality vanishing of the subset Möbius transform: if `DependsOn g S`, then
`subsetMobius (fun T => g fun i => decide (i ∈ T)) M = 0` whenever `¬ M ⊆ S`. -/
private theorem subsetMobius_eq_zero_of_not_subset {R : Type*} [CommRing R] {n : ℕ}
    {g : BitString n → R} {S M : Finset (Fin n)} (hdep : DependsOn g (S : Set (Fin n)))
    (hnot : ¬ M ⊆ S) :
    subsetMobius (fun T => g fun i => decide (i ∈ T)) M = 0 := by
  have hfun : (fun T : Finset (Fin n) => g fun i => decide (i ∈ T)) =
      fun T : Finset (Fin n) => ∑ U ∈ S.powerset,
        subsetMobius (fun T' => g fun v => decide (v ∈ T')) U *
          monomial R U (fun i => decide (i ∈ T)) := by
    funext T
    conv_lhs => rw [eq_sum_subsetMobius_smul_monomial_of_dependsOn hdep]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, subsetMobius_sum]
  refine Finset.sum_eq_zero fun U hU => ?_
  rw [subsetMobius_const_mul, subsetMobius_monomial]
  have hne : U ≠ M := fun heq => hnot (heq ▸ Finset.mem_powerset.mp hU)
  simp [hne]

/-- Granularity bound: any non-zero Fourier coefficient of a `t`-local Boolean function has
magnitude at least `1 / 2 ^ t` (derived directly from
`BitString.exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree`). -/
theorem abs_fourierCoeff_ge_of_dependsOn {n t : ℕ} {f : BitString n → Bool} {S A : Finset (Fin n)}
    (hdep : DependsOn f (S : Set (Fin n))) (hSt : S.card ≤ t)
    (hne : BitString.fourierCoeff (fun x => signVal (f x)) A ≠ 0) :
    (1 : ℝ) / (2 ^ t : ℝ) ≤ |BitString.fourierCoeff (fun x => signVal (f x)) A| := by
  have hdep_sign : DependsOn (fun x => signVal (f x)) (S : Set (Fin n)) :=
    fun _ _ h => congrArg signVal (hdep h)
  have hlow : (fun x => signVal (f x)) ∈ lowDegree ℝ (Fin n) t :=
    mem_lowDegree_of_dependsOn hdep_sign hSt
  obtain ⟨z, hz⟩ := exists_fourierCoeff_signVal_eq_intCast_div_two_pow_of_mem_lowDegree f hlow A
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div] at hz
    exact hne hz
  have hz_abs : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz_ne
  rw [hz, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (t - 1))]
  have hpow : (2 : ℝ) ^ (t - 1) ≤ (2 : ℝ) ^ t :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le t 1)
  calc (1 : ℝ) / (2 ^ t : ℝ)
      ≤ (1 : ℝ) / (2 ^ (t - 1) : ℝ) := one_div_le_one_div_of_le (by positivity) hpow
    _ ≤ |(z : ℝ)| / (2 ^ (t - 1) : ℝ) := div_le_div_of_nonneg_right hz_abs (by positivity)

/-- Subcube balance of `r`-Fourier-resilient functions: restricting any `≤ r` variables of an
`r`-Fourier-resilient function leaves a balanced function (zero sign sum), proved via Plancherel
and `BitString.fourierCoeff_ite_forall_mem_eq`. -/
theorem subcube_sum_signVal_eq_zero_of_isFourierResilient {n r : ℕ} {f : BitString n → Bool}
    (hres : IsFourierResilient f r) (U : Finset (Fin n)) (hUr : U.card ≤ r) (a : BitString n) :
    ∑ x ∈ Finset.univ.filter (fun x : BitString n => ∀ i ∈ U, x i = a i), signVal (f x) = 0 := by
  classical
  have hexp : 𝔼 x : BitString n,
      signVal (f x) * (if ∀ i ∈ U, x i = a i then (1 : ℝ) else 0) = 0 := by
    rw [expect_mul_eq_sum_fourierCoeff_mul]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [fourierCoeff_ite_forall_mem_eq]
    split_ifs with hSU
    · have hSr : S.card ≤ r := (Finset.card_le_card hSU).trans hUr
      rw [hres S hSr, zero_mul]
    · rw [mul_zero]
  rw [Fintype.expect_eq_sum_div_card] at hexp
  have hcard_pos : ((Fintype.card (BitString n) : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum0 : ∑ x : BitString n,
      signVal (f x) * (if ∀ i ∈ U, x i = a i then (1 : ℝ) else 0) = 0 :=
    (div_eq_zero_iff.mp hexp).resolve_right hcard_pos
  simpa only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] using hsum0

/-- Factoring the sign sum over the subcube `x|_{S \ M} = 0` by projecting onto `M` and `Sᶜ`. -/
private theorem sum_subcube_signVal_factor {n : ℕ} {f : BitString n → Bool}
    {S M : Finset (Fin n)} (hdep : DependsOn f (S : Set (Fin n))) (hMS : M ⊆ S) :
    ∑ x ∈ Finset.univ.filter (fun x : BitString n => ∀ i ∈ S \ M, x i = false), signVal (f x) =
      ((2 ^ (n - S.card) : ℕ) : ℝ) *
        ∑ A ∈ M.powerset, signVal (f fun i => decide (i ∈ A)) := by
  classical
  let subcube := Finset.univ.filter fun x : BitString n => ∀ i ∈ S \ M, x i = false
  let pairSet : Finset (Finset (Fin n) × ((i : (Sᶜ : Finset (Fin n))) → Bool)) :=
    M.powerset ×ˢ Finset.univ
  have hbij : ∑ x ∈ subcube, signVal (f x) =
      ∑ p ∈ pairSet, signVal (f fun i => decide (i ∈ p.1)) := by
    refine Finset.sum_bij (fun x _ => (M.filter fun i => x i = true, fun i => x i.val))
      ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ M), Finset.mem_univ _⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : M.filter (fun i => x₁ i = true) = M.filter (fun i => x₂ i = true) :=
        congrArg Prod.fst heq
      have h2 : (fun i : (Sᶜ : Finset (Fin n)) => x₁ i.val) =
          (fun i : (Sᶜ : Finset (Fin n)) => x₂ i.val) := congrArg Prod.snd heq
      funext i
      by_cases hiS : i ∈ S
      · by_cases hiM : i ∈ M
        · have hm1 : x₁ i = true ↔ x₂ i = true := by
            have hmem := congrArg (fun s => i ∈ s) h1
            simpa [Finset.mem_filter, hiM] using hmem
          cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
        · have hiU : i ∈ S \ M := Finset.mem_sdiff.mpr ⟨hiS, hiM⟩
          rw [(Finset.mem_filter.mp hx₁).2 i hiU, (Finset.mem_filter.mp hx₂).2 i hiU]
      · exact congrFun h2 ⟨i, Finset.mem_compl.mpr hiS⟩
    · intro p hp
      rcases p with ⟨A, p2⟩
      have hAM : A ⊆ M := Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
      let x : BitString n := fun i =>
        if hi : i ∈ S then decide (i ∈ A) else p2 ⟨i, Finset.mem_compl.mpr hi⟩
      refine ⟨x, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i hiU => ?_⟩
        obtain ⟨hiS, hiM⟩ := Finset.mem_sdiff.mp hiU
        have hiA : i ∉ A := fun h => hiM (hAM h)
        simp [x, hiS, hiA]
      · apply Prod.ext
        · ext i
          simp only [Finset.mem_filter, x]
          constructor
          · rintro ⟨hiM, hxi⟩
            have hiS : i ∈ S := hMS hiM
            simp only [hiS, ↓reduceDIte, decide_eq_true_eq] at hxi
            exact hxi
          · intro hiA
            have hiM : i ∈ M := hAM hiA
            have hiS : i ∈ S := hMS hiM
            exact ⟨hiM, by simp [hiS, hiA]⟩
        · funext i
          have hiS : i.val ∉ S := Finset.mem_compl.mp i.property
          simp [x, hiS]
    · intro x hx
      congr 1
      refine hdep fun i hiS => ?_
      by_cases hiM : i ∈ M
      · cases hxi : x i <;> simp [hiM, hxi]
      · have hiU : i ∈ S \ M := Finset.mem_sdiff.mpr ⟨hiS, hiM⟩
        rw [(Finset.mem_filter.mp hx).2 i hiU]
        simp [hiM]
  rw [hbij, Finset.sum_product]
  have hcard_c : (Finset.univ : Finset ((i : (Sᶜ : Finset (Fin n))) → Bool)).card =
      2 ^ (n - S.card) := by
    simp [Fintype.card_pi]
  calc ∑ A ∈ M.powerset, ∑ _p2 : (i : (Sᶜ : Finset (Fin n))) → Bool,
        signVal (f fun i => decide (i ∈ A))
      = ∑ A ∈ M.powerset, ((2 ^ (n - S.card) : ℕ) : ℝ) *
          signVal (f fun i => decide (i ∈ A)) := by
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [Finset.sum_const, hcard_c, nsmul_eq_mul]
    _ = ((2 ^ (n - S.card) : ℕ) : ℝ) *
          ∑ A ∈ M.powerset, signVal (f fun i => decide (i ∈ A)) := by
        rw [← Finset.mul_sum]

/-- **Siegenthaler's Degree-Resilience Theorem** (after [Siegenthaler1984]):
if `f : BitString n → Bool` depends on at most `t` variables (`DependsOn f S`, `S.card ≤ t`) and
is `r`-Fourier-resilient (`r < t`), then `x ↦ bitVal (ZMod 2) (f x)` has `𝔽₂`-degree at most
`max 1 (t - r - 1)` (i.e. lies in `BitString.lowDegree (ZMod 2) (Fin n) (max 1 (t - r - 1))`).
In particular:
* for even `t = 2 * k` (`k ≥ 1`) and `r = k - 1`, `deg_{𝔽₂}(f) ≤ k`;
* for odd `t = 2 * k + 1` (`k ≥ 1`) and `r = k`, `deg_{𝔽₂}(f) ≤ k`. -/
theorem siegenthaler_anf_degree_le {n t r : ℕ} {f : BitString n → Bool} {S : Finset (Fin n)}
    (hdep : DependsOn f (S : Set (Fin n))) (hSt : S.card ≤ t) (hres : IsFourierResilient f r)
    (hrt : r < t) :
    (fun x => bitVal (ZMod 2) (f x)) ∈ lowDegree (ZMod 2) (Fin n) (max 1 (t - r - 1)) := by
  classical
  rw [mem_lowDegree_iff_subsetMobius_eq_zero]
  intro M hM
  by_cases hMS : M ⊆ S
  · have hUr : (S \ M).card ≤ r := by
      rw [Finset.card_sdiff_of_subset hMS]
      have hle : t - r - 1 < M.card := lt_of_le_of_lt (le_max_right _ _) hM
      omega
    have hM2 : 2 ≤ M.card := by
      have h1 : 1 < M.card := lt_of_le_of_lt (le_max_left _ _) hM
      omega
    have hsub0 := subcube_sum_signVal_eq_zero_of_isFourierResilient hres (S \ M) hUr
      (fun _ => false)
    rw [sum_subcube_signVal_factor hdep hMS] at hsub0
    have hpos : ((2 ^ (n - S.card) : ℕ) : ℝ) ≠ 0 := by positivity
    have hsign0 : ∑ A ∈ M.powerset, signVal (f fun i => decide (i ∈ A)) = 0 :=
      (mul_eq_zero.mp hsub0).resolve_left hpos
    set ones := (M.powerset.filter fun A => f (fun i => decide (i ∈ A)) = true).card
    have hcount : (2 ^ M.card : ℝ) = 2 * (ones : ℝ) := by
      have hrewrite : ∑ A ∈ M.powerset, signVal (f fun i => decide (i ∈ A)) =
          (2 ^ M.card : ℝ) - 2 * (ones : ℝ) := by
        simp only [signVal_eq_one_sub_two_mul_bitVal, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_powerset, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        push_cast
        congr 1
        congr 1
        rw [show ones = (M.powerset.filter fun A => f (fun i => decide (i ∈ A)) = true).card
          from rfl, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        cases f (fun i => decide (i ∈ A)) <;> simp
      linarith
    have hones_even : Even ones := by
      have hnat : 2 ^ M.card = 2 * ones := by exact_mod_cast hcount
      obtain ⟨k, hk⟩ : ∃ k, M.card = k + 2 := ⟨M.card - 2, by omega⟩
      rw [hk, pow_add] at hnat
      refine ⟨2 ^ k, ?_⟩
      have h4 : (2 : ℕ) ^ 2 = 4 := by decide
      omega
    have hzmod_sign : ∀ (k : ℕ) (z : ZMod 2), (-1 : ℤ) ^ k • z = z := by
      intro k z
      rw [zsmul_eq_mul]
      have hm1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
      simp [Int.cast_pow, hm1]
    unfold subsetMobius
    have hsum_ones : (∑ A ∈ M.powerset,
        (-1 : ℤ) ^ (M.card - A.card) • bitVal (ZMod 2) (f fun i => decide (i ∈ A))) =
        (ones : ZMod 2) := by
      rw [show ones = (M.powerset.filter fun A => f (fun i => decide (i ∈ A)) = true).card
        from rfl, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [hzmod_sign]
      cases f (fun i => decide (i ∈ A)) <;> simp
    rw [hsum_ones]
    obtain ⟨m, hm⟩ := hones_even
    rw [hm, Nat.cast_add]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    exact h2 _
  · exact subsetMobius_eq_zero_of_not_subset (fun _ _ h => congrArg (bitVal (ZMod 2)) (hdep h)) hMS

/-! ### Part 3: Local PRG linear-distinguisher barrier at stretch `O_t(n ^ ⌊t / 2⌋)` -/

/-- Number of Boolean monomials of degree `≤ k` on `n` variables:
`monomialCount n k = ∑ d ∈ range (k + 1), C(n, d)`. -/
@[expose] def monomialCount (n k : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (k + 1), Nat.choose n d

/-- Number of non-empty subsets of `Fin n` of size `≤ r`:
`nonemptySubsetCount n r = ∑ d ∈ Icc 1 r, C(n, d)`. -/
@[expose] def nonemptySubsetCount (n r : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 r, Nat.choose n d

/-- Exact count of subsets of `Fin n` of cardinality `≤ k`. -/
theorem card_filter_card_le_eq_monomialCount (n k : ℕ) :
    #{M : Finset (Fin n) | #M ≤ k} = monomialCount n k := by
  classical
  have hpart : ({M : Finset (Fin n) | #M ≤ k} : Finset _) =
      (Finset.range (k + 1)).biUnion
        (fun d => Finset.powersetCard d (Finset.univ : Finset (Fin n))) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hM; exact ⟨M.card, by omega, rfl⟩
    · rintro ⟨d, hd, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · simp [monomialCount]
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro M h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Subset of `Finset (Fin n)` of cardinality in `[1, r]`. -/
private def nonemptyBoundedSets (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun T => 1 ≤ T.card ∧ T.card ≤ r

private theorem card_nonemptyBoundedSets (n r : ℕ) :
    (nonemptyBoundedSets n r).card = nonemptySubsetCount n r := by
  classical
  have hpart : nonemptyBoundedSets n r = (Finset.Icc 1 r).biUnion
      (fun d => Finset.powersetCard d (Finset.univ : Finset (Fin n))) := by
    ext T
    simp only [nonemptyBoundedSets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hT; exact ⟨T.card, hT, rfl⟩
    · rintro ⟨d, hd, rfl⟩; exact hd
  rw [hpart, Finset.card_biUnion]
  · simp [nonemptySubsetCount]
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

/-- Exact bias of the linear (XOR) distinguisher `J : Finset (Fin m)` on generator
`G : BitString n → BitString m`: `|E_x[χ_J(G(x))]|`.
Since a uniform `y : BitString m` has bias `0` for every non-empty `J`, the distinguishing
advantage of `parityOn J` against `G(U_n)` vs `U_m` is `linearTestBias G J / 2`. -/
@[expose] noncomputable def linearTestBias {n m : ℕ} (G : BitString n → BitString m)
    (J : Finset (Fin m)) : ℝ :=
  |𝔼 x : BitString n, chi ℝ J (G x)|

/-- Second moment expansion for a `±1`-signed sum of output signs. -/
private theorem expect_sq_signedSum_eq {n m : ℕ} (G : BitString n → BitString m)
    (L : Finset (Fin m)) (σ : Fin m → ℝ) (hσ_sq : ∀ j, σ j * σ j = 1) :
    𝔼 x : BitString n, (∑ j ∈ L, σ j * signVal (G x j)) ^ 2 =
      (L.card : ℝ) +
        ∑ p ∈ L.offDiag, σ p.1 * σ p.2 * 𝔼 x : BitString n, chi ℝ {p.1, p.2} (G x) := by
  classical
  have hpt : ∀ x : BitString n, (∑ j ∈ L, σ j * signVal (G x j)) ^ 2 =
      (L.card : ℝ) + ∑ p ∈ L.offDiag, σ p.1 * σ p.2 * chi ℝ {p.1, p.2} (G x) := by
    intro x
    rw [sq, Finset.sum_mul]
    have hprod : (∑ j₁ ∈ L, σ j₁ * signVal (G x j₁) * ∑ j₂ ∈ L, σ j₂ * signVal (G x j₂)) =
        ∑ p ∈ L ×ˢ L, (σ p.1 * σ p.2) * (signVal (G x p.1) * signVal (G x p.2)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hprod, (Finset.diag_union_offDiag L).symm,
      Finset.sum_union (Finset.disjoint_diag_offDiag L)]
    congr 1
    · rw [Finset.sum_diag]
      have h1 : ∀ j ∈ L, (σ j * σ j) * (signVal (G x j) * signVal (G x j)) = 1 :=
        fun j _ => by rw [hσ_sq j, signVal_mul_self, one_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [chi_eq_prod_signVal, Finset.prod_pair (Finset.mem_offDiag.mp hp).2.2]
  simp only [hpt, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  congr 1
  rw [Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_expect]

/-- **Cauchy–Schwarz / Parseval 2-Output Collision Lemma:**
if a cluster `L : Finset (Fin m)` of at least `2 ^ (2 * t + 1)` outputs all correlate with the
same input parity `T` at magnitude `|fourierCoeff (signVal ∘ G · j) T| ≥ 1 / 2 ^ t`, then there
exist two distinct outputs `j₁ ≠ j₂` in `L` whose XOR has bias at least `1 / 2 ^ (2 * t + 1)`. -/
theorem exists_pair_bias_of_correlated_cluster {n m t : ℕ} (G : BitString n → BitString m)
    (T : Finset (Fin n)) (L : Finset (Fin m))
    (hLcard : 2 ^ (2 * t + 1) ≤ L.card)
    (hcorr : ∀ j ∈ L,
      (1 : ℝ) / (2 ^ t : ℝ) ≤ |BitString.fourierCoeff (fun x => signVal (G x j)) T|) :
    ∃ j₁ ∈ L, ∃ j₂ ∈ L, j₁ ≠ j₂ ∧
      (1 : ℝ) / (2 ^ (2 * t + 1) : ℝ) ≤ linearTestBias G {j₁, j₂} := by
  classical
  let σ : Fin m → ℝ := fun j =>
    if 0 ≤ BitString.fourierCoeff (fun x => signVal (G x j)) T then 1 else -1
  have hσ_mul : ∀ j, σ j * BitString.fourierCoeff (fun x => signVal (G x j)) T =
      |BitString.fourierCoeff (fun x => signVal (G x j)) T| := by
    intro j
    dsimp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h
      rw [neg_one_mul, abs_of_neg h]
  have hσ_abs : ∀ j, |σ j| = 1 := fun j => by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_sq : ∀ j, σ j * σ j = 1 := fun j => by dsimp only [σ]; split_ifs <;> norm_num
  let Z : BitString n → ℝ := fun x => ∑ j ∈ L, σ j * signVal (G x j)
  have hZ_coeff : BitString.fourierCoeff Z T =
      ∑ j ∈ L, |BitString.fourierCoeff (fun x => signVal (G x j)) T| := by
    calc BitString.fourierCoeff Z T
        = 𝔼 x : BitString n, ∑ j ∈ L, σ j * (signVal (G x j) * chi ℝ T x) := by
          unfold BitString.fourierCoeff Z
          refine Finset.expect_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ L, σ j * BitString.fourierCoeff (fun x => signVal (G x j)) T := by
          rw [Finset.expect_sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_expect]
          rfl
      _ = ∑ j ∈ L, |BitString.fourierCoeff (fun x => signVal (G x j)) T| :=
          Finset.sum_congr rfl fun j _ => hσ_mul j
  have hparseval : (BitString.fourierCoeff Z T) ^ 2 ≤ 𝔼 x : BitString n, (Z x) ^ 2 := by
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    exact Finset.single_le_sum (f := fun S => (BitString.fourierCoeff Z S) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ T)
  have hcs_r : ((∑ j ∈ L, |BitString.fourierCoeff (fun x => signVal (G x j)) T|)) ^ 2 ≤
      (L.card : ℝ) + ∑ p ∈ L.offDiag, linearTestBias G {p.1, p.2} := by
    rw [hZ_coeff, expect_sq_signedSum_eq G L σ hσ_sq] at hparseval
    refine hparseval.trans (add_le_add le_rfl (Finset.sum_le_sum fun p _ => ?_))
    have h1 : σ p.1 * σ p.2 * (𝔼 x : BitString n, chi ℝ {p.1, p.2} (G x)) ≤
        |σ p.1 * σ p.2 * (𝔼 x : BitString n, chi ℝ {p.1, p.2} (G x))| := le_abs_self _
    rw [abs_mul, abs_mul, hσ_abs p.1, hσ_abs p.2, one_mul, one_mul] at h1
    exact h1
  have hsum_lb : (L.card : ℝ) / (2 ^ t : ℝ) ≤
      ∑ j ∈ L, |BitString.fourierCoeff (fun x => signVal (G x j)) T| := by
    calc (L.card : ℝ) / (2 ^ t : ℝ)
        = ∑ _j ∈ L, (1 : ℝ) / (2 ^ t : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ j ∈ L, |BitString.fourierCoeff (fun x => signVal (G x j)) T| :=
          Finset.sum_le_sum fun j hj => hcorr j hj
  have hsq_lb : ((L.card : ℝ) / (2 ^ t : ℝ)) ^ 2 ≤
      (L.card : ℝ) + ∑ p ∈ L.offDiag, linearTestBias G {p.1, p.2} :=
    (pow_le_pow_left₀ (by positivity) hsum_lb 2).trans hcs_r
  have hL_ge2 : (2 : ℕ) ≤ L.card :=
    (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ 2 * t + 1)).trans hLcard
  have hoff_ne : L.offDiag.Nonempty := by
    rw [← Finset.card_pos, Finset.offDiag_card]
    have : 2 * 2 ≤ L.card * L.card := Nat.mul_le_mul hL_ge2 hL_ge2
    have : L.card < L.card * L.card := by nlinarith
    omega
  by_contra hall
  push Not at hall
  have hupper : ∑ p ∈ L.offDiag, linearTestBias G {p.1, p.2} <
      (L.offDiag.card : ℝ) * ((1 : ℝ) / (2 ^ (2 * t + 1) : ℝ)) := by
    calc ∑ p ∈ L.offDiag, linearTestBias G {p.1, p.2}
        < ∑ _p ∈ L.offDiag, (1 : ℝ) / (2 ^ (2 * t + 1) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hoff_ne fun p hp =>
            hall p.1 (Finset.mem_offDiag.mp hp).1 p.2 (Finset.mem_offDiag.mp hp).2.1
              (Finset.mem_offDiag.mp hp).2.2
      _ = (L.offDiag.card : ℝ) * ((1 : ℝ) / (2 ^ (2 * t + 1) : ℝ)) := by simp
  have hoff_le : (L.offDiag.card : ℝ) ≤ (L.card : ℝ) ^ 2 := by
    rw [Finset.offDiag_card]
    have hcast : ((L.card * L.card - L.card : ℕ) : ℝ) ≤ ((L.card * L.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (L.card * L.card) L.card
    simpa [sq] using hcast
  have hL_real : (2 ^ (2 * t + 1) : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hLcard
  have hpow_rel : (2 ^ (2 * t + 1) : ℝ) = 2 * (2 ^ t : ℝ) ^ 2 := by ring
  have hcomb : ((L.card : ℝ) / (2 ^ t : ℝ)) ^ 2 <
      (L.card : ℝ) + (L.card : ℝ) ^ 2 * ((1 : ℝ) / (2 ^ (2 * t + 1) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hoff_le
      (by positivity : (0 : ℝ) ≤ 1 / (2 ^ (2 * t + 1) : ℝ))
    linarith
  rw [div_pow, hpow_rel] at hcomb
  rw [hpow_rel] at hL_real
  have hmul_c : (L.card : ℝ) ^ 2 * 2 <
      (L.card : ℝ) * (2 * (2 ^ t : ℝ) ^ 2) + (L.card : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_right hcomb (by positivity : (0 : ℝ) < 2 * (2 ^ t : ℝ) ^ 2)
    field_simp at this
    linarith
  nlinarith

/-- Helper: relate `bitVal (ZMod 2) (parityOn A x)` to the `ZMod 2` sum of `bitVal (ZMod 2) (x i)`.
-/
private theorem bitVal_parityOn_zmod2 {n : ℕ} (A : Finset (Fin n)) (x : BitString n) :
    bitVal (ZMod 2) (parityOn A x) = ∑ i ∈ A, bitVal (ZMod 2) (x i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [parityOn_insert ha, Finset.sum_insert ha, ← ih]
    cases x a <;> cases parityOn s x <;> decide

/-- **`𝔽₂`-Linear Dependency Lemma for Low-Degree Maps:**
if `H : Finset (Fin m)` has cardinality `> monomialCount n k` and every output `j ∈ H` lies in
`BitString.lowDegree (ZMod 2) (Fin n) k`, then there exists a non-empty subset `J ⊆ H` such that
`parityOn J (G x) = false` identically for all `x : BitString n`. -/
theorem exists_parity_zero_of_lowDegree {n m k : ℕ} (G : BitString n → BitString m)
    (H : Finset (Fin m)) (hH : monomialCount n k < H.card)
    (hdeg : ∀ j ∈ H, (fun x => bitVal (ZMod 2) (G x j)) ∈ lowDegree (ZMod 2) (Fin n) k) :
    ∃ J : Finset (Fin m), J ⊆ H ∧ J.Nonempty ∧
      ∀ x : BitString n, parityOn J (G x) = false := by
  classical
  let T : (H → ZMod 2) →ₗ[ZMod 2] lowDegree (ZMod 2) (Fin n) k :=
    { toFun := fun lam =>
        ∑ j : H, lam j • (⟨fun x => bitVal (ZMod 2) (G x j.val), hdeg j.val j.property⟩ :
          lowDegree (ZMod 2) (Fin n) k)
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hlt_rank : Module.finrank (ZMod 2) (lowDegree (ZMod 2) (Fin n) k) <
      Module.finrank (ZMod 2) (H → ZMod 2) := by
    rw [finrank_lowDegree, card_filter_card_le_eq_monomialCount, Module.finrank_pi,
      Fintype.card_coe]
    exact hH
  have hnot_inj : ¬ Function.Injective T := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hlt_rank
  obtain ⟨lam, hlam_ker, hlam_ne⟩ : ∃ lam : H → ZMod 2, T lam = 0 ∧ lam ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    exact hne (hall v hv)
  let J : Finset (Fin m) := H.filter fun j => ∃ hj : j ∈ H, lam ⟨j, hj⟩ = 1
  have hJsub : J ⊆ H := Finset.filter_subset _ H
  have hJne : J.Nonempty := by
    obtain ⟨⟨j, hj⟩, hjne⟩ : ∃ idx : H, lam idx ≠ 0 := by
      by_contra h0; push Not at h0; exact hlam_ne (funext h0)
    have hj1 : lam ⟨j, hj⟩ = 1 := by
      match h : lam ⟨j, hj⟩ with
      | 0 => exact absurd h hjne
      | 1 => rfl
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hj, hj1⟩⟩
  refine ⟨J, hJsub, hJne, fun x => ?_⟩
  have hz : bitVal (ZMod 2) (parityOn J (G x)) = 0 := by
    rw [bitVal_parityOn_zmod2]
    have hsum_J : ∑ j ∈ J, bitVal (ZMod 2) (G x j) =
        ∑ j : H, lam j * bitVal (ZMod 2) (G x j.val) := by
      have h1 : ∑ j ∈ J, bitVal (ZMod 2) (G x j) =
          ∑ j ∈ H, if ∃ hj : j ∈ H, lam ⟨j, hj⟩ = 1 then bitVal (ZMod 2) (G x j) else 0 :=
        Finset.sum_filter _ _
      rw [h1, ← Finset.sum_attach H
        (fun j => if ∃ hj : j ∈ H, lam ⟨j, hj⟩ = 1 then bitVal (ZMod 2) (G x j) else 0)]
      change ∑ j : H,
          (if ∃ hj : j.val ∈ H, lam ⟨j.val, hj⟩ = 1 then bitVal (ZMod 2) (G x j.val) else 0) =
        ∑ j : H, lam j * bitVal (ZMod 2) (G x j.val)
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases j with ⟨j, hj⟩
      match hval : lam ⟨j, hj⟩ with
      | 0 =>
        rw [ite_eq_right (fun ⟨_, h⟩ => zero_ne_one (hval.symm.trans h)), zero_mul]
      | 1 =>
        rw [ite_eq_left ⟨hj, hval⟩, one_mul]
    rw [hsum_J]
    have hval := congrArg (fun v : lowDegree (ZMod 2) (Fin n) k => v.val x) hlam_ker
    simpa [T, Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using hval
  cases hp : parityOn J (G x)
  · rfl
  · rw [hp] at hz
    exact absurd hz (by decide)

/-- Weight-1 avoided string from a constant-zero parity relation `∀ x, parityOn J (G x) = false`.
-/
theorem exists_weightOne_avoid_of_parity_zero {n m : ℕ} {G : BitString n → BitString m}
    {J : Finset (Fin m)} (hJne : J.Nonempty)
    (hzero : ∀ x : BitString n, parityOn J (G x) = false) :
    ∃ y : BitString m, y ∉ Set.range G ∧ BitString.weight y = 1 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hJne
  let y : BitString m := fun j => decide (j = j₀)
  refine ⟨y, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have h1 := hzero x
    rw [hx] at h1
    have hy : parityOn J y = true := by
      unfold parityOn y
      have hf : (J.filter fun j => decide (j = j₀) = true) = {j₀} := by
        ext j
        simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hj₀, h⟩⟩
      rw [hf, Finset.card_singleton]
      decide
    rw [hy] at h1
    exact Bool.noConfusion h1
  · unfold BitString.weight
    have hf : (Finset.univ.filter fun j => y j = true) = {j₀} := by
      ext j
      simp [y]
    rw [hf, Finset.card_singleton]

/-- **Unconditional Local PRG Linear Distinguisher Barrier** ([MosselShpilkaTrevisan2006],
[KortenPitassiImpagliazzo2025]):
for every locality `t ≥ 2` and every `t`-local map `G : LocalMap n m t`, whenever
`m > monomialCount n (t / 2) + 2 ^ (2 * t + 1) * nonemptySubsetCount n ((t - 1) / 2)`
(`= O_t(n ^ ⌊t / 2⌋)`), there exists a non-empty linear (XOR) distinguisher `J : Finset (Fin m)`
with `linearTestBias G.toFun J ≥ 1 / 2 ^ (2 * t + 1)`. -/
theorem localPRG_linear_distinguisher_barrier {n m t : ℕ} (ht : 2 ≤ t) (G : LocalMap n m t)
    (hm : monomialCount n (t / 2) + 2 ^ (2 * t + 1) * nonemptySubsetCount n ((t - 1) / 2) < m) :
    ∃ J : Finset (Fin m), J.Nonempty ∧
      (1 : ℝ) / (2 ^ (2 * t + 1) : ℝ) ≤ linearTestBias G.toFun J := by
  classical
  set r := (t - 1) / 2
  set k := t / 2
  -- Case 1: some output `j` is unbalanced (`fourierCoeff (signVal ∘ G · j) ∅ ≠ 0`).
  by_cases hunbal : ∃ j : Fin m, BitString.fourierCoeff (fun x => signVal (G.toFun x j)) ∅ ≠ 0
  · obtain ⟨j, hj⟩ := hunbal
    refine ⟨{j}, Finset.singleton_nonempty j, ?_⟩
    have h1 := abs_fourierCoeff_ge_of_dependsOn (G.dependsOn j) (G.card_deps_le j) hj
    have heq : linearTestBias G.toFun {j} =
        |BitString.fourierCoeff (fun x => signVal (G.toFun x j)) ∅| := by
      unfold linearTestBias
      rw [fourierCoeff_empty]
      congr 1
      refine Finset.expect_congr rfl fun x _ => chi_singleton j (G.toFun x)
    rw [heq]
    have hpow : (2 ^ t : ℝ) ≤ (2 ^ (2 * t + 1) : ℝ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (one_div_le_one_div_of_le (by positivity) hpow).trans h1
  · push Not at hunbal
    -- Partition `Fin m` into `r`-Fourier-resilient outputs `H` and non-`r`-Fourier-resilient `L`.
    let H := (Finset.univ : Finset (Fin m)).filter fun j =>
      IsFourierResilient (fun x => G.toFun x j) r
    let L := (Finset.univ : Finset (Fin m)).filter fun j =>
      ¬ IsFourierResilient (fun x => G.toFun x j) r
    have hHL : H.card + L.card = m := by
      simpa [H, L] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m)))
        (p := fun j => IsFourierResilient (fun x => G.toFun x j) r)
    -- Case 2: `H.card > monomialCount n k`. By Siegenthaler, every `j ∈ H` has `𝔽₂`-degree `≤ k`.
    by_cases hH : monomialCount n k < H.card
    · have hdeg : ∀ j ∈ H,
          (fun x => bitVal (ZMod 2) (G.toFun x j)) ∈ lowDegree (ZMod 2) (Fin n) k := by
        intro j hj
        have hres_j : IsFourierResilient (fun x => G.toFun x j) r := (Finset.mem_filter.mp hj).2
        have hmax : max 1 (t - r - 1) = k := by omega
        have h := siegenthaler_anf_degree_le (G.dependsOn j) (G.card_deps_le j) hres_j (by omega)
        rwa [hmax] at h
      obtain ⟨J, -, hJne, hzero⟩ := exists_parity_zero_of_lowDegree G.toFun H hH hdeg
      refine ⟨J, hJne, ?_⟩
      have hbias1 : linearTestBias G.toFun J = 1 := by
        unfold linearTestBias
        have hpt : ∀ x : BitString n, chi ℝ J (G.toFun x) = 1 := fun x => by
          rw [chi_eq_signVal_parityOn, hzero x, signVal_false]
        simp only [hpt, Finset.expect_const Finset.univ_nonempty, abs_one]
      rw [hbias1]
      have hge1 : (1 : ℝ) ≤ (2 ^ (2 * t + 1) : ℝ) := one_le_pow₀ (by norm_num)
      exact (div_le_one (by positivity)).mpr hge1
    · -- Case 3: `L.card > 2 ^ (2 * t + 1) * nonemptySubsetCount n r`.
      have hLgt : 2 ^ (2 * t + 1) * nonemptySubsetCount n r < L.card := by omega
      have hmap : ∀ j ∈ L, ∃ T ∈ nonemptyBoundedSets n r,
          BitString.fourierCoeff (fun x => signVal (G.toFun x j)) T ≠ 0 := by
        intro j hj
        have hnotres : ¬ IsFourierResilient (fun x => G.toFun x j) r := (Finset.mem_filter.mp hj).2
        unfold IsFourierResilient at hnotres
        push Not at hnotres
        obtain ⟨T, hTr, hTne⟩ := hnotres
        have hTpos : 1 ≤ T.card := by
          by_contra h0
          have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
          exact hTne (hTe ▸ hunbal j)
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTpos, hTr⟩, hTne⟩
      let pickT : Fin m → Finset (Fin n) := fun j =>
        if h : j ∈ L then (hmap j h).choose else ∅
      have hsum_fib : L.card =
          ∑ T ∈ nonemptyBoundedSets n r, (L.filter fun j => pickT j = T).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := pickT) (t := nonemptyBoundedSets n r)]
        intro j hj
        have hj' : j ∈ L := hj
        have : pickT j = (hmap j hj').choose := by simp only [pickT, hj', ↓reduceDIte]
        rw [this]
        exact (hmap j hj').choose_spec.1
      have hex_heavy : ∃ T ∈ nonemptyBoundedSets n r,
          2 ^ (2 * t + 1) ≤ (L.filter fun j => pickT j = T).card := by
        by_contra hall_small
        push Not at hall_small
        have hle : ∑ T ∈ nonemptyBoundedSets n r, (L.filter fun j => pickT j = T).card ≤
            (nonemptyBoundedSets n r).card * 2 ^ (2 * t + 1) := by
          calc ∑ T ∈ nonemptyBoundedSets n r, (L.filter fun j => pickT j = T).card
              ≤ ∑ _T ∈ nonemptyBoundedSets n r, 2 ^ (2 * t + 1) :=
                Finset.sum_le_sum fun T hT => le_of_lt (hall_small T hT)
            _ = (nonemptyBoundedSets n r).card * 2 ^ (2 * t + 1) := by simp
        rw [card_nonemptyBoundedSets, ← hsum_fib] at hle
        linarith
      obtain ⟨T, -, hTcard⟩ := hex_heavy
      let L_T := L.filter fun j => pickT j = T
      have hcorr : ∀ j ∈ L_T,
          (1 : ℝ) / (2 ^ t : ℝ) ≤ |BitString.fourierCoeff (fun x => signVal (G.toFun x j)) T| := by
        intro j hj
        obtain ⟨hjL, hpick⟩ := Finset.mem_filter.mp hj
        have hne_j : BitString.fourierCoeff (fun x => signVal (G.toFun x j)) T ≠ 0 := by
          have : pickT j = (hmap j hjL).choose := by simp only [pickT, hjL, ↓reduceDIte]
          rw [← hpick, this]
          exact (hmap j hjL).choose_spec.2
        exact abs_fourierCoeff_ge_of_dependsOn (G.dependsOn j) (G.card_deps_le j) hne_j
      obtain ⟨j₁, _, j₂, _, hne, hbias⟩ :=
        exists_pair_bias_of_correlated_cluster G.toFun T L_T hTcard hcorr
      exact ⟨{j₁, j₂}, Finset.insert_nonempty _ _, hbias⟩

private theorem localPRG_barrier_of_le {n m t : ℕ} {b : ℝ} (ht : 2 ≤ t) (G : LocalMap n m t)
    (hm : monomialCount n (t / 2) + 2 ^ (2 * t + 1) * nonemptySubsetCount n ((t - 1) / 2) < m)
    (hb : b = (2 : ℝ) ^ (2 * t + 1)) :
    ∃ J : Finset (Fin m), J.Nonempty ∧ (1 : ℝ) / b ≤ linearTestBias G.toFun J := by
  rw [hb]
  exact localPRG_linear_distinguisher_barrier ht G hm

/-- Concrete specialization of `localPRG_linear_distinguisher_barrier` at `t = 3`:
linear stretch `m > 129 * n + 1` breaks every `3`-local PRG with bias `≥ 1 / 128`. -/
theorem localPRG_barrier_t3 {n m : ℕ} (G : LocalMap n m 3) (hm : 129 * n + 1 < m) :
    ∃ J : Finset (Fin m), J.Nonempty ∧ (1 : ℝ) / 128 ≤ linearTestBias G.toFun J :=
  localPRG_barrier_of_le (by decide) G (by
    change monomialCount n 1 + 128 * nonemptySubsetCount n 1 < m
    simp only [monomialCount, nonemptySubsetCount, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.choose_zero_right, Nat.choose_one_right, Finset.Icc_self,
      Finset.sum_singleton]
    omega) (by norm_num)

/-- Concrete specialization of `localPRG_linear_distinguisher_barrier` at `t = 4`:
quadratic stretch `m > 1 + 513 * n + C(n, 2)` breaks every `4`-local PRG with bias `≥ 1 / 512`. -/
theorem localPRG_barrier_t4 {n m : ℕ} (G : LocalMap n m 4)
    (hm : 1 + 513 * n + Nat.choose n 2 < m) :
    ∃ J : Finset (Fin m), J.Nonempty ∧ (1 : ℝ) / 512 ≤ linearTestBias G.toFun J :=
  localPRG_barrier_of_le (by decide) G (by
    change monomialCount n 2 + 512 * nonemptySubsetCount n 1 < m
    simp only [monomialCount, nonemptySubsetCount, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, Nat.choose_zero_right, Nat.choose_one_right, Finset.Icc_self,
      Finset.sum_singleton]
    omega) (by norm_num)

/-! ### Part 4: `NC⁰_t-Avoid` — Deterministic `FP` and Low-Weight Combinatorial Avoidance -/

/-- **Deterministic `FP` `NC⁰₂-Avoid` via `IsKLocal 2`** [GuruswamiLyuWang2022]:
direct bridge from `RangeAvoidanceData.IsKLocal 2` to `exists_twoLocal_avoid_computableInPolyTime`
(no oracle, exact stretch `m > n`). -/
theorem exists_kLocal_two_avoid_computableInPolyTime :
    ∃ f : RangeAvoidanceInstance → List Bool,
      ComputableInPolyTime f encRangeAvoidance encBits ∧
      ∀ a : RangeAvoidanceInstance, a.val.IsKLocal 2 → RangeAvoidance a (f a) := by
  obtain ⟨f, hf, hsol⟩ := exists_twoLocal_avoid_computableInPolyTime
  exact ⟨f, hf, fun a h2 => hsol a (a.val.isKLocal_two_iff_isTwoLocal.mp h2)⟩

private theorem lowDegree_of_evenLocal_resilient {n m k : ℕ} (hk : 1 ≤ k)
    (G : LocalMap n m (2 * k))
    (hres : ∀ j : Fin m, IsFourierResilient (fun x => G.toFun x j) (k - 1)) :
    ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (fun x => bitVal (ZMod 2) (G.toFun x j)) ∈ lowDegree (ZMod 2) (Fin n) k := by
  intro j _
  have hmax : max 1 (2 * k - (k - 1) - 1) = k := by omega
  have h := siegenthaler_anf_degree_le (G.dependsOn j) (G.card_deps_le j) (hres j) (by omega)
  rwa [hmax] at h

private theorem lowDegree_of_localMap {n m t : ℕ} (G : LocalMap n m t) :
    ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (fun x => bitVal (ZMod 2) (G.toFun x j)) ∈ lowDegree (ZMod 2) (Fin n) t :=
  fun j _ => mem_lowDegree_of_dependsOn
    (fun _ _ h => congrArg (bitVal (ZMod 2)) (G.dependsOn j h)) (G.card_deps_le j)

/-- **Quadratic-Stretch Weight-1 Avoidance for `(k - 1)`-Fourier-Resilient `2 * k`-Local Maps:**
every `(k - 1)`-Fourier-resilient `(2 * k)`-local map (`k ≥ 1`) with stretch `m > monomialCount n k`
(`= O_k(n ^ (t / 2))`) admits an avoided vector `y ∉ Set.range G.toFun` of Hamming weight `1`. -/
theorem exists_evenLocal_resilient_avoid {n m k : ℕ} (hk : 1 ≤ k) (G : LocalMap n m (2 * k))
    (hres : ∀ j : Fin m, IsFourierResilient (fun x => G.toFun x j) (k - 1))
    (hm : monomialCount n k < m) :
    ∃ y : BitString m, y ∉ Set.range G.toFun ∧ BitString.weight y = 1 := by
  obtain ⟨J, -, hJne, hzero⟩ := exists_parity_zero_of_lowDegree G.toFun Finset.univ
    (by simpa using hm) (lowDegree_of_evenLocal_resilient hk G hres)
  exact exists_weightOne_avoid_of_parity_zero hJne hzero

/-- **General `t`-Local Weight-1 Avoidance at Degree-`t` Stretch:**
every `t`-local map `G : LocalMap n m t` with `m > monomialCount n t` admits an avoided vector
`y ∉ Set.range G.toFun` of Hamming weight `1`. -/
theorem exists_kLocal_degree_avoid {n m t : ℕ} (G : LocalMap n m t)
    (hm : monomialCount n t < m) :
    ∃ y : BitString m, y ∉ Set.range G.toFun ∧ BitString.weight y = 1 := by
  obtain ⟨J, -, hJne, hzero⟩ := exists_parity_zero_of_lowDegree G.toFun Finset.univ
    (by simpa using hm) (lowDegree_of_localMap G)
  exact exists_weightOne_avoid_of_parity_zero hJne hzero

private theorem linearIndependent_snoc_of_notMem_span {m k : ℕ}
    {L : Fin k → (Fin m → ZMod 2)} (hLind : LinearIndependent (ZMod 2) L)
    {v : Fin m → ZMod 2} (hvW : v ∉ Submodule.span (ZMod 2) (Set.range L)) :
    LinearIndependent (ZMod 2) (Fin.snoc L v) := by
  classical
  let L' : Fin (k + 1) → (Fin m → ZMod 2) := Fin.snoc L v
  have hcast_zero : ∀ (t : Finset (Fin (k + 1))) (g : Fin (k + 1) → ZMod 2),
      Fin.last k ∉ t → ∑ j ∈ t, g j • L' j = 0 → ∀ i ∈ t, g i = 0 := by
    intro t g hnot hsum i hi
    have hi_ne : i ≠ Fin.last k := fun h => hnot (h ▸ hi)
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi_ne
    let s' : Finset (Fin k) := Finset.univ.filter fun j => j.castSucc ∈ t
    have hsum' : ∑ j ∈ s', g j.castSucc • L j = 0 := by
      rw [← hsum]
      refine Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h
        exact Fin.castSucc_injective k h
      · intro j hj
        have hj_ne : j ≠ Fin.last k := fun h => hnot (h ▸ hj)
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj_ne
        exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
      · intro j _
        dsimp only [L']
        rw [Fin.snoc_castSucc]
    exact (linearIndependent_iff'.mp hLind) s' (fun j => g j.castSucc) hsum' i'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_cases hlast : Fin.last k ∈ s
  · have hsplit := Finset.add_sum_erase s (fun j => g j • L' j) hlast
    have hv_zero : g (Fin.last k) = 0 := by
      by_contra hne
      have h1 : g (Fin.last k) = 1 := by
        match hval : g (Fin.last k) with
        | 0 => exact absurd hval hne
        | 1 => rfl
      have hv_eq : v = - ∑ j ∈ s.erase (Fin.last k), g j • L' j := by
        have hlv : L' (Fin.last k) = v := by simp [L']
        rw [h1, one_smul, hlv] at hsplit
        exact eq_neg_of_add_eq_zero_left (hsplit.trans hsum)
      apply hvW
      rw [hv_eq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hj).1
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hsn : L' j'.castSucc = L j' := by simp [L']
      exact ⟨j', hsn.symm⟩
    have hsum_er : ∑ j ∈ s.erase (Fin.last k), g j • L' j = 0 := by
      rw [hv_zero, zero_smul, zero_add] at hsplit
      exact hsplit.trans hsum
    by_cases hi_last : i = Fin.last k
    · exact hi_last ▸ hv_zero
    · exact hcast_zero (s.erase (Fin.last k)) g (Finset.notMem_erase _ _) hsum_er i
        (Finset.mem_erase.mpr ⟨hi_last, hi⟩)
  · exact hcast_zero s g hlast hsum i hi

private theorem surjective_rowMap_of_linearIndependent {m B : ℕ}
    {L : Fin B → (Fin m → ZMod 2)} (hLind : LinearIndependent (ZMod 2) L) :
    Function.Surjective (fun (y : Fin m → ZMod 2) (b : Fin B) => ∑ j : Fin m, L b j * y j) := by
  classical
  let Phi : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin B → ZMod 2) :=
    { toFun := fun y b => ∑ j : Fin m, L b j * y j
      map_add' := fun y₁ y₂ => by
        funext b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        funext b
        simp [mul_left_comm, Finset.mul_sum] }
  change Function.Surjective Phi
  by_contra hnot
  have hne_top : LinearMap.range Phi ≠ ⊤ := fun htop =>
    hnot fun z => LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)
  have hlt : Module.finrank (ZMod 2) (LinearMap.range Phi) <
      Module.finrank (ZMod 2) (Fin B → ZMod 2) :=
    Submodule.finrank_lt hne_top
  let Psi : (Fin B → ZMod 2) →ₗ[ZMod 2] (LinearMap.range Phi →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun g =>
        { toFun := fun z => ∑ b : Fin B, g b * z.val b
          map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c z => by simp [mul_left_comm, Finset.mul_sum] }
      map_add' := fun g₁ g₂ => by
        ext z
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        ext z
        simp [mul_assoc, Finset.mul_sum] }
  have hrank_dual : Module.finrank (ZMod 2) (LinearMap.range Phi →ₗ[ZMod 2] ZMod 2) =
      Module.finrank (ZMod 2) (LinearMap.range Phi) :=
    Subspace.dual_finrank_eq
  have hnot_inj : ¬ Function.Injective Psi := fun hinj =>
    not_lt_of_ge ((LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hrank_dual) hlt
  obtain ⟨g, hg_ker, hg_ne⟩ : ∃ g : Fin B → ZMod 2, Psi g = 0 ∧ g ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    exact hne (hall v hv)
  have hcomb0 : ∑ b : Fin B, g b • L b = 0 := by
    funext j
    let ej : Fin m → ZMod 2 := fun k => if k = j then 1 else 0
    have h0 := congrArg (fun f => f ⟨Phi ej, LinearMap.mem_range_self Phi ej⟩) hg_ker
    dsimp only [Psi, Phi, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
    have hPhi_ej : ∀ b : Fin B, (∑ k : Fin m, L b k * ej k) = L b j := fun b => by simp [ej]
    simp only [hPhi_ej] at h0
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
  apply hg_ne
  funext b
  exact (linearIndependent_iff'.mp hLind) Finset.univ g hcomb0 b (Finset.mem_univ b)

private theorem exists_minSupport_sol_le {m B : ℕ} (L : Fin B → (Fin m → ZMod 2))
    (target : Fin B → ZMod 2)
    (hex : ∃ yZ : Fin m → ZMod 2, ∀ b : Fin B, ∑ j : Fin m, L b j * yZ j = target b) :
    ∃ yZ : Fin m → ZMod 2,
      (∀ b : Fin B, ∑ j : Fin m, L b j * yZ j = target b) ∧
      (Finset.univ.filter fun j => yZ j ≠ 0).card ≤ B := by
  classical
  have hex_k : ∃ k : ℕ, ∃ yZ : Fin m → ZMod 2,
      (∀ b : Fin B, ∑ j : Fin m, L b j * yZ j = target b) ∧
      (Finset.univ.filter fun j => yZ j ≠ 0).card = k := by
    obtain ⟨yZ₀, hyZ₀⟩ := hex
    exact ⟨_, yZ₀, hyZ₀, rfl⟩
  let kMin := Nat.find hex_k
  obtain ⟨yZ, hyZ, hyZ_card⟩ := Nat.find_spec hex_k
  refine ⟨yZ, hyZ, ?_⟩
  rw [hyZ_card]
  by_contra hgt
  push Not at hgt
  let P : Finset (Fin m) := Finset.univ.filter fun j => yZ j ≠ 0
  let R : (P → ZMod 2) →ₗ[ZMod 2] (Fin B → ZMod 2) :=
    { toFun := fun c b => ∑ j : P, L b j.val * c j
      map_add' := fun c₁ c₂ => by
        funext b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        funext b
        simp [mul_left_comm, Finset.mul_sum] }
  have hlt_R : Module.finrank (ZMod 2) (Fin B → ZMod 2) <
      Module.finrank (ZMod 2) (P → ZMod 2) := by
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe, hyZ_card]
    exact hgt
  have hnot_inj_R : ¬ Function.Injective R := fun hinj =>
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj) hlt_R
  obtain ⟨c, hc_ker, hc_ne⟩ : ∃ c : P → ZMod 2, R c = 0 ∧ c ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot_inj_R
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    exact hne (hall v hv)
  let cExt : Fin m → ZMod 2 := fun j => if hj : j ∈ P then c ⟨j, hj⟩ else 0
  have hPhi_cExt : ∀ b : Fin B, ∑ j : Fin m, L b j * cExt j = 0 := fun b => by
    have h1 : ∑ j : Fin m, L b j * cExt j = ∑ j ∈ P, L b j * cExt j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ P) fun j _ hjP => ?_
      simp [cExt, hjP]
    rw [h1, ← Finset.sum_attach P (fun j => L b j * cExt j)]
    have h2 : ∑ j ∈ P.attach, L b j.val * cExt j.val = R c b := by
      rw [← Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun j _ => by simp [cExt, j.property]
    rw [h2, hc_ker]
    rfl
  let yZ' : Fin m → ZMod 2 := yZ + cExt
  have hyZ'_sol : ∀ b : Fin B, ∑ j : Fin m, L b j * yZ' j = target b := fun b => by
    simp only [yZ', Pi.add_apply, mul_add, Finset.sum_add_distrib, hyZ b, hPhi_cExt b, add_zero]
  obtain ⟨j₀, hj₀ne⟩ : ∃ j₀ : P, c j₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hc_ne (funext h0)
  have hsub_er : (Finset.univ.filter fun j => yZ' j ≠ 0) ⊆ P.erase j₀.val := by
    intro j hj
    have hj_ne0 : yZ' j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hjP : j ∈ P := by
      by_contra hnotP
      have hy0 : yZ j = 0 := by simpa [P] using hnotP
      have hc0 : cExt j = 0 := by simp [cExt, hnotP]
      exact hj_ne0 (by simp [yZ', hy0, hc0])
    refine Finset.mem_erase.mpr ⟨fun heq => ?_, hjP⟩
    have hy1 : yZ j = 1 := by
      have hne0 : yZ j ≠ 0 := (Finset.mem_filter.mp hjP).2
      match hval : yZ j with
      | 0 => exact absurd hval hne0
      | 1 => rfl
    have hc1 : cExt j = 1 := by
      have hc_eq : cExt j = c j₀ := by
        simp only [cExt, hjP, ↓reduceDIte]
        congr 1
        exact Subtype.ext heq
      rw [hc_eq]
      match hval : c j₀ with
      | 0 => exact absurd hval hj₀ne
      | 1 => rfl
    have hsum0 : yZ' j = 0 := by
      change yZ j + cExt j = 0
      rw [hy1, hc1]
      decide
    exact hj_ne0 hsum0
  have hcard_lt : (Finset.univ.filter fun j => yZ' j ≠ 0).card < kMin := by
    calc (Finset.univ.filter fun j => yZ' j ≠ 0).card
        ≤ (P.erase j₀.val).card := Finset.card_le_card hsub_er
      _ < P.card := Finset.card_erase_lt_of_mem j₀.property
      _ = kMin := hyZ_card
  exact Nat.find_min hex_k hcard_lt ⟨yZ', hyZ'_sol, rfl⟩

/-- **Multi-Branch Simultaneous Low-Weight Linear-Subspace Avoidance (`𝔽₂`):**
if the input domain `BitString n` is covered by `B` branches `branch : Fin B → Set (BitString n)`
and on each branch `b` the `𝔽₂` linear-dependence subspace
`V b = {λ : Fin m → ZMod 2 | ∀ x ∈ branch b, ∑ j, λ j * (G x j) = 0}` has dimension at least `B`
(in particular, whenever each branch's coordinate functions span a subspace of dimension `≤ D`
with `D + B ≤ m`), then there exists a single vector `y : BitString m` of **Hamming weight at most
`B`** (`BitString.weight y ≤ B`) simultaneously avoiding every branch, hence `y ∉ Set.range G`. -/
theorem exists_avoid_of_branch_nullspaces {n m B : ℕ} (G : BitString n → BitString m)
    (branch : Fin B → Set (BitString n))
    (hcover : ∀ x : BitString n, ∃ b : Fin B, x ∈ branch b)
    (V : Fin B → Submodule (ZMod 2) (Fin m → ZMod 2))
    (hV_sound : ∀ (b : Fin B) (lam : Fin m → ZMod 2), lam ∈ V b →
      ∀ x ∈ branch b, ∑ j : Fin m, lam j * bitVal (ZMod 2) (G x j) = 0)
    (hV_rank : ∀ b : Fin B, B ≤ Module.finrank (ZMod 2) (V b)) :
    ∃ y : BitString m, y ∉ Set.range G ∧ BitString.weight y ≤ B := by
  classical
  have hpick : ∀ k (hk : k ≤ B), ∃ L : Fin k → (Fin m → ZMod 2),
      (∀ i : Fin k, L i ∈ V ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) ∧
      LinearIndependent (ZMod 2) L := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
    | succ k ih =>
      obtain ⟨L, hLV, hLind⟩ := ih (by omega)
      let W : Submodule (ZMod 2) (Fin m → ZMod 2) := Submodule.span (ZMod 2) (Set.range L)
      have hW_rank : Module.finrank (ZMod 2) W ≤ k := by
        have h1 := finrank_span_le_card (R := ZMod 2) (Set.range L)
        have h2 : (Set.range L).toFinset.card ≤ k := by
          have hsub : (Set.range L).toFinset ⊆ Finset.univ.image L := by
            intro v hv
            rw [Set.mem_toFinset, Set.mem_range] at hv
            obtain ⟨i, rfl⟩ := hv
            exact Finset.mem_image_of_mem L (Finset.mem_univ i)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        exact h1.trans h2
      let b : Fin B := ⟨k, hk⟩
      have hex : ∃ v ∈ V b, v ∉ W := by
        by_contra hsub
        push Not at hsub
        have hr := Submodule.finrank_mono (show V b ≤ W from fun v hv => hsub v hv)
        have hrb := hV_rank b
        omega
      obtain ⟨v, hvVb, hvW⟩ := hex
      refine ⟨Fin.snoc L v, fun i => Fin.lastCases ?_ (fun j => ?_) i,
        linearIndependent_snoc_of_notMem_span hLind hvW⟩
      · simpa [b] using hvVb
      · simpa using hLV j
  obtain ⟨L, hLV, hLind⟩ := hpick B le_rfl
  obtain ⟨yZ₀, hyZ₀⟩ := surjective_rowMap_of_linearIndependent hLind (fun _ => 1)
  obtain ⟨yZ, hyZ, hyZ_card⟩ :=
    exists_minSupport_sol_le L (fun _ => 1) ⟨yZ₀, fun b => congrFun hyZ₀ b⟩
  let y : BitString m := fun j => decide (yZ j = 1)
  have hy_cast : ∀ j : Fin m, bitVal (ZMod 2) (y j) = yZ j := fun j => by
    match h : yZ j with
    | 0 =>
      have hy0 : y j = false := decide_eq_false (by rw [h]; exact zero_ne_one)
      rw [hy0]
      rfl
    | 1 =>
      have hy1 : y j = true := decide_eq_true h
      rw [hy1]
      rfl
  have hy_wt : BitString.weight y ≤ B := by
    unfold BitString.weight
    have hsupp : (Finset.univ.filter fun j => y j = true) =
        Finset.univ.filter fun j => yZ j ≠ 0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, decide_eq_true_eq]
      match hval : yZ j with
      | 0 => simp
      | 1 => simp
    rw [hsupp]
    exact hyZ_card
  refine ⟨y, ?_, hy_wt⟩
  rintro ⟨x, hx⟩
  obtain ⟨b, hxb⟩ := hcover x
  have h0 := hV_sound b (L b) (hLV b) x hxb
  have h1 := hyZ b
  rw [hx] at h0
  simp only [hy_cast] at h0
  rw [h0] at h1
  exact absurd h1 (by decide)

private theorem card_filter_subset_compl_card_le {n d : ℕ} (H : Finset (Fin n)) :
    (Finset.univ.filter fun M : Finset (Fin n) => M ⊆ Hᶜ ∧ M.card ≤ d).card =
      monomialCount (n - H.card) d := by
  classical
  let activeSets : Finset (Finset (Fin n)) := Finset.univ.filter fun M => M ⊆ Hᶜ ∧ M.card ≤ d
  let e : (Hᶜ : Finset (Fin n)) ≃ Fin (n - H.card) :=
    (Hᶜ : Finset (Fin n)).equivFin.trans
      (finCongr (by rw [Finset.card_compl, Fintype.card_fin]))
  let imgOf : ∀ M ∈ activeSets, Finset (Fin (n - H.card)) :=
    fun M hM => (M.attach).image fun i => e ⟨i.val, (Finset.mem_filter.mp hM).2.1 i.property⟩
  have hsub_of_img_eq {M₁ M₂ : Finset (Fin n)} (hM₁ : M₁ ∈ activeSets) (hM₂ : M₂ ∈ activeSets)
      (heq : imgOf M₁ hM₁ = imgOf M₂ hM₂) : M₁ ⊆ M₂ := by
    intro x hx₁
    have hxC : x ∈ (Hᶜ : Finset (Fin n)) := (Finset.mem_filter.mp hM₁).2.1 hx₁
    have hmem : e ⟨x, hxC⟩ ∈ imgOf M₂ hM₂ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨⟨x, hx₁⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨⟨y, hy₂⟩, -, hyEq⟩ := Finset.mem_image.mp hmem
    have hxy : y = x := congrArg Subtype.val (e.injective hyEq)
    exact hxy ▸ hy₂
  have hbij : activeSets.card = #{S : Finset (Fin (n - H.card)) | #S ≤ d} := by
    refine Finset.card_bij imgOf ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_filter] at hM ⊢
      exact ⟨Finset.mem_univ _, Finset.card_image_le.trans (by simpa using hM.2.2)⟩
    · intro M₁ hM₁ M₂ hM₂ heq
      exact Finset.Subset.antisymm (hsub_of_img_eq hM₁ hM₂ heq) (hsub_of_img_eq hM₂ hM₁ heq.symm)
    · intro S hS
      rw [Finset.mem_filter] at hS
      let M : Finset (Fin n) := S.image fun k => (e.symm k).val
      have hMsub : M ⊆ Hᶜ := fun x hx => by
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
        exact (e.symm k).property
      have hMcard : M.card ≤ d := Finset.card_image_le.trans hS.2
      refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMsub, hMcard⟩, ?_⟩
      ext k
      simp only [imgOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨x, hxM, rfl⟩
        obtain ⟨k', hk'S, rfl⟩ := Finset.mem_image.mp hxM
        simpa using hk'S
      · intro hkS
        exact ⟨(e.symm k).val, Finset.mem_image_of_mem _ hkS, by simp⟩
  rw [hbij, card_filter_card_le_eq_monomialCount]

/-- Helper: build the `𝔽₂` linear-dependence submodule on a branch where every output coordinate
restricts to an `𝔽₂`-polynomial of degree `≤ d` on the `n - |H|` unfixed variables. -/
private theorem finrank_branch_nullspace_ge {n m d : ℕ} (G : BitString n → BitString m)
    (H : Finset (Fin n)) (a : Fin n → Bool)
    (hdeg : ∀ j : Fin m,
      (fun x : BitString n => bitVal (ZMod 2) (G (fun i => if i ∈ H then a i else x i) j)) ∈
        lowDegree (ZMod 2) (Fin n) d) :
    let br : Set (BitString n) := {x | ∀ i ∈ H, x i = a i}
    let V : Submodule (ZMod 2) (Fin m → ZMod 2) :=
      { carrier := {lam | ∀ x ∈ br, ∑ j : Fin m, lam j * bitVal (ZMod 2) (G x j) = 0}
        add_mem' := fun hu hv x hx => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu x hx, hv x hx, add_zero]
        zero_mem' := fun _ _ => by simp
        smul_mem' := fun c _ hu x hx => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu x hx, mul_zero] }
    m - monomialCount (n - H.card) d ≤ Module.finrank (ZMod 2) V := by
  classical
  intro br V
  let activeSets : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun M => M ⊆ Hᶜ ∧ M.card ≤ d
  have hcard_active : activeSets.card = monomialCount (n - H.card) d :=
    card_filter_subset_compl_card_le H
  let gRest : Fin m → BitString n → ZMod 2 :=
    fun j x => bitVal (ZMod 2) (G (fun i => if i ∈ H then a i else x i) j)
  have hgDep : ∀ j : Fin m, DependsOn (gRest j) ((Hᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro j x₁ x₂ hagree
    dsimp only [gRest]
    congr 2
    funext i
    by_cases hi : i ∈ H
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      exact hagree i (Finset.mem_compl.mpr hi)
  let T : (Fin m → ZMod 2) →ₗ[ZMod 2] (activeSets → ZMod 2) :=
    { toFun := fun lam M =>
        ∑ j : Fin m, lam j * subsetMobius (fun U => gRest j fun i => decide (i ∈ U)) M.val
      map_add' := fun u v => by
        funext M
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        funext M
        simp [mul_assoc, Finset.mul_sum] }
  have hker_le : LinearMap.ker T ≤ V := by
    intro lam hlam x hx
    have hGx : ∀ j : Fin m, bitVal (ZMod 2) (G x j) = gRest j x := fun j => by
      dsimp only [gRest]
      congr 2
      funext i
      by_cases hi : i ∈ H
      · simp [hi, hx i hi]
      · simp [hi]
    have hanf : ∀ j : Fin m, bitVal (ZMod 2) (G x j) =
        ∑ M ∈ activeSets,
          subsetMobius (fun U => gRest j fun i => decide (i ∈ U)) M * monomial (ZMod 2) M x := by
      intro j
      rw [hGx j]
      have hexp := congrFun (eq_sum_subsetMobius_smul_monomial (gRest j)) x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hexp
      rw [hexp]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun M _ hMnot => ?_
      simp only [activeSets, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hMnot
      by_cases hsub : M ⊆ Hᶜ
      · rw [subsetMobius_eq_zero_of_mem_lowDegree (hdeg j) (hMnot hsub), zero_mul]
      · rw [subsetMobius_eq_zero_of_not_subset (hgDep j) hsub, zero_mul]
    simp only [hanf, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun M hM => ?_
    have hcoeff : ∑ j : Fin m, lam j *
          (subsetMobius (fun U => gRest j fun i => decide (i ∈ U)) M * monomial (ZMod 2) M x) =
        (T lam ⟨M, hM⟩) * monomial (ZMod 2) M x := by
      dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcoeff, LinearMap.mem_ker.mp hlam]
    simp
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by simp
  have hcod : Module.finrank (ZMod 2) (LinearMap.range T) ≤ monomialCount (n - H.card) d := by
    calc Module.finrank (ZMod 2) (LinearMap.range T)
        ≤ Module.finrank (ZMod 2) (activeSets → ZMod 2) := Submodule.finrank_le _
      _ = monomialCount (n - H.card) d := by simp [hcard_active]
  have hmono : Module.finrank (ZMod 2) (LinearMap.ker T) ≤ Module.finrank (ZMod 2) V :=
    Submodule.finrank_mono hker_le
  omega

/-- **Hitting-Set Low-Weight Branch Avoidance Theorem:**
if `H : Finset (Fin n)` of size `h = H.card` satisfies that for every assignment `a : Fin n → Bool`,
each output bit of `G` restricted by `x|_H = a` lies in `BitString.lowDegree (ZMod 2) (Fin n) d`,
and `monomialCount (n - h) d + 2 ^ h ≤ m`, then there exists an avoided vector
`y : BitString m` (`y ∉ Set.range G`) of **Hamming weight at most `2 ^ h`** (genuinely beating
range-size pigeonhole whenever `2 ^ n` exceeds the weight-`≤ 2 ^ h` Hamming ball). -/
theorem hittingSet_linear_avoid {n m d : ℕ} (G : BitString n → BitString m)
    (H : Finset (Fin n))
    (hdeg : ∀ (a : Fin n → Bool) (j : Fin m),
      (fun x : BitString n => bitVal (ZMod 2) (G (fun i => if i ∈ H then a i else x i) j)) ∈
        lowDegree (ZMod 2) (Fin n) d)
    (hm : monomialCount (n - H.card) d + 2 ^ H.card ≤ m) :
    ∃ y : BitString m, y ∉ Set.range G ∧ BitString.weight y ≤ 2 ^ H.card := by
  classical
  let eB : (H → Bool) ≃ Fin (2 ^ H.card) :=
    (Fintype.equivFin (H → Bool)).trans (finCongr (by simp))
  let assignOf (b : Fin (2 ^ H.card)) : Fin n → Bool :=
    fun i => if hi : i ∈ H then (eB.symm b) ⟨i, hi⟩ else false
  let branch (b : Fin (2 ^ H.card)) : Set (BitString n) :=
    {x | ∀ i ∈ H, x i = assignOf b i}
  have hcover : ∀ x : BitString n, ∃ b : Fin (2 ^ H.card), x ∈ branch b := by
    intro x
    refine ⟨eB (fun i : H => x i.val), fun i hi => ?_⟩
    simp [assignOf, hi]
  let V (b : Fin (2 ^ H.card)) : Submodule (ZMod 2) (Fin m → ZMod 2) :=
    { carrier := {lam | ∀ x ∈ branch b, ∑ j : Fin m, lam j * bitVal (ZMod 2) (G x j) = 0}
      add_mem' := fun hu hv x hx => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu x hx, hv x hx, add_zero]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c _ hu x hx => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu x hx, mul_zero] }
  refine exists_avoid_of_branch_nullspaces G branch hcover V (fun b lam hlam x hx => hlam x hx)
    fun b => ?_
  have hge := finrank_branch_nullspace_ge G H (assignOf b) (hdeg (assignOf b))
  change m - monomialCount (n - H.card) d ≤ Module.finrank (ZMod 2) (V b) at hge
  omega

/-- **Odd-Locality Single-Variable Restriction Weight-`≤ 2` Avoidance (`t = 2k + 1 → 2k`):**
if a `(2 * k + 1)`-local map `G` has a variable `i₀` touching all outputs such that both
`x i₀ = false` and `x i₀ = true` restrictions are `(k - 1)`-Fourier-resilient `2 * k`-local
functions (`k ≥ 1`), then `monomialCount (n - 1) k + 2 ≤ m` guarantees an avoided vector
`y ∉ Set.range G.toFun` of **Hamming weight at most `2`** (beating range-size pigeonhole
whenever `2 ^ n > 1 + m + C(m, 2)`). -/
theorem oddLocal_oneVar_restriction_avoid {n m k : ℕ} (hk : 1 ≤ k)
    (G : LocalMap n m (2 * k + 1)) (i₀ : Fin n)
    (hhit : ∀ j : Fin m, i₀ ∈ G.deps j)
    (hres : ∀ (b : Bool) (j : Fin m),
      IsFourierResilient (fun x : BitString n => G.toFun (Function.update x i₀ b) j) (k - 1))
    (hm : monomialCount (n - 1) k + 2 ≤ m) :
    ∃ y : BitString m, y ∉ Set.range G.toFun ∧ BitString.weight y ≤ 2 := by
  classical
  have hcard1 : ({i₀} : Finset (Fin n)).card = 1 := Finset.card_singleton i₀
  have h := hittingSet_linear_avoid G.toFun {i₀} (d := k) (fun a j => ?_)
    (by simpa [hcard1] using hm)
  · simpa [hcard1] using h
  have hfun_eq :
      (fun x : BitString n =>
        G.toFun (fun i => if i ∈ ({i₀} : Finset (Fin n)) then a i else x i) j) =
      (fun x : BitString n => G.toFun (Function.update x i₀ (a i₀)) j) := by
    funext x
    congr 1
    funext i
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi]
  have hfun_eq' :
      (fun x : BitString n =>
        bitVal (ZMod 2) (G.toFun (fun i => if i ∈ ({i₀} : Finset (Fin n)) then a i else x i) j)) =
      (fun x : BitString n => bitVal (ZMod 2) (G.toFun (Function.update x i₀ (a i₀)) j)) := by
    funext x; rw [congrFun hfun_eq x]
  rw [hfun_eq']
  have hdep_rest : DependsOn (fun x : BitString n => G.toFun (Function.update x i₀ (a i₀)) j)
      (((G.deps j).erase i₀ : Finset (Fin n)) : Set (Fin n)) := by
    intro x₁ x₂ hagree
    refine G.dependsOn j fun i hi => ?_
    by_cases h0 : i = i₀
    · subst h0; simp
    · simp only [Function.update_of_ne h0]
      exact hagree i (Finset.mem_erase.mpr ⟨h0, hi⟩)
  have hcard_er : ((G.deps j).erase i₀).card ≤ 2 * k := by
    have h1 := Finset.card_erase_add_one (hhit j)
    have h2 := G.card_deps_le j
    omega
  have hmax : max 1 (2 * k - (k - 1) - 1) = k := by omega
  have hdeg := siegenthaler_anf_degree_le hdep_rest hcard_er (hres (a i₀) j) (by omega)
  rwa [hmax] at hdeg

/-! ### Part 5: Restricted Static Cell-Probe Lower Bounds (`w = 1`, Non-Adaptive) -/

/-- The explicit point-query static problem on `N` queries with only `N + 1` databases:
database `0` answers `false` to every query, while database `j + 1` answers `true` only on query
`j` (the `j`-th standard basis vector `e_j`). -/
@[expose] def pointQueryProblem (N : ℕ) : Fin (N + 1) → BitString N :=
  fun d q => decide (d.val = q.val + 1)

/-- Full `𝔽₂`-affine span: no non-empty parity `J : Finset (Fin N)` is constant across all
answer tables of `f : D → BitString N`. -/
@[expose] def HasFullAffineSpan {D : Type} {N : ℕ} (f : D → BitString N) : Prop :=
  ∀ J : Finset (Fin N), J.Nonempty → ∃ d₁ d₂ : D, parityOn J (f d₁) ≠ parityOn J (f d₂)

/-- `pointQueryProblem N` has full `𝔽₂`-affine span (with only `N + 1` databases). -/
theorem pointQueryProblem_hasFullAffineSpan (N : ℕ) :
    HasFullAffineSpan (pointQueryProblem N) := by
  intro J ⟨q₀, hq₀⟩
  refine ⟨⟨0, Nat.succ_pos N⟩, ⟨q₀.val + 1, Nat.succ_lt_succ q₀.isLt⟩, ?_⟩
  have h0 : parityOn J (pointQueryProblem N ⟨0, Nat.succ_pos N⟩) = false := by
    unfold parityOn pointQueryProblem
    have hf : (J.filter fun q => decide (0 = q.val + 1) = true) = ∅ := by
      ext q; simp
    rw [hf, Finset.card_empty]
    decide
  have h1 : parityOn J (pointQueryProblem N ⟨q₀.val + 1, Nat.succ_lt_succ q₀.isLt⟩) = true := by
    unfold parityOn pointQueryProblem
    have hf : (J.filter fun q => decide (q₀.val + 1 = q.val + 1) = true) = {q₀} := by
      ext q
      simp only [Finset.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact Fin.ext (by omega)
      · rintro rfl; exact ⟨hq₀, rfl⟩
    rw [hf, Finset.card_singleton]
    decide
  rw [h0, h1]
  decide

private theorem le_monomialCount_of_lowDegree_solves {D : Type} {N S t d : ℕ}
    {f : D → BitString N} (hf : HasFullAffineSpan f)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 t) (hsol : P.Solves f)
    (hdeg : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      (fun x => bitVal (ZMod 2) ((LocalMap.ofNonAdaptiveStaticScheme P).toFun x j)) ∈
        lowDegree (ZMod 2) (Fin S) d) :
    N ≤ monomialCount S d := by
  by_contra hgt
  push Not at hgt
  let G := LocalMap.ofNonAdaptiveStaticScheme P
  obtain ⟨J, -, hJne, hzero⟩ := exists_parity_zero_of_lowDegree G.toFun Finset.univ
    (by simpa using hgt) hdeg
  obtain ⟨d₁, d₂, hne⟩ := hf J hJne
  have hpar (d₀ : D) : parityOn J (f d₀) = false := by
    have heq : f d₀ = G.toFun (memToBool (P.encode d₀)) := by
      funext q
      dsimp only [G, LocalMap.ofNonAdaptiveStaticScheme, NonAdaptiveStaticScheme.tableMap]
      rw [boolToMem_memToBool]
      exact (hsol d₀ q).symm
    rw [heq]
    exact hzero _
  exact hne ((hpar d₁).trans (hpar d₂).symm)

/-- **Naive degree-`t` linearization baseline for `w = 1` non-adaptive static cell-probe schemes
(`S = Ω_t(N ^ (1 / t))`):**
any non-adaptive `t`-probe `1`-bit `StaticScheme` solving a problem with full `𝔽₂`-affine span
satisfies `N ≤ monomialCount S t`. -/
theorem static_cellProbe_degree_linearization_lb {D : Type} {N S t : ℕ}
    {f : D → BitString N} (hf : HasFullAffineSpan f)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 t) (hsol : P.Solves f) :
    N ≤ monomialCount S t :=
  le_monomialCount_of_lowDegree_solves hf P hsol
    (lowDegree_of_localMap (LocalMap.ofNonAdaptiveStaticScheme P))

/-- **Restricted Even-`t = 2k` Static Cell-Probe Lower Bound for `(k - 1)`-Fourier-Resilient
`w = 1` Non-Adaptive Decoders (via Siegenthaler 1984 + Degree-`k` Linearization):**
for any `k ≥ 1`, any static problem `f : D → BitString N` with full `𝔽₂`-affine span (such as
`pointQueryProblem N`, which has only `N + 1` databases), and any **non-adaptive `(2 * k)`-probe
`1`-bit** scheme `P` solving `f` whose query functions are **`(k - 1)`-Fourier-resilient**,
**`N ≤ monomialCount S k ≤ (S + 1) ^ k`** (i.e. `S + 1 ≥ N ^ (2 / t)`), quadratically beating
both the pigeonhole baseline (`N + 1 ≤ 2 ^ S`) and naive degree-`2k` linearization
(`N ≤ monomialCount S (2 * k)`).

**Scope note:** the `(k - 1)`-Fourier-resilience restriction on the `w = 1` non-adaptive decoders
is essential for `pointQueryProblem N` (unrestricted `2 * k`-conjunctions solve
`pointQueryProblem N` in `S = O(N ^ (1 / (2 * k)))`). Unrestricted `t ≥ 4` and general-`w`
static cell-probe bounds from [KortenPitassiImpagliazzo2025] are not formalized here. -/
theorem static_cellProbe_resilient_quadratic_break_lb {D : Type} {N S k : ℕ} (hk : 1 ≤ k)
    {f : D → BitString N} (hf : HasFullAffineSpan f)
    (P : NonAdaptiveStaticScheme D (Fin N) Bool S 1 (2 * k)) (hsol : P.Solves f)
    (hres : ∀ q : Fin N,
      IsFourierResilient (fun x : BitString S => P.tableMap (boolToMem x) q) (k - 1)) :
    N ≤ monomialCount S k ∧ N ≤ (S + 1) ^ k :=
  have hle : N ≤ monomialCount S k :=
    le_monomialCount_of_lowDegree_solves hf P hsol
      (lowDegree_of_evenLocal_resilient hk (LocalMap.ofNonAdaptiveStaticScheme P) hres)
  ⟨hle, hle.trans (Cslib.sum_range_choose_le_add_one_pow S k)⟩

end Cslib.Complexity
