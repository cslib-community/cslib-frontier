/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PermutationOracle
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev

/-!
# In-Place Permutation Subset-Preimage Verification (`QMA` Upper Bound and `QCMA` Lower Bound)

This module formalizes the **in-place permutation subset-preimage verification** problem
following [Fefferman and Kimmel][FeffermanKimmel2018].

For input length `n ≥ 6`, let `k = n / 2` and `d = n - k`, let
`halfZero n = {x : Fin n → Bool | x 0 = false}` be the first half of `{0,1}^n`, and let
`targetPrefix n = {y : Fin n → Bool | ∀ i < k, y i = false}` be the prefix target subset of size
`2 ^ d`. Given an in-place permutation `σ : Equiv.Perm (Fin n → Bool)`, its preimage
`preimageSet σ = {x | σ x ∈ targetPrefix n}` has cardinality `2 ^ d`:

* **YES permutations** (`IsYesPreimagePerm σ`): `preimageSet σ ⊆ halfZero n`.
* **NO permutations** (`IsNoPreimagePerm σ`): `4 * (preimageSet σ ∩ halfZero n).card ≤ 2 ^ d`.

## Forward-only `QMA` upper bound

A single copy of the verifier makes **1 uncontrolled forward query**
to `P_σ`: flipping a fair coin `c`, it either checks `w 0 = false` (`c = false`) or applies `P_σ`,
applies `H^{⊗ d}` to the last `d` witness qubits, and checks `w = 0^n` (`c = true`). Its exact
acceptance probability on any `ψ : Qubits n` is
`(1 / 2) ∑_{x ∈ halfZero n} |ψ_x|² + (1 / 2) |⟨preimageState σ, ψ⟩|²`:

* On any YES permutation, supplying `preimageState σ` achieves exact completeness `1`.
* On any NO permutation, Cauchy–Schwarz and an exact square completion give soundness
  `≤ (3 / 4) ‖ψ‖²` on every state `ψ`.

Running 4 independent disjoint copies in parallel and taking the AND of their outputs yields a
polynomial-time uniform **forward-only** 4-query verifier `subsetPreimageVerifier` with exact
completeness `1` and soundness `≤ (3 / 4) ^ 4 = 81 / 256 < 1 / 3` against arbitrary (possibly
entangled) `4n`-qubit quantum witnesses (`subsetPreimageVerifier_completeness`,
`subsetPreimageVerifier_soundness`). Thus `permPreimageLanguage D ∈ ForwardQMAWithDistPermOracle
D encBits` for every preimage-structured `DistPermOracle D`.

## Exponential forward-only `QCMA` query–witness lower bound

For any `m`-bit classical witness and `T`-query forward-only (`inv = false` at arity `n`)
unitary-oracle circuit distinguishing all bucketed YES distributional in-place permutation oracles
from all NO distributional in-place permutation oracles by margin `≥ 1 / 3`:

1. **Greedy block-fixing lemma**: pigeonholing a witness `y*` onto a `2^{-m}`-dense family of
   bucketed YES specifications and greedily fixing coordinates whose conditional density at least
   doubles fixes at most `|J| ≤ m ≤ 2 ^ d / 4` buckets while ensuring every remaining bucket
   `v ∈ U` satisfies `Pr_{h ∈ F}[h v = a] < 2 / L` (`L = 2 ^ (k - 1)`).
2. **Forward-only quadratic potential**: for each off-arity oracle realization, pivot tuple `c`,
   and base permutation `π`, the potential
   `Φ_t = ‖|F|⁻¹ ∑_{h ∈ F} |ψ_t^{σ_h}⟩ + L^{-M} ∑_b |ψ_t^{τ_b}⟩‖²` starts at `4`, satisfies
   `1 / 36 ≤ E[4 - Φ_T]` via the exact Hilbert-space variance identity and Cauchy–Schwarz, is
   preserved by every gate and off-arity query, and drops by at most `18 / √L` per forward
   (uncontrolled or controlled) arity-`n` query.

Consequently either `2 ^ (n - n / 2) < 4 * m` or `√(2 ^ (n / 2 - 1)) ≤ 648 * T`
(`inPlacePerm_qcma_query_witness_lb`).

## Main definitions

* `Cslib.Quantum.halfZero`, `Cslib.Quantum.targetPrefix`, `Cslib.Quantum.preimageSet`,
  `Cslib.Quantum.preimageState`: subset-preimage objects and uniform preimage witness state.
* `Cslib.Quantum.IsYesPreimagePerm`, `Cslib.Quantum.IsNoPreimagePerm`,
  `Cslib.Quantum.IsYesDistPermAt`, `Cslib.Quantum.IsNoDistPermAt`,
  `Cslib.Quantum.IsPreimageDistOracle`, `Cslib.Quantum.permPreimageLanguage`: YES/NO predicates
  and unary subset-preimage language.
* `Cslib.Quantum.subsetPreimageVerifier`: 4-query polynomial-time uniform forward-only `QMA`
  verifier family.
* `Cslib.Quantum.bucketEquiv`, `Cslib.Quantum.specPermFinset`: bucketed distributional
  permutation families for the `QCMA` lower bound.

## Main results

* `Cslib.Quantum.subsetPreimageVerifier_isForwardOnly`,
  `Cslib.Quantum.subsetPreimageVerifier_queryCount`: forward-only 4-query structure.
* `Cslib.Quantum.subsetPreimageVerifier_completeness`,
  `Cslib.Quantum.subsetPreimageVerifier_soundness`: exact completeness `1` and soundness
  `≤ 81 / 256` against arbitrary entangled `4n`-qubit witnesses.
* `Cslib.Complexity.permPreimageLanguage_mem_ForwardQMAWithDistPermOracle`: membership in
  `ForwardQMAWithDistPermOracle D encBits`.
* `Cslib.Quantum.exists_yesSpec_or_noSpec_defeats_forward_qcma`,
  `Cslib.Quantum.inPlacePerm_qcma_query_witness_lb`: exponential forward-only `QCMA`
  query–witness lower bound [Fefferman and Kimmel][FeffermanKimmel2018].

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Part 1: Subset-preimage sets, states, and YES/NO predicates -/

/-- The first half of `{0,1}^n`: strings whose bit `0` is `false`. -/
@[expose] def halfZero (n : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun x => ∀ h : 0 < n, x ⟨0, h⟩ = false

/-- The prefix target subset `{y : Fin n → Bool | ∀ i < n / 2, y i = false}` of size
`2 ^ (n - n / 2)`. -/
@[expose] def targetPrefix (n : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun y => ∀ i : Fin n, i.val < n / 2 → y i = false

/-- Equivalence between `targetPrefix n` and `Fin (n - n / 2) → Bool`. -/
private def targetPrefixEquiv (n : ℕ) :
    {y : Fin n → Bool // y ∈ targetPrefix n} ≃ (Fin (n - n / 2) → Bool) where
  toFun y j := y.val ⟨n / 2 + j.val, by omega⟩
  invFun v :=
    ⟨fun i => if h : i.val < n / 2 then false else v ⟨i.val - n / 2, by omega⟩, by
      simp only [targetPrefix, mem_filter, mem_univ, true_and]
      intro i hi
      simp only [hi, ↓reduceDIte]⟩
  left_inv y := by
    apply Subtype.ext
    funext i
    have hy := (mem_filter.mp y.property).2
    by_cases hi : i.val < n / 2
    · simp only [hi, ↓reduceDIte, hy i hi]
    · simp only [hi, ↓reduceDIte]
      exact congrArg y.val (Fin.ext (by dsimp only; omega))
  right_inv v := by
    funext j
    simp only [show ¬(n / 2 + j.val < n / 2) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

@[simp] theorem card_targetPrefix (n : ℕ) : (targetPrefix n).card = 2 ^ (n - n / 2) := by
  rw [← Fintype.card_coe, Fintype.card_congr (targetPrefixEquiv n), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- The preimage `σ⁻¹(targetPrefix n)` of a permutation `σ : Equiv.Perm (Fin n → Bool)`. -/
@[expose] def preimageSet {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) : Finset (Fin n → Bool) :=
  (targetPrefix n).map σ.symm.toEmbedding

@[simp] theorem mem_preimageSet {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) (x : Fin n → Bool) :
    x ∈ preimageSet σ ↔ σ x ∈ targetPrefix n := by
  simp only [preimageSet, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [Equiv.apply_symm_apply] using hy
  · intro h
    exact ⟨σ x, h, σ.symm_apply_apply x⟩

@[simp] theorem card_preimageSet {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    (preimageSet σ).card = 2 ^ (n - n / 2) := by
  rw [preimageSet, card_map, card_targetPrefix]

/-- Uniform superposition `|S⟩ = |S|^{-1/2} ∑_{x ∈ S} |x⟩` over a subset `S ⊆ {0,1}^n`. -/
@[expose] noncomputable def subsetState {n : ℕ} (S : Finset (Fin n → Bool)) : Qubits n :=
  WithLp.toLp 2 fun x => if x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) else 0

@[simp] theorem subsetState_apply {n : ℕ} (S : Finset (Fin n → Bool)) (x : Fin n → Bool) :
    (subsetState S).ofLp x = if x ∈ S then (((Real.sqrt (S.card : ℝ))⁻¹ : ℝ) : ℂ) else 0 :=
  rfl

theorem norm_subsetState {n : ℕ} {S : Finset (Fin n → Bool)} (hS : S.Nonempty) :
    ‖subsetState S‖ = 1 := by
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hsq : ‖subsetState S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (x : Fin n → Bool) :
        ‖(subsetState S).ofLp x‖ ^ 2 = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      simp only [subsetState_apply]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hpos.le]
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (subsetState S)]

/-- The uniform preimage witness state `|S_pre(σ)⟩ = 2^{-(n - n/2)/2} ∑_{σ(x) ∈ T} |x⟩`. -/
@[expose] noncomputable def preimageState {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) : Qubits n :=
  subsetState (preimageSet σ)

theorem norm_preimageState {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) : ‖preimageState σ‖ = 1 :=
  norm_subsetState (Finset.card_pos.mp (by rw [card_preimageSet]; positivity))

/-- `P_σ` maps `|S_pre(σ)⟩` exactly to `|targetPrefix n⟩`. -/
theorem eval_ofPerm_preimageState {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) :
    unitaryEquiv (Gate.ofPerm σ) (preimageState σ) = subsetState (targetPrefix n) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (σ.symm y)]
  · simp only [Gate.ofPerm_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul,
      preimageState, subsetState_apply, mem_preimageSet, card_preimageSet, card_targetPrefix]
  · intro x _ hx
    have hne : y ≠ σ x := fun h => hx ((Equiv.symm_apply_eq σ).mpr h).symm
    simp only [Gate.ofPerm_apply, hne, ↓reduceIte, zero_mul]
  · intro hm; exact absurd (mem_univ _) hm

/-- **YES permutation**: every preimage of `targetPrefix n` lies in `halfZero n`. -/
@[expose] def IsYesPreimagePerm {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) : Prop :=
  preimageSet σ ⊆ halfZero n

/-- **NO permutation**: at most `1 / 4` of the preimage of `targetPrefix n` lies in `halfZero n`. -/
@[expose] def IsNoPreimagePerm {n : ℕ} (σ : Equiv.Perm (Fin n → Bool)) : Prop :=
  4 * (preimageSet σ ∩ halfZero n).card ≤ (targetPrefix n).card

theorem not_isYes_and_isNo {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)}
    (hy : IsYesPreimagePerm σ) (hn : IsNoPreimagePerm σ) : False := by
  have hinter : preimageSet σ ∩ halfZero n = preimageSet σ := Finset.inter_eq_left.mpr hy
  unfold IsNoPreimagePerm at hn
  rw [hinter, card_preimageSet, card_targetPrefix] at hn
  have hpos : 0 < 2 ^ (n - n / 2) := Nat.two_pow_pos _
  omega

/-- Bit-0 flip permutation `x ↦ update x 0 (!x 0)` (identity for `n = 0`). -/
@[expose] def bitFlip0 (n : ℕ) : Equiv.Perm (Fin n → Bool) :=
  if h : 0 < n then
    Function.Involutive.toPerm (fun x => Function.update x ⟨0, h⟩ (!x ⟨0, h⟩)) (fun x => by
      funext i
      by_cases hi : i = ⟨0, h⟩
      · subst hi; simp
      · simp [Function.update_of_ne hi])
  else Equiv.refl _

theorem isYesPreimagePerm_refl {n : ℕ} (hn : 2 ≤ n) :
    IsYesPreimagePerm (Equiv.refl (Fin n → Bool)) := by
  intro x hx
  rw [mem_preimageSet, Equiv.refl_apply, targetPrefix, mem_filter] at hx
  rw [halfZero, mem_filter]
  exact ⟨mem_univ x, fun h0 => hx.2 ⟨0, h0⟩ (by dsimp only; omega)⟩

theorem isNoPreimagePerm_bitFlip0 {n : ℕ} (hn : 2 ≤ n) : IsNoPreimagePerm (bitFlip0 n) := by
  have h0 : 0 < n := by omega
  have hemp : preimageSet (bitFlip0 n) ∩ halfZero n = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_inter, mem_preimageSet, targetPrefix, mem_filter, halfZero, mem_filter] at hx
    have hbit : x ⟨0, h0⟩ = false := hx.2.2 h0
    have hflip : bitFlip0 n x ⟨0, h0⟩ = true := by
      simp only [bitFlip0, h0, ↓reduceDIte]
      change Function.update x ⟨0, h0⟩ (!x ⟨0, h0⟩) ⟨0, h0⟩ = true
      rw [Function.update_self, hbit]
      rfl
    have hfalse : bitFlip0 n x ⟨0, h0⟩ = false := hx.1.2 ⟨0, h0⟩ (by dsimp only; omega)
    rw [hflip] at hfalse
    cases hfalse
  rw [IsNoPreimagePerm, hemp, card_empty, mul_zero]
  exact Nat.zero_le _

/-- Distributional YES oracle at arity `n`: every permutation in `D.perms n` shares a single
preimage subset `S ⊆ halfZero n` of size `2 ^ (n - n / 2)`. -/
@[expose] def IsYesDistPermAt (D : DistPermOracle) (n : ℕ) : Prop :=
  ∃ S : Finset (Fin n → Bool),
    S ⊆ halfZero n ∧ S.card = 2 ^ (n - n / 2) ∧ ∀ σ ∈ D.perms n, preimageSet σ = S

/-- Distributional NO oracle at arity `n`: every permutation in `D.perms n` is a NO permutation. -/
@[expose] def IsNoDistPermAt (D : DistPermOracle) (n : ℕ) : Prop :=
  ∀ σ ∈ D.perms n, IsNoPreimagePerm σ

theorem not_isYesDistPermAt_and_isNoDistPermAt {D : DistPermOracle} {n : ℕ}
    (hy : IsYesDistPermAt D n) (hn : IsNoDistPermAt D n) : False := by
  obtain ⟨σ, hσ⟩ := D.nonempty n
  obtain ⟨S, hS, _, hpre⟩ := hy
  exact not_isYes_and_isNo (by rw [IsYesPreimagePerm, hpre σ hσ]; exact hS) (hn σ hσ)

/-- A `DistPermOracle` is **preimage-structured** when every arity `n ≥ 6` is either a
distributional YES oracle or a distributional NO oracle. -/
@[expose] def IsPreimageDistOracle (D : DistPermOracle) : Prop :=
  ∀ n : ℕ, 6 ≤ n → IsYesDistPermAt D n ∨ IsNoDistPermAt D n

/-- The **unary subset-preimage language** of a distributional in-place permutation oracle:
`1^n ∈ permPreimageLanguage D` iff `n ≥ 6` and `IsYesDistPermAt D n`. -/
@[expose] def permPreimageLanguage (D : DistPermOracle) : Set (List Bool) :=
  {x | ∃ n : ℕ, 6 ≤ n ∧ x = List.replicate n true ∧ IsYesDistPermAt D n}

/-! ### Part 2: Forward-only 4-query `QMA` verifier for subset-preimage verification -/

/-- Exact soundness algebra lemma: if `‖u‖² ≤ 1 / 4` and `‖v‖² ≤ 1 - ‖u‖²` with `u ⊥ v` (encoded
via Cauchy–Schwarz norms `a, b, p`), then `(1/2)(a² + (√p·a + √(1-p)·b)²) ≤ (3/4)(a² + b²)`. -/
private theorem half_add_sq_le_three_fourths {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp4 : p ≤ 1 / 4) :
    (1 / 2 : ℝ) * (a ^ 2 + (Real.sqrt p * a + Real.sqrt (1 - p) * b) ^ 2) ≤
      (3 / 4 : ℝ) * (a ^ 2 + b ^ 2) := by
  have hp1 : 0 ≤ 1 - p := by linarith
  have hsp : Real.sqrt p ≤ 1 / 2 := by
    have : Real.sqrt p ≤ Real.sqrt (1 / 4 : ℝ) := Real.sqrt_le_sqrt hp4
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  have hs1p_sq : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt hp1
  have hprod : 2 * Real.sqrt p * Real.sqrt (1 - p) * a * b ≤
      (1 / 2 - p) * a ^ 2 + (1 / 2 + p) * b ^ 2 := by
    have hdisc : (1 / 2 - p) * (1 / 2 + p) ≥ p * (1 - p) := by nlinarith
    have h1 : 0 ≤ 1 / 2 - p := by linarith
    have h2 : 0 ≤ 1 / 2 + p := by linarith
    have hsq : 0 ≤ (Real.sqrt (1 / 2 - p) * a - Real.sqrt (1 / 2 + p) * b) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (1 / 2 - p) * Real.sqrt (1 / 2 + p) ≥
        Real.sqrt p * Real.sqrt (1 - p) := by
      rw [← Real.sqrt_mul h1, ← Real.sqrt_mul hp0]
      exact Real.sqrt_le_sqrt hdisc
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have hcross : 2 * (Real.sqrt p * Real.sqrt (1 - p)) * (a * b) ≤
        2 * (Real.sqrt (1 / 2 - p) * Real.sqrt (1 / 2 + p)) * (a * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (by norm_num)) hab
    nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]
  nlinarith

/-- Single-copy operator bound: for any NO permutation `σ` and any (not necessarily unit) vector
`ψ : Qubits n`, `(1/2) ∑_{x ∈ halfZero n} ‖ψ_x‖² + (1/2) |⟨preimageState σ, ψ⟩|² ≤ (3/4) ‖ψ‖²`. -/
private theorem singleCopy_soundness_bound {n : ℕ} {σ : Equiv.Perm (Fin n → Bool)}
    (hno : IsNoPreimagePerm σ) (ψ : Qubits n) :
    (1 / 2 : ℝ) * (∑ x ∈ halfZero n, ‖ψ.ofLp x‖ ^ 2) +
      (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ) ψ‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ‖ ^ 2 := by
  let S₀ := halfZero n
  let a : ℝ := Real.sqrt (∑ x ∈ S₀, ‖ψ.ofLp x‖ ^ 2)
  let b : ℝ := Real.sqrt (∑ x ∈ S₀ᶜ, ‖ψ.ofLp x‖ ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∑ x ∈ S₀, ‖ψ.ofLp x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hb2 : b ^ 2 = ∑ x ∈ S₀ᶜ, ‖ψ.ofLp x‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hab2 : a ^ 2 + b ^ 2 = ‖ψ‖ ^ 2 := by
    rw [ha2, hb2, Finset.sum_add_sum_compl, EuclideanSpace.norm_sq_eq]
  let p : ℝ := ∑ x ∈ S₀, ‖(preimageState σ).ofLp x‖ ^ 2
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp_val : p = ((preimageSet σ ∩ halfZero n).card : ℝ) / ((targetPrefix n).card : ℝ) := by
    have hpos : (0 : ℝ) < (targetPrefix n).card := by rw [card_targetPrefix]; positivity
    have hterm (x : Fin n → Bool) :
        ‖(preimageState σ).ofLp x‖ ^ 2 =
          if x ∈ preimageSet σ then ((targetPrefix n).card : ℝ)⁻¹ else 0 := by
      simp only [preimageState, subsetState_apply, card_preimageSet, card_targetPrefix]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (by positivity)]
      · simp
    simp only [p, hterm, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [Finset.inter_comm]
  have hp4 : p ≤ 1 / 4 := by
    rw [hp_val]
    have hpos : (0 : ℝ) < (targetPrefix n).card := by rw [card_targetPrefix]; positivity
    rw [div_le_iff₀ hpos]
    unfold IsNoPreimagePerm at hno
    cast_linarith
  have h1p : ∑ x ∈ S₀ᶜ, ‖(preimageState σ).ofLp x‖ ^ 2 = 1 - p := by
    have htot : ∑ x ∈ S₀, ‖(preimageState σ).ofLp x‖ ^ 2 +
        ∑ x ∈ S₀ᶜ, ‖(preimageState σ).ofLp x‖ ^ 2 = 1 := by
      rw [Finset.sum_add_sum_compl, ← EuclideanSpace.norm_sq_eq, norm_preimageState, one_pow]
    linarith
  have hcs (A : Finset (Fin n → Bool)) :
      ‖∑ x ∈ A, star ((preimageState σ).ofLp x) * ψ.ofLp x‖ ≤
        Real.sqrt (∑ x ∈ A, ‖(preimageState σ).ofLp x‖ ^ 2) *
          Real.sqrt (∑ x ∈ A, ‖ψ.ofLp x‖ ^ 2) := by
    have h1 : ‖∑ x ∈ A, star ((preimageState σ).ofLp x) * ψ.ofLp x‖ ≤
        ∑ x ∈ A, ‖(preimageState σ).ofLp x‖ * ‖ψ.ofLp x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [norm_mul, norm_star]
    refine h1.trans ?_
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq A
      (fun x => ‖(preimageState σ).ofLp x‖) (fun x => ‖ψ.ofLp x‖)
    have hnonneg : 0 ≤ ∑ x ∈ A, ‖(preimageState σ).ofLp x‖ * ‖ψ.ofLp x‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hrhs_nonneg : 0 ≤ Real.sqrt (∑ x ∈ A, ‖(preimageState σ).ofLp x‖ ^ 2) *
        Real.sqrt (∑ x ∈ A, ‖ψ.ofLp x‖ ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hnn1 : 0 ≤ ∑ x ∈ A, ‖(preimageState σ).ofLp x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg ‖(preimageState σ).ofLp x‖
    have hnn2 : 0 ≤ ∑ x ∈ A, ‖ψ.ofLp x‖ ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg ‖ψ.ofLp x‖
    nlinarith [Real.sq_sqrt hnn1, Real.sq_sqrt hnn2,
      mul_pow (Real.sqrt (∑ x ∈ A, ‖(preimageState σ).ofLp x‖ ^ 2))
        (Real.sqrt (∑ x ∈ A, ‖ψ.ofLp x‖ ^ 2)) 2]
  have hinner : ‖inner ℂ (preimageState σ) ψ‖ ≤ Real.sqrt p * a + Real.sqrt (1 - p) * b := by
    rw [PiLp.inner_apply, ← Finset.sum_add_sum_compl S₀]
    simp only [RCLike.inner_apply', ← RCLike.star_def]
    refine (norm_add_le _ _).trans ?_
    have hA := hcs S₀
    have hB := hcs S₀ᶜ
    rw [h1p] at hB
    linarith
  have hinner_sq : ‖inner ℂ (preimageState σ) ψ‖ ^ 2 ≤
      (Real.sqrt p * a + Real.sqrt (1 - p) * b) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hinner 2
  have hmain := half_add_sq_le_three_fourths ha0 hb0 hp0 hp4
  rw [hab2] at hmain
  rw [← ha2]
  linarith

/-! #### Circuit building blocks for the 4-copy forward-only verifier -/

/-- Classical prefix checking `x.all id` into qubit `6 * n`, using scratch `5 * n .. 6 * n`. -/
private def preimageCheckAllTrueCodes (n : ℕ) : List GateCode :=
  (false, 5 * n, []) ::
    (List.range n).map fun i => (false, 5 * n + i + 1, [i, 5 * n + i])

/-- Witness wire list `[n + r * n, …, n + r * n + n - 1]` for copy `r ∈ {0, 1, 2, 3}`. -/
private def copyWitnessWires (n r : ℕ) : List ℕ :=
  (List.range n).map fun i => n + r * n + i

/-- Base ancilla index `6 * n + 1 + r * (n + 3)` for copy `r ∈ {0, 1, 2, 3}`. -/
private def copyAncBase (n r : ℕ) : ℕ :=
  6 * n + 1 + r * (n + 3)

/-- Gate codes testing `coin = false ∧ w_0 = false` into `out` (restoring `coin` and `w_0`). -/
private def copyHalfZeroTestCodes (w0 coin out : ℕ) : List GateCode :=
  [(false, coin, []), (false, w0, []), (false, out, [coin, w0]),
   (false, w0, []), (false, coin, [])]

/-- Gate codes testing `coin = true ∧ (W = 0^n)` into `out` using `zeroTestCodes` on
`zbase .. zbase + n`. -/
private def copyZeroTestToOutCodes (n r : ℕ) : List GateCode :=
  GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2) ++
    [(false, copyAncBase n r + 1, [copyAncBase n r, copyAncBase n r + 2])]

/-- Unitary-oracle instructions for a single copy `r ∈ {0, 1, 2, 3}` (1 uncontrolled forward query):
1. `H` on `coin`,
2. set `out := (coin == false && w_0 == false)`,
3. forward uncontrolled query `P_σ` on `copyWitnessWires n r`,
4. Hadamard layer on the last `n - n / 2` qubits of `copyWitnessWires n r`,
5. test `W = 0^n` into `zbase` and XOR `coin && zflag` into `out`. -/
private def copyInstructions (n r : ℕ) : UnitaryOracleCircuit :=
  let wBase := n + r * n
  let coin := copyAncBase n r
  let out := copyAncBase n r + 1
  ([ (true, coin, []) ] ++ copyHalfZeroTestCodes wBase coin out).map
      (fun g => UnitaryOracleGateCode.gate (false, g)) ++
    [ UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩ ] ++
    (hadamardCodes (wBase + n / 2) (n - n / 2) ++ copyZeroTestToOutCodes n r).map
      (fun g => UnitaryOracleGateCode.gate (false, g))

/-- Classical suffix computing `x.all id ∧ out(0) ∧ out(1) ∧ out(2) ∧ out(3)` into
`10 * n + 17` and swapping into output qubit `0`. -/
private def preimageFinalAndCodes (n : ℕ) : List GateCode :=
  let fb := 10 * n + 13
  [ (false, fb, [6 * n, copyAncBase n 0 + 1]),
    (false, fb + 1, [fb, copyAncBase n 1 + 1]),
    (false, fb + 2, [fb + 1, copyAncBase n 2 + 1]),
    (false, fb + 3, [fb + 2, copyAncBase n 3 + 1]) ] ++
    GateCode.swapWireCodes 0 (fb + 3)

/-- Full 4-copy forward-only instruction list for input length `n`. -/
private def preimageVerifierInstructions (n : ℕ) : UnitaryOracleCircuit :=
  (preimageCheckAllTrueCodes n).map (fun g => UnitaryOracleGateCode.gate (false, g)) ++
    copyInstructions n 0 ++ copyInstructions n 1 ++
    copyInstructions n 2 ++ copyInstructions n 3 ++
    (preimageFinalAndCodes n).map (fun g => UnitaryOracleGateCode.gate (false, g))

private def preimageVerifierDesc (ℓ : ℕ) : UnitaryOracleCircuitDescription :=
  if ℓ = 0 then
    { width := 1, witnessLength := 0, instructions := [] }
  else if ℓ < 6 then
    { width := ℓ + 1, witnessLength := 0,
      instructions := (GateCode.swapWireCodes 0 ℓ).map fun g =>
        UnitaryOracleGateCode.gate (false, g) }
  else
    { width := 10 * ℓ + 18, witnessLength := 4 * ℓ,
      instructions := preimageVerifierInstructions ℓ }

private theorem isClassical_preimageCheckAllTrueCodes (n : ℕ) :
    GateCode.IsClassical (10 * n + 18) (preimageCheckAllTrueCodes n) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · refine ⟨rfl, by simp, by simp, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    rw [List.mem_range] at hi
    refine ⟨rfl, by simp, by simp; omega, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega

private theorem isClassical_copyHalfZeroTestCodes {W w0 coin out : ℕ}
    (hw0 : w0 < W) (hcoin : coin < W) (hout : out < W)
    (hne1 : coin ≠ out) (hne2 : w0 ≠ out) (hne3 : coin ≠ w0) :
    GateCode.IsClassical W (copyHalfZeroTestCodes w0 coin out) := by
  intro g hg
  simp only [copyHalfZeroTestCodes, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, by simp, by simp, by simp [hcoin]⟩
  · exact ⟨rfl, by simp, by simp, by simp [hw0]⟩
  · refine ⟨rfl, by simp, by simp [hne1.symm, hne2.symm, hne3], fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · exact ⟨rfl, by simp, by simp, by simp [hw0]⟩
  · exact ⟨rfl, by simp, by simp, by simp [hcoin]⟩

private theorem isClassical_copyZeroTestToOutCodes {n r : ℕ} (_hn : 6 ≤ n) (hr : r < 4) :
    GateCode.IsClassical (10 * n + 18) (copyZeroTestToOutCodes n r) := by
  refine GateCode.IsClassical.append.mpr ⟨?_, ?_⟩
  · refine GateCode.isClassical_zeroTestCodes ?_ ?_
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hi
      simp only [copyAncBase]
      have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
      omega
    · simp only [copyWitnessWires, List.length_map, List.length_range, copyAncBase]
      have : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
      omega
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    have : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
    refine ⟨rfl, by simp, by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true, not_or]
      exact ⟨⟨by omega, by omega⟩, by omega⟩, fun q hq => ?_⟩
    simp only [copyAncBase, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> omega

private theorem isClassical_preimageFinalAndCodes {n : ℕ} (hn : 6 ≤ n) :
    GateCode.IsClassical (10 * n + 18) (preimageFinalAndCodes n) := by
  refine GateCode.IsClassical.append.mpr ⟨?_, ?_⟩
  · intro g hg
    simp only [copyAncBase, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;>
      refine ⟨rfl, by simp, by simp; omega, fun q hq => ?_⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega)
  · exact GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)

private theorem copyInstructions_wellFormed {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4) :
    ∀ g ∈ copyInstructions n r, g.WellFormed (10 * n + 18) := by
  intro g hg
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  unfold copyInstructions at hg
  dsimp only at hg
  rcases List.mem_append.mp hg with hg1 | hg2
  · rcases List.mem_append.mp hg1 with hg1a | hg1b
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg1a
      rcases List.mem_cons.mp hgc with rfl | hgc
      · exact ⟨by simp only [copyAncBase]; omega, rfl⟩
      · exact (isClassical_copyHalfZeroTestCodes
          (w0 := n + r * n) (coin := copyAncBase n r) (out := copyAncBase n r + 1)
          (by omega) (by simp only [copyAncBase]; omega) (by simp only [copyAncBase]; omega)
          (by simp only [copyAncBase]; omega) (by simp only [copyAncBase]; omega)
          (by simp only [copyAncBase]; omega) gc hgc).2
    · obtain rfl := List.mem_singleton.mp hg1b
      refine ⟨List.nodup_range.map (fun _ _ h => by omega), fun w hw => ?_,
        fun _ hc => by cases hc⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
      rw [List.mem_range] at hi; omega
  · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg2
    rcases List.mem_append.mp hgc with hgc | hgc
    · exact wellFormed_hadamardCodes (by omega) gc hgc
    · exact (isClassical_copyZeroTestToOutCodes hn hr gc hgc).2

private theorem preimageVerifierDesc_wellFormed (ℓ : ℕ) :
    (preimageVerifierDesc ℓ).WellFormed ℓ := by
  unfold preimageVerifierDesc
  split_ifs with h0 hlt
  · subst h0
    exact ⟨by dsimp only; omega, by dsimp only; omega, fun _ h => by cases h⟩
  · refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢
    obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
    exact (GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega) gc hgc).2
  · have h6 : 6 ≤ ℓ := by omega
    refine ⟨by dsimp only; omega, by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢
    unfold preimageVerifierInstructions at hg
    simp only [List.mem_append] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (isClassical_preimageCheckAllTrueCodes ℓ gc hgc).2
    · exact copyInstructions_wellFormed h6 (by omega) g hg
    · exact copyInstructions_wellFormed h6 (by omega) g hg
    · exact copyInstructions_wellFormed h6 (by omega) g hg
    · exact copyInstructions_wellFormed h6 (by omega) g hg
    · obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
      exact (isClassical_preimageFinalAndCodes h6 gc hgc).2

/-- Division by `2` on unary natural numbers is computable in polynomial time. -/
private theorem computableInPolyTime_div_two :
    ComputableInPolyTime (fun n : ℕ => n / 2) encUnary encUnary := by
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (2 * p.2 + 1 < p.1))
      (encProd encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_lt.comp ((by fun_prop : ComputableInPolyTime
      (fun p : ℕ × ℕ => 2 * p.2 + 1) (encProd encUnary encUnary) encUnary).prod (by fun_prop))
  have hcnt : ComputableInPolyTime
      (fun n : ℕ => (List.range n).countP (fun i => decide (2 * i + 1 < n)))
      encUnary encUnary :=
    ComputableInPolyTime.countPWithInput (by fun_prop) htest
  refine hcnt.of_enc_eq fun n => congrArg encUnary ?_
  have haux : ∀ k ≤ n, (List.range k).countP (fun i => decide (2 * i + 1 < n)) = min k (n / 2) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.countP_append, List.countP_singleton, ih (by omega)]
      by_cases h : 2 * k + 1 < n
      · simp only [h, decide_true, ↓reduceIte]; omega
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  rw [haux n le_rfl]
  omega

private theorem computableInPolyTime_copyInstructions (r : ℕ) :
    ComputableInPolyTime (fun n : ℕ => copyInstructions n r)
      encUnary (encList encUnitaryOracleGateCode) := by
  open scoped UnitaryOracleQueryCode in
  have hphase : ComputableInPolyTime (fun g : GateCode => (false, g))
      encGateCode encPhaseGateCode := by
    unfold encPhaseGateCode; fun_prop
  have hgate : ComputableInPolyTime (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
      encGateCode encUnitaryOracleGateCode := by fun_prop
  have hdiv2 : ComputableInPolyTime (fun n : ℕ => n / 2) encUnary encUnary :=
    computableInPolyTime_div_two
  have hsub2 : ComputableInPolyTime (fun n : ℕ => n - n / 2) encUnary encUnary :=
    ComputableInPolyTime.unary_sub' (by fun_prop) hdiv2
  have hwires : ComputableInPolyTime (fun n : ℕ => copyWitnessWires n r)
      encUnary (encList encUnary) := by
    unfold copyWitnessWires; fun_prop
  have hanc : ComputableInPolyTime (fun n : ℕ => copyAncBase n r) encUnary encUnary := by
    unfold copyAncBase; fun_prop
  have hhz : ComputableInPolyTime
      (fun n : ℕ => copyHalfZeroTestCodes (n + r * n) (copyAncBase n r) (copyAncBase n r + 1))
      encUnary (encList encGateCode) := by
    unfold copyHalfZeroTestCodes; fun_prop
  have hpart1 : ComputableInPolyTime
      (fun n : ℕ => ((true, copyAncBase n r, []) ::
        copyHalfZeroTestCodes (n + r * n) (copyAncBase n r) (copyAncBase n r + 1)).map
          (fun g => UnitaryOracleGateCode.gate (false, g)))
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  have hpart2 : ComputableInPolyTime
      (fun n : ℕ => [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩])
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  have hhad : ComputableInPolyTime
      (fun n : ℕ => hadamardCodes (n + r * n + n / 2) (n - n / 2))
      encUnary (encList encGateCode) :=
    computableInPolyTime_hadamardCodes (by fun_prop) hsub2
  have hzt : ComputableInPolyTime (fun n : ℕ => copyZeroTestToOutCodes n r)
      encUnary (encList encGateCode) := by
    unfold copyZeroTestToOutCodes
    have hz0 : ComputableInPolyTime
        (fun n : ℕ => GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2))
        encUnary (encList encGateCode) :=
      GateCode.computableInPolyTime_zeroTestCodes hwires (by fun_prop)
    fun_prop
  have hpart3 : ComputableInPolyTime
      (fun n : ℕ => (hadamardCodes (n + r * n + n / 2) (n - n / 2) ++
        copyZeroTestToOutCodes n r).map (fun g => UnitaryOracleGateCode.gate (false, g)))
      encUnary (encList encUnitaryOracleGateCode) := by fun_prop
  unfold copyInstructions
  dsimp only
  fun_prop

/-- **The 4-query polynomial-time uniform forward-only `QMA` verifier family** for
`permPreimageLanguage D` [Fefferman and Kimmel][FeffermanKimmel2018]. -/
def subsetPreimageVerifier : UniformUnitaryOracleVerifierFamily where
  description := preimageVerifierDesc
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    have hphase : ComputableInPolyTime (fun g : GateCode => (false, g))
        encGateCode encPhaseGateCode := by
      unfold encPhaseGateCode; fun_prop
    have hgate : ComputableInPolyTime (fun g : GateCode => UnitaryOracleGateCode.gate (false, g))
        encGateCode encUnitaryOracleGateCode := by fun_prop
    have hcheck : ComputableInPolyTime preimageCheckAllTrueCodes
        encUnary (encList encGateCode) := by
      unfold preimageCheckAllTrueCodes; fun_prop
    have hfin : ComputableInPolyTime preimageFinalAndCodes encUnary (encList encGateCode) := by
      unfold preimageFinalAndCodes copyAncBase GateCode.swapWireCodes
      fun_prop
    have h0 := computableInPolyTime_copyInstructions 0
    have h1 := computableInPolyTime_copyInstructions 1
    have h2 := computableInPolyTime_copyInstructions 2
    have h3 := computableInPolyTime_copyInstructions 3
    have hinst : ComputableInPolyTime preimageVerifierInstructions
        encUnary (encList encUnitaryOracleGateCode) := by
      unfold preimageVerifierInstructions
      fun_prop
    have hcond0 : ComputableInPolyTime (fun ℓ : ℕ => decide (ℓ = 0)) encUnary encBool :=
      (ComputableInPolyTime.unary_lt.comp
        ((ComputableInPolyTime.id' (α := ℕ)).prod (.const 1))).of_enc_eq fun ℓ =>
        congrArg encBool (by by_cases h : ℓ = 0 <;> simp [h])
    have hcond6 : ComputableInPolyTime (fun ℓ : ℕ => decide (ℓ < 6)) encUnary encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.id' (α := ℕ)).prod (.const 6))
    have hswap_small : ComputableInPolyTime
        (fun ℓ : ℕ => (GateCode.swapWireCodes 0 ℓ).map fun g =>
          UnitaryOracleGateCode.gate (false, g))
        encUnary (encList encUnitaryOracleGateCode) := by
      unfold GateCode.swapWireCodes
      fun_prop
    unfold preimageVerifierDesc
    exact ComputableInPolyTime.ite_decide hcond0 (.const _)
      (ComputableInPolyTime.ite_decide hcond6 (by fun_prop) (by fun_prop))
  wellFormed := preimageVerifierDesc_wellFormed

/-- `subsetPreimageVerifier` is strictly forward-only (`inv = false` on every query). -/
theorem subsetPreimageVerifier_isForwardOnly : subsetPreimageVerifier.IsForwardOnly := by
  intro ℓ q hq
  change UnitaryOracleGateCode.query q ∈ (preimageVerifierDesc ℓ).instructions at hq
  have hnot_gate : ∀ l : List GateCode,
      UnitaryOracleGateCode.query q ∉ l.map (fun g => UnitaryOracleGateCode.gate (false, g)) :=
    fun l h => by obtain ⟨_, _, heq⟩ := List.mem_map.mp h; cases heq
  unfold preimageVerifierDesc at hq
  split_ifs at hq
  · cases hq
  · exact absurd hq (hnot_gate _)
  · dsimp only at hq
    unfold preimageVerifierInstructions at hq
    simp only [List.mem_append] at hq
    have hcopy_fwd : ∀ r, UnitaryOracleGateCode.query q ∈ copyInstructions ℓ r →
        q.inv = false := fun r h => by
      unfold copyInstructions at h
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact absurd h (hnot_gate _)
      · have hqeq := List.mem_singleton.mp h
        cases hqeq
        rfl
      · exact absurd h (hnot_gate _)
    rcases hq with ((((h | h) | h) | h) | h) | h
    · exact absurd h (hnot_gate _)
    · exact hcopy_fwd 0 h
    · exact hcopy_fwd 1 h
    · exact hcopy_fwd 2 h
    · exact hcopy_fwd 3 h
    · exact absurd h (hnot_gate _)

/-- `subsetPreimageVerifier` makes `0` queries on inputs of length `< 6` and exactly `4` queries
on every input of length `≥ 6`. -/
theorem subsetPreimageVerifier_queryCount (ℓ : ℕ) :
    (subsetPreimageVerifier.description ℓ).instructions.queryCount = if ℓ < 6 then 0 else 4 := by
  change (preimageVerifierDesc ℓ).instructions.queryCount = _
  have h0a : ∀ l : List GateCode,
      (l.map fun g => UnitaryOracleGateCode.gate (false, g)).countP
        UnitaryOracleGateCode.isQuery = 0 := fun l => by
    rw [List.countP_eq_zero]
    intro g hg
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
    simp [UnitaryOracleGateCode.isQuery]
  unfold preimageVerifierDesc
  by_cases h0 : ℓ = 0
  · subst h0; rfl
  · by_cases hlt : ℓ < 6
    · simp only [h0, hlt, ↓reduceIte, UnitaryOracleCircuit.queryCount, h0a]
    · simp only [h0, hlt, ↓reduceIte]
      unfold preimageVerifierInstructions UnitaryOracleCircuit.queryCount
      have hcopy1 (r : ℕ) :
          (copyInstructions ℓ r).countP UnitaryOracleGateCode.isQuery = 1 := by
        unfold copyInstructions
        simp only [List.countP_append, h0a, zero_add, add_zero]
        rfl
      simp only [List.countP_append, h0a, hcopy1, zero_add, add_zero]

/-! #### Exact semantics of a single copy and 4-copy completeness / soundness -/

/-- Exact action of the classical prefix `preimageCheckAllTrueCodes n`. -/
private theorem classicalRun_preimageCheckAllTrueCodes (n : ℕ) (x : List Bool) (hx : x.length = n) :
    let s := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState (10 * n + 18) x)
    readBit s (6 * n) = x.all id ∧
    (∀ q, n ≤ q → q < 5 * n → readBit s q = false) ∧
    (∀ q, 6 * n < q → readBit s q = false) := by
  set W := 10 * n + 18
  set s₀ := inputState W x
  have hs₀_high (q : ℕ) (hq : n ≤ q) : readBit s₀ q = false :=
    readBit_inputState_of_le (hx ▸ hq)
  set s1 := GateCode.classicalStep (false, 5 * n, []) s₀
  have hs1_5n : readBit s1 (5 * n) = true := by
    rw [GateCode.readBit_classicalStep]
    simp [show 5 * n < W by omega, hs₀_high (5 * n) (by omega)]
  have hs1_ne (q : ℕ) (hq : q ≠ 5 * n) : readBit s1 q = readBit s₀ q := by
    rw [GateCode.readBit_classicalStep]; simp [hq]
  suffices hchain : ∀ k ≤ n,
      let sk := GateCode.classicalRun
        ((List.range k).map fun i => (false, 5 * n + i + 1, [i, 5 * n + i])) s1
      readBit sk (5 * n + k) = (x.take k).all id ∧
      (∀ q, q < 5 * n → readBit sk q = readBit s₀ q) ∧
      (∀ q, 5 * n + k < q → readBit sk q = false) by
    obtain ⟨hall, hlow, hhigh⟩ := hchain n le_rfl
    have htake : x.take n = x := List.take_of_length_le (le_of_eq hx)
    rw [preimageCheckAllTrueCodes, GateCode.classicalRun_cons]
    refine ⟨?_, fun q hq1 hq2 => (hlow q hq2).trans (hs₀_high q hq1),
      fun q hq => hhigh q (by omega)⟩
    simpa only [show 5 * n + n = 6 * n by omega, htake] using hall
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, fun q hq => hs1_ne q (by omega),
      fun q hq => (hs1_ne q (by omega)).trans (hs₀_high q (by omega))⟩
    simpa only [List.range_zero, List.map_nil, GateCode.classicalRun_nil, Nat.add_zero,
      List.take_zero, List.all_nil] using hs1_5n
  | succ k ih =>
    obtain ⟨hprev, hlow, hhigh⟩ := ih (Nat.le_of_succ_le hk)
    set sk := GateCode.classicalRun
      ((List.range k).map fun i => (false, 5 * n + i + 1, [i, 5 * n + i])) s1
    have hsplit : ((List.range (k + 1)).map fun i => (false, 5 * n + i + 1, [i, 5 * n + i])) =
        ((List.range k).map fun i => (false, 5 * n + i + 1, [i, 5 * n + i])) ++
          [(false, 5 * n + k + 1, [k, 5 * n + k])] := by
      simp [List.range_succ]
    rw [hsplit, GateCode.classicalRun_append, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
    have hstep (q : ℕ) :
        readBit (GateCode.classicalStep (false, 5 * n + k + 1, [k, 5 * n + k]) sk) q =
          if q = 5 * n + k + 1 ∧ 5 * n + k + 1 < W then
            readBit sk q ^^ (readBit sk k && readBit sk (5 * n + k))
          else readBit sk q := by
      rw [GateCode.readBit_classicalStep]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true]
      by_cases hc : q = 5 * n + k + 1 ∧ 5 * n + k + 1 < W
      · rw [decide_eq_true hc, ite_eq_left hc, Bool.true_and]
      · rw [decide_eq_false hc, ite_eq_right hc, Bool.false_and, Bool.xor_false]
    refine ⟨?_, fun q hq => by rw [hstep, ite_eq_right (by omega), hlow q hq],
      fun q hq => by rw [hstep, ite_eq_right (by omega), hhigh q (by omega)]⟩
    rw [← Nat.add_assoc, hstep, ite_eq_left ⟨rfl, by omega⟩, hhigh (5 * n + k + 1) (by omega),
      Bool.false_xor, hlow k (by omega), hprev, readBit_inputState (by omega) k]
    have hklt : k < x.length := by omega
    rw [List.take_succ_eq_append_getElem hklt, List.all_append, List.all_cons, List.all_nil,
      Bool.and_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some,
      id_eq, Bool.and_comm]

/-- Action of `copyHalfZeroTestCodes w0 coin out` on any basis string. -/
private theorem readBit_classicalRun_copyHalfZeroTestCodes {W w0 coin out : ℕ}
    (hw0 : w0 < W) (hcoin : coin < W) (hout : out < W)
    (hne1 : coin ≠ out) (hne2 : w0 ≠ out) (hne3 : coin ≠ w0) (z : Fin W → Bool) :
    let y := GateCode.classicalRun (copyHalfZeroTestCodes w0 coin out) z
    readBit y out = (readBit z out ^^ (!readBit z coin && !readBit z w0)) ∧
    ∀ q, q ≠ out → readBit y q = readBit z q := by
  intro y
  have h1' : ∀ (s : Fin W → Bool) (q : ℕ),
      readBit (GateCode.classicalStep (false, coin, []) s) q =
        if q = coin then !readBit s q else readBit s q := fun s q => by
    rw [GateCode.readBit_classicalStep]
    by_cases hq : q = coin
    · subst hq; simp [hcoin]
    · simp [hq]
  have h2 : ∀ (s : Fin W → Bool) (q : ℕ),
      readBit (GateCode.classicalStep (false, w0, []) s) q =
        if q = w0 then !readBit s q else readBit s q := fun s q => by
    rw [GateCode.readBit_classicalStep]
    by_cases hq : q = w0
    · subst hq; simp [hw0]
    · simp [hq]
  have h3 : ∀ (s : Fin W → Bool) (q : ℕ),
      readBit (GateCode.classicalStep (false, out, [coin, w0]) s) q =
        if q = out then readBit s q ^^ (readBit s coin && readBit s w0) else readBit s q :=
    fun s q => by
      rw [GateCode.readBit_classicalStep]
      by_cases hq : q = out
      · subst hq; simp [hout]
      · simp [hq]
  simp only [y, copyHalfZeroTestCodes, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
  refine ⟨?_, fun q hq => ?_⟩
  · simp [h1', h2, h3, hne1.symm, hne2.symm, hne3, hne3.symm]
  · by_cases hqc : q = coin
    · subst hqc; simp [h1', h2, h3, hne1, hne3]
    · by_cases hqw : q = w0
      · subst hqw; simp [h1', h2, h3, hne2, hne3.symm]
      · simp [h1', h2, h3, hq, hqc, hqw]

/-- Action of `preimageFinalAndCodes n` on output bit `0` when scratch `10*n+13..10*n+16` start
at `false`. -/
private theorem readBit_preimageFinalAndCodes_zero {n : ℕ} (hn : 6 ≤ n)
    (z : Fin (10 * n + 18) → Bool)
    (hzero : ∀ j < 4, readBit z (10 * n + 13 + j) = false) :
    (GateCode.classicalRun (preimageFinalAndCodes n) z) ⟨0, by omega⟩ =
      (readBit z (6 * n) &&
        readBit z (copyAncBase n 0 + 1) &&
        readBit z (copyAncBase n 1 + 1) &&
        readBit z (copyAncBase n 2 + 1) &&
        readBit z (copyAncBase n 3 + 1)) := by
  let W := 10 * n + 18
  let fb := 10 * n + 13
  rw [preimageFinalAndCodes, GateCode.classicalRun_append]
  set y1 := GateCode.classicalStep (false, fb, [6 * n, copyAncBase n 0 + 1]) z
  set y2 := GateCode.classicalStep (false, fb + 1, [fb, copyAncBase n 1 + 1]) y1
  set y3 := GateCode.classicalStep (false, fb + 2, [fb + 1, copyAncBase n 2 + 1]) y2
  set y4 := GateCode.classicalStep (false, fb + 3, [fb + 2, copyAncBase n 3 + 1]) y3
  have hy_eq : GateCode.classicalRun
      [ (false, fb, [6 * n, copyAncBase n 0 + 1]),
        (false, fb + 1, [fb, copyAncBase n 1 + 1]),
        (false, fb + 2, [fb + 1, copyAncBase n 2 + 1]),
        (false, fb + 3, [fb + 2, copyAncBase n 3 + 1]) ] z = y4 := rfl
  rw [hy_eq]
  have hswap := GateCode.readBit_classicalRun_swapWireCodes (width := W)
    (by omega : 0 ≠ fb + 3) (by omega : 0 < W) (by omega : fb + 3 < W) y4
  rw [readBit_of_lt _ (by omega : 0 < W)] at hswap
  refine hswap.trans ?_
  have hstep : ∀ (t c1 c2 : ℕ) (ht : t < W) (s : Fin W → Bool) (q : ℕ),
      readBit (GateCode.classicalStep (false, t, [c1, c2]) s) q =
        if q = t then readBit s q ^^ (readBit s c1 && readBit s c2) else readBit s q :=
    fun t c1 c2 ht s q => by
      rw [GateCode.readBit_classicalStep]
      by_cases hq : q = t
      · subst hq; simp [ht]
      · simp [hq]
  have hne : ∀ (a b : ℕ), a < fb → b ≥ fb → a ≠ b := fun _ _ ha hb => by omega
  have h3a : copyAncBase n 3 + 1 < fb := by simp only [copyAncBase, fb]; omega
  have h2a : copyAncBase n 2 + 1 < fb := by simp only [copyAncBase, fb]; omega
  have h1a : copyAncBase n 1 + 1 < fb := by simp only [copyAncBase, fb]; omega
  have h0a : copyAncBase n 0 + 1 < fb := by simp only [copyAncBase, fb]; omega
  have hy1_fb : readBit y1 fb = (readBit z (6 * n) && readBit z (copyAncBase n 0 + 1)) := by
    rw [hstep _ _ _ (by omega), ite_eq_left rfl, hzero 0 (by omega), Bool.false_xor]
  have hy1_other (q : ℕ) (hq : q ≠ fb) : readBit y1 q = readBit z q := by
    rw [hstep _ _ _ (by omega), ite_eq_right hq]
  have hy2_fb1 : readBit y2 (fb + 1) = (readBit y1 fb && readBit z (copyAncBase n 1 + 1)) := by
    rw [hstep _ _ _ (by omega), ite_eq_left rfl, hy1_other (fb + 1) (by omega), hzero 1 (by omega),
      Bool.false_xor, hy1_other _ (hne _ _ h1a le_rfl)]
  have hy2_other (q : ℕ) (hq : q ≠ fb + 1) : readBit y2 q = readBit y1 q := by
    rw [hstep _ _ _ (by omega), ite_eq_right hq]
  have hy3_fb2 :
      readBit y3 (fb + 2) = (readBit y2 (fb + 1) && readBit z (copyAncBase n 2 + 1)) := by
    rw [hstep _ _ _ (by omega), ite_eq_left rfl, hy2_other (fb + 2) (by omega),
      hy1_other (fb + 2) (by omega), hzero 2 (by omega), Bool.false_xor,
      hy2_other _ (hne _ _ h2a (by omega)), hy1_other _ (hne _ _ h2a le_rfl)]
  have hy3_other (q : ℕ) (hq : q ≠ fb + 2) : readBit y3 q = readBit y2 q := by
    rw [hstep _ _ _ (by omega), ite_eq_right hq]
  rw [hstep _ _ _ (by omega), ite_eq_left rfl, hy3_other (fb + 3) (by omega),
    hy2_other (fb + 3) (by omega), hy1_other (fb + 3) (by omega), hzero 3 (by omega),
    Bool.false_xor, hy3_other _ (hne _ _ h3a (by omega)), hy2_other _ (hne _ _ h3a (by omega)),
    hy1_other _ (hne _ _ h3a le_rfl), hy3_fb2, hy2_fb1, hy1_fb]

/-- Single-qubit Hadamard evaluation at a basis string `y` with `y k = false`. -/
private theorem eval_singleHadamard_apply_false {W : ℕ} (k : Fin W) (ψ : Qubits W)
    (y : Fin W → Bool) (hyk : y k = false) :
    ((Circuit.ofCodes W [(true, k.val, [])]).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (ψ.ofLp y + ψ.ofLp (Function.update y k true)) := by
  have hklt : k.val < W := k.isLt
  set e : Fin 1 ↪ Fin W := ⟨![k], fun i j _ => Subsingleton.elim i j⟩
  have hcode : Circuit.ofCodes W [(true, k.val, [])] = [⟨1, Gate.hadamard, e⟩] := by
    simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, GateCode.toPlacedGate?,
      dite_eq_left hklt]
    rfl
  rw [hcode, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, unitaryEquiv_apply, mulVec,
    dotProduct]
  set y1 := Function.update y k true
  have hne : y ≠ y1 := fun h => by
    have := congrFun h k; simp [y1, hyk] at this
  have hzero : ∀ x : Fin W → Bool, x ∉ ({y, y1} : Finset (Fin W → Bool)) →
      (PlacedGate.matrix ⟨1, Gate.hadamard, e⟩ : Matrix _ _ ℂ) y x * ψ.ofLp x = 0 := by
    intro x hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    rw [PlacedGate.matrix_apply]
    split_ifs with hoff
    · exfalso
      cases hxk : x k
      · apply hx.1
        funext j
        by_cases hjk : j = k
        · rw [hjk, hxk, hyk]
        · exact (hoff j fun ⟨i, hi⟩ => hjk ((Subsingleton.elim i 0 ▸ hi).symm)).symm
      · apply hx.2
        funext j
        by_cases hjk : j = k
        · rw [hjk, hxk]; simp [y1]
        · simp only [y1, Function.update_of_ne hjk]
          exact (hoff j fun ⟨i, hi⟩ => hjk ((Subsingleton.elim i 0 ▸ hi).symm)).symm
    · rw [zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ({y, y1} : Finset _)) (fun x _ hx => hzero x hx),
    Finset.sum_pair hne]
  have h1 : (PlacedGate.matrix ⟨1, Gate.hadamard, e⟩ : Matrix _ _ ℂ) y y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [PlacedGate.matrix_apply, ite_eq_left (fun _ _ => rfl), Gate.hadamard_apply]
    have hy0 : (y ∘ e) 0 = false := hyk
    rw [hy0]; simp
  have h2 : (PlacedGate.matrix ⟨1, Gate.hadamard, e⟩ : Matrix _ _ ℂ) y y1 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hoff : ∀ j, (¬∃ i : Fin 1, e i = j) → y j = y1 j := fun j hj => by
      have hjk : j ≠ k := fun h => hj ⟨0, h.symm⟩
      simp [y1, Function.update_of_ne hjk]
    rw [PlacedGate.matrix_apply, ite_eq_left hoff, Gate.hadamard_apply]
    have hcy : (y ∘ e) 0 = false := hyk
    rw [hcy]; simp
  rw [h1, h2]
  ring

/-- Action of `hadamardCodes o p` at any basis string `y` that is `false` on `o .. o + p - 1`. -/
private theorem eval_hadamardCodes_apply_zero {W o p : ℕ} (h : o + p ≤ W) (φ : Qubits W)
    (y : Fin W → Bool) (hy : ∀ i : Fin p, y (blockEmb o h i) = false) :
    (Circuit.eval (Circuit.ofCodes W (hadamardCodes o p)) φ).ofLp y =
      ∑ v : Fin p → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p * φ.ofLp (glue (blockEmb o h) v y) := by
  induction p generalizing y with
  | zero =>
    have hg : ∀ v : Fin 0 → Bool, glue (blockEmb o h) v y = y := fun v => by
      funext j
      rw [glue_blockEmb_apply, dite_eq_right (by omega)]
    simp [hadamardCodes, hg]
  | succ p ih =>
    have hp : o + p ≤ W := by omega
    have hlt : o + p < W := by omega
    have hsplit : hadamardCodes o (p + 1) = hadamardCodes o p ++ [(true, o + p, [])] := by
      simp [hadamardCodes, List.range_succ]
    rw [hsplit, Circuit.ofCodes_append, Circuit.eval_append]
    have hylast : y ⟨o + p, hlt⟩ = false := by
      have h' := hy (Fin.last p)
      rwa [show blockEmb o h (Fin.last p) = ⟨o + p, hlt⟩ from
        Fin.ext (by simp [blockEmb_apply_val]; omega)] at h'
    rw [eval_singleHadamard_apply_false ⟨o + p, hlt⟩ _ y hylast]
    have hy1 : ∀ i : Fin p, y (blockEmb o hp i) = false := fun i => by
      have h' := hy (Fin.castSucc i)
      rwa [show blockEmb o h (Fin.castSucc i) = blockEmb o hp i from
        Fin.ext (by simp [blockEmb_apply_val])] at h'
    have hy2 : ∀ i : Fin p, (Function.update y ⟨o + p, hlt⟩ true) (blockEmb o hp i) = false :=
      fun i => by
        rw [Function.update_of_ne (fun heq => by
          have := congrArg Fin.val heq; simp only [blockEmb_apply_val] at this; omega)]
        exact hy1 i
    rw [ih hp y hy1, ih hp (Function.update y ⟨o + p, hlt⟩ true) hy2, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    have hupd (r : Fin p → Bool) (c : Bool) :
        glue (blockEmb o hp) r (Function.update y ⟨o + p, hlt⟩ c) =
          glue (blockEmb o h) (Fin.snoc r c) y := by
      funext j
      by_cases hj : j.val = o + p
      · have hjeq : j = ⟨o + p, hlt⟩ := Fin.ext hj
        rw [hjeq, glue_blockEmb_apply, dite_eq_right (by simp), Function.update_self,
          glue_blockEmb_apply, dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [glue_blockEmb_apply, glue_blockEmb_apply]
        by_cases hj' : o ≤ j.val ∧ j.val < o + p
        · rw [dite_eq_left hj', dite_eq_left ⟨hj'.1, by omega⟩]
          rw [show (⟨j.val - o, by omega⟩ : Fin (p + 1)) = Fin.castSucc ⟨j.val - o, by omega⟩
            from rfl, Fin.snoc_castSucc]
        · rw [dite_eq_right hj', dite_eq_right (by omega),
            Function.update_of_ne (fun heq => hj (congrArg Fin.val heq))]
    have hself : Function.update y ⟨o + p, hlt⟩ false = y :=
      Function.update_eq_self_iff.mpr hylast.symm
    rw [← (Fin.snocEquiv fun _ : Fin (p + 1) => Bool).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p * φ.ofLp (glue (blockEmb o hp) r y) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ p *
            φ.ofLp (glue (blockEmb o hp) r (Function.update y ⟨o + p, hlt⟩ true))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1) * φ.ofLp (glue (blockEmb o h) (Fin.snoc r true) y) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (p + 1) * φ.ofLp (glue (blockEmb o h) (Fin.snoc r false) y)
    rw [← hupd r true, ← hupd r false, hself]
    ring

/-- Hadamard layer on the last `n - n / 2` qubits of `n` qubits maps `|targetPrefix n⟩` to
`|0^n⟩`. -/
private theorem eval_hadamardTail_zero_apply {W n o : ℕ} (ho : o + n ≤ W) (φ : Qubits W)
    (y : Fin W → Bool) (hy_zero : ∀ i : Fin n, y ⟨o + i.val, by omega⟩ = false) :
    (Circuit.eval (Circuit.ofCodes W (hadamardCodes (o + n / 2) (n - n / 2))) φ).ofLp y =
      ∑ v : Fin (n - n / 2) → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) *
          φ.ofLp (glue (blockEmb (o + n / 2) (by omega)) v y) := by
  refine eval_hadamardCodes_apply_zero (by omega) φ y fun i => ?_
  have hi : n / 2 + i.val < n := by omega
  have h1 := hy_zero ⟨n / 2 + i.val, hi⟩
  have hfin : (⟨o + (n / 2 + i.val), by omega⟩ : Fin W) = blockEmb (o + n / 2) (by omega) i :=
    Fin.ext (by simp [blockEmb_apply_val]; omega)
  rwa [hfin] at h1

/-! #### Wire locality, orthogonal bit projections, and single-copy semantics -/

/-- Orthogonal projection of a state onto the subspace where qubit `q` equals `b`. -/
private noncomputable def bitProj {W : ℕ} (q : Fin W) (b : Bool) (φ : Qubits W) : Qubits W :=
  WithLp.toLp 2 fun z => if z q = b then φ.ofLp z else 0

private theorem bitProj_apply {W : ℕ} (q : Fin W) (b : Bool) (φ : Qubits W) (z : Fin W → Bool) :
    (bitProj q b φ).ofLp z = if z q = b then φ.ofLp z else 0 :=
  rfl

private theorem bitProj_comm {W : ℕ} (q₁ q₂ : Fin W) (b₁ b₂ : Bool) (φ : Qubits W) :
    bitProj q₁ b₁ (bitProj q₂ b₂ φ) = bitProj q₂ b₂ (bitProj q₁ b₁ φ) := by
  ext z
  simp only [bitProj_apply]
  by_cases h1 : z q₁ = b₁ <;> by_cases h2 : z q₂ = b₂ <;> simp [h1, h2]

private theorem norm_sq_bitProj_add_compl {W : ℕ} (q : Fin W) (φ : Qubits W) :
    ‖bitProj q true φ‖ ^ 2 + ‖bitProj q false φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases h : z q <;> simp [bitProj_apply, h]

/-- A placed gate whose wires avoid qubit `q` commutes with `bitProj q b`. -/
private theorem placedGate_eval_bitProj {W : ℕ} (g : PlacedGate W) (q : Fin W) (b : Bool)
    (hq : ∀ i, g.wires i ≠ q) (φ : Qubits W) :
    g.eval (bitProj q b φ) = bitProj q b (g.eval φ) := by
  ext y
  have hnot : ¬∃ i, g.wires i = q := fun ⟨i, hi⟩ => hq i hi
  simp only [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct, bitProj_apply]
  by_cases hy : y q = b
  · rw [ite_eq_left hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [PlacedGate.matrix_apply]
    split_ifs with hagree hxb
    · rfl
    · exfalso; exact hxb ((hagree q hnot).symm.trans hy)
    · simp
    · simp
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [PlacedGate.matrix_apply]
    split_ifs with hagree hxb
    · exfalso; exact hy ((hagree q hnot).trans hxb)
    · simp
    · simp
    · simp

/-- A circuit whose placed gates all avoid qubit `q` commutes with `bitProj q b`. -/
private theorem circuit_eval_bitProj {W : ℕ} (C : Circuit W) (q : Fin W) (b : Bool)
    (hq : ∀ g ∈ C, ∀ i, g.wires i ≠ q) (φ : Qubits W) :
    C.eval (bitProj q b φ) = bitProj q b (C.eval φ) := by
  induction C generalizing φ with
  | nil => simp
  | cons g gs ih =>
    simp only [Circuit.eval_cons]
    rw [placedGate_eval_bitProj g q b (hq g (List.mem_cons_self ..)),
      ih (fun g' hg' => hq g' (List.mem_cons_of_mem _ hg'))]

/-- Whether a wire `q` belongs to the wire footprint of copy `r`: witness block
`[n + r * n, n + (r + 1) * n)` or ancilla block `[copyAncBase n r, copyAncBase n r + n + 3)`. -/
private def InCopyBlock (n r q : ℕ) : Prop :=
  (n + r * n ≤ q ∧ q < n + r * n + n) ∨
    (copyAncBase n r ≤ q ∧ q < copyAncBase n r + n + 3)

/-- If every target and control wire of a `GateCode` satisfies `P`, then every wire of its
placed gate satisfies `P`. -/
private theorem gateCode_toPlacedGate?_wires_mem {W : ℕ} {P : ℕ → Prop} (gc : GateCode)
    (pg : PlacedGate W) (hpg : gc.toPlacedGate? W = some pg)
    (hmem : ∀ w ∈ gc.2.1 :: gc.2.2, P w) (i : Fin pg.arity) : P (pg.wires i).val := by
  rcases gc with ⟨hflag, t, cs⟩
  cases hflag
  · rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩
    · simp only [GateCode.toPlacedGate?] at hpg
      split_ifs at hpg with ht
      · cases hpg
        fin_cases i
        exact hmem t (List.mem_cons_self ..)
    · simp only [GateCode.toPlacedGate?] at hpg
      split_ifs at hpg with hc
      · cases hpg
        fin_cases i
        · exact hmem c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · exact hmem t (List.mem_cons_self ..)
    · simp only [GateCode.toPlacedGate?] at hpg
      split_ifs at hpg with hc
      · cases hpg
        fin_cases i
        · exact hmem c1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · exact hmem c2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        · exact hmem t (List.mem_cons_self ..)
    · simp [GateCode.toPlacedGate?] at hpg
  · cases cs with
    | nil =>
      simp only [GateCode.toPlacedGate?] at hpg
      split_ifs at hpg with ht
      · cases hpg
        fin_cases i
        exact hmem t (List.mem_cons_self ..)
    | cons _ _ => simp [GateCode.toPlacedGate?] at hpg

/-- Every wire appearing in `GateCode.andCodes cs w0` belongs either to `cs` or to
`[w0, w0 + cs.length]`. -/
private theorem andCodes_wires_mem {P : ℕ → Prop} (cs : List ℕ) (w0 : ℕ)
    (hcs : ∀ c ∈ cs, P c) :
    ∀ g ∈ GateCode.andCodes cs w0, ∀ u ∈ g.2.1 :: g.2.2,
      P u ∨ (w0 ≤ u ∧ u ≤ w0 + cs.length) := by
  induction cs generalizing w0 with
  | nil =>
    intro g hg u hu
    obtain rfl := List.mem_singleton.mp hg
    simp only [List.mem_singleton] at hu
    subst hu
    right
    simp
  | cons c cs ih =>
    intro g hg u hu
    rcases List.mem_append.mp hg with hg | hg
    · rcases ih (w0 + 1) (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) g hg u hu with h | h
      · exact Or.inl h
      · right
        simp only [List.length_cons]
        omega
    · obtain rfl := List.mem_singleton.mp hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · right
        simp only [List.length_cons]
        omega
      · exact Or.inl (hcs u (List.mem_cons_self ..))
      · right
        simp only [List.length_cons]
        omega

/-- Every placed gate in `copyInstructions n r` acts strictly inside `InCopyBlock n r`. -/
private theorem copyInstructions_wires_in_block {n r : ℕ} (hn : 6 ≤ n) (_hr : r < 4)
    (U : UnitaryOracle) :
    ∀ g ∈ UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r),
      ∀ i, InCopyBlock n r (g.wires i).val := by
  set W := 10 * n + 18
  have hgate_mem (l : List GateCode) (pg : PlacedGate W)
      (hpg : pg ∈ UnitaryOracleCircuit.toCircuit W U
        (l.map fun g => UnitaryOracleGateCode.gate (false, g))) :
      ∃ gc ∈ l, gc.toPlacedGate? W = some pg := by
    rw [UnitaryOracleCircuit.toCircuit_map_gateCode, Circuit.ofCodes, List.mem_filterMap] at hpg
    exact hpg
  intro pg hpg i
  unfold copyInstructions at hpg
  rw [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_append,
    List.mem_append, List.mem_append] at hpg
  rcases hpg with (h1 | h2) | h3
  · obtain ⟨gc, hgc, hpg⟩ := hgate_mem _ pg h1
    refine gateCode_toPlacedGate?_wires_mem gc pg hpg (fun w hw => ?_) i
    simp only [copyHalfZeroTestCodes, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hgc
    rcases hgc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        all_goals first | exact Or.inl (by omega) | exact Or.inr (by omega)
  · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?] at h2
    split_ifs at h2 with hwf
    · obtain rfl := List.mem_singleton.mp h2
      have hlen : (copyWitnessWires n r).length = n := by simp [copyWitnessWires]
      have hi : i.val < (copyWitnessWires n r).length := i.isLt
      have hval_i : (((UnitaryOracleQueryCode.mk false none (copyWitnessWires n r)).toPlacedGate U
          hwf).wires i).val = (copyWitnessWires n r)[i.val]'hi := rfl
      have hget : (copyWitnessWires n r)[i.val]'hi = n + r * n + i.val := by
        simp only [copyWitnessWires, List.getElem_map, List.getElem_range]
      left
      rw [hval_i, hget]
      omega
    · cases h2
  · obtain ⟨gc, hgc, hpg⟩ := hgate_mem _ pg h3
    refine gateCode_toPlacedGate?_wires_mem gc pg hpg (fun w hw => ?_) i
    rcases List.mem_append.mp hgc with hgc | hgc
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hgc
      rw [List.mem_range] at hj
      simp only [List.mem_singleton] at hw
      subst hw
      exact Or.inl (by omega)
    · unfold copyZeroTestToOutCodes at hgc
      rcases List.mem_append.mp hgc with hgc | hgc
      · unfold GateCode.zeroTestCodes at hgc
        rcases List.mem_append.mp hgc with hgc | hgc
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hgc
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hj
          simp only [List.mem_singleton] at hw
          subst hw
          exact Or.inl (by omega)
        · have hmem := andCodes_wires_mem (P := fun u => n + r * n ≤ u ∧ u < n + r * n + n)
            (copyWitnessWires n r) (copyAncBase n r + 2) (fun c' hc' => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc'
              rw [List.mem_range] at hj
              omega) gc hgc w hw
          simp only [copyWitnessWires, List.length_map, List.length_range] at hmem
          rcases hmem with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
      · obtain rfl := List.mem_singleton.mp hgc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        all_goals exact Or.inr (by omega)

/-- Copy `r` ancillas `[copyAncBase n r, copyAncBase n r + n + 3)` are all `false` in `φ`. -/
private def AncZero (n r : ℕ) (φ : Qubits (10 * n + 18)) : Prop :=
  ∀ z : Fin (10 * n + 18) → Bool,
    (∃ j : Fin (10 * n + 18), copyAncBase n r ≤ j.val ∧ j.val < copyAncBase n r + n + 3 ∧
      z j = true) → φ.ofLp z = 0

/-- Copy `r` commutes with `bitProj q b` for every qubit `q` outside `InCopyBlock n r`. -/
private theorem copyCircuit_comm_bitProj {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    (U : UnitaryOracle) (q : Fin (10 * n + 18)) (hq : ¬InCopyBlock n r q.val)
    (b : Bool) (φ : Qubits (10 * n + 18)) :
    (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval
        (bitProj q b φ) =
      bitProj q b
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ) :=
  circuit_eval_bitProj _ q b
    (fun g hg i hi => hq (hi ▸ copyInstructions_wires_in_block hn hr U g hg i)) φ

/-- When `r ≠ s` (`r, s < 4`), every wire in copy `s`'s ancilla block lies outside
`InCopyBlock n r`. -/
private theorem not_inCopyBlock_of_anc_ne {n r s q : ℕ} (hr : r < 4) (_hs : s < 4)
    (hrs : r ≠ s) (hq1 : copyAncBase n s ≤ q) (hq2 : q < copyAncBase n s + n + 3) :
    ¬InCopyBlock n r q := by
  intro hmem
  unfold InCopyBlock at hmem
  unfold copyAncBase at hmem hq1 hq2
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · omega
  · rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have : (r + 1) * (n + 3) ≤ s * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
      have : r * (n + 3) + (n + 3) ≤ s * (n + 3) := by linarith
      omega
    · have : (s + 1) * (n + 3) ≤ r * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
      have : s * (n + 3) + (n + 3) ≤ r * (n + 3) := by linarith
      omega

/-- Copy `r` preserves `AncZero n s` for every `s ≠ r` (`r, s < 4`). -/
private theorem copyCircuit_preserves_ancZero {n r s : ℕ} (hn : 6 ≤ n) (hr : r < 4) (hs : s < 4)
    (hrs : r ≠ s) (U : UnitaryOracle) {φ : Qubits (10 * n + 18)} (hφ : AncZero n s φ) :
    AncZero n s
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ) := by
  intro z ⟨j, hj1, hj2, hzj⟩
  have hnot := not_inCopyBlock_of_anc_ne hr hs hrs hj1 hj2
  have hproj0 : bitProj j true φ = 0 := by
    ext y
    simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs with hy
    · exact hφ y ⟨j, hj1, hj2, hy⟩
    · rfl
  have hcomm := copyCircuit_comm_bitProj hn hr U j hnot true φ
  rw [hproj0, map_zero] at hcomm
  have hz := congrArg (fun v : Qubits (10 * n + 18) => v.ofLp z) hcomm.symm
  simpa only [bitProj_apply, hzj, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] using hz

/-- Copy `r` preserves support on `z j = false` for any qubit `j` outside `InCopyBlock n r`. -/
private theorem copyCircuit_preserves_bit_false {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    (U : UnitaryOracle) (j : Fin (10 * n + 18)) (hj : ¬InCopyBlock n r j.val)
    {φ : Qubits (10 * n + 18)} (hφ : ∀ z, z j = true → φ.ofLp z = 0) :
    ∀ z, z j = true →
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval φ).ofLp z =
        0 := by
  intro z hzj
  have hproj0 : bitProj j true φ = 0 := by
    ext y
    simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs with hy
    · exact hφ y hy
    · rfl
  have hcomm := copyCircuit_comm_bitProj hn hr U j hj true φ
  rw [hproj0, map_zero] at hcomm
  have hz := congrArg (fun v : Qubits (10 * n + 18) => v.ofLp z) hcomm.symm
  simpa only [bitProj_apply, hzj, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] using hz

/-- Embedding of copy `r`'s `n` witness qubits `[n + r * n, n + (r + 1) * n)` into `10 * n + 18`. -/
private def copyWitnessEmb (n r : ℕ) (hr : r < 4) : Fin n ↪ Fin (10 * n + 18) :=
  blockEmb (n + r * n) (by
    have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    omega)

/-- Witness slice of `φ` on copy `r`'s witness register `W_r` for a fixed assignment `ext` to all
remaining qubits. -/
private noncomputable def copyWitnessSlice {n r : ℕ} (hr : r < 4) (φ : Qubits (10 * n + 18))
    (ext : {j : Fin (10 * n + 18) // ¬∃ i, copyWitnessEmb n r hr i = j} → Bool) : Qubits n :=
  WithLp.toLp 2 fun x => φ.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (x, ext))

private theorem sum_norm_sq_copyWitnessSlice {n r : ℕ} (hr : r < 4) (φ : Qubits (10 * n + 18)) :
    ∑ ext, ‖copyWitnessSlice hr φ ext‖ ^ 2 = ‖φ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, copyWitnessSlice]
  rw [← Fintype.sum_prod_type_right
    (f := fun p : (Fin n → Bool) × _ => ‖φ.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm p)‖ ^ 2)]
  exact Fintype.sum_equiv (splitEquiv (copyWitnessEmb n r hr)).symm _ _ fun _ => rfl

/-- Helper `Fin` index for `coin` of copy `r` (`r < 4`). -/
private def copyCoinFin (n r : ℕ) (hr : r < 4) : Fin (10 * n + 18) :=
  ⟨copyAncBase n r, by
    have : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
    simp only [copyAncBase]; omega⟩

/-- Helper `Fin` index for `out` of copy `r` (`r < 4`). -/
private def copyOutFin (n r : ℕ) (hr : r < 4) : Fin (10 * n + 18) :=
  ⟨copyAncBase n r + 1, by
    have : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
    simp only [copyAncBase]; omega⟩

/-- Steps 3–4 (oracle query `P_σ` + Hadamard tail) of copy `r` avoid every ancilla wire
`j ≥ copyAncBase n r`. -/
private theorem copyStep34_avoid {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    (j : Fin (10 * n + 18)) (hj : copyAncBase n r ≤ j.val) :
    ∀ g ∈ UnitaryOracleCircuit.toCircuit (10 * n + 18) U
        [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩] ++
        Circuit.ofCodes (10 * n + 18) (hadamardCodes (n + r * n + n / 2) (n - n / 2)),
      ∀ i, g.wires i ≠ j := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  intro g hg i hi
  have hval := congrArg Fin.val hi
  rw [List.mem_append] at hg
  rcases hg with h3 | h4
  · simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?] at h3
    split_ifs at h3 with hwf
    · obtain rfl := List.mem_singleton.mp h3
      have hlen : (copyWitnessWires n r).length = n := by simp [copyWitnessWires]
      have hi : i.val < (copyWitnessWires n r).length := i.isLt
      have hwi : (((UnitaryOracleQueryCode.mk false none (copyWitnessWires n r)).toPlacedGate U
          hwf).wires i).val = (copyWitnessWires n r)[i.val]'hi := rfl
      rw [hwi] at hval
      simp only [copyWitnessWires, List.getElem_map, List.getElem_range] at hval
      simp only [copyAncBase] at hj; omega
    · cases h3
  · rw [Circuit.ofCodes, List.mem_filterMap] at h4
    obtain ⟨gc, hgc, hpg⟩ := h4
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hgc
    rw [List.mem_range] at hk
    simp only [GateCode.toPlacedGate?] at hpg
    split_ifs at hpg with ht
    · cases hpg
      fin_cases i
      change n + r * n + n / 2 + k = j.val at hval
      simp only [copyAncBase] at hj; omega

/-- Step 5 (`copyZeroTestToOutCodes n r`) never writes to `coin`. -/
private theorem copyStep5_ne_coin (n r : ℕ) :
    ∀ g ∈ copyZeroTestToOutCodes n r, g.2.1 ≠ copyAncBase n r := by
  intro g hg
  unfold copyZeroTestToOutCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · unfold GateCode.zeroTestCodes at hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hj
      have : r * n ≤ r * (n + 3) := Nat.mul_le_mul_left r (by omega)
      simp only [copyAncBase]; omega
    · rcases g with ⟨hb, t, cs⟩
      have ht := GateCode.target_mem_andCodes hb t cs hg
      simp only [copyAncBase] at ht ⊢; omega
  · obtain rfl := List.mem_singleton.mp hg
    simp only [copyAncBase]; omega

private theorem copyStep5_unrun_coin {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    (y : Fin (10 * n + 18) → Bool) :
    GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y (copyCoinFin n r hr) =
      y (copyCoinFin n r hr) := by
  have hcl5 := isClassical_copyZeroTestToOutCodes hn hr
  have hrun := GateCode.readBit_classicalRun_of_forall_ne (copyStep5_ne_coin n r)
    (GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y)
  rw [GateCode.classicalRun_classicalUnrun hcl5,
    readBit_of_lt _ (by have := (copyCoinFin n r hr).isLt; simpa only [copyCoinFin] using this),
    readBit_of_lt _
      (by have := (copyCoinFin n r hr).isLt; simpa only [copyCoinFin] using this)] at hrun
  exact hrun.symm

/-- Split `copyInstructions n r` into steps 1–2 (coin flip + half-zero test), steps 3–4 (oracle
query + Hadamard tail), and step 5 (zero test to output). -/
private theorem copyInstructions_toCircuit_split {n r : ℕ} (hr : r < 4) (U : UnitaryOracle) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    UnitaryOracleCircuit.toCircuit W U (copyInstructions n r) =
      (Circuit.ofCodes W [(true, coin.val, [])] ++
          Circuit.ofCodes W (copyHalfZeroTestCodes (n + r * n) coin.val out.val)) ++
        ((UnitaryOracleCircuit.toCircuit W U
            [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩] ++
          Circuit.ofCodes W (hadamardCodes (n + r * n + n / 2) (n - n / 2))) ++
        Circuit.ofCodes W (copyZeroTestToOutCodes n r)) := by
  intro W coin out
  unfold copyInstructions
  simp only [UnitaryOracleCircuit.toCircuit_append, UnitaryOracleCircuit.toCircuit_map_gateCode,
    Circuit.ofCodes_append, List.append_assoc, coin, out, copyCoinFin, copyOutFin]

/-- The zero-test subcircuit of step 5 never writes to `out`. -/
private theorem copyStep5_zeroTest_ne_out {n r : ℕ} (hr : r < 4) :
    ∀ g ∈ GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2),
      g.2.1 ≠ copyAncBase n r + 1 := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  intro g hg
  unfold GateCode.zeroTestCodes at hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    simp only [copyAncBase]
    omega
  · rcases g with ⟨hb, t, cs⟩
    have ht := GateCode.target_mem_andCodes hb t cs hg
    simp only [copyAncBase] at ht ⊢
    omega

/-- When `z coin = false`, step 5 leaves the `out` qubit unchanged. -/
private theorem copyStep5_classicalRun_out_of_coin_false {n r : ℕ} (_hn : 6 ≤ n) (hr : r < 4)
    (z : Fin (10 * n + 18) → Bool) (hzc : z (copyCoinFin n r hr) = false) :
    GateCode.classicalRun (copyZeroTestToOutCodes n r) z (copyOutFin n r hr) =
      z (copyOutFin n r hr) := by
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  rw [copyZeroTestToOutCodes, GateCode.classicalRun_append, GateCode.classicalRun_cons,
    GateCode.classicalRun_nil]
  set u := GateCode.classicalRun
    (GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2)) z
  have hu_coin : readBit u (copyAncBase n r) = false := by
    have hne : ∀ g ∈ GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2),
        g.2.1 ≠ copyAncBase n r := fun g hg => copyStep5_ne_coin n r g (List.mem_append_left _ hg)
    rw [GateCode.readBit_classicalRun_of_forall_ne hne,
      readBit_of_lt _ (by
        have := (copyCoinFin n r hr).isLt
        simpa only [copyCoinFin] using this)]
    exact hzc
  have hu_out : readBit u (copyAncBase n r + 1) = readBit z (copyAncBase n r + 1) :=
    GateCode.readBit_classicalRun_of_forall_ne (copyStep5_zeroTest_ne_out hr) z
  have hout_lt : copyAncBase n r + 1 < 10 * n + 18 := by
    simp only [copyAncBase]
    omega
  have hstep := GateCode.readBit_classicalStep
    (false, copyAncBase n r + 1, [copyAncBase n r, copyAncBase n r + 2]) u (copyAncBase n r + 1)
  rw [readBit_of_lt _ hout_lt] at hstep
  simp only [GateCode.target_mk, GateCode.controls_mk,
    List.all_cons, List.all_nil, Bool.and_true, hu_coin, Bool.false_and,
    Bool.and_false, Bool.xor_false] at hstep
  exact hstep.trans (by rw [hu_out]; exact readBit_of_lt z hout_lt)

/-- Step 5 commutes with projecting onto `coin = false` and `out = true`. -/
private theorem copyStep5_comm_bitProj_coin_false_out_true {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    (v : Qubits (10 * n + 18)) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    bitProj coin false
      (bitProj out true ((Circuit.ofCodes W (copyZeroTestToOutCodes n r)).eval v)) =
      (Circuit.ofCodes W (copyZeroTestToOutCodes n r)).eval
        (bitProj coin false (bitProj out true v)) := by
  intro W coin out
  have hcl5 := isClassical_copyZeroTestToOutCodes hn hr
  ext y
  dsimp only [W]
  rw [bitProj_apply, bitProj_apply, Circuit.eval_ofCodes_apply hcl5,
    Circuit.eval_ofCodes_apply hcl5, bitProj_apply, bitProj_apply]
  set u := GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y
  have huc : u coin = y coin := copyStep5_unrun_coin hn hr y
  by_cases hyc : y coin = false
  · have huc' : u coin = false := huc.trans hyc
    have huo : u out = y out := by
      have hrun := copyStep5_classicalRun_out_of_coin_false hn hr u huc'
      rw [GateCode.classicalRun_classicalUnrun hcl5] at hrun
      exact hrun.symm
    rw [ite_eq_left hyc, ite_eq_left huc', huo]
  · have huc' : ¬u coin = false := huc ▸ hyc
    rw [ite_eq_right hyc, ite_eq_right huc']

/-- Squared amplitude after steps 1–2 on the `coin = false`, `out = true` branch. -/
private theorem copyStep12_norm_sq_false {n r : ℕ} (_hn : 6 ≤ n) (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (y : Fin (10 * n + 18) → Bool)
    (hyc : y (copyCoinFin n r hr) = false) (hyo : y (copyOutFin n r hr) = true) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    have hwBase_lt : n + r * n < W := by
      have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
      omega
    ‖((Circuit.ofCodes W (copyHalfZeroTestCodes (n + r * n) coin.val out.val)).eval
        ((Circuit.ofCodes W [(true, coin.val, [])]).eval φ)).ofLp y‖ ^ 2 =
      if y ⟨n + r * n, hwBase_lt⟩ = false then
        (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2
      else 0 := by
  intro W coin out hwBase_lt
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  let wBase := n + r * n
  have hco_ne : coin.val ≠ out.val := by
    simp only [coin, out, copyCoinFin, copyOutFin]
    omega
  have hwo_ne : wBase ≠ out.val := by
    simp only [wBase, out, copyOutFin, copyAncBase]
    omega
  have hwc_ne : wBase ≠ coin.val := by
    simp only [wBase, coin, copyCoinFin, copyAncBase]
    omega
  have hcl2 : GateCode.IsClassical W (copyHalfZeroTestCodes wBase coin.val out.val) :=
    isClassical_copyHalfZeroTestCodes hwBase_lt coin.isLt out.isLt hco_ne hwo_ne hwc_ne.symm
  rw [Circuit.eval_ofCodes_apply hcl2]
  set u := GateCode.classicalUnrun (copyHalfZeroTestCodes wBase coin.val out.val) y
  have hrun_u : GateCode.classicalRun (copyHalfZeroTestCodes wBase coin.val out.val) u = y :=
    GateCode.classicalRun_classicalUnrun hcl2 y
  obtain ⟨huo, hune⟩ := readBit_classicalRun_copyHalfZeroTestCodes (W := W)
    hwBase_lt coin.isLt out.isLt hco_ne hwo_ne hwc_ne.symm u
  rw [hrun_u, readBit_of_lt _ out.isLt, readBit_of_lt _ out.isLt, readBit_of_lt _ coin.isLt,
    readBit_of_lt _ hwBase_lt] at huo
  have hune_fin (q : Fin W) (hq : q ≠ out) : y q = u q := by
    have h := hune q.val (fun heq => hq (Fin.ext heq))
    rwa [hrun_u, readBit_of_lt _ q.isLt, readBit_of_lt _ q.isLt] at h
  have huc : u coin = false :=
    (hune_fin coin (fun h => hco_ne (congrArg Fin.val h))).symm.trans hyc
  have huw : u ⟨wBase, hwBase_lt⟩ = y ⟨wBase, hwBase_lt⟩ :=
    (hune_fin ⟨wBase, hwBase_lt⟩ (fun h => hwo_ne (congrArg Fin.val h))).symm
  rw [eval_singleHadamard_apply_false coin φ u huc]
  have hφ_upd : φ.ofLp (Function.update u coin true) = 0 :=
    hφ _ ⟨coin, by simp only [coin, copyCoinFin]; omega,
      by simp only [coin, copyCoinFin]; omega, Function.update_self ..⟩
  rw [hφ_upd, add_zero]
  cases hyw : y ⟨wBase, hwBase_lt⟩
  · simp only [↓reduceIte]
    have huo_f : u out = false := by
      rw [hyo, huc, huw, hyw] at huo
      cases h : u out <;> simp [h] at huo ⊢
    have hu_eq : u = Function.update y out false := by
      funext j
      by_cases hjo : j = out
      · subst hjo
        rw [huo_f, Function.update_self]
      · rw [Function.update_of_ne hjo, ← hune_fin j hjo]
    rw [hu_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  · simp only [Bool.true_eq_false, ↓reduceIte]
    have huo_t : u out = true := by
      rw [hyo, huc, huw, hyw] at huo
      cases h : u out <;> simp [h] at huo ⊢
    have hφ0 : φ.ofLp u = 0 :=
      hφ u ⟨out, by simp only [out, copyOutFin]; omega,
        by simp only [out, copyOutFin]; omega, huo_t⟩
    rw [hφ0, mul_zero, norm_zero, zero_pow two_ne_zero]

/-- Reindexing the `coin = false, out = true, wBase = false` sum by flipping `out` recovers
`(1 / 2) * ∑ z, if z wBase = false then ‖φ_z‖² else 0` whenever `AncZero n r φ`. -/
private theorem sum_coin_false_out_true_eq_half_sum {n r : ℕ} (_hn : 6 ≤ n) (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    have hwBase_lt : n + r * n < W := by
      have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
      omega
    ∑ y : Fin W → Bool,
      (if y coin = false ∧ y out = true ∧ y ⟨n + r * n, hwBase_lt⟩ = false then
        (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2 else 0) =
    (1 / 2 : ℝ) * ∑ z : Fin W → Bool,
      if z ⟨n + r * n, hwBase_lt⟩ = false then ‖φ.ofLp z‖ ^ 2 else 0 := by
  intro W coin out hwBase_lt
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv
    (Function.Involutive.toPerm (fun y : Fin W → Bool => Function.update y out (!y out))
      (fun y => by funext j; by_cases h : j = out <;> simp [h])) _ _ fun y => ?_
  change (if y coin = false ∧ y out = true ∧ y ⟨wBase, hwBase_lt⟩ = false then
      (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2 else 0) =
    (1 / 2 : ℝ) * (if Function.update y out (!y out) ⟨wBase, hwBase_lt⟩ = false then
      ‖φ.ofLp (Function.update y out (!y out))‖ ^ 2 else 0)
  have hne_c : coin ≠ out := fun h => by
    have hv := congrArg Fin.val h
    simp only [coin, out, copyCoinFin, copyOutFin] at hv
    omega
  have hne_w : (⟨wBase, hwBase_lt⟩ : Fin W) ≠ out := fun h => by
    have hv := congrArg Fin.val h
    simp only [out, copyOutFin, wBase, copyAncBase] at hv
    omega
  by_cases hyo : y out = true
  · have hupd : Function.update y out (!y out) = Function.update y out false := by
      rw [hyo]
      rfl
    rw [hupd, Function.update_of_ne hne_w]
    by_cases hyw : y ⟨wBase, hwBase_lt⟩ = false
    · by_cases hyc : y coin = false
      · rw [ite_eq_left ⟨hyc, hyo, hyw⟩, ite_eq_left hyw]
      · have hφ0 : φ.ofLp (Function.update y out false) = 0 :=
          hφ _ ⟨coin, by simp only [coin, copyCoinFin]; omega,
            by simp only [coin, copyCoinFin]; omega, by
              rw [Function.update_of_ne hne_c]
              exact Bool.eq_true_of_not_eq_false hyc⟩
        rw [ite_eq_right (fun h => hyc h.1), ite_eq_left hyw, hφ0, norm_zero,
          zero_pow two_ne_zero, mul_zero]
    · rw [ite_eq_right (fun h => hyw h.2.2), ite_eq_right hyw, mul_zero]
  · have hyo_f : y out = false := Bool.eq_false_iff.mpr hyo
    have hupd_t : Function.update y out (!y out) out = true := by
      rw [Function.update_self, hyo_f]
      rfl
    have hφ0 : φ.ofLp (Function.update y out (!y out)) = 0 :=
      hφ _ ⟨out, by simp only [out, copyOutFin]; omega,
        by simp only [out, copyOutFin]; omega, hupd_t⟩
    rw [ite_eq_right (fun h => hyo h.2.1)]
    by_cases hyw' : Function.update y out (!y out) ⟨wBase, hwBase_lt⟩ = false
    · rw [ite_eq_left hyw', hφ0, norm_zero, zero_pow two_ne_zero, mul_zero]
    · rw [ite_eq_right hyw', mul_zero]

/-- `coin = false` branch of a single copy: squared norm with `out = true` equals
`(1 / 2) * ∑ ext, ∑ x ∈ halfZero n, ‖(slice ext)_x‖²`. -/
private theorem copyCircuit_branch_false {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    ‖bitProj coin false (bitProj out true
      ((UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ))‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ ext, ∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2 := by
  intro W coin out
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  have hwBase_lt : wBase < W := by
    dsimp only [wBase, W]
    omega
  let cStep1 := Circuit.ofCodes W [(true, coin.val, [])]
  let cStep2 := Circuit.ofCodes W (copyHalfZeroTestCodes wBase coin.val out.val)
  let cStep3 := UnitaryOracleCircuit.toCircuit W U
    [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]
  let cStep4 := Circuit.ofCodes W (hadamardCodes (wBase + n / 2) (n - n / 2))
  let cStep5 := Circuit.ofCodes W (copyZeroTestToOutCodes n r)
  set ψ₂ := cStep2.eval (cStep1.eval φ)
  have hstep_norm :
      ‖bitProj coin false (bitProj out true
        ((UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ))‖ ^ 2 =
      ‖bitProj coin false (bitProj out true ψ₂)‖ ^ 2 := by
    have hrew : bitProj coin false (bitProj out true
        ((UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ)) =
        ((cStep3 ++ cStep4) ++ cStep5).eval (bitProj coin false (bitProj out true ψ₂)) := by
      have hψ2_eq : (cStep1 ++ cStep2).eval φ = ψ₂ := by simp only [ψ₂, Circuit.eval_append]
      rw [copyInstructions_toCircuit_split hr U, Circuit.eval_append, hψ2_eq, Circuit.eval_append,
        copyStep5_comm_bitProj_coin_false_out_true hn hr,
        ← circuit_eval_bitProj (cStep3 ++ cStep4) out true
          (copyStep34_avoid hn hr U out (by simp only [out, copyOutFin]; omega)),
        ← circuit_eval_bitProj (cStep3 ++ cStep4) coin false
          (copyStep34_avoid hn hr U coin (by simp only [coin, copyCoinFin]; omega)),
        ← Circuit.eval_append]
    rw [hrew, LinearIsometryEquiv.norm_map]
  rw [hstep_norm, EuclideanSpace.norm_sq_eq]
  have hrew_sum :
      ∑ y : Fin W → Bool, ‖(bitProj coin false (bitProj out true ψ₂)).ofLp y‖ ^ 2 =
        ∑ y : Fin W → Bool,
          if y coin = false ∧ y out = true ∧ y ⟨wBase, hwBase_lt⟩ = false then
            (1 / 2 : ℝ) * ‖φ.ofLp (Function.update y out false)‖ ^ 2
          else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [bitProj_apply]
    by_cases hyc : y coin = false
    · by_cases hyo : y out = true
      · rw [ite_eq_left hyc, ite_eq_left hyo, copyStep12_norm_sq_false hn hr hφ y hyc hyo]
        by_cases hyw : y ⟨wBase, hwBase_lt⟩ = false
        · rw [ite_eq_left hyw, ite_eq_left ⟨hyc, hyo, hyw⟩]
        · rw [ite_eq_right hyw, ite_eq_right (fun h => hyw h.2.2)]
      · rw [ite_eq_left hyc, ite_eq_right hyo, ite_eq_right (fun h => hyo h.2.1),
          norm_zero, zero_pow two_ne_zero]
    · rw [ite_eq_right hyc, ite_eq_right (fun h => hyc h.1), norm_zero, zero_pow two_ne_zero]
  rw [hrew_sum, sum_coin_false_out_true_eq_half_sum hn hr hφ]
  congr 1
  rw [← Fintype.sum_equiv (splitEquiv (copyWitnessEmb n r hr)).symm
    (fun p : (Fin n → Bool) × _ =>
      if (splitEquiv (copyWitnessEmb n r hr)).symm p ⟨wBase, by omega⟩ = false then
        ‖φ.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm p)‖ ^ 2 else 0)
    (fun z : Fin W → Bool => if z ⟨wBase, by omega⟩ = false then ‖φ.ofLp z‖ ^ 2 else 0)
    (fun _ => rfl), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ext _ => ?_
  have h0w : copyWitnessEmb n r hr ⟨0, by omega⟩ = ⟨wBase, by omega⟩ :=
    Fin.ext (by simp [copyWitnessEmb, blockEmb_apply_val, wBase])
  have hrew (x : Fin n → Bool) :
      ((splitEquiv (copyWitnessEmb n r hr)).symm (x, ext) ⟨wBase, by omega⟩ = false) ↔
        x ∈ halfZero n := by
    rw [← h0w, splitEquiv_symm_apply_wire, halfZero, mem_filter]
    simp only [mem_univ, true_and]
    exact ⟨fun h _ => h, fun h => h (by omega)⟩
  simp_rw [copyWitnessSlice, hrew]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- `coin = true` evaluation after steps 1–2 (`H` on `coin` and `copyHalfZeroTestCodes`). -/
private theorem copyStep12_apply_true {n r : ℕ} (_hn : 6 ≤ n) (hr : r < 4)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hzc : z (copyCoinFin n r hr) = true) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    ((Circuit.ofCodes W (copyHalfZeroTestCodes (n + r * n) coin.val out.val)).eval
      ((Circuit.ofCodes W [(true, coin.val, [])]).eval φ)).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * φ.ofLp (Function.update z coin false) := by
  intro W coin out
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  let wBase := n + r * n
  have hwBase_lt : wBase < W := by
    dsimp only [wBase, W]
    omega
  have hco_ne : coin.val ≠ out.val := by
    simp only [coin, out, copyCoinFin, copyOutFin]
    omega
  have hwo_ne : wBase ≠ out.val := by
    simp only [wBase, out, copyOutFin, copyAncBase]
    omega
  have hwc_ne : wBase ≠ coin.val := by
    simp only [wBase, coin, copyCoinFin, copyAncBase]
    omega
  have hcl2 : GateCode.IsClassical W (copyHalfZeroTestCodes wBase coin.val out.val) :=
    isClassical_copyHalfZeroTestCodes hwBase_lt coin.isLt out.isLt hco_ne hwo_ne hwc_ne.symm
  have hfix : GateCode.classicalRun (copyHalfZeroTestCodes wBase coin.val out.val) z = z := by
    obtain ⟨ho, hne⟩ := readBit_classicalRun_copyHalfZeroTestCodes (W := W)
      hwBase_lt coin.isLt out.isLt hco_ne hwo_ne hwc_ne.symm z
    funext j
    by_cases hjo : j = out
    · subst hjo
      rw [readBit_of_lt _ out.isLt, readBit_of_lt _ out.isLt, readBit_of_lt _ coin.isLt, hzc] at ho
      simpa only [Bool.not_true, Bool.false_and, Bool.xor_false] using ho
    · have h := hne j.val (fun heq => hjo (Fin.ext heq))
      rwa [readBit_of_lt _ j.isLt, readBit_of_lt _ j.isLt] at h
  have hunfix : GateCode.classicalUnrun (copyHalfZeroTestCodes wBase coin.val out.val) z = z := by
    conv_lhs => rw [← hfix]
    exact GateCode.classicalUnrun_classicalRun hcl2 z
  rw [Circuit.eval_ofCodes_apply hcl2, hunfix]
  set cStep1 := Circuit.ofCodes W [(true, coin.val, [])]
  set z0 := Function.update z coin false
  have hz0_c : z0 coin = false := Function.update_self ..
  have hz_eq : z = Function.update z0 coin true := by
    funext j
    by_cases hj : j = coin
    · subst hj
      rw [Function.update_self, hzc]
    · simp only [z0, Function.update_of_ne hj]
  have hwf1 : GateCode.WellFormed W (true, coin.val, []) := ⟨coin.isLt, rfl⟩
  have hket_z : (cStep1.eval (ket z)).ofLp z0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have h1 := eval_singleHadamard_apply_false coin (ket z) z0 hz0_c
    have hne : z0 ≠ z := fun h => by
      have hc := congrFun h coin
      rw [hz0_c, hzc] at hc
      cases hc
    rw [ket_apply, ite_eq_right hne, ← hz_eq, ket_apply, ite_eq_left rfl, zero_add, mul_one] at h1
    exact h1
  have hinner_eq : (cStep1.eval φ).ofLp z = inner ℂ (cStep1.eval (ket z)) φ := by
    have hrev := Circuit.eval_ofCodes_reverse (m := W) (gs := [(true, coin.val, [])])
      (fun g hg => by rw [List.mem_singleton.mp hg]; exact hwf1) φ
    rw [List.reverse_singleton] at hrev
    calc (cStep1.eval φ).ofLp z = inner ℂ (ket z) (cStep1.eval φ) := by
          simp [ket, EuclideanSpace.inner_single_left]
      _ = inner ℂ (cStep1.eval (ket z)) (cStep1.eval (cStep1.eval φ)) :=
          (LinearIsometryEquiv.inner_map_map _ _ _).symm
      _ = inner ℂ (cStep1.eval (ket z)) φ := by rw [hrev]
  rw [hinner_eq, PiLp.inner_apply, Finset.sum_eq_single z0]
  · simp only [RCLike.inner_apply', hket_z, Complex.conj_ofReal]
  · intro x _ hx
    by_cases hxc : x coin = false
    · have hvan : (cStep1.eval (ket z)).ofLp x = 0 := by
        rw [eval_singleHadamard_apply_false coin (ket z) x hxc, ket_apply, ket_apply]
        have h1 : x ≠ z := fun h => by
          rw [h, hzc] at hxc
          cases hxc
        have h2 : Function.update x coin true ≠ z := fun h => by
          apply hx
          funext j
          by_cases hj : j = coin
          · subst hj
            rw [hxc, hz0_c]
          · have hxj := congrFun h j
            simp only [z0, Function.update_of_ne hj] at hxj ⊢
            exact hxj
        simp [h1, h2]
      simp [hvan]
    · have hφ0 : φ.ofLp x = 0 :=
        hφ x ⟨coin, by simp only [coin, copyCoinFin]; omega,
          by simp only [coin, copyCoinFin]; omega, Bool.eq_true_of_not_eq_false hxc⟩
      simp [hφ0]
  · intro hm
    exact absurd (mem_univ z0) hm

/-- On any basis state with `coin = true` and zero post-coin ancillas, step 5 sets `out` to
`true` iff every witness bit of copy `r` is `false`. -/
private theorem copyStep5_classicalRun_out_iff_witness_zero {n r : ℕ} (_hn : 6 ≤ n) (hr : r < 4)
    (z : Fin (10 * n + 18) → Bool)
    (hsupp : z (copyCoinFin n r hr) = true ∧
      ∀ j : Fin (10 * n + 18), copyAncBase n r + 1 ≤ j.val →
        j.val < copyAncBase n r + n + 3 → z j = false) :
    GateCode.classicalRun (copyZeroTestToOutCodes n r) z (copyOutFin n r hr) = true ↔
      ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false := by
  let W := 10 * n + 18
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hr2 : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega)
  have hzero_anc (q : ℕ) (hq1 : copyAncBase n r + 2 ≤ q) (hq2 : q ≤ copyAncBase n r + 2 + n) :
      readBit z q = false := by
    have hqlt : q < W := by simp only [copyAncBase, W] at hq2 ⊢; omega
    rw [readBit_of_lt _ hqlt]
    exact hsupp.2 ⟨q, hqlt⟩ (by dsimp only; omega) (by dsimp only; omega)
  have hzt := GateCode.readBit_classicalRun_zeroTestCodes
    (m := W) (cs := copyWitnessWires n r) (w := copyAncBase n r + 2)
    (List.nodup_range.map fun _ _ h => by omega)
    (fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (hc : c ∈ (List.range n).map (fun i => n + r * n + i))
      rw [List.mem_range] at hj
      simp only [copyAncBase]
      omega)
    (by
      simp only [copyWitnessWires, List.length_map, List.length_range]
      unfold copyAncBase
      omega)
    z (by simpa only [copyWitnessWires, List.length_map, List.length_range] using hzero_anc)
  have hout_val : GateCode.classicalRun (copyZeroTestToOutCodes n r) z (copyOutFin n r hr) =
      (copyWitnessWires n r).all (fun c => !readBit z c) := by
    rw [copyZeroTestToOutCodes, GateCode.classicalRun_append, GateCode.classicalRun_cons,
      GateCode.classicalRun_nil]
    set u := GateCode.classicalRun
      (GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2)) z
    have hcoin_lt : copyAncBase n r < 10 * n + 18 := by simp only [copyAncBase]; omega
    have hout_lt : copyAncBase n r + 1 < 10 * n + 18 := by simp only [copyAncBase]; omega
    have hu_coin : readBit u (copyAncBase n r) = true := by
      have hne : ∀ g ∈ GateCode.zeroTestCodes (copyWitnessWires n r) (copyAncBase n r + 2),
          g.2.1 ≠ copyAncBase n r := fun g hg => copyStep5_ne_coin n r g (List.mem_append_left _ hg)
      rw [GateCode.readBit_classicalRun_of_forall_ne hne, readBit_of_lt _ hcoin_lt]
      exact hsupp.1
    have hu_out : readBit u (copyAncBase n r + 1) = false := by
      rw [GateCode.readBit_classicalRun_of_forall_ne (copyStep5_zeroTest_ne_out hr),
        readBit_of_lt _ hout_lt]
      exact hsupp.2 (copyOutFin n r hr) (by simp only [copyOutFin]; omega)
        (by simp only [copyOutFin]; omega)
    have hstep := GateCode.readBit_classicalStep
      (false, copyAncBase n r + 1, [copyAncBase n r, copyAncBase n r + 2]) u (copyAncBase n r + 1)
    rw [readBit_of_lt _ hout_lt] at hstep
    simp only [GateCode.target_mk, GateCode.controls_mk, hout_lt, true_and, decide_true,
      Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, hu_coin, hu_out,
      Bool.false_xor] at hstep
    exact hstep.trans hzt
  rw [hout_val, List.all_eq_true]
  constructor
  · intro hall i
    have h := hall _ (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩)
    rw [readBit_of_lt _ (by omega : n + r * n + i.val < W), Bool.not_eq_true'] at h
    have hfin : (⟨n + r * n + i.val, by omega⟩ : Fin W) = copyWitnessEmb n r hr i :=
      Fin.ext (by simp only [copyWitnessEmb, blockEmb_apply_val]; omega)
    rwa [← hfin]
  · intro hall c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
    rw [List.mem_range] at hj
    rw [readBit_of_lt _ (by omega : n + r * n + j < W), Bool.not_eq_true']
    have hfin : (⟨n + r * n + j, by omega⟩ : Fin W) = copyWitnessEmb n r hr ⟨j, hj⟩ :=
      Fin.ext (by simp only [copyWitnessEmb, blockEmb_apply_val]; omega)
    rw [hfin]
    exact hall ⟨j, hj⟩

/-- Step 5 (`copyZeroTestToOutCodes`) projects any state supported on `coin = true` and zero
post-coin ancillas onto the all-zero witness subspace with `out = true`. -/
private theorem copyStep5_norm_sq_out_true {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    (ψ₄ : Qubits (10 * n + 18))
    (hcoin : ∀ z, z (copyCoinFin n r hr) = false → ψ₄.ofLp z = 0)
    (hanc : ∀ z, (∃ j : Fin (10 * n + 18), copyAncBase n r + 1 ≤ j.val ∧
      j.val < copyAncBase n r + n + 3 ∧ z j = true) → ψ₄.ofLp z = 0) :
    let W := 10 * n + 18
    ‖bitProj (copyOutFin n r hr) true
      ((Circuit.ofCodes W (copyZeroTestToOutCodes n r)).eval ψ₄)‖ ^ 2 =
      ∑ z : Fin W → Bool,
        if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0 := by
  intro W
  let coin := copyCoinFin n r hr
  let out := copyOutFin n r hr
  have hcl5 := isClassical_copyZeroTestToOutCodes hn hr
  rw [EuclideanSpace.norm_sq_eq]
  have hrew_c5 (y : Fin W → Bool) :
      (bitProj (copyOutFin n r hr) true
        ((Circuit.ofCodes W (copyZeroTestToOutCodes n r)).eval ψ₄)).ofLp y =
        if y (copyOutFin n r hr) = true then
          ψ₄.ofLp (GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y)
        else 0 := by
    rw [bitProj_apply, Circuit.eval_ofCodes_apply hcl5]
  simp_rw [hrew_c5]
  refine (Fintype.sum_equiv
    ⟨GateCode.classicalRun (copyZeroTestToOutCodes n r),
     GateCode.classicalUnrun (copyZeroTestToOutCodes n r),
     GateCode.classicalUnrun_classicalRun hcl5,
     GateCode.classicalRun_classicalUnrun hcl5⟩
    (fun z => if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0)
    (fun y => ‖if y out = true then
      ψ₄.ofLp (GateCode.classicalUnrun (copyZeroTestToOutCodes n r) y) else 0‖ ^ 2)
    (fun z => ?_)).symm
  simp only [Equiv.coe_fn_mk, GateCode.classicalUnrun_classicalRun hcl5]
  by_cases hsupp : z coin = true ∧
      ∀ j : Fin W, copyAncBase n r + 1 ≤ j.val → j.val < copyAncBase n r + n + 3 → z j = false
  · have hiff := copyStep5_classicalRun_out_iff_witness_zero hn hr z hsupp
    by_cases hcond : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false
    · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]
    · rw [ite_eq_right (fun h => hcond (hiff.mp h)), ite_eq_right hcond, norm_zero,
        zero_pow two_ne_zero]
  · have hψ0 : ψ₄.ofLp z = 0 := by
      by_cases hzc : z coin = true
      · push Not at hsupp
        obtain ⟨j, hj1, hj2, hzj⟩ := hsupp hzc
        exact hanc z ⟨j, hj1, hj2, Bool.eq_true_of_not_eq_false hzj⟩
      · exact hcoin z (Bool.eq_false_iff.mpr hzc)
    rw [hψ0]
    split_ifs <;> simp

/-- Action of copy `r`'s arity-`n` forward permutation oracle query on an arbitrary state `v`. -/
private theorem copyStep3_eval_apply {n r : ℕ} (_hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (v : Qubits (10 * n + 18)) (y : Fin (10 * n + 18) → Bool) :
    ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U
        [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]).eval v).ofLp y =
      v.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm (y ∘ copyWitnessEmb n r hr),
          (splitEquiv (copyWitnessEmb n r hr) y).2)) := by
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have hwf3 : (UnitaryOracleQueryCode.mk false none (copyWitnessWires n r)).WellFormed
      (10 * n + 18) := by
    refine ⟨List.nodup_range.map (fun _ _ h => by omega), fun w hw => ?_, fun _ h => by cases h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    rw [List.mem_range] at hj
    omega
  have hlen : (copyWitnessWires n r).length = n := by simp [copyWitnessWires]
  simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
    UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hwf3, Circuit.eval_cons, Circuit.eval_nil,
    UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false, PlacedGate.eval, PlacedGate.matrix]
  have haux : ∀ (m : ℕ) (hm : m = n) (B : Fin m ↪ Fin (10 * n + 18))
      (_hB : B = (Fin.castOrderIso hm).toEmbedding.trans (copyWitnessEmb n r hr)),
      (unitaryEquiv (place B (U m)) v).ofLp y =
        v.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm
          (σ.symm (y ∘ copyWitnessEmb n r hr), (splitEquiv (copyWitnessEmb n r hr) y).2)) := by
    intro m hm B hB
    subst m
    subst hB
    have hBeq : (Fin.castOrderIso rfl).toEmbedding.trans (copyWitnessEmb n r hr) =
        copyWitnessEmb n r hr := by
      ext i
      rfl
    rw [hBeq, hUn, eval_place_ofPerm_apply]
  exact haux (copyWitnessWires n r).length hlen (UnitaryOracleQueryCode.targetEmb hwf3) (by
    ext i
    have hi : i.val < (copyWitnessWires n r).length := i.isLt
    change (copyWitnessWires n r)[i.val]'hi = i.val + (n + r * n)
    simp only [copyWitnessWires, List.getElem_map, List.getElem_range]
    omega)

/-- Per-tail-index summand identity for steps 3–4 (`P_σ` followed by Hadamard tail) on a basis
state with zero witness block and `coin = true`. -/
private theorem copyStep34_hadamard_term {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false)
    (hzc : z (copyCoinFin n r hr) = true) (v : Fin (n - n / 2) → Bool) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    let ψ₂ := (Circuit.ofCodes W (copyHalfZeroTestCodes (n + r * n) coin.val out.val)).eval
      ((Circuit.ofCodes W [(true, coin.val, [])]).eval φ)
    let cStep3 := UnitaryOracleCircuit.toCircuit W U
      [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]
    have htail_le : n + r * n + n / 2 + (n - n / 2) ≤ W := by
      have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
      omega
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) *
      (cStep3.eval (bitProj coin true ψ₂)).ofLp
        (glue (blockEmb (n + r * n + n / 2) htail_le) v z) =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp
          (σ.symm ((targetPrefixEquiv n).symm v).val)) := by
  intro W coin out ψ₂ cStep3 htail_le
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  have hsqrt_pow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) =
      (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) := by
    have hsp (k : ℕ) : Real.sqrt 2 ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (by positivity)]
    rw [← Complex.ofReal_pow, inv_pow, hsp]
  have hcoin_ne (i : Fin n) : copyWitnessEmb n r hr i ≠ coin := fun h => by
    have hv := congrArg Fin.val h
    simp only [copyWitnessEmb, blockEmb_apply_val, coin, copyCoinFin, copyAncBase] at hv
    omega
  have hcoin_sub : ¬∃ i : Fin n, copyWitnessEmb n r hr i = coin := fun ⟨i, hi⟩ => hcoin_ne i hi
  set yv := glue (blockEmb (wBase + n / 2) htail_le) v z
  rw [copyStep3_eval_apply hn hr hUn, bitProj_apply]
  have hyv_coin : yv coin = true := by
    have hnot (i : Fin (n - n / 2)) : blockEmb (wBase + n / 2) htail_le i ≠ coin := fun h => by
      have hv := congrArg Fin.val h
      simp only [blockEmb_apply_val, coin, copyCoinFin, wBase, copyAncBase] at hv
      omega
    dsimp only [yv]
    rw [glue_of_not _ _ _ hnot, hzc]
  have hpre_coin : (splitEquiv (copyWitnessEmb n r hr)).symm
      (σ.symm (yv ∘ copyWitnessEmb n r hr),
        (splitEquiv (copyWitnessEmb n r hr) yv).2) coin = true := by
    rw [splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub]
    exact hyv_coin
  rw [ite_eq_left hpre_coin, copyStep12_apply_true hn hr hφ _ hpre_coin, hsqrt_pow]
  have hyv_comp : yv ∘ copyWitnessEmb n r hr = ((targetPrefixEquiv n).symm v).val := by
    funext i
    simp only [Function.comp_apply, targetPrefixEquiv, Equiv.coe_fn_symm_mk, yv,
      glue_blockEmb_apply]
    have hvi : (copyWitnessEmb n r hr i).val = wBase + i.val := by
      simp only [copyWitnessEmb, blockEmb_apply_val, wBase]
      omega
    by_cases hi : i.val < n / 2
    · rw [dite_eq_right (by omega), dite_eq_left hi]
      exact hz_w i
    · rw [dite_eq_left (by omega), dite_eq_right hi]
      exact congrArg v (Fin.ext (by dsimp only; omega))
  have hupd_eq :
      Function.update ((splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm (yv ∘ copyWitnessEmb n r hr),
          (splitEquiv (copyWitnessEmb n r hr) yv).2)) coin false =
      (splitEquiv (copyWitnessEmb n r hr)).symm
        (σ.symm ((targetPrefixEquiv n).symm v).val,
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2) := by
    apply (splitEquiv (copyWitnessEmb n r hr)).injective
    apply Prod.ext
    · funext i
      simp only [splitEquiv_apply_fst, Function.comp_apply, Function.update_of_ne (hcoin_ne i),
        splitEquiv_symm_apply_wire, hyv_comp]
    · funext j
      simp only [splitEquiv_apply_snd, Equiv.apply_symm_apply]
      by_cases hjc : j.val = coin
      · rw [hjc, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hjc, Function.update_of_ne hjc,
          splitEquiv_symm_apply_of_not _ _ _ j.val j.property]
        refine glue_of_not _ _ _ fun i h => j.property ⟨⟨n / 2 + i.val, by omega⟩, ?_⟩
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [copyWitnessEmb, blockEmb_apply_val, wBase] at hv ⊢
        omega
  rw [hupd_eq]
  change (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp
          (σ.symm ((targetPrefixEquiv n).symm v).val)) = _
  ring

/-- Exact amplitude after steps 3–4 (`P_σ` + Hadamard tail) on a basis state whose witness block
is all `false` and whose `coin` bit is `true`. -/
private theorem copyStep34_apply_of_witness_zero {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) (z : Fin (10 * n + 18) → Bool)
    (hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false)
    (hzc : z (copyCoinFin n r hr) = true) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    let ψ₂ := (Circuit.ofCodes W (copyHalfZeroTestCodes (n + r * n) coin.val out.val)).eval
      ((Circuit.ofCodes W [(true, coin.val, [])]).eval φ)
    (((UnitaryOracleCircuit.toCircuit W U
        [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩] ++
      Circuit.ofCodes W (hadamardCodes (n + r * n + n / 2) (n - n / 2))).eval
        (bitProj coin true ψ₂))).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        inner ℂ (preimageState σ)
          (copyWitnessSlice hr φ
            (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2) := by
  intro W coin out ψ₂
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  let cStep3 := UnitaryOracleCircuit.toCircuit W U
    [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]
  have hstep4 := eval_hadamardTail_zero_apply (W := W) (n := n) (o := wBase) (by omega)
    (cStep3.eval (bitProj coin true ψ₂)) z (fun i => by
      have hfin : (⟨wBase + i.val, by omega⟩ : Fin W) = copyWitnessEmb n r hr i :=
        Fin.ext (by simp only [copyWitnessEmb, blockEmb_apply_val, wBase]; omega)
      rw [hfin]
      exact hz_w i)
  rw [Circuit.eval_append, hstep4]
  rw [show (∑ v : Fin (n - n / 2) → Bool,
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n - n / 2) *
        (cStep3.eval (bitProj coin true ψ₂)).ofLp
          (glue (blockEmb (wBase + n / 2) (by omega)) v z)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ∑ v : Fin (n - n / 2) → Bool,
        (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
          (copyWitnessSlice hr φ
            (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp
            (σ.symm ((targetPrefixEquiv n).symm v).val) by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => copyStep34_hadamard_term hn hr hUn hφ z hz_w hzc v]
  congr 1
  have hsum_pre :
      inner ℂ (preimageState σ)
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2) =
      ∑ x ∈ preimageSet σ, (((Real.sqrt ((2 : ℝ) ^ (n - n / 2)))⁻¹ : ℝ) : ℂ) *
        (copyWitnessSlice hr φ
          (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2).ofLp x := by
    rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ (preimageSet σ))
      (fun x _ hx => by simp [preimageState, subsetState_apply, hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [RCLike.inner_apply', preimageState, subsetState_apply, hx, ↓reduceIte,
      card_preimageSet, Nat.cast_pow, Nat.cast_ofNat, Complex.conj_ofReal]
  rw [hsum_pre, preimageSet, Finset.sum_map, ← Finset.sum_coe_sort (targetPrefix n)]
  exact Fintype.sum_equiv (targetPrefixEquiv n).symm _ _ fun _ => rfl

/-- On the `coin = true` branch, steps 3–4 preserve support on `coin = true` and zero post-coin
ancillas. -/
private theorem copyStep34_support_true {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4) (U : UnitaryOracle)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    let ψ₂ := (Circuit.ofCodes W (copyHalfZeroTestCodes (n + r * n) coin.val out.val)).eval
      ((Circuit.ofCodes W [(true, coin.val, [])]).eval φ)
    let ψ₄ := (UnitaryOracleCircuit.toCircuit W U
        [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩] ++
      Circuit.ofCodes W (hadamardCodes (n + r * n + n / 2) (n - n / 2))).eval
        (bitProj coin true ψ₂)
    (∀ z, z coin = false → ψ₄.ofLp z = 0) ∧
    (∀ z, (∃ j : Fin W, copyAncBase n r + 1 ≤ j.val ∧ j.val < copyAncBase n r + n + 3 ∧
      z j = true) → ψ₄.ofLp z = 0) := by
  intro W coin out ψ₂ ψ₄
  let cStep34 := UnitaryOracleCircuit.toCircuit W U
      [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩] ++
    Circuit.ofCodes W (hadamardCodes (n + r * n + n / 2) (n - n / 2))
  refine ⟨fun z hzc => ?_, fun z ⟨j, hj1, hj2, hzj⟩ => ?_⟩
  · have hcomm := circuit_eval_bitProj cStep34 coin false
      (copyStep34_avoid hn hr U coin (by simp only [coin, copyCoinFin]; omega))
      (bitProj coin true ψ₂)
    have h0 : bitProj coin false (bitProj coin true ψ₂) = 0 := by
      ext y
      simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
      cases y coin <;> simp
    rw [h0, map_zero] at hcomm
    have hz := congrArg (fun v : Qubits W => v.ofLp z) hcomm.symm
    simpa only [ψ₄, cStep34, bitProj_apply, hzc, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      using hz
  · have hproj0 : bitProj j true (bitProj coin true ψ₂) = 0 := by
      ext y
      simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
      by_cases hyj : y j = true
      · by_cases hyc : y coin = true
        · rw [ite_eq_left hyj, ite_eq_left hyc, copyStep12_apply_true hn hr hφ y hyc]
          have hne : j ≠ coin := fun h => by
            have hv := congrArg Fin.val h
            simp only [coin, copyCoinFin] at hv
            omega
          have hφ0 : φ.ofLp (Function.update y coin false) = 0 :=
            hφ _ ⟨j, by omega, hj2, by rw [Function.update_of_ne hne]; exact hyj⟩
          rw [hφ0, mul_zero]
        · simp [hyj, hyc]
      · simp [hyj]
    have hcomm := circuit_eval_bitProj cStep34 j true
      (copyStep34_avoid hn hr U j (by omega)) (bitProj coin true ψ₂)
    rw [hproj0, map_zero] at hcomm
    have hz := congrArg (fun v : Qubits W => v.ofLp z) hcomm.symm
    simpa only [ψ₄, cStep34, bitProj_apply, hzj, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
      using hz

/-- `coin = true` branch of a single copy: squared norm with `out = true` equals
`(1 / 2) * ∑ ext, ‖⟨preimageState σ, slice ext⟩‖²`. -/
private theorem copyCircuit_branch_true {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    let W := 10 * n + 18
    let coin := copyCoinFin n r hr
    let out := copyOutFin n r hr
    ‖bitProj coin true (bitProj out true
      ((UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ))‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ ext, ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2 := by
  intro W coin out
  have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  let wBase := n + r * n
  let cStep1 := Circuit.ofCodes W [(true, coin.val, [])]
  let cStep2 := Circuit.ofCodes W (copyHalfZeroTestCodes wBase coin.val out.val)
  let cStep3 := UnitaryOracleCircuit.toCircuit W U
    [UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n r⟩]
  let cStep4 := Circuit.ofCodes W (hadamardCodes (wBase + n / 2) (n - n / 2))
  let cStep5 := Circuit.ofCodes W (copyZeroTestToOutCodes n r)
  set ψ₂ := cStep2.eval (cStep1.eval φ)
  set ψ₄ := (cStep3 ++ cStep4).eval (bitProj coin true ψ₂)
  obtain ⟨hψ₄_coin_false, hψ₄_zero_anc⟩ := copyStep34_support_true hn hr U hφ
  have hψ_end_true :
      bitProj coin true ((UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ) =
        cStep5.eval ψ₄ := by
    have hcl5 := isClassical_copyZeroTestToOutCodes hn hr
    have hcomm5 : bitProj coin true (cStep5.eval ((cStep3 ++ cStep4).eval ψ₂)) =
        cStep5.eval (bitProj coin true ((cStep3 ++ cStep4).eval ψ₂)) := by
      ext y
      dsimp only [W, cStep5]
      rw [bitProj_apply, Circuit.eval_ofCodes_apply hcl5, Circuit.eval_ofCodes_apply hcl5,
        bitProj_apply, copyStep5_unrun_coin hn hr y]
    have hψ2_eq : (cStep1 ++ cStep2).eval φ = ψ₂ := by simp only [ψ₂, Circuit.eval_append]
    rw [copyInstructions_toCircuit_split hr U, Circuit.eval_append, hψ2_eq, Circuit.eval_append,
      hcomm5, ← circuit_eval_bitProj (cStep3 ++ cStep4) coin true
        (copyStep34_avoid hn hr U coin (by simp only [coin, copyCoinFin]; omega))]
  rw [bitProj_comm, hψ_end_true, copyStep5_norm_sq_out_true hn hr ψ₄ hψ₄_coin_false hψ₄_zero_anc]
  rw [← Fintype.sum_equiv (splitEquiv (copyWitnessEmb n r hr)).symm
    (fun p : (Fin n → Bool) × _ =>
      if ∀ i : Fin n, (splitEquiv (copyWitnessEmb n r hr)).symm p
          (copyWitnessEmb n r hr i) = false then
        ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm p)‖ ^ 2 else 0)
    (fun z : Fin W → Bool =>
      if ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false then ‖ψ₄.ofLp z‖ ^ 2 else 0)
    (fun _ => rfl), Fintype.sum_prod_type_right]
  have hzero_only (ext : _) :
      ∑ x : Fin n → Bool,
        (if ∀ i : Fin n, (splitEquiv (copyWitnessEmb n r hr)).symm (x, ext)
            (copyWitnessEmb n r hr i) = false then
          ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (x, ext))‖ ^ 2 else 0) =
      ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext))‖ ^ 2 := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp [splitEquiv_symm_apply_wire]
    · intro x _ hx
      have hne : ¬∀ i : Fin n, x i = false := fun hall => hx (funext hall)
      simp [splitEquiv_symm_apply_wire, hne]
    · intro hm
      exact absurd (mem_univ _) hm
  simp_rw [hzero_only]
  have hcoin_sub : ¬∃ i : Fin n, copyWitnessEmb n r hr i = coin := fun ⟨i, hi⟩ => by
    have hv := congrArg Fin.val hi
    simp only [copyWitnessEmb, blockEmb_apply_val, coin, copyCoinFin, copyAncBase] at hv
    omega
  let cIdx : {j : Fin W // ¬∃ i, copyWitnessEmb n r hr i = j} := ⟨coin, hcoin_sub⟩
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv
    (Function.Involutive.toPerm (fun ext => Function.update ext cIdx (!ext cIdx))
      (fun ext => by funext j; by_cases h : j = cIdx <;> simp [h])) _ _ fun ext => ?_
  change ‖ψ₄.ofLp ((splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext))‖ ^ 2 =
    (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ)
      (copyWitnessSlice hr φ (Function.update ext cIdx (!ext cIdx)))‖ ^ 2
  set z := (splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext)
  have hz_w : ∀ i : Fin n, z (copyWitnessEmb n r hr i) = false := fun i =>
    splitEquiv_symm_apply_wire _ _ _ i
  have hzc : z coin = ext cIdx := splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub
  cases hec : ext cIdx
  · rw [hψ₄_coin_false z (hzc.trans hec), norm_zero, zero_pow two_ne_zero]
    have hslice0 : copyWitnessSlice hr φ (Function.update ext cIdx true) = 0 := by
      ext x
      simp only [copyWitnessSlice, WithLp.ofLp_zero, Pi.zero_apply]
      exact hφ _ ⟨coin, by simp only [coin, copyCoinFin]; omega,
        by simp only [coin, copyCoinFin]; omega, by
          rw [splitEquiv_symm_apply_of_not _ _ _ coin hcoin_sub, Function.update_self]⟩
    simp [hslice0]
  · rw [copyStep34_apply_of_witness_zero hn hr hUn hφ z hz_w (hzc.trans hec),
      Bool.not_true, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    have hupd : (splitEquiv (copyWitnessEmb n r hr) (Function.update z coin false)).2 =
        Function.update ext cIdx false := by
      funext j
      simp only [splitEquiv_apply_snd]
      by_cases hj : j = cIdx
      · subst hj
        simp only [cIdx, Function.update_self]
      · have hjv : j.val ≠ coin := fun h => hj (Subtype.ext h)
        rw [Function.update_of_ne hjv, Function.update_of_ne hj]
        exact splitEquiv_symm_apply_of_not _ _ _ j.val j.property
    rw [hupd]

/-- Exact single-copy acceptance norm identity: on any state `φ` with `AncZero n r φ` and any
oracle `U` with `U n = Gate.ofPerm σ`, the squared norm of `bitProj out_r true (copy_r φ)` equals
`∑ ext, (1/2) ∑_{x ∈ halfZero n} ‖(slice ext)_x‖² + (1/2) |⟨preimageState σ, slice ext⟩|²`. -/
private theorem copyCircuit_accept_norm_sq {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    let W := 10 * n + 18
    let out : Fin W := copyOutFin n r hr
    ‖bitProj out true ((UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ)‖ ^ 2 =
      ∑ ext,
        ((1 / 2 : ℝ) * (∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2) +
         (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2) := by
  intro W out
  rw [← norm_sq_bitProj_add_compl (copyCoinFin n r hr),
    copyCircuit_branch_true hn hr hUn hφ, copyCircuit_branch_false hn hr U hφ,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ext _ => by ring

/-- Single-copy soundness on any NO permutation `σ`: applying copy `r` and projecting onto
`out_r = true` shrinks squared norm by at least `3 / 4`, for any `φ` with `AncZero n r φ`. -/
private theorem copyCircuit_soundness_norm_sq {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hno : IsNoPreimagePerm σ) {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ) :
    let W := 10 * n + 18
    let out : Fin W := copyOutFin n r hr
    ‖bitProj out true ((UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ)‖ ^ 2 ≤
      (3 / 4 : ℝ) * ‖φ‖ ^ 2 := by
  intro W out
  rw [copyCircuit_accept_norm_sq hn hr hUn hφ]
  calc ∑ ext,
          ((1 / 2 : ℝ) * (∑ x ∈ halfZero n, ‖(copyWitnessSlice hr φ ext).ofLp x‖ ^ 2) +
           (1 / 2 : ℝ) * ‖inner ℂ (preimageState σ) (copyWitnessSlice hr φ ext)‖ ^ 2)
      ≤ ∑ ext, (3 / 4 : ℝ) * ‖copyWitnessSlice hr φ ext‖ ^ 2 :=
        Finset.sum_le_sum fun ext _ => singleCopy_soundness_bound hno _
    _ = (3 / 4 : ℝ) * ∑ ext, ‖copyWitnessSlice hr φ ext‖ ^ 2 := (Finset.mul_sum ..).symm
    _ = (3 / 4 : ℝ) * ‖φ‖ ^ 2 := by rw [sum_norm_sq_copyWitnessSlice]

/-- Single-copy completeness on any YES permutation `σ`: if every witness slice of `φ` on copy
`r` is a scalar multiple of `preimageState σ` (and `AncZero n r φ`), then copy `r` sets
`out_r = true` with probability `1`. -/
private theorem copyCircuit_completeness_bitProj {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hyes : IsYesPreimagePerm σ) {φ : Qubits (10 * n + 18)} (hφ : AncZero n r φ)
    (hslice : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ ext = c • preimageState σ) :
    let W := 10 * n + 18
    let out : Fin W := copyOutFin n r hr
    bitProj out false ((UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ) = 0 := by
  intro W out
  set ψ := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n r)).eval φ
  have hnorm_eq : ‖bitProj out true ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [LinearIsometryEquiv.norm_map, copyCircuit_accept_norm_sq hn hr hUn hφ,
      ← sum_norm_sq_copyWitnessSlice hr φ]
    refine Finset.sum_congr rfl fun ext _ => ?_
    obtain ⟨c, hc⟩ := hslice ext
    rw [hc]
    have hnorm_c : ‖c • preimageState σ‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_smul, norm_preimageState, mul_one]
    have hinner : ‖inner ℂ (preimageState σ) (c • preimageState σ)‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_preimageState]
      simp
    have hhalf : ∑ x ∈ halfZero n, ‖(c • preimageState σ).ofLp x‖ ^ 2 = ‖c‖ ^ 2 := by
      have hcompl0 : ∑ x ∈ (halfZero n)ᶜ, ‖(c • preimageState σ).ofLp x‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hnot : x ∉ preimageSet σ := fun hmem =>
          (Finset.mem_compl.mp hx) (hyes hmem)
        simp [preimageState, subsetState_apply, hnot]
      have htot := Finset.sum_add_sum_compl (halfZero n)
        (fun x => ‖(c • preimageState σ).ofLp x‖ ^ 2)
      rw [hcompl0, add_zero, ← EuclideanSpace.norm_sq_eq, hnorm_c] at htot
      exact htot
    rw [hnorm_c, hinner, hhalf]
    ring
  have hzero_sq : ‖bitProj out false ψ‖ ^ 2 = 0 := by
    have hadd := norm_sq_bitProj_add_compl out ψ
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero_sq)

/-- 4-copy tensor-product witness state `|S⟩^{⊗ 4} : Qubits (4 * n)`. -/
private noncomputable def fourCopyWitness {n : ℕ} (S : Finset (Fin n → Bool)) : Qubits (4 * n) :=
  WithLp.toLp 2 fun z =>
    ∏ r : Fin 4, (subsetState S).ofLp (fun i : Fin n => z ⟨r.val * n + i.val, by
      have : r.val * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
      omega⟩)

private theorem norm_fourCopyWitness {n : ℕ} (hn : 0 < n) {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) :
    ‖fourCopyWitness S‖ = 1 := by
  let eqv : (Fin (4 * n) → Bool) ≃ (Fin 4 → Fin n → Bool) :=
    { toFun := fun z r i => z ⟨r.val * n + i.val, by
        have : r.val * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
        omega⟩
      invFun := fun f j =>
        f ⟨j.val / n, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩ ⟨j.val % n, Nat.mod_lt j.val hn⟩
      left_inv := fun z => by
        funext j
        exact congrArg z (Fin.ext (by
          dsimp only
          have := Nat.div_add_mod j.val n
          linarith [mul_comm (j.val / n) n]))
      right_inv := fun f => by
        funext r i
        have hdiv : (r.val * n + i.val) / n = r.val := by
          rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
        have hmod : (r.val * n + i.val) % n = i.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
        simp only [hdiv, hmod, Fin.eta] }
  have hsq : ‖fourCopyWitness S‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hre := Fintype.sum_equiv eqv
      (fun z => ‖(fourCopyWitness S).ofLp z‖ ^ 2)
      (fun f : Fin 4 → Fin n → Bool => ∏ r : Fin 4, ‖(subsetState S).ofLp (f r)‖ ^ 2)
      (fun z => by
        simp only [fourCopyWitness, eqv, Equiv.coe_fn_mk, norm_prod, Finset.prod_pow])
    rw [hre,
      ← Fintype.prod_sum (fun (_ : Fin 4) (x : Fin n → Bool) => ‖(subsetState S).ofLp x‖ ^ 2)]
    have h1 : ∑ x : Fin n → Bool, ‖(subsetState S).ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_subsetState hS, one_pow]
    simp only [h1, Finset.prod_const_one]
  nlinarith [norm_nonneg (fourCopyWitness S)]

/-- Helper transport for `subsetPreimageVerifier.acceptProb` when `6 ≤ x.length`. -/
private theorem subsetPreimageVerifier_acceptProb_eq_of_ge {U : UnitaryOracle}
    (x : List Bool) (hx : 6 ≤ x.length)
    (w : Qubits (subsetPreimageVerifier.description x.length).witnessLength) :
    let n := x.length
    let W := 10 * n + 18
    let hw : (subsetPreimageVerifier.description n).witnessLength = 4 * n := by
      change (preimageVerifierDesc n).witnessLength = 4 * n
      unfold preimageVerifierDesc
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    let ψ : Qubits (4 * n) := WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast hw)
    subsetPreimageVerifier.acceptProb U x w =
      measureProb
        ((UnitaryOracleCircuit.toCircuit W U (preimageVerifierInstructions n)).eval
          (embedState (blockEmb n (by omega : n + 4 * n ≤ W)) (inputState W x) ψ))
        (accepting W) := by
  intro n W hw ψ
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState UniformUnitaryOracleVerifierFamily.witnessQubits
  have haux :
      ∀ (D : UnitaryOracleCircuitDescription)
        (hD : D = { width := W, witnessLength := 4 * n,
                    instructions := preimageVerifierInstructions n })
        (hwf : D.WellFormed n) (w' : Qubits D.witnessLength)
        (hw' : ∀ z : Fin (4 * n) → Bool, ψ.ofLp z = w'.ofLp (z ∘ Fin.cast (by rw [hD]))),
        measureProb
          ((UnitaryOracleCircuit.toCircuit D.width U D.instructions).eval
            (embedState (blockEmb n hwf.input_le) (inputState D.width x) w'))
          (accepting D.width) =
        measureProb
          ((UnitaryOracleCircuit.toCircuit W U (preimageVerifierInstructions n)).eval
            (embedState (blockEmb n (by omega : n + 4 * n ≤ W)) (inputState W x) ψ))
          (accepting W) := by
    intro D hD hwf w' hw'
    subst hD
    have hweq : w' = ψ := by ext z; exact (hw' z).symm
    rw [hweq]
  exact haux (subsetPreimageVerifier.description n)
    (by
      change preimageVerifierDesc n = _
      unfold preimageVerifierDesc
      rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (subsetPreimageVerifier.wellFormed n) w (fun _ => rfl)

private theorem preimagePrefix_eval {n : ℕ} (x : List Bool) (ψ : Qubits (4 * n)) :
    let W := 10 * n + 18
    let e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
    let s₁ := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState W x)
    (Circuit.ofCodes W (preimageCheckAllTrueCodes n)).eval (embedState e4 (inputState W x) ψ) =
      embedState e4 s₁ ψ := by
  intro W e4 s₁
  have hht : ∀ g ∈ preimageCheckAllTrueCodes n, ∀ i : Fin (4 * n), (e4 i : ℕ) ≠ g.2.1 := by
    intro g hg i
    simp only [e4, blockEmb_apply_val]
    rcases List.mem_cons.mp hg with rfl | hg
    · dsimp only; omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj; dsimp only; omega
  have hhc : ∀ g ∈ preimageCheckAllTrueCodes n, ∀ i : Fin (4 * n), (e4 i : ℕ) ∉ g.2.2 := by
    intro g hg i
    simp only [e4, blockEmb_apply_val]
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  exact Circuit.eval_ofCodes_embedState (isClassical_preimageCheckAllTrueCodes n) e4 e4
    (inputState W x) s₁ (fun z => GateCode.classicalRun_glue e4 hht hhc z _) ψ

private theorem preimagePrefix_bit_false {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) (j : Fin (10 * n + 18)) (hj : 6 * n < j.val) :
    let W := 10 * n + 18
    let e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
    let s₁ := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState W x)
    ∀ z, z j = true → (embedState e4 s₁ ψ).ofLp z = 0 := by
  intro W e4 s₁ z hzj
  obtain ⟨_, _, hhigh⟩ := classicalRun_preimageCheckAllTrueCodes n x hx
  rw [embedState_apply]
  split_ifs with hagree
  · exfalso
    have hnot : ∀ i : Fin (4 * n), e4 i ≠ j := fun i hi => by
      have := congrArg Fin.val hi; simp only [e4, blockEmb_apply_val] at this; omega
    have h1 := hagree j hnot
    have h2 := hhigh j.val hj
    rw [readBit_of_lt _ j.isLt] at h2
    have h2' : s₁ j = false := by simpa only [s₁, Fin.eta] using h2
    rw [h1, h2'] at hzj; cases hzj
  · rfl

private theorem preimagePrefix_ancZero {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) (r : ℕ) :
    let W := 10 * n + 18
    let e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
    let s₁ := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState W x)
    AncZero n r (embedState e4 s₁ ψ) := fun z ⟨j, hj1, _, hzj⟩ =>
  preimagePrefix_bit_false hx ψ j (by simp only [copyAncBase] at hj1; omega) z hzj

private theorem preimagePrefix_bit_6n {n : ℕ} {x : List Bool} (hx : x.length = n)
    (ψ : Qubits (4 * n)) {b : Bool} (hb : x.all id = b) :
    let W := 10 * n + 18
    let e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
    let s₁ := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState W x)
    ∀ z, z ⟨6 * n, by omega⟩ = !b → (embedState e4 s₁ ψ).ofLp z = 0 := by
  intro W e4 s₁ z hzj
  obtain ⟨h6n, _, _⟩ := classicalRun_preimageCheckAllTrueCodes n x hx
  rw [embedState_apply]
  split_ifs with hagree
  · exfalso
    have hnot : ∀ i : Fin (4 * n), e4 i ≠ ⟨6 * n, by omega⟩ := fun i hi => by
      have := congrArg Fin.val hi; simp only [e4, blockEmb_apply_val] at this; omega
    have h1 := hagree ⟨6 * n, by omega⟩ hnot
    rw [hb, readBit_of_lt _ (by omega : 6 * n < W)] at h6n
    have h6n' : s₁ ⟨6 * n, by omega⟩ = b := h6n
    rw [h1, h6n'] at hzj
    cases b <;> cases hzj
  · rfl

private theorem not_inCopyBlock_out {n r s : ℕ} (hr : r < 4) (hs : s < 4) (hrs : r ≠ s) :
    ¬InCopyBlock n r (copyAncBase n s + 1) :=
  not_inCopyBlock_of_anc_ne hr hs hrs (by omega) (by omega)

private theorem not_inCopyBlock_6n {n r : ℕ} (hr : r < 4) : ¬InCopyBlock n r (6 * n) := by
  intro hmem; unfold InCopyBlock at hmem; unfold copyAncBase at hmem
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega); omega

private theorem not_inCopyBlock_fb {n r j : ℕ} (hr : r < 4) (_hj : j < 4) :
    ¬InCopyBlock n r (10 * n + 13 + j) := by
  intro hmem; unfold InCopyBlock at hmem; unfold copyAncBase at hmem
  have : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  have : r * (n + 3) ≤ 3 * (n + 3) := Nat.mul_le_mul_right (n + 3) (by omega); omega

/-- Sequential evaluation of the four parallel verifier copies on a `(10 * n + 18)`-qubit state. -/
private noncomputable def evalFourCopies (n : ℕ) (U : UnitaryOracle)
    (φ : Qubits (10 * n + 18)) : Qubits (10 * n + 18) :=
  (UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 3)).eval
    ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 2)).eval
      ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 1)).eval
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n 0)).eval φ)))

private theorem preimageVerifier_eval_eq_finalAnd {n : ℕ} (U : UnitaryOracle) (x : List Bool)
    (ψ : Qubits (4 * n)) :
    let W := 10 * n + 18
    let e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
    let s₁ := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState W x)
    (UnitaryOracleCircuit.toCircuit W U (preimageVerifierInstructions n)).eval
        (embedState e4 (inputState W x) ψ) =
      (Circuit.ofCodes W (preimageFinalAndCodes n)).eval
        (evalFourCopies n U (embedState e4 s₁ ψ)) := by
  intro W e4 s₁
  have hpref : (Circuit.ofCodes W (preimageCheckAllTrueCodes n)).eval
      (embedState e4 (inputState W x) ψ) = embedState e4 s₁ ψ :=
    preimagePrefix_eval x ψ
  unfold preimageVerifierInstructions evalFourCopies
  simp only [UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append,
    UnitaryOracleCircuit.toCircuit_map_gateCode, hpref]
  dsimp only [W]

private theorem evalFourCopies_preserves_bit_false {n : ℕ} (hn : 6 ≤ n) (U : UnitaryOracle)
    (j : Fin (10 * n + 18)) (hj : ∀ r < 4, ¬InCopyBlock n r j.val)
    {φ : Qubits (10 * n + 18)} (hφ : ∀ z, z j = true → φ.ofLp z = 0) :
    ∀ z, z j = true → (evalFourCopies n U φ).ofLp z = 0 :=
  copyCircuit_preserves_bit_false hn (by omega) U j (hj 3 (by omega))
    (copyCircuit_preserves_bit_false hn (by omega) U j (hj 2 (by omega))
      (copyCircuit_preserves_bit_false hn (by omega) U j (hj 1 (by omega))
        (copyCircuit_preserves_bit_false hn (by omega) U j (hj 0 (by omega)) hφ)))

private theorem copyCircuit_preserves_bitProj_zero {n r : ℕ} (hn : 6 ≤ n) (hr : r < 4)
    (U : UnitaryOracle) (q : Fin (10 * n + 18)) (hq : ¬InCopyBlock n r q.val) (b : Bool)
    {ψ : Qubits (10 * n + 18)} (h0 : bitProj q b ψ = 0) :
    bitProj q b ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r)).eval ψ) =
      0 := by
  rw [← copyCircuit_comm_bitProj hn hr U q hq b ψ, h0, map_zero]

private theorem subsetPreimageVerifier_witnessLength_eq {n : ℕ} (hn : 6 ≤ n) :
    (subsetPreimageVerifier.description n).witnessLength = 4 * n := by
  change (preimageVerifierDesc n).witnessLength = 4 * n
  unfold preimageVerifierDesc
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem subsetPreimageVerifier_acceptProb_eq_of_len {n : ℕ} (hn : 6 ≤ n)
    (U : UnitaryOracle) (x : List Bool) (hlen : x.length = n)
    (w : Qubits (subsetPreimageVerifier.description x.length).witnessLength)
    (ψ : Qubits (4 * n))
    (hwlen : (subsetPreimageVerifier.description x.length).witnessLength = 4 * n)
    (hψ : ∀ z : Fin (4 * n) → Bool, ψ.ofLp z = w.ofLp (z ∘ Fin.cast hwlen)) :
    subsetPreimageVerifier.acceptProb U x w =
      measureProb
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (preimageVerifierInstructions n)).eval
          (embedState (blockEmb n (by omega : n + 4 * n ≤ 10 * n + 18))
            (inputState (10 * n + 18) x) ψ))
        (accepting (10 * n + 18)) := by
  have hlen6 : 6 ≤ x.length := hlen.symm ▸ hn
  rw [subsetPreimageVerifier_acceptProb_eq_of_ge x hlen6 w]
  have htransport :
      ∀ (m : ℕ) (hm : m = n) (y : List Bool) (_hy : y.length = m) (_hy6 : 6 ≤ y.length)
        (φ : Qubits (4 * m))
        (_hφ : ∀ z : Fin (4 * m) → Bool,
          φ.ofLp z = ψ.ofLp (z ∘ Fin.cast (congrArg (4 * ·) hm).symm)),
      measureProb
        ((UnitaryOracleCircuit.toCircuit (10 * m + 18) U (preimageVerifierInstructions m)).eval
          (embedState (blockEmb m (by omega : m + 4 * m ≤ 10 * m + 18))
            (inputState (10 * m + 18) y) φ))
        (accepting (10 * m + 18)) =
      measureProb
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (preimageVerifierInstructions n)).eval
          (embedState (blockEmb n (by omega : n + 4 * n ≤ 10 * n + 18))
            (inputState (10 * n + 18) y) ψ))
        (accepting (10 * n + 18)) := by
    intro m hm y _ _ φ hφ
    subst hm
    have heq : φ = ψ := by
      ext z
      exact hφ z
    rw [heq]
  exact htransport x.length hlen x rfl hlen6 _ fun z => by
    rw [hψ]
    exact congrArg w.ofLp rfl

/-- Every witness slice of `embedState e4 s₁ (fourCopyWitness S)` on copy `r` is a scalar multiple
of `preimageState σ` whenever `preimageSet σ = S`. -/
private theorem fourCopyWitness_slice_eq_smul {n r : ℕ} (hr : r < 4)
    {S : Finset (Fin n → Bool)} {σ : Equiv.Perm (Fin n → Bool)} (hpre : preimageSet σ = S)
    (s₁ : Fin (10 * n + 18) → Bool) (ext : _) :
    let W := 10 * n + 18
    let e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
    ∃ c : ℂ, copyWitnessSlice hr (embedState e4 s₁ (fourCopyWitness S)) ext =
      c • preimageState σ := by
  intro W e4
  have hpre_eq : preimageState σ = subsetState S := by rw [preimageState, hpre]
  rw [hpre_eq]
  have hr_mul (k : ℕ) (hk : k < 4) : k * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
  by_cases hag : ∀ j : Fin W, (¬∃ i : Fin (4 * n), e4 i = j) →
      (splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext) j = s₁ j
  · refine ⟨∏ r' ∈ (univ : Finset (Fin 4)).erase ⟨r, hr⟩,
      (subsetState S).ofLp (fun i : Fin n =>
        (splitEquiv (copyWitnessEmb n r hr)).symm (fun _ => false, ext)
          ⟨n + r'.val * n + i.val, by have := hr_mul r'.val r'.isLt; omega⟩), ?_⟩
    ext x'
    simp only [copyWitnessSlice, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, embedState_apply]
    have hagree' : AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (x', ext)) s₁ := by
      intro j hj
      have hj_not : ¬∃ i : Fin n, copyWitnessEmb n r hr i = j := by
        rintro ⟨i, rfl⟩
        apply hj ⟨r * n + i.val, by have := hr_mul r hr; omega⟩
        exact Fin.ext (by simp [e4, copyWitnessEmb, blockEmb_apply_val]; omega)
      rw [splitEquiv_symm_apply_of_not _ _ _ j hj_not]
      have h := hag j (fun ⟨i, hi⟩ => hj i hi)
      rwa [splitEquiv_symm_apply_of_not _ _ _ j hj_not] at h
    rw [ite_eq_left hagree']
    simp only [fourCopyWitness, Function.comp_apply]
    rw [← Finset.mul_prod_erase univ _ (mem_univ (⟨r, hr⟩ : Fin 4)), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun r' hr' => ?_
      have hrne : r'.val ≠ r := fun h => (Finset.mem_erase.mp hr').1 (Fin.ext h)
      refine congrArg (subsetState S).ofLp (funext fun i => ?_)
      have hidx : e4 ⟨r'.val * n + i.val, by have := hr_mul r'.val r'.isLt; omega⟩ =
          ⟨n + r'.val * n + i.val, by have := hr_mul r'.val r'.isLt; omega⟩ :=
        Fin.ext (by simp [e4, blockEmb_apply_val]; omega)
      rw [hidx]
      have hnot : ¬∃ k : Fin n, copyWitnessEmb n r hr k =
          ⟨n + r'.val * n + i.val, by have := hr_mul r'.val r'.isLt; omega⟩ := by
        rintro ⟨k, hk⟩
        have hval := congrArg Fin.val hk
        simp only [copyWitnessEmb, blockEmb_apply_val] at hval
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · have : (r'.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
          have : r'.val * n + n ≤ r * n := by linarith
          omega
        · have : (r + 1) * n ≤ r'.val * n := Nat.mul_le_mul_right n (by omega)
          have : r * n + n ≤ r'.val * n := by linarith
          omega
      rw [splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_symm_apply_of_not _ _ _ _ hnot]
    · refine congrArg (subsetState S).ofLp (funext fun i => ?_)
      have hidx : e4 ⟨r * n + i.val, by have := hr_mul r hr; omega⟩ = copyWitnessEmb n r hr i :=
        Fin.ext (by simp [e4, copyWitnessEmb, blockEmb_apply_val]; omega)
      rw [hidx, splitEquiv_symm_apply_wire]
  · refine ⟨0, ?_⟩
    ext x'
    simp only [copyWitnessSlice, zero_smul, WithLp.ofLp_zero, Pi.zero_apply, embedState_apply]
    have hdis' : ¬AgreeOff e4 ((splitEquiv (copyWitnessEmb n r hr)).symm (x', ext)) s₁ := by
      intro hagree'
      apply hag
      intro j hj
      have hj_not : ¬∃ i : Fin n, copyWitnessEmb n r hr i = j := by
        rintro ⟨i, rfl⟩
        apply hj ⟨⟨r * n + i.val, by have := hr_mul r hr; omega⟩,
          Fin.ext (by simp [e4, copyWitnessEmb, blockEmb_apply_val]; omega)⟩
      rw [splitEquiv_symm_apply_of_not _ _ _ j hj_not]
      have h := hagree' j (fun i hi => hj ⟨i, hi⟩)
      rwa [splitEquiv_symm_apply_of_not _ _ _ j hj_not] at h
    rw [ite_eq_right hdis']

/-- A single placed gate acting disjointly from copy `r`'s witness register preserves the property
that every witness slice on copy `r` is a scalar multiple of a fixed `n`-qubit state `u`. -/
private theorem placedGate_disjoint_preserves_slice {n r : ℕ} (hr : r < 4)
    (u : Qubits n) (g : PlacedGate (10 * n + 18))
    (hg : ∀ i k, g.wires i ≠ copyWitnessEmb n r hr k)
    {φ' : Qubits (10 * n + 18)} (hφ' : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ' ext = c • u) :
    ∀ ext, ∃ c : ℂ, copyWitnessSlice hr (g.eval φ') ext = c • u := by
  intro ext
  choose coeff hcoeff using hφ'
  let emb := copyWitnessEmb n r hr
  refine ⟨∑ ext', (g.matrix : Matrix _ _ ℂ)
    ((splitEquiv emb).symm (fun _ => false, ext))
    ((splitEquiv emb).symm (fun _ => false, ext')) * coeff ext', ?_⟩
  ext x
  simp only [copyWitnessSlice, PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Fintype.sum_equiv (splitEquiv emb)
    (fun z => (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (x, ext)) z * φ'.ofLp z)
    (fun p => (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (x, ext))
        ((splitEquiv emb).symm p) * φ'.ofLp ((splitEquiv emb).symm p))
    (fun z => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ext' _ => ?_
  rw [Finset.sum_eq_single x]
  · have hcomp (e : _) : (splitEquiv emb).symm (x, e) ∘ g.wires =
        (splitEquiv emb).symm (fun _ => false, e) ∘ g.wires := by
      funext i
      have hnot : ¬∃ k, emb k = g.wires i := fun ⟨k, hk⟩ => hg i k hk.symm
      rw [Function.comp_apply, Function.comp_apply,
        splitEquiv_symm_apply_of_not _ _ _ _ hnot, splitEquiv_symm_apply_of_not _ _ _ _ hnot]
    have hmat :
        (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (x, ext))
          ((splitEquiv emb).symm (x, ext')) =
        (g.matrix : Matrix _ _ ℂ) ((splitEquiv emb).symm (fun _ => false, ext))
          ((splitEquiv emb).symm (fun _ => false, ext')) := by
      rw [PlacedGate.matrix_apply, PlacedGate.matrix_apply, hcomp ext, hcomp ext']
      refine if_congr ⟨fun hall j hj => ?_, fun hall j hj => ?_⟩ rfl rfl
      · by_cases hje : ∃ k, emb k = j
        · obtain ⟨k, rfl⟩ := hje
          rw [splitEquiv_symm_apply_wire, splitEquiv_symm_apply_wire]
        · have := hall j hj
          rw [splitEquiv_symm_apply_of_not _ _ _ j hje,
            splitEquiv_symm_apply_of_not _ _ _ j hje] at this ⊢
          exact this
      · by_cases hje : ∃ k, emb k = j
        · obtain ⟨k, rfl⟩ := hje
          rw [splitEquiv_symm_apply_wire, splitEquiv_symm_apply_wire]
        · have := hall j hj
          rw [splitEquiv_symm_apply_of_not _ _ _ j hje,
            splitEquiv_symm_apply_of_not _ _ _ j hje] at this ⊢
          exact this
    have hval := congrArg (fun v : Qubits n => v.ofLp x) (hcoeff ext')
    simp only [copyWitnessSlice, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hval
    rw [hmat, hval, mul_assoc]
  · intro x' _ hx'
    rw [PlacedGate.matrix_apply]
    have hne : ¬∀ j, (¬∃ i, g.wires i = j) →
        (splitEquiv emb).symm (x, ext) j = (splitEquiv emb).symm (x', ext') j := by
      intro hall
      apply hx'
      funext k
      have hnot : ¬∃ i, g.wires i = emb k := fun ⟨i, hi⟩ => hg i k hi
      have h := hall (emb k) hnot
      rw [splitEquiv_symm_apply_wire, splitEquiv_symm_apply_wire] at h
      exact h.symm
    rw [ite_eq_right hne, zero_mul]
  · intro hm
    exact absurd (mem_univ x) hm

/-- Copy `r'` (`r' ≠ r`) preserves the witness-slice proportionality on copy `r`. -/
private theorem copyCircuit_preserves_slice {n r' r : ℕ} (hn : 6 ≤ n) (hr' : r' < 4) (hr : r < 4)
    (hne : r' ≠ r) (U : UnitaryOracle) (u : Qubits n) {ψ : Qubits (10 * n + 18)}
    (hψ : ∀ ext, ∃ c : ℂ, copyWitnessSlice hr ψ ext = c • u) :
    ∀ ext, ∃ c : ℂ,
      copyWitnessSlice hr
        ((UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r')).eval ψ) ext =
      c • u := by
  have hdisj : ∀ g ∈ UnitaryOracleCircuit.toCircuit (10 * n + 18) U (copyInstructions n r'),
      ∀ (i : Fin g.arity) (k : Fin n), g.wires i ≠ copyWitnessEmb n r hr k := by
    intro g hg i k heq
    have h1 := copyInstructions_wires_in_block hn hr' U g hg i
    rw [heq] at h1
    simp only [InCopyBlock, copyWitnessEmb, blockEmb_apply_val, copyAncBase] at h1
    have hr1 : r * n ≤ 3 * n := Nat.mul_le_mul_right n (by omega)
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (r' + 1) * n ≤ r * n := Nat.mul_le_mul_right n (by omega)
        have : r' * n + n ≤ r * n := by linarith
        omega
      · have : (r + 1) * n ≤ r' * n := Nat.mul_le_mul_right n (by omega)
        have : r * n + n ≤ r' * n := by linarith
        omega
    · omega
  suffices hcirc : ∀ (C : Circuit (10 * n + 18)),
      (∀ g ∈ C, ∀ i k, g.wires i ≠ copyWitnessEmb n r hr k) →
      ∀ (φ' : Qubits (10 * n + 18)),
        (∀ ext, ∃ c : ℂ, copyWitnessSlice hr φ' ext = c • u) →
        ∀ ext, ∃ c : ℂ, copyWitnessSlice hr (C.eval φ') ext = c • u from
    hcirc _ hdisj ψ hψ
  intro C
  induction C with
  | nil =>
    intro _ φ' hφ'
    simpa using hφ'
  | cons g gs ih =>
    intro hC φ' hφ'
    rw [Circuit.eval_cons]
    exact ih (fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')) _
      (placedGate_disjoint_preserves_slice hr u g (hC g (List.mem_cons_self ..)) hφ')

/-- When every copy output qubit and the all-true flag are supported on `true` and the four
final-AND scratch ancillas are supported on `false`, `preimageFinalAndCodes` accepts with
probability `1`. -/
private theorem preimageFinalAnd_measureProb_eq_one {n : ℕ} (hn : 6 ≤ n)
    {φ₄ : Qubits (10 * n + 18)} (hnorm : ‖φ₄‖ = 1)
    (houts : ∀ (r : ℕ) (hr : r < 4), bitProj (copyOutFin n r hr) false φ₄ = 0)
    (h6n : bitProj ⟨6 * n, by omega⟩ false φ₄ = 0)
    (hfb : ∀ (j : ℕ) (hj : j < 4), ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0) :
    measureProb ((Circuit.ofCodes (10 * n + 18) (preimageFinalAndCodes n)).eval φ₄)
      (accepting (10 * n + 18)) = 1 := by
  let W := 10 * n + 18
  set final := (Circuit.ofCodes W (preimageFinalAndCodes n)).eval φ₄
  have hnorm_final : ‖final‖ = 1 := by
    simp only [final, LinearIsometryEquiv.norm_map]
    exact hnorm
  have hcl_fin := isClassical_preimageFinalAndCodes hn
  have hfrom_proj (q : Fin W) (hq : bitProj q false φ₄ = 0) (z : Fin W → Bool)
      (hzq : z q = false) : φ₄.ofLp z = 0 := by
    have hz := congrArg (fun v : Qubits W => v.ofLp z) hq
    simpa only [bitProj_apply, hzq, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply] using hz
  have hvanish : ∀ y ∈ (accepting W)ᶜ, final.ofLp y = 0 := by
    intro y hy
    rw [Finset.mem_compl, mem_accepting (by omega : 0 < W)] at hy
    have hy0 : y ⟨0, by omega⟩ = false := Bool.eq_false_iff.mpr hy
    simp only [final]
    rw [Circuit.eval_ofCodes_apply hcl_fin]
    set z := GateCode.classicalUnrun (preimageFinalAndCodes n) y
    have hrun : GateCode.classicalRun (preimageFinalAndCodes n) z = y :=
      GateCode.classicalRun_classicalUnrun hcl_fin y
    by_cases hfbz : ∀ j < 4, readBit z (10 * n + 13 + j) = false
    · have h0 := readBit_preimageFinalAndCodes_zero hn z hfbz
      rw [hrun, hy0] at h0
      have hread_out (r : ℕ) (hr : r < 4) :
          readBit z (copyAncBase n r + 1) = z (copyOutFin n r hr) := by
        simpa only [copyOutFin] using readBit_of_lt z (copyOutFin n r hr).isLt
      by_cases hb6 : readBit z (6 * n) = true
      · by_cases hb0 : readBit z (copyAncBase n 0 + 1) = true
        · by_cases hb1 : readBit z (copyAncBase n 1 + 1) = true
          · by_cases hb2 : readBit z (copyAncBase n 2 + 1) = true
            · by_cases hb3 : readBit z (copyAncBase n 3 + 1) = true
              · simp [hb6, hb0, hb1, hb2, hb3] at h0
              · exact hfrom_proj (copyOutFin n 3 (by omega)) (houts 3 (by omega)) z
                  ((hread_out 3 (by omega)).symm.trans (Bool.eq_false_iff.mpr hb3))
            · exact hfrom_proj (copyOutFin n 2 (by omega)) (houts 2 (by omega)) z
                ((hread_out 2 (by omega)).symm.trans (Bool.eq_false_iff.mpr hb2))
          · exact hfrom_proj (copyOutFin n 1 (by omega)) (houts 1 (by omega)) z
              ((hread_out 1 (by omega)).symm.trans (Bool.eq_false_iff.mpr hb1))
        · exact hfrom_proj (copyOutFin n 0 (by omega)) (houts 0 (by omega)) z
            ((hread_out 0 (by omega)).symm.trans (Bool.eq_false_iff.mpr hb0))
      · exact hfrom_proj ⟨6 * n, by omega⟩ h6n z
          ((readBit_of_lt z (by omega : 6 * n < W)).symm.trans (Bool.eq_false_iff.mpr hb6))
    · push Not at hfbz
      obtain ⟨j, hj, hzj⟩ := hfbz
      exact hfb j hj z ((readBit_of_lt z (by omega : 10 * n + 13 + j < W)).symm.trans
        (Bool.eq_true_of_not_eq_false hzj))
  have hcompl0 : measureProb final (accepting W)ᶜ = 0 := by
    unfold measureProb
    exact Finset.sum_eq_zero fun y hy => by rw [hvanish y hy, norm_zero, zero_pow two_ne_zero]
  have hsum1 : measureProb final (accepting W) + measureProb final (accepting W)ᶜ = 1 := by
    rw [measureProb_compl, hnorm_final, one_pow]
    ring
  linarith

/-- **Exact completeness `= 1` for `subsetPreimageVerifier`**: on `x = 1^n` (`6 ≤ n`), if
`S ⊆ halfZero n` has size `2 ^ (n - n / 2)`, then the single `4n`-qubit witness `|S⟩^{⊗ 4}` is
accepted with exact probability `1` against **every** unitary oracle `U` with `U n = Gate.ofPerm σ`
and `preimageSet σ = S`. -/
theorem subsetPreimageVerifier_completeness {n : ℕ} (hn : 6 ≤ n)
    {S : Finset (Fin n → Bool)} (hS : S ⊆ halfZero n) (hcard : S.card = 2 ^ (n - n / 2)) :
    ∃ w : Qubits (subsetPreimageVerifier.description (List.replicate n true).length).witnessLength,
      ‖w‖ = 1 ∧
      ∀ (U : UnitaryOracle) (σ : Equiv.Perm (Fin n → Bool)),
        U n = Gate.ofPerm σ → preimageSet σ = S →
          subsetPreimageVerifier.acceptProb U (List.replicate n true) w = 1 := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hlen : (List.replicate n true).length = n := List.length_replicate
  have hwlen : (subsetPreimageVerifier.description (List.replicate n true).length).witnessLength =
      4 * n := hlen.symm ▸ subsetPreimageVerifier_witnessLength_eq hn
  let w :
      Qubits (subsetPreimageVerifier.description (List.replicate n true).length).witnessLength :=
    WithLp.toLp 2 fun z => (fourCopyWitness S).ofLp (z ∘ Fin.cast hwlen.symm)
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = ‖fourCopyWitness S‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv
        (Equiv.arrowCongr (Fin.castOrderIso hwlen).toEquiv (Equiv.refl Bool)) _ _ fun _ => rfl
    nlinarith [norm_nonneg w, norm_fourCopyWitness (by omega : 0 < n) hS_ne]
  refine ⟨w, hw_norm, fun U σ hUn hpre => ?_⟩
  rw [subsetPreimageVerifier_acceptProb_eq_of_len hn U (List.replicate n true) hlen w
      (fourCopyWitness S) hwlen (fun _ => rfl),
    preimageVerifier_eval_eq_finalAnd]
  set x := List.replicate n true
  set W := 10 * n + 18
  set e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
  set s₁ := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState W x)
  set φ₀ : Qubits W := embedState e4 s₁ (fourCopyWitness S)
  have hyes : IsYesPreimagePerm σ := by rw [IsYesPreimagePerm, hpre]; exact hS
  set φ₁ := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 0)).eval φ₀
  set φ₂ := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 1)).eval φ₁
  set φ₃ := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 2)).eval φ₂
  set φ₄ := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 3)).eval φ₃
  have hanc0 (r : ℕ) : AncZero n r φ₀ := preimagePrefix_ancZero hlen (fourCopyWitness S) r
  have hanc1_1 := copyCircuit_preserves_ancZero (r := 0) (s := 1) hn (by omega) (by omega)
    (by omega) U (hanc0 1)
  have hanc1_2 := copyCircuit_preserves_ancZero (r := 0) (s := 2) hn (by omega) (by omega)
    (by omega) U (hanc0 2)
  have hanc1_3 := copyCircuit_preserves_ancZero (r := 0) (s := 3) hn (by omega) (by omega)
    (by omega) U (hanc0 3)
  have hanc2_2 := copyCircuit_preserves_ancZero (r := 1) (s := 2) hn (by omega) (by omega)
    (by omega) U hanc1_2
  have hanc2_3 := copyCircuit_preserves_ancZero (r := 1) (s := 3) hn (by omega) (by omega)
    (by omega) U hanc1_3
  have hanc3_3 := copyCircuit_preserves_ancZero (r := 2) (s := 3) hn (by omega) (by omega)
    (by omega) U hanc2_3
  have hsl0 (r : ℕ) (hr : r < 4) := fourCopyWitness_slice_eq_smul hr hpre s₁
  have hsl1_1 := copyCircuit_preserves_slice (r' := 0) (r := 1) hn (by omega) (by omega)
    (by omega) U _ (hsl0 1 (by omega))
  have hsl1_2 := copyCircuit_preserves_slice (r' := 0) (r := 2) hn (by omega) (by omega)
    (by omega) U _ (hsl0 2 (by omega))
  have hsl1_3 := copyCircuit_preserves_slice (r' := 0) (r := 3) hn (by omega) (by omega)
    (by omega) U _ (hsl0 3 (by omega))
  have hsl2_2 := copyCircuit_preserves_slice (r' := 1) (r := 2) hn (by omega) (by omega)
    (by omega) U _ hsl1_2
  have hsl2_3 := copyCircuit_preserves_slice (r' := 1) (r := 3) hn (by omega) (by omega)
    (by omega) U _ hsl1_3
  have hsl3_3 := copyCircuit_preserves_slice (r' := 2) (r := 3) hn (by omega) (by omega)
    (by omega) U _ hsl2_3
  have hout0_1 :=
    copyCircuit_completeness_bitProj hn (by omega) hUn hyes (hanc0 0) (hsl0 0 (by omega))
  have hout1_2 := copyCircuit_completeness_bitProj hn (by omega) hUn hyes hanc1_1 hsl1_1
  have hout2_3 := copyCircuit_completeness_bitProj hn (by omega) hUn hyes hanc2_2 hsl2_2
  have hout3_4 := copyCircuit_completeness_bitProj hn (by omega) hUn hyes hanc3_3 hsl3_3
  have hpres (r : ℕ) := @copyCircuit_preserves_bitProj_zero n r
  have houts (r : ℕ) (hr : r < 4) : bitProj (copyOutFin n r hr) false φ₄ = 0 := by
    interval_cases r
    · exact hpres 3 hn (by omega) U _ (not_inCopyBlock_out (by omega) (by omega) (by omega)) false
        (hpres 2 hn (by omega) U _ (not_inCopyBlock_out (by omega) (by omega) (by omega)) false
          (hpres 1 hn (by omega) U _
            (not_inCopyBlock_out (by omega) (by omega) (by omega)) false hout0_1))
    · exact hpres 3 hn (by omega) U _ (not_inCopyBlock_out (by omega) (by omega) (by omega)) false
        (hpres 2 hn (by omega) U _
          (not_inCopyBlock_out (by omega) (by omega) (by omega)) false hout1_2)
    · exact hpres 3 hn (by omega) U _
        (not_inCopyBlock_out (by omega) (by omega) (by omega)) false hout2_3
    · exact hout3_4
  have h6n_0 : bitProj ⟨6 * n, by omega⟩ false φ₀ = 0 := by
    ext z
    simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs with h
    · exact preimagePrefix_bit_6n hlen (fourCopyWitness S) (b := true) (by simp [x]) z h
    · rfl
  have h6n_4 : bitProj ⟨6 * n, by omega⟩ false φ₄ = 0 :=
    hpres 3 hn (by omega) U _ (not_inCopyBlock_6n (by omega)) false
      (hpres 2 hn (by omega) U _ (not_inCopyBlock_6n (by omega)) false
        (hpres 1 hn (by omega) U _ (not_inCopyBlock_6n (by omega)) false
          (hpres 0 hn (by omega) U _ (not_inCopyBlock_6n (by omega)) false h6n_0)))
  have hnorm4 : ‖φ₄‖ = 1 := by
    simp only [φ₄, φ₃, φ₂, φ₁, LinearIsometryEquiv.norm_map, φ₀, LinearIsometry.norm_map,
      norm_fourCopyWitness (by omega : 0 < n) hS_ne]
  exact preimageFinalAnd_measureProb_eq_one hn hnorm4 houts h6n_4 fun j hj =>
    evalFourCopies_preserves_bit_false hn U ⟨10 * n + 13 + j, by omega⟩
      (fun r hr => not_inCopyBlock_fb hr hj)
      (preimagePrefix_bit_false hlen (fourCopyWitness S) ⟨10 * n + 13 + j, by omega⟩
        (by dsimp only; omega))

/-- When the four final-AND scratch ancillas are supported on `false`, the acceptance probability
after `preimageFinalAndCodes` is bounded above by the squared norm of the projection onto all four
copy output qubits being `true`. -/
private theorem preimageFinalAnd_measureProb_le_proj {n : ℕ} (hn : 6 ≤ n)
    (φ₄ : Qubits (10 * n + 18))
    (hfb : ∀ (j : ℕ) (hj : j < 4), ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0) :
    measureProb ((Circuit.ofCodes (10 * n + 18) (preimageFinalAndCodes n)).eval φ₄)
        (accepting (10 * n + 18)) ≤
      ‖bitProj (copyOutFin n 3 (by omega)) true
        (bitProj (copyOutFin n 2 (by omega)) true
          (bitProj (copyOutFin n 1 (by omega)) true
            (bitProj (copyOutFin n 0 (by omega)) true φ₄)))‖ ^ 2 := by
  let W := 10 * n + 18
  have hcl_fin := isClassical_preimageFinalAndCodes hn
  unfold measureProb
  rw [EuclideanSpace.norm_sq_eq]
  have hre :
      ∑ y ∈ accepting W, ‖((Circuit.ofCodes W (preimageFinalAndCodes n)).eval φ₄).ofLp y‖ ^ 2 =
      ∑ z : Fin W → Bool,
        if (GateCode.classicalRun (preimageFinalAndCodes n) z) ⟨0, by omega⟩ = true then
          ‖φ₄.ofLp z‖ ^ 2 else 0 := by
    rw [← Finset.univ_inter (accepting W), ← Finset.sum_ite_mem]
    refine Fintype.sum_equiv
      ⟨GateCode.classicalUnrun (preimageFinalAndCodes n),
       GateCode.classicalRun (preimageFinalAndCodes n),
       GateCode.classicalRun_classicalUnrun hcl_fin,
       GateCode.classicalUnrun_classicalRun hcl_fin⟩ _ _ fun y => ?_
    dsimp only [Equiv.coe_fn_mk]
    rw [Circuit.eval_ofCodes_apply hcl_fin, GateCode.classicalRun_classicalUnrun hcl_fin]
    exact if_congr (mem_accepting (by omega : 0 < W)) rfl rfl
  rw [hre]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases hfbz : ∀ j < 4, readBit z (10 * n + 13 + j) = false
  · rw [readBit_preimageFinalAndCodes_zero hn z hfbz]
    have hread_out (r : ℕ) (hr : r < 4) :
        readBit z (copyAncBase n r + 1) = z (copyOutFin n r hr) := by
      simpa only [copyOutFin] using readBit_of_lt z (copyOutFin n r hr).isLt
    rw [hread_out 0 (by omega), hread_out 1 (by omega), hread_out 2 (by omega),
      hread_out 3 (by omega)]
    simp only [bitProj_apply]
    by_cases h0 : z (copyOutFin n 0 (by omega)) = true
    · by_cases h1 : z (copyOutFin n 1 (by omega)) = true
      · by_cases h2 : z (copyOutFin n 2 (by omega)) = true
        · by_cases h3 : z (copyOutFin n 3 (by omega)) = true
          · simp only [h0, h1, h2, h3, ↓reduceIte]
            split_ifs <;> linarith [sq_nonneg ‖φ₄.ofLp z‖]
          · simp only [Bool.eq_false_iff.mpr h3, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact sq_nonneg _
        · simp only [Bool.eq_false_iff.mpr h2, Bool.and_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
          exact sq_nonneg _
      · simp only [Bool.eq_false_iff.mpr h1, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact sq_nonneg _
    · simp only [Bool.eq_false_iff.mpr h0, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      exact sq_nonneg _
  · push Not at hfbz
    obtain ⟨j, hj, hzj⟩ := hfbz
    have hφ0 : φ₄.ofLp z = 0 := hfb j hj z
      ((readBit_of_lt z (by omega : 10 * n + 13 + j < W)).symm.trans
        (Bool.eq_true_of_not_eq_false hzj))
    rw [hφ0]
    simp only [bitProj_apply, norm_zero, zero_pow two_ne_zero]
    split_ifs <;> simp

/-- Four-copy product soundness bound: on a NO permutation `σ`, projecting all four copy output
qubits onto `true` after `evalFourCopies` reduces squared norm by at least `(3 / 4) ^ 4 = 81 / 256`,
even on arbitrarily entangled witnesses. -/
private theorem evalFourCopies_soundness_norm_sq {n : ℕ} (hn : 6 ≤ n)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hno : IsNoPreimagePerm σ) {φ₀ : Qubits (10 * n + 18)}
    (hanc : ∀ r < 4, AncZero n r φ₀) :
    ‖bitProj (copyOutFin n 3 (by omega)) true
      (bitProj (copyOutFin n 2 (by omega)) true
        (bitProj (copyOutFin n 1 (by omega)) true
          (bitProj (copyOutFin n 0 (by omega)) true (evalFourCopies n U φ₀))))‖ ^ 2 ≤
      (81 / 256 : ℝ) * ‖φ₀‖ ^ 2 := by
  let W := 10 * n + 18
  let U0 := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 0)).eval
  let U1 := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 1)).eval
  let U2 := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 2)).eval
  let U3 := (UnitaryOracleCircuit.toCircuit W U (copyInstructions n 3)).eval
  have hcomm_all :
      bitProj (copyOutFin n 3 (by omega)) true
        (bitProj (copyOutFin n 2 (by omega)) true
          (bitProj (copyOutFin n 1 (by omega)) true
            (bitProj (copyOutFin n 0 (by omega)) true (evalFourCopies n U φ₀)))) =
      bitProj (copyOutFin n 3 (by omega)) true
        (U3 (bitProj (copyOutFin n 2 (by omega)) true
          (U2 (bitProj (copyOutFin n 1 (by omega)) true
            (U1 (bitProj (copyOutFin n 0 (by omega)) true (U0 φ₀))))))) := by
    simp only [evalFourCopies, U3, U2, U1, U0]
    rw [← copyCircuit_comm_bitProj hn (by omega) U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn (by omega) U (copyOutFin n 1 (by omega))
        (not_inCopyBlock_out (by omega) (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn (by omega) U (copyOutFin n 2 (by omega))
        (not_inCopyBlock_out (by omega) (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn (by omega) U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn (by omega) U (copyOutFin n 1 (by omega))
        (not_inCopyBlock_out (by omega) (by omega) (by omega)) true,
      ← copyCircuit_comm_bitProj hn (by omega) U (copyOutFin n 0 (by omega))
        (not_inCopyBlock_out (by omega) (by omega) (by omega)) true]
  have hanc_proj (r : ℕ) (q : Fin W) (b : Bool) {φ' : Qubits W} (h : AncZero n r φ') :
      AncZero n r (bitProj q b φ') := fun z hz => by
    simp only [bitProj_apply]
    split_ifs
    · exact h z hz
    · rfl
  set ψ₀ := bitProj (copyOutFin n 0 (by omega)) true (U0 φ₀)
  set ψ₁ := bitProj (copyOutFin n 1 (by omega)) true (U1 ψ₀)
  set ψ₂ := bitProj (copyOutFin n 2 (by omega)) true (U2 ψ₁)
  set ψ₃ := bitProj (copyOutFin n 3 (by omega)) true (U3 ψ₂)
  have hanc0_1 := hanc_proj 1 (copyOutFin n 0 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 0) (s := 1) hn (by omega) (by omega) (by omega) U
      (hanc 1 (by omega)))
  have hanc0_2 := hanc_proj 2 (copyOutFin n 0 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 0) (s := 2) hn (by omega) (by omega) (by omega) U
      (hanc 2 (by omega)))
  have hanc0_3 := hanc_proj 3 (copyOutFin n 0 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 0) (s := 3) hn (by omega) (by omega) (by omega) U
      (hanc 3 (by omega)))
  have hanc1_2 := hanc_proj 2 (copyOutFin n 1 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 1) (s := 2) hn (by omega) (by omega) (by omega) U hanc0_2)
  have hanc1_3 := hanc_proj 3 (copyOutFin n 1 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 1) (s := 3) hn (by omega) (by omega) (by omega) U hanc0_3)
  have hanc2_3 := hanc_proj 3 (copyOutFin n 2 (by omega)) true
    (copyCircuit_preserves_ancZero (r := 2) (s := 3) hn (by omega) (by omega) (by omega) U hanc1_3)
  have hb0 : ‖ψ₀‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖φ₀‖ ^ 2 :=
    copyCircuit_soundness_norm_sq hn (by omega) hUn hno (hanc 0 (by omega))
  have hb1 : ‖ψ₁‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ₀‖ ^ 2 :=
    copyCircuit_soundness_norm_sq hn (by omega) hUn hno hanc0_1
  have hb2 : ‖ψ₂‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ₁‖ ^ 2 :=
    copyCircuit_soundness_norm_sq hn (by omega) hUn hno hanc1_2
  have hb3 : ‖ψ₃‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ψ₂‖ ^ 2 :=
    copyCircuit_soundness_norm_sq hn (by omega) hUn hno hanc2_3
  rw [hcomm_all]
  change ‖ψ₃‖ ^ 2 ≤ (81 / 256 : ℝ) * ‖φ₀‖ ^ 2
  linarith

/-- **Soundness `≤ 81 / 256 < 1 / 3` for `subsetPreimageVerifier` on NO permutations**: on `1^n`
(`6 ≤ n`), if `U n = Gate.ofPerm σ` and `IsNoPreimagePerm σ`, then **every** unit `4n`-qubit
quantum witness (possibly arbitrarily entangled across the 4 copies) is accepted with probability
at most `(3 / 4) ^ 4 = 81 / 256`. -/
theorem subsetPreimageVerifier_soundness {n : ℕ} (hn : 6 ≤ n)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hno : IsNoPreimagePerm σ)
    (w : Qubits (subsetPreimageVerifier.description (List.replicate n true).length).witnessLength)
    (hw : ‖w‖ = 1) :
    subsetPreimageVerifier.acceptProb U (List.replicate n true) w ≤ 81 / 256 := by
  let x := List.replicate n true
  have hlen : x.length = n := List.length_replicate
  have hwlen : (subsetPreimageVerifier.description x.length).witnessLength = 4 * n :=
    hlen.symm ▸ subsetPreimageVerifier_witnessLength_eq hn
  let ψ : Qubits (4 * n) := WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast hwlen)
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv
        (Equiv.arrowCongr (Fin.castOrderIso hwlen).symm.toEquiv (Equiv.refl Bool)) _ _ fun _ => rfl
    nlinarith [norm_nonneg ψ, hw]
  rw [subsetPreimageVerifier_acceptProb_eq_of_len hn U x hlen w ψ hwlen (fun _ => rfl),
    preimageVerifier_eval_eq_finalAnd]
  set W := 10 * n + 18
  set e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
  set s₁ := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState W x)
  set φ₀ : Qubits W := embedState e4 s₁ ψ
  have hle1 := preimageFinalAnd_measureProb_le_proj hn (evalFourCopies n U φ₀) fun j hj =>
    evalFourCopies_preserves_bit_false hn U ⟨10 * n + 13 + j, by omega⟩
      (fun r hr => not_inCopyBlock_fb hr hj)
      (preimagePrefix_bit_false hlen ψ ⟨10 * n + 13 + j, by omega⟩ (by dsimp only; omega))
  have hle2 := evalFourCopies_soundness_norm_sq hn hUn hno
    (fun r _ => preimagePrefix_ancZero hlen ψ r)
  have hφ₀_norm : ‖φ₀‖ = 1 := by rw [LinearIsometry.norm_map, hψ_norm]
  rw [hφ₀_norm, one_pow, mul_one] at hle2
  exact hle1.trans hle2

private theorem subsetPreimageVerifier_acceptProb_nil (U : UnitaryOracle)
    (w : Qubits (subsetPreimageVerifier.description 0).witnessLength) :
    subsetPreimageVerifier.acceptProb U [] w = 0 := by
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState
    UniformUnitaryOracleVerifierFamily.witnessQubits measureProb
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy0 : y ⟨0, (subsetPreimageVerifier.wellFormed 0).width_pos⟩ = true :=
    (mem_accepting (subsetPreimageVerifier.wellFormed 0).width_pos).mp hy
  have hrun : (UnitaryOracleCircuit.toCircuit
      (subsetPreimageVerifier.description ([] : List Bool).length).width U
      (subsetPreimageVerifier.description ([] : List Bool).length).instructions).eval
        (embedState
          (blockEmb ([] : List Bool).length
            (subsetPreimageVerifier.wellFormed ([] : List Bool).length).input_le)
          (inputState (subsetPreimageVerifier.description ([] : List Bool).length).width []) w) =
      embedState
        (blockEmb ([] : List Bool).length
          (subsetPreimageVerifier.wellFormed ([] : List Bool).length).input_le)
        (inputState (subsetPreimageVerifier.description ([] : List Bool).length).width []) w := by
    change (UnitaryOracleCircuit.toCircuit 1 U []).eval _ = _
    exact Circuit.eval_nil _
  rw [hrun, embedState_apply]
  have hdis : ¬AgreeOff
      (blockEmb ([] : List Bool).length
        (subsetPreimageVerifier.wellFormed ([] : List Bool).length).input_le) y
      (inputState (subsetPreimageVerifier.description ([] : List Bool).length).width []) := by
    intro hagree
    have hnot (i : Fin (subsetPreimageVerifier.description ([] : List Bool).length).witnessLength) :
        blockEmb ([] : List Bool).length
          (subsetPreimageVerifier.wellFormed ([] : List Bool).length).input_le i ≠
          ⟨0, (subsetPreimageVerifier.wellFormed ([] : List Bool).length).width_pos⟩ :=
      absurd i.isLt (by change ¬i.val < 0; omega)
    have h := hagree ⟨0, (subsetPreimageVerifier.wellFormed ([] : List Bool).length).width_pos⟩ hnot
    rw [hy0] at h
    simp [inputState] at h
  rw [ite_eq_right hdis, norm_zero, zero_pow two_ne_zero]

private theorem subsetPreimageVerifier_acceptProb_small (U : UnitaryOracle) (x : List Bool)
    (h0 : x.length ≠ 0) (hlt6 : x.length < 6)
    (w : Qubits (subsetPreimageVerifier.description x.length).witnessLength) :
    subsetPreimageVerifier.acceptProb U x w = 0 := by
  let smallDesc : UnitaryOracleCircuitDescription :=
    { width := x.length + 1, witnessLength := 0,
      instructions := (GateCode.swapWireCodes 0 x.length).map fun g =>
        UnitaryOracleGateCode.gate (false, g) }
  have hdesc : subsetPreimageVerifier.description x.length = smallDesc := by
    change preimageVerifierDesc x.length = _
    unfold preimageVerifierDesc
    rw [ite_eq_right h0, ite_eq_left hlt6]
  have haux :
      ∀ (D : UnitaryOracleCircuitDescription) (_hD : D = smallDesc)
        (hwf : D.WellFormed x.length) (w' : Qubits D.witnessLength),
        measureProb
          ((UnitaryOracleCircuit.toCircuit D.width U D.instructions).eval
            (embedState (blockEmb x.length hwf.input_le) (inputState D.width x) w'))
          (accepting D.width) = 0 := by
    intro D hD hwf w'
    subst hD
    unfold measureProb
    dsimp only [smallDesc]
    rw [UnitaryOracleCircuit.toCircuit_map_gateCode]
    have hcl : GateCode.IsClassical (x.length + 1) (GateCode.swapWireCodes 0 x.length) :=
      GateCode.isClassical_swapWireCodes (by omega) (by omega) (by omega)
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [Circuit.eval_ofCodes_apply hcl, embedState_apply]
    have hy0 : y ⟨0, by omega⟩ = true := (mem_accepting (by omega : 0 < x.length + 1)).mp hy
    have hdis : ¬AgreeOff (blockEmb x.length hwf.input_le)
        (GateCode.classicalUnrun (GateCode.swapWireCodes 0 x.length) y)
        (inputState (x.length + 1) x) := by
      intro hagree
      set u := GateCode.classicalUnrun (GateCode.swapWireCodes 0 x.length) y
      have hrun : GateCode.classicalRun (GateCode.swapWireCodes 0 x.length) u = y :=
        GateCode.classicalRun_classicalUnrun hcl y
      have hsw := GateCode.readBit_classicalRun_swapWireCodes (width := x.length + 1)
        (by omega : 0 ≠ x.length) (by omega : 0 < x.length + 1)
        (by omega : x.length < x.length + 1) u
      rw [hrun, readBit_of_lt _ (by omega : 0 < x.length + 1), hy0,
        readBit_of_lt _ (by omega : x.length < x.length + 1)] at hsw
      have hxlt : x.length < smallDesc.width := by dsimp only [smallDesc]; omega
      have hu_ell := hagree ⟨x.length, hxlt⟩ (fun i => Fin.elim0 i)
      have hinp_ell : inputState (x.length + 1) x ⟨x.length, by omega⟩ = false := by
        have h := readBit_inputState_of_le (x := x) (m := x.length + 1) le_rfl
        rwa [readBit_of_lt _ (by omega : x.length < x.length + 1)] at h
      rw [hu_ell, hinp_ell] at hsw
      cases hsw
    rw [ite_eq_right hdis, norm_zero, zero_pow two_ne_zero]
  unfold UniformUnitaryOracleVerifierFamily.acceptProb UniformUnitaryOracleVerifierFamily.run
    UniformUnitaryOracleVerifierFamily.initialState
    UniformUnitaryOracleVerifierFamily.witnessQubits
  exact haux (subsetPreimageVerifier.description x.length) hdesc
    (subsetPreimageVerifier.wellFormed x.length) w

private theorem subsetPreimageVerifier_acceptProb_not_all_true_ge (U : UnitaryOracle)
    (x : List Bool) (hge6 : 6 ≤ x.length) (hfalse : x.all id = false)
    (w : Qubits (subsetPreimageVerifier.description x.length).witnessLength) :
    subsetPreimageVerifier.acceptProb U x w = 0 := by
  let n := x.length
  let W := 10 * n + 18
  have hwlen : (subsetPreimageVerifier.description n).witnessLength = 4 * n :=
    subsetPreimageVerifier_witnessLength_eq hge6
  let ψ : Qubits (4 * n) := WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast hwlen)
  rw [subsetPreimageVerifier_acceptProb_eq_of_len hge6 U x rfl w ψ hwlen (fun _ => rfl),
    preimageVerifier_eval_eq_finalAnd]
  set e4 : Fin (4 * n) ↪ Fin W := blockEmb n (by omega : n + 4 * n ≤ W)
  set s₁ := GateCode.classicalRun (preimageCheckAllTrueCodes n) (inputState W x)
  set φ₀ : Qubits W := embedState e4 s₁ ψ
  set φ₄ := evalFourCopies n U φ₀
  have h6n_4 : ∀ z, z ⟨6 * n, by omega⟩ = true → φ₄.ofLp z = 0 :=
    evalFourCopies_preserves_bit_false hge6 U ⟨6 * n, by omega⟩
      (fun r hr => not_inCopyBlock_6n hr) (preimagePrefix_bit_6n rfl ψ hfalse)
  have hfb_4 (j : ℕ) (hj : j < 4) :
      ∀ z, z ⟨10 * n + 13 + j, by omega⟩ = true → φ₄.ofLp z = 0 :=
    evalFourCopies_preserves_bit_false hge6 U ⟨10 * n + 13 + j, by omega⟩
      (fun r hr => not_inCopyBlock_fb hr hj)
      (preimagePrefix_bit_false rfl ψ ⟨10 * n + 13 + j, by omega⟩ (by dsimp only; omega))
  have hcl_fin := isClassical_preimageFinalAndCodes hge6
  unfold measureProb
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [Circuit.eval_ofCodes_apply hcl_fin]
  set z := GateCode.classicalUnrun (preimageFinalAndCodes n) y
  have hrun : GateCode.classicalRun (preimageFinalAndCodes n) z = y :=
    GateCode.classicalRun_classicalUnrun hcl_fin y
  have hy0 : y ⟨0, by omega⟩ = true := (mem_accepting (by omega : 0 < W)).mp hy
  have hφz : φ₄.ofLp z = 0 := by
    by_cases hfb : ∀ j < 4, readBit z (10 * n + 13 + j) = false
    · have h0 := readBit_preimageFinalAndCodes_zero hge6 z hfb
      rw [hrun, hy0] at h0
      by_cases hb6 : readBit z (6 * n) = true
      · exact h6n_4 z (by rwa [← readBit_of_lt z (by omega : 6 * n < W)])
      · rw [Bool.eq_false_iff.mpr hb6, Bool.false_and] at h0
        cases h0
    · push Not at hfb
      obtain ⟨j, hj, hzj⟩ := hfb
      exact hfb_4 j hj z (by
        rw [← readBit_of_lt z (by omega : 10 * n + 13 + j < W)]
        exact Bool.eq_true_of_not_eq_false hzj)
  rw [hφz, norm_zero, zero_pow two_ne_zero]

/-- **Exact soundness `= 0` on inputs not of the form `1^n` (`6 ≤ n`)** (for any unitary oracle). -/
theorem subsetPreimageVerifier_soundness_not_all_true (U : UnitaryOracle) (x : List Bool)
    (hx : x.length < 6 ∨ x.all id = false)
    (w : Qubits (subsetPreimageVerifier.description x.length).witnessLength) :
    subsetPreimageVerifier.acceptProb U x w = 0 := by
  by_cases h0 : x.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    exact subsetPreimageVerifier_acceptProb_nil U w
  · by_cases hlt6 : x.length < 6
    · exact subsetPreimageVerifier_acceptProb_small U x h0 hlt6 w
    · exact subsetPreimageVerifier_acceptProb_not_all_true_ge U x (by omega)
        (hx.resolve_left hlt6) w

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

/-- **Forward-only `QMA` membership of `permPreimageLanguage D`**: for every preimage-structured
distributional permutation oracle `D`, `permPreimageLanguage D` is verified in
`ForwardQMAWithDistPermOracle D encBits` with exact completeness `1` and soundness `≤ 81 / 256`
by `subsetPreimageVerifier` [Fefferman and Kimmel][FeffermanKimmel2018]. -/
theorem permPreimageLanguage_mem_ForwardQMAWithDistPermOracle {D : DistPermOracle}
    (hD : IsPreimageDistOracle D) :
    permPreimageLanguage D ∈ ForwardQMAWithDistPermOracle D encBits := by
  have hB_le (n : ℕ) (hn : 6 ≤ n) :
      n ≤ (subsetPreimageVerifier.description
        (List.replicate n true).length).instructions.maxQueryArity := by
    have hmem : UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n 0⟩ ∈
        (subsetPreimageVerifier.description (List.replicate n true).length).instructions := by
      rw [List.length_replicate]
      change _ ∈ (preimageVerifierDesc n).instructions
      unfold preimageVerifierDesc
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only
      unfold preimageVerifierInstructions copyInstructions
      simp
    have hle := UnitaryOracleCircuit.queryArity_le_maxQueryArity hmem
    simpa [UnitaryOracleGateCode.queryArity, copyWitnessWires] using hle
  refine ⟨subsetPreimageVerifier, subsetPreimageVerifier_isForwardOnly, fun x => ⟨fun hx => ?_,
    fun hx w hw => ?_⟩⟩
  · rcases hx with ⟨n, hn, rfl, S, hS, hcard, hpre⟩
    obtain ⟨w, hw, hacc⟩ := subsetPreimageVerifier_completeness hn hS hcard
    have henc : encBits (List.replicate n true) = List.replicate n true := rfl
    refine ⟨w, hw, ?_⟩
    change 2 / 3 ≤ subsetPreimageVerifier.expectedAcceptProb D (List.replicate n true) w
    have heq : subsetPreimageVerifier.expectedAcceptProb D (List.replicate n true) w = 1 := by
      refine subsetPreimageVerifier.expectedAcceptProb_eq_of_forall_eq D _ w fun s => ?_
      have hB := hB_le n hn
      have hreal : D.realize _ s n = Gate.ofPerm (s ⟨n, Nat.lt_succ_of_le hB⟩).val := by
        simp only [DistPermOracle.realize, hB, ↓reduceDIte]
      exact hacc _ _ hreal (hpre _ (s ⟨n, Nat.lt_succ_of_le hB⟩).property)
    rw [heq]; norm_num
  · change subsetPreimageVerifier.expectedAcceptProb D x w ≤ 1 / 3
    by_cases hform : ∃ n : ℕ, 6 ≤ n ∧ x = List.replicate n true
    · obtain ⟨n, hn, rfl⟩ := hform
      have hno : IsNoDistPermAt D n := by
        rcases hD n hn with hyes | hno
        · exact absurd ⟨n, hn, rfl, hyes⟩ hx
        · exact hno
      have hle : subsetPreimageVerifier.expectedAcceptProb D (List.replicate n true) w ≤
          81 / 256 := by
        refine subsetPreimageVerifier.expectedAcceptProb_le_of_forall_le D _ w fun s => ?_
        have hB := hB_le n hn
        have hreal : D.realize _ s n = Gate.ofPerm (s ⟨n, Nat.lt_succ_of_le hB⟩).val :=
          dite_eq_left hB
        exact subsetPreimageVerifier_soundness hn hreal
          (hno _ (s ⟨n, Nat.lt_succ_of_le hB⟩).property) w hw
      linarith
    · have hbad : x.length < 6 ∨ x.all id = false := by
        by_cases hlt : x.length < 6
        · exact Or.inl hlt
        · right
          cases hall : x.all id
          · rfl
          · exfalso
            apply hform
            refine ⟨x.length, by omega, List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩⟩
            exact (List.all_eq_true.mp hall) b hb
      have h0 : subsetPreimageVerifier.expectedAcceptProb D x w = 0 :=
        subsetPreimageVerifier.expectedAcceptProb_eq_of_forall_eq D x w fun s =>
          subsetPreimageVerifier_soundness_not_all_true (D.realize _ s) x hbad w
      rw [h0]; norm_num

end Cslib.Complexity

/-! ### Bucketed distributional families and forward-only `QCMA` query–witness lower bound -/

namespace Cslib.Quantum

open Finset

/-! #### Bucket decomposition and `specPermFinset` -/

/-- Explicit bijection splitting `Fin n → Bool` (`6 ≤ n`) into
`(halfBit, slot, bucket) : Bool × (Fin (n / 2 - 1) → Bool) × (Fin (n - n / 2) → Bool)`. -/
@[expose] def bucketEquiv {n : ℕ} (hn : 6 ≤ n) :
    (Fin n → Bool) ≃ Bool × (Fin (n / 2 - 1) → Bool) × (Fin (n - n / 2) → Bool) where
  toFun x :=
    (x ⟨0, by omega⟩,
     fun j => x ⟨j.val + 1, by omega⟩,
     fun v => x ⟨n / 2 + v.val, by omega⟩)
  invFun
    | (b, a, v), i =>
      if h0 : i.val = 0 then b
      else if h1 : i.val < n / 2 then a ⟨i.val - 1, by omega⟩
      else v ⟨i.val - n / 2, by omega⟩
  left_inv x := by
    funext i
    dsimp only
    split_ifs with h0 h1
    · congr 1; exact Fin.ext h0.symm
    · congr 1; exact Fin.ext (by dsimp only; omega)
    · congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    rcases p with ⟨b, a, v⟩
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · funext j; dsimp only
      rw [dite_eq_right (by omega : ¬j.val + 1 = 0),
        dite_eq_left (by omega : j.val + 1 < n / 2)]
      exact congrArg a (Fin.ext (by dsimp only; omega))
    · funext j; dsimp only
      rw [dite_eq_right (by omega : ¬n / 2 + j.val = 0),
        dite_eq_right (by omega : ¬n / 2 + j.val < n / 2)]
      congr 1; exact Fin.ext (by dsimp only; omega)

/-- Bitstring in `Fin n → Bool` with half-bit `b`, slot `a`, and bucket `v`. -/
@[expose] def bucketElem {n : ℕ} (hn : 6 ≤ n) (b : Bool) (a : Fin (n / 2 - 1) → Bool)
    (v : Fin (n - n / 2) → Bool) : Fin n → Bool :=
  (bucketEquiv hn).symm (b, a, v)

/-- Canonical element of `targetPrefix n` indexed by bucket `v`. -/
@[expose] def targetOf {n : ℕ} (hn : 6 ≤ n) (v : Fin (n - n / 2) → Bool) : Fin n → Bool :=
  bucketElem hn false (fun _ => false) v

private theorem bucketElem_mem_halfZero {n : ℕ} (hn : 6 ≤ n) (b : Bool)
    (a : Fin (n / 2 - 1) → Bool) (v : Fin (n - n / 2) → Bool) :
    bucketElem hn b a v ∈ halfZero n ↔ b = false := by
  simp only [halfZero, mem_filter, mem_univ, true_and]
  have h0 : bucketElem hn b a v ⟨0, by omega⟩ = b := by
    simp [bucketElem, bucketEquiv]
  exact ⟨fun h => h0 ▸ h (by omega), fun h _ => h0.trans h⟩

private theorem targetOf_mem_targetPrefix {n : ℕ} (hn : 6 ≤ n) (v : Fin (n - n / 2) → Bool) :
    targetOf hn v ∈ targetPrefix n := by
  rw [targetPrefix, mem_filter]
  refine ⟨mem_univ _, fun i hi => ?_⟩
  simp only [targetOf, bucketElem, bucketEquiv, Equiv.coe_fn_symm_mk]
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0]
  · rw [dite_eq_right h0, dite_eq_left hi]

private theorem bucketElem_injective {n : ℕ} (hn : 6 ≤ n)
    (spec : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    Function.Injective (fun v => bucketElem hn (spec v).1 (spec v).2 v) := by
  intro v₁ v₂ h
  have h' := congrArg (bucketEquiv hn) h
  simp only [bucketElem, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
  exact h'.2.2

/-- All permutations `σ` mapping `bucketElem hn (spec v).1 (spec v).2 v` to `targetOf hn v`
for every bucket `v : Fin (n - n / 2) → Bool`. -/
@[expose] def specPermFinset {n : ℕ} (hn : 6 ≤ n)
    (spec : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    Finset (Equiv.Perm (Fin n → Bool)) :=
  univ.filter fun σ => ∀ v, σ (bucketElem hn (spec v).1 (spec v).2 v) = targetOf hn v

theorem specPermFinset_nonempty {n : ℕ} (hn : 6 ≤ n)
    (spec : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    (specPermFinset hn spec).Nonempty := by
  let f : Bool × (Fin (n / 2 - 1) → Bool) × (Fin (n - n / 2) → Bool) →
      Bool × (Fin (n / 2 - 1) → Bool) × (Fin (n - n / 2) → Bool) :=
    fun p => (p.1 ^^ (spec p.2.2).1, fun j => p.2.1 j ^^ (spec p.2.2).2 j, p.2.2)
  have hinv : Function.Involutive f := fun ⟨b, a, v⟩ => by
    refine Prod.ext (by simp [f]) (Prod.ext ?_ rfl)
    funext j; simp [f]
  let σ : Equiv.Perm (Fin n → Bool) :=
    ((bucketEquiv hn).trans (hinv.toPerm f)).trans (bucketEquiv hn).symm
  refine ⟨σ, mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩⟩
  simp only [σ, Equiv.trans_apply, bucketElem, targetOf, Equiv.apply_symm_apply,
    Function.Involutive.coe_toPerm, f]
  congr 1
  refine Prod.ext (by simp) (Prod.ext ?_ rfl)
  funext j; simp

private theorem preimageSet_of_mem_specPermFinset {n : ℕ} (hn : 6 ≤ n)
    {spec : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)}
    {σ : Equiv.Perm (Fin n → Bool)} (hσ : σ ∈ specPermFinset hn spec) :
    preimageSet σ = univ.image (fun v => bucketElem hn (spec v).1 (spec v).2 v) := by
  have hspec := (mem_filter.mp hσ).2
  have hsub : univ.image (fun v => bucketElem hn (spec v).1 (spec v).2 v) ⊆ preimageSet σ := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    rw [mem_preimageSet, hspec v]
    exact targetOf_mem_targetPrefix hn v
  symm
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_image_of_injective _ (bucketElem_injective hn spec), card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, card_preimageSet]

/-- Every specification with `(spec v).1 = false` for all `v` defines a YES distributional
permutation finset whose permutations share the exact same preimage subset `T ⊆ halfZero n`. -/
theorem specPermFinset_isYes {n : ℕ} (hn : 6 ≤ n)
    {spec : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)}
    (hspec : ∀ v, (spec v).1 = false) :
    ∃ T : Finset (Fin n → Bool), T ⊆ halfZero n ∧ T.card = 2 ^ (n - n / 2) ∧
      ∀ σ ∈ specPermFinset hn spec, preimageSet σ = T := by
  let T := univ.image (fun v => bucketElem hn (spec v).1 (spec v).2 v)
  refine ⟨T, ?_, ?_, fun σ hσ => preimageSet_of_mem_specPermFinset hn hσ⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact (bucketElem_mem_halfZero hn _ _ _).mpr (hspec v)
  · rw [card_image_of_injective _ (bucketElem_injective hn spec), card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]

/-- Every specification with at most `2 ^ (n - n / 2) / 4` buckets in `halfZero n` defines a NO
distributional permutation finset. -/
theorem specPermFinset_isNo {n : ℕ} (hn : 6 ≤ n)
    {spec : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)}
    (hspec : 4 * (univ.filter fun v => (spec v).1 = false).card ≤ 2 ^ (n - n / 2)) :
    ∀ σ ∈ specPermFinset hn spec, IsNoPreimagePerm σ := by
  intro σ hσ
  unfold IsNoPreimagePerm
  rw [preimageSet_of_mem_specPermFinset hn hσ]
  have hinter :
      univ.image (fun v => bucketElem hn (spec v).1 (spec v).2 v) ∩ halfZero n =
        (univ.filter fun v => (spec v).1 = false).image
          (fun v => bucketElem hn (spec v).1 (spec v).2 v) := by
    ext x
    simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨⟨v, rfl⟩, hx0⟩
      exact ⟨v, (bucketElem_mem_halfZero hn _ _ _).mp hx0, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, rfl⟩, (bucketElem_mem_halfZero hn _ _ _).mpr hv⟩
  rw [hinter, card_image_of_injective _ (bucketElem_injective hn spec), card_targetPrefix]
  exact hspec

/-! #### Bucket swap involution and `specPermFinset` bijection -/

private def bucketSwapFun {n : ℕ} (U : Finset (Fin (n - n / 2) → Bool))
    (c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool))
    (p : Bool × (Fin (n / 2 - 1) → Bool) × (Fin (n - n / 2) → Bool)) :
    Bool × (Fin (n / 2 - 1) → Bool) × (Fin (n - n / 2) → Bool) :=
  if p.2.2 ∈ U then
    if p.1 = true ∧ p.2.1 = c p.2.2 then ((f p.2.2).1, (f p.2.2).2, p.2.2)
    else if p.1 = (f p.2.2).1 ∧ p.2.1 = (f p.2.2).2 then (true, c p.2.2, p.2.2)
    else p
  else p

private theorem bucketSwapFun_involutive {n : ℕ} (U : Finset (Fin (n - n / 2) → Bool))
    (c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    Function.Involutive (bucketSwapFun U c f) := by
  rintro ⟨b, a, v⟩
  by_cases hv : v ∈ U
  · by_cases h1 : b = true ∧ a = c v
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [bucketSwapFun, hv, ↓reduceIte, and_self]
      by_cases h2 : (f v).1 = true ∧ (f v).2 = c v
      · simp only [h2, and_self, ↓reduceIte]
      · simp only [h2, ↓reduceIte]
    · by_cases h2 : b = (f v).1 ∧ a = (f v).2
      · rcases h2 with ⟨rfl, rfl⟩
        simp only [bucketSwapFun, hv, ↓reduceIte, h1, and_self]
      · simp only [bucketSwapFun, hv, ↓reduceIte, h1, h2]
  · simp only [bucketSwapFun, hv, ↓reduceIte]

/-- Involution swapping `(true, c v, v)` with `((f v).1, (f v).2, v)` for every `v ∈ U`. -/
private def bucketSwap {n : ℕ} (hn : 6 ≤ n) (U : Finset (Fin (n - n / 2) → Bool))
    (c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    Equiv.Perm (Fin n → Bool) :=
  ((bucketEquiv hn).trans ((bucketSwapFun_involutive U c f).toPerm _)).trans (bucketEquiv hn).symm

private theorem bucketSwap_symm {n : ℕ} (hn : 6 ≤ n) (U : Finset (Fin (n - n / 2) → Bool))
    (c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    (bucketSwap hn U c f).symm = bucketSwap hn U c f := by
  ext x
  simp only [bucketSwap, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply,
    Function.Involutive.toPerm_symm]

private theorem bucketSwap_mul_self {n : ℕ} (hn : 6 ≤ n) (U : Finset (Fin (n - n / 2) → Bool))
    (c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    bucketSwap hn U c f * bucketSwap hn U c f = 1 := by
  conv_lhs => rw [← bucketSwap_symm hn U c f]
  exact inv_mul_cancel _

private theorem bucketSwap_apply_not_mem {n : ℕ} (hn : 6 ≤ n)
    {U : Finset (Fin (n - n / 2) → Bool)}
    (c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool))
    {v : Fin (n - n / 2) → Bool} (hv : v ∉ U) (b : Bool) (a : Fin (n / 2 - 1) → Bool) :
    bucketSwap hn U c f (bucketElem hn b a v) = bucketElem hn b a v := by
  simp [bucketSwap, bucketElem, bucketSwapFun, hv]

private theorem bucketSwap_apply_piv {n : ℕ} (hn : 6 ≤ n)
    {U : Finset (Fin (n - n / 2) → Bool)}
    (c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool))
    {v : Fin (n - n / 2) → Bool} (hv : v ∈ U) :
    bucketSwap hn U c f (bucketElem hn true (c v) v) = bucketElem hn (f v).1 (f v).2 v := by
  simp [bucketSwap, bucketElem, bucketSwapFun, hv]

private theorem bucketSwap_apply_target {n : ℕ} (hn : 6 ≤ n)
    {U : Finset (Fin (n - n / 2) → Bool)}
    (c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool))
    {v : Fin (n - n / 2) → Bool} (hv : v ∈ U) :
    bucketSwap hn U c f (bucketElem hn (f v).1 (f v).2 v) = bucketElem hn true (c v) v := by
  have h1 := bucketSwap_apply_piv hn c f hv
  have h2 := congrArg (bucketSwap hn U c f) h1
  have hinv : bucketSwap hn U c f (bucketSwap hn U c f (bucketElem hn true (c v) v)) =
      bucketElem hn true (c v) v := by
    have := Equiv.Perm.mul_apply (bucketSwap hn U c f) (bucketSwap hn U c f)
      (bucketElem hn true (c v) v)
    rw [bucketSwap_mul_self] at this
    exact this.symm
  exact h2.symm.trans hinv

private def pivSpec {n : ℕ} (J : Finset (Fin (n - n / 2) → Bool))
    (g c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool)) :
    (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool) :=
  fun v => if v ∈ J then (false, g v) else (true, c v)

private def modSpec {n : ℕ} (J : Finset (Fin (n - n / 2) → Bool))
    (g : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool) :=
  fun v => if v ∈ J then (false, g v) else f v

private theorem mul_bucketSwap_mem_specPermFinset {n : ℕ} (hn : 6 ≤ n)
    (J : Finset (Fin (n - n / 2) → Bool))
    (g c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool))
    (π : Equiv.Perm (Fin n → Bool)) :
    π * bucketSwap hn Jᶜ c f ∈ specPermFinset hn (modSpec J g f) ↔
      π ∈ specPermFinset hn (pivSpec J g c) := by
  simp only [specPermFinset, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply]
  refine forall_congr' fun v => ?_
  by_cases hv : v ∈ J
  · have hv' : v ∉ Jᶜ := by simp [hv]
    simp only [modSpec, pivSpec, hv, ↓reduceIte, bucketSwap_apply_not_mem hn c f hv']
  · have hv' : v ∈ Jᶜ := by simp [hv]
    simp only [modSpec, pivSpec, hv, ↓reduceIte, bucketSwap_apply_target hn c f hv']

private def specPermEquiv {n : ℕ} (hn : 6 ≤ n) (J : Finset (Fin (n - n / 2) → Bool))
    (g c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    {π // π ∈ specPermFinset hn (pivSpec J g c)} ≃
      {σ // σ ∈ specPermFinset hn (modSpec J g f)} where
  toFun π := ⟨π.val * bucketSwap hn Jᶜ c f,
    (mul_bucketSwap_mem_specPermFinset hn J g c f π.val).mpr π.property⟩
  invFun σ := ⟨σ.val * bucketSwap hn Jᶜ c f, by
    have h := (mul_bucketSwap_mem_specPermFinset hn J g c f (σ.val * bucketSwap hn Jᶜ c f)).mp
    rw [mul_assoc, bucketSwap_mul_self, mul_one] at h
    exact h σ.property⟩
  left_inv π := Subtype.ext (by
    change π.val * bucketSwap hn Jᶜ c f * bucketSwap hn Jᶜ c f = π.val
    rw [mul_assoc, bucketSwap_mul_self, mul_one])
  right_inv σ := Subtype.ext (by
    change σ.val * bucketSwap hn Jᶜ c f * bucketSwap hn Jᶜ c f = σ.val
    rw [mul_assoc, bucketSwap_mul_self, mul_one])

private theorem card_specPermFinset_piv_eq_mod {n : ℕ} (hn : 6 ≤ n)
    (J : Finset (Fin (n - n / 2) → Bool))
    (g c : (Fin (n - n / 2) → Bool) → (Fin (n / 2 - 1) → Bool))
    (f : (Fin (n - n / 2) → Bool) → Bool × (Fin (n / 2 - 1) → Bool)) :
    (specPermFinset hn (pivSpec J g c)).card = (specPermFinset hn (modSpec J g f)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (specPermEquiv hn J g c f)

/-! #### Greedy block-fixing lemma -/

private theorem exists_fixing_low_marginal {V A : Type*} [Fintype V]
    [Fintype A] [DecidableEq A] (hA : 1 ≤ Fintype.card A) (m : ℕ) (F₀ : Finset (V → A))
    (hF₀ : Fintype.card A ^ Fintype.card V ≤ 2 ^ m * F₀.card) :
    ∃ (J : Finset V) (g : V → A) (F : Finset (V → A)),
      F ⊆ F₀ ∧ F.Nonempty ∧ J.card ≤ m ∧
      (∀ h ∈ F, ∀ v ∈ J, h v = g v) ∧
      (∀ v ∉ J, ∀ a : A, Fintype.card A * (F.filter fun h => h v = a).card < 2 * F.card) := by
  classical
  have hstep : ∀ (r : ℕ) (J : Finset V) (g : V → A) (F : Finset (V → A)),
      (univ \ J).card = r →
      F ⊆ F₀ →
      (∀ h ∈ F, ∀ v ∈ J, h v = g v) →
      2 ^ J.card * Fintype.card A ^ (Fintype.card V - J.card) ≤ 2 ^ m * F.card →
      ∃ (J' : Finset V) (g' : V → A) (F' : Finset (V → A)),
        F' ⊆ F₀ ∧ F'.Nonempty ∧ J'.card ≤ m ∧
        (∀ h ∈ F', ∀ v ∈ J', h v = g' v) ∧
        (∀ v ∉ J', ∀ a : A,
          Fintype.card A * (F'.filter fun h => h v = a).card < 2 * F'.card) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro J g F hr hsub hfix hdens
      have hcard_le : F.card ≤ Fintype.card A ^ (Fintype.card V - J.card) := by
        have hinj : Set.InjOn (fun (h : V → A) (v : {v : V // v ∉ J}) => h v.val) F := by
          intro h₁ hh₁ h₂ hh₂ heq
          funext v
          by_cases hv : v ∈ J
          · exact (hfix h₁ hh₁ v hv).trans (hfix h₂ hh₂ v hv).symm
          · exact congrFun heq ⟨v, hv⟩
        have himg := card_image_of_injOn hinj
        have hle := card_le_univ (F.image fun (h : V → A) (v : {v : V // v ∉ J}) => h v.val)
        rw [himg, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe] at hle
        exact hle
      have hpos_pow : 0 < Fintype.card A ^ (Fintype.card V - J.card) := pow_pos (by omega) _
      have hFne : F.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        rw [hemp, card_empty, mul_zero] at hdens
        have : 0 < 2 ^ J.card * Fintype.card A ^ (Fintype.card V - J.card) :=
          Nat.mul_pos (Nat.two_pow_pos _) hpos_pow
        omega
      have hJle : J.card ≤ m := by
        have h1 : 2 ^ J.card * Fintype.card A ^ (Fintype.card V - J.card) ≤
            2 ^ m * Fintype.card A ^ (Fintype.card V - J.card) :=
          hdens.trans (Nat.mul_le_mul_left _ hcard_le)
        have h2 : 2 ^ J.card ≤ 2 ^ m := Nat.le_of_mul_le_mul_right h1 hpos_pow
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2
      by_cases hlow : ∀ v ∉ J, ∀ a : A,
          Fintype.card A * (F.filter fun h => h v = a).card < 2 * F.card
      · exact ⟨J, g, F, hsub, hFne, hJle, hfix, hlow⟩
      · push Not at hlow
        obtain ⟨v, hvJ, a, hheavy⟩ := hlow
        let J' := insert v J
        let g' := Function.update g v a
        let F' := F.filter fun h => h v = a
        have hJ'_card : J'.card = J.card + 1 := card_insert_of_notMem hvJ
        have hJ_lt : J.card < Fintype.card V := by
          have hv_mem : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _, hvJ⟩
          have hsdiff : 0 < (univ \ J).card := card_pos.mpr ⟨v, hv_mem⟩
          rw [card_sdiff, Finset.inter_univ, card_univ] at hsdiff
          omega
        have hr' : (univ \ J').card < r := by
          rw [← hr, card_sdiff, card_sdiff, Finset.inter_univ, Finset.inter_univ,
            card_univ, hJ'_card]
          omega
        have hdens' : 2 ^ J'.card * Fintype.card A ^ (Fintype.card V - J'.card) ≤
            2 ^ m * F'.card := by
          have hpow : Fintype.card A ^ (Fintype.card V - J.card) =
              Fintype.card A ^ (Fintype.card V - J'.card) * Fintype.card A := by
            rw [← pow_succ, hJ'_card]
            congr 1; omega
          have hmul :
              2 ^ J'.card * Fintype.card A ^ (Fintype.card V - J'.card) * Fintype.card A ≤
                2 ^ m * F'.card * Fintype.card A := by
            calc 2 ^ J'.card * Fintype.card A ^ (Fintype.card V - J'.card) * Fintype.card A
                = 2 * (2 ^ J.card * Fintype.card A ^ (Fintype.card V - J.card)) := by
                    rw [hpow, hJ'_card, pow_succ]; ring
              _ ≤ 2 * (2 ^ m * F.card) := Nat.mul_le_mul_left 2 hdens
              _ = 2 ^ m * (2 * F.card) := by ring
              _ ≤ 2 ^ m * (Fintype.card A * F'.card) := Nat.mul_le_mul_left _ hheavy
              _ = 2 ^ m * F'.card * Fintype.card A := by ring
          exact Nat.le_of_mul_le_mul_right hmul (by omega)
        refine ih (univ \ J').card hr' J' g' F' rfl ((filter_subset _ F).trans hsub) ?_ hdens'
        intro h hh u hu
        obtain ⟨hhF, hhv⟩ := mem_filter.mp hh
        rcases mem_insert.mp hu with rfl | huJ
        · simp [g', hhv]
        · have huv : u ≠ v := fun h => hvJ (h ▸ huJ)
          simp only [g', Function.update_of_ne huv]
          exact hfix h hhF u huJ
  obtain ⟨a₀⟩ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact hstep (univ \ ∅).card ∅ (fun _ => a₀) F₀ rfl (Subset.refl F₀)
    (fun _ _ _ h => absurd h (notMem_empty _)) (by simpa using hF₀)

/-! #### Hilbert-space quadratic potential helpers -/

private theorem norm_sq_sub_norm_add_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v d : E) :
    ‖v‖ ^ 2 - ‖v + d‖ ^ 2 ≤ 2 * ‖v‖ * ‖d‖ := by
  have h := norm_add_sq (𝕜 := ℂ) v d
  have hre : -(‖v‖ * ‖d‖) ≤ RCLike.re (inner ℂ v d) := by
    have h1 : |RCLike.re (inner ℂ v d)| ≤ ‖inner ℂ v d‖ := RCLike.abs_re_le_norm _
    have h2 : ‖inner ℂ v d‖ ≤ ‖v‖ * ‖d‖ := norm_inner_le_norm v d
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hd2 : 0 ≤ ‖d‖ ^ 2 := sq_nonneg _
  nlinarith

private theorem norm_sq_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → E) :
    ‖((s.card : ℝ)⁻¹ : ℂ) • ∑ a ∈ s, f a‖ ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos.le, mul_pow]
  have h1 : ‖∑ a ∈ s, f a‖ ^ 2 ≤ (∑ a ∈ s, ‖f a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  have h2 : (∑ a ∈ s, ‖f a‖) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  calc ((s.card : ℝ)⁻¹) ^ 2 * ‖∑ a ∈ s, f a‖ ^ 2
      ≤ ((s.card : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
    _ = (s.card : ℝ)⁻¹ * ∑ a ∈ s, ‖f a‖ ^ 2 := by field_simp [hpos.ne']

private theorem norm_sq_avg_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → E) (hf : ∀ a ∈ s, ‖f a‖ = 1) :
    ‖((s.card : ℝ)⁻¹ : ℂ) • ∑ a ∈ s, f a‖ ^ 2 ≤ 1 := by
  refine (norm_sq_avg_le hs f).trans_eq ?_
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [Finset.sum_congr rfl (fun a ha => show ‖f a‖ ^ 2 = 1 by rw [hf a ha, one_pow]),
    Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne']

private theorem real_avg_sq_le {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    ((s.card : ℝ)⁻¹ * ∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a ^ 2 := by
  have hsp : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [mul_pow]
  calc ((s.card : ℝ)⁻¹) ^ 2 * (∑ a ∈ s, f a) ^ 2
      ≤ ((s.card : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * ∑ a ∈ s, f a ^ 2) :=
        mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
    _ = (s.card : ℝ)⁻¹ * ∑ a ∈ s, f a ^ 2 := by field_simp [hsp.ne']

private theorem norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private theorem abs_measureProb_sub_le {W : ℕ} {ψ m : Qubits W} (hψ : ‖ψ‖ = 1) (hm : ‖m‖ ≤ 1)
    (S : Finset (Fin W → Bool)) :
    |measureProb ψ S - measureProb m S| ≤ 2 * ‖ψ - m‖ := by
  let P : Qubits W → Qubits W := fun v => WithLp.toLp 2 fun y => if y ∈ S then v.ofLp y else 0
  have hP_sq (v : Qubits W) : ‖P v‖ ^ 2 = measureProb v S := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold measureProb
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [P]
    split_ifs <;> simp
  have hP_le (v : Qubits W) : ‖P v‖ ≤ ‖v‖ := by
    have hsq : ‖P v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [P]
      split_ifs
      · exact le_rfl
      · simp
    nlinarith [norm_nonneg (P v), norm_nonneg v]
  have hP_sub : P ψ - P m = P (ψ - m) := by
    ext y; simp only [P, WithLp.ofLp_sub, Pi.sub_apply]; split_ifs <;> simp
  rw [← hP_sq ψ, ← hP_sq m]
  have hfac : ‖P ψ‖ ^ 2 - ‖P m‖ ^ 2 = (‖P ψ‖ - ‖P m‖) * (‖P ψ‖ + ‖P m‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hdiff : |‖P ψ‖ - ‖P m‖| ≤ ‖ψ - m‖ := by
    calc |‖P ψ‖ - ‖P m‖| ≤ ‖P ψ - P m‖ := abs_norm_sub_norm_le (P ψ) (P m)
      _ = ‖P (ψ - m)‖ := by rw [hP_sub]
      _ ≤ ‖ψ - m‖ := hP_le (ψ - m)
  have hsum : ‖P ψ‖ + ‖P m‖ ≤ 2 := by
    linarith [hP_le ψ, hP_le m]
  calc |‖P ψ‖ - ‖P m‖| * (‖P ψ‖ + ‖P m‖)
      ≤ ‖ψ - m‖ * 2 := mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    _ = 2 * ‖ψ - m‖ := mul_comm _ _

private theorem avg_sq_dist_one_side {W : ℕ} {γ : Type*} {s : Finset γ} (hs : s.Nonempty)
    (h : γ → Qubits W) (hh : ∀ x ∈ s, ‖h x‖ = 1) (m : Qubits W) :
    (s.card : ℝ)⁻¹ * ∑ x ∈ s, ‖h x - m‖ ^ 2 =
      1 - 2 * RCLike.re (inner ℂ (((s.card : ℝ)⁻¹ : ℂ) • ∑ x ∈ s, h x) m) + ‖m‖ ^ 2 := by
  have hspos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hterm : ∀ x ∈ s, ‖h x - m‖ ^ 2 = 1 - 2 * RCLike.re (inner ℂ (h x) m) + ‖m‖ ^ 2 := by
    intro x hx
    have hsub := norm_sub_sq (𝕜 := ℂ) (h x) m
    rw [hh x hx, one_pow] at hsub
    exact hsub
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, mul_add, mul_sub, inv_mul_cancel₀ hspos.ne',
    inv_mul_cancel_left₀ hspos.ne']
  have hinner : (s.card : ℝ)⁻¹ * (2 * ∑ x ∈ s, RCLike.re (inner ℂ (h x) m)) =
      2 * RCLike.re (inner ℂ (((s.card : ℝ)⁻¹ : ℂ) • ∑ x ∈ s, h x) m) := by
    rw [inner_smul_left, sum_inner, ← Complex.ofReal_inv, Complex.conj_ofReal,
      RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.re_sum]
    change (s.card : ℝ)⁻¹ * (2 * ∑ x ∈ s, (inner ℂ (h x) m).re) =
      2 * ((s.card : ℝ)⁻¹ * ∑ x ∈ s, (inner ℂ (h x) m).re)
    ring
  linarith

private theorem avg_sq_dist_eq_one_sub_norm_sq {W : ℕ} {α β : Type*}
    {F : Finset α} {G : Finset β} (hF : F.Nonempty) (hG : G.Nonempty)
    (f : α → Qubits W) (g : β → Qubits W)
    (hf : ∀ a ∈ F, ‖f a‖ = 1) (hg : ∀ b ∈ G, ‖g b‖ = 1) :
    let u : Qubits W := ((F.card : ℝ)⁻¹ : ℂ) • ∑ a ∈ F, f a
    let w : Qubits W := ((G.card : ℝ)⁻¹ : ℂ) • ∑ b ∈ G, g b
    let m : Qubits W := ((2 : ℝ)⁻¹ : ℂ) • (u + w)
    ‖m‖ ≤ 1 ∧
      (1 / 2 : ℝ) * (F.card : ℝ)⁻¹ * ∑ a ∈ F, ‖f a - m‖ ^ 2 +
        (1 / 2 : ℝ) * (G.card : ℝ)⁻¹ * ∑ b ∈ G, ‖g b - m‖ ^ 2 = 1 - ‖m‖ ^ 2 ∧
      4 * (1 - ‖m‖ ^ 2) = 4 - ‖u + w‖ ^ 2 := by
  intro u w m
  have hu : ‖u‖ ≤ 1 := by nlinarith [(norm_sq_avg_le_one hF f hf : ‖u‖ ^ 2 ≤ 1), norm_nonneg u]
  have hw : ‖w‖ ≤ 1 := by nlinarith [(norm_sq_avg_le_one hG g hg : ‖w‖ ^ 2 ≤ 1), norm_nonneg w]
  have hm_norm : ‖m‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hadd := norm_add_le u w
    linarith
  have havg_f : (F.card : ℝ)⁻¹ * ∑ a ∈ F, ‖f a - m‖ ^ 2 =
      1 - 2 * RCLike.re (inner ℂ u m) + ‖m‖ ^ 2 := avg_sq_dist_one_side hF f hf m
  have havg_g : (G.card : ℝ)⁻¹ * ∑ b ∈ G, ‖g b - m‖ ^ 2 =
      1 - 2 * RCLike.re (inner ℂ w m) + ‖m‖ ^ 2 := avg_sq_dist_one_side hG g hg m
  have hre_mm : RCLike.re (inner ℂ u m) + RCLike.re (inner ℂ w m) = 2 * ‖m‖ ^ 2 := by
    have h2 : RCLike.re (inner ℂ m m) = ‖m‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, pow_two, pow_two, RCLike.re_to_complex]
      simp
    have huw : u + w = ((2 : ℝ) : ℂ) • m := by
      simp only [m, smul_smul]; norm_num
    have h3 : inner ℂ (u + w) m = ((2 : ℝ) : ℂ) * inner ℂ m m := by
      rw [huw, inner_smul_left, Complex.conj_ofReal]
    have h4 : RCLike.re (inner ℂ (u + w) m) = 2 * RCLike.re (inner ℂ m m) := by
      rw [h3, RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl
    rw [inner_add_left, map_add] at h4
    linarith
  have h4 : 4 * (1 - ‖m‖ ^ 2) = 4 - ‖u + w‖ ^ 2 := by
    have hnorm : ‖m‖ = 2⁻¹ * ‖u + w‖ := by
      simp only [m, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hnorm]; ring
  refine ⟨hm_norm, ?_, h4⟩
  rw [mul_assoc, havg_f, mul_assoc, havg_g]
  linarith

/-! #### Forward-only quadratic potential and one-step query drop -/

private abbrev Bucket (n : ℕ) := Fin (n - n / 2) → Bool
private abbrev Slot (n : ℕ) := Fin (n / 2 - 1) → Bool
private abbrev BucketMap (n : ℕ) := Bucket n → Slot n

private def yesSwap {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (c h : BucketMap n) : Equiv.Perm (Fin n → Bool) :=
  bucketSwap hn Jᶜ c (fun v => (false, h v))

private def noSwap {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (c b : BucketMap n) : Equiv.Perm (Fin n → Bool) :=
  bucketSwap hn Jᶜ c (fun v => (true, b v))

private theorem bucketSwap_apply_ne_piv {n : ℕ} (hn : 6 ≤ n)
    {U : Finset (Bucket n)} (c : BucketMap n) (f : Bucket n → Bool × Slot n)
    {v : Bucket n} (hv : v ∈ U) {b : Bool} {a : Slot n} (hne : b ≠ true ∨ a ≠ c v) :
    bucketSwap hn U c f (bucketElem hn b a v) =
      if (f v).1 = b ∧ a = (f v).2 then bucketElem hn true (c v) v
      else bucketElem hn b a v := by
  simp only [bucketSwap, Equiv.trans_apply, bucketElem, Equiv.apply_symm_apply,
    Function.Involutive.coe_toPerm, bucketSwapFun, hv, ↓reduceIte]
  rw [ite_eq_right (by tauto : ¬(b = true ∧ a = c v))]
  by_cases h1 : (f v).1 = b <;> by_cases h2 : a = (f v).2
  · rw [ite_eq_left ⟨h1.symm, h2⟩, ite_eq_left ⟨h1, h2⟩]
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right (fun h => h1 h.1.symm), ite_eq_right (fun h => h1 h.1)]
  · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right (fun h => h2 h.2)]

private theorem card_filter_bucketMap_eval {n : ℕ} (v : Bucket n) (a : Slot n) :
    2 ^ (n / 2 - 1) * (univ.filter fun b : BucketMap n => b v = a).card =
      Fintype.card (BucketMap n) := by
  have heq : ∀ a' : Slot n,
      (univ.filter fun b : BucketMap n => b v = a').card =
        (univ.filter fun b : BucketMap n => b v = a).card := fun a' => by
    refine Finset.card_bij (fun b _ => Function.update b v a)
      (fun b _ => by simp)
      (fun b₁ hb₁ b₂ hb₂ heq => by
        funext u
        by_cases huv : u = v
        · subst huv
          exact (mem_filter.mp hb₁).2.trans (mem_filter.mp hb₂).2.symm
        · have := congrFun heq u
          simpa only [Function.update_of_ne huv] using this)
      (fun b hb => ⟨Function.update b v a', by simp, by
        funext u
        by_cases huv : u = v
        · subst huv; simp [(mem_filter.mp hb).2]
        · simp [Function.update_of_ne huv]⟩)
  have hsum : ∑ a' : Slot n, (univ.filter fun b : BucketMap n => b v = a').card =
      Fintype.card (BucketMap n) := by
    rw [← card_biUnion (fun a₁ _ a₂ _ hne => disjoint_left.mpr fun b hb₁ hb₂ =>
      hne ((mem_filter.mp hb₁).2.symm.trans (mem_filter.mp hb₂).2))]
    have hunion : univ.biUnion (fun a' : Slot n => univ.filter fun b : BucketMap n => b v = a') =
        univ := by
      ext b; simp
    rw [hunion, card_univ]
  rw [Finset.sum_congr rfl (fun a' _ => heq a'), Finset.sum_const, card_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  exact hsum

private theorem sum_bucketMap_eval {n : ℕ} (v : Bucket n) (φ : Slot n → ℝ) :
    (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ c : BucketMap n, φ (c v) =
      ((2 : ℝ) ^ (n / 2 - 1))⁻¹ * ∑ a : Slot n, φ a := by
  have hpart : ∑ c : BucketMap n, φ (c v) =
      ∑ a : Slot n, ((univ.filter fun c : BucketMap n => c v = a).card : ℝ) * φ a := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (BucketMap n)))
      (t := (univ : Finset (Slot n))) (g := fun c => c v) (fun _ _ => mem_univ _)
      (fun c => φ (c v))
    rw [← hfib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (fun c hc => by rw [(mem_filter.mp hc).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hpart]
  have hL : (0 : ℝ) < (2 : ℝ) ^ (n / 2 - 1) := by positivity
  have hBM : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  have hratio (a : Slot n) :
      (Fintype.card (BucketMap n) : ℝ)⁻¹ *
        ((univ.filter fun c : BucketMap n => c v = a).card : ℝ) =
      ((2 : ℝ) ^ (n / 2 - 1))⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul₀ hBM.ne', eq_mul_inv_iff_mul_eq₀ hL.ne', mul_comm]
    exact_mod_cast card_filter_bucketMap_eval v a
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, hratio a]

private theorem sum_four_regions {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (c : BucketMap n) (f : (Fin n → Bool) → ℝ) :
    ∑ z : Fin n → Bool, f z =
      (∑ v ∈ J, (∑ a : Slot n, f (bucketElem hn false a v) +
          ∑ a : Slot n, f (bucketElem hn true a v))) +
        (∑ v ∈ Jᶜ, f (bucketElem hn true (c v) v)) +
        (∑ v ∈ Jᶜ, ∑ a : Slot n, f (bucketElem hn false a v)) +
        (∑ v ∈ Jᶜ, ∑ a ∈ univ.filter (· ≠ c v), f (bucketElem hn true a v)) := by
  rw [← Fintype.sum_equiv (bucketEquiv hn).symm
    (fun p => f ((bucketEquiv hn).symm p)) f (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type_right]
  have hT : ∑ v : Bucket n, ∑ a : Slot n, f (bucketElem hn true a v) =
      (∑ v ∈ J, ∑ a : Slot n, f (bucketElem hn true a v)) +
        ∑ v ∈ Jᶜ, ∑ a : Slot n, f (bucketElem hn true a v) :=
    (Finset.sum_add_sum_compl J _).symm
  have hF : ∑ v : Bucket n, ∑ a : Slot n, f (bucketElem hn false a v) =
      (∑ v ∈ J, ∑ a : Slot n, f (bucketElem hn false a v)) +
        ∑ v ∈ Jᶜ, ∑ a : Slot n, f (bucketElem hn false a v) :=
    (Finset.sum_add_sum_compl J _).symm
  have hsplit_true (v : Bucket n) :
      ∑ a : Slot n, f (bucketElem hn true a v) =
        f (bucketElem hn true (c v) v) +
          ∑ a ∈ univ.filter (· ≠ c v), f (bucketElem hn true a v) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Slot n)) (· = c v)
      (fun a => f (bucketElem hn true a v))).symm
    rw [h1, Finset.sum_filter]
    congr 1
    rw [Finset.sum_eq_single (c v)]
    · simp
    · intro a _ ha; simp [ha]
    · intro hm; exact absurd (mem_univ _) hm
  have hTc : ∑ v ∈ Jᶜ, ∑ a : Slot n, f (bucketElem hn true a v) =
      (∑ v ∈ Jᶜ, f (bucketElem hn true (c v) v)) +
        ∑ v ∈ Jᶜ, ∑ a ∈ univ.filter (· ≠ c v), f (bucketElem hn true a v) := by
    rw [Finset.sum_congr rfl (fun v _ => hsplit_true v), Finset.sum_add_distrib]
  change (∑ v : Bucket n, ∑ a : Slot n, f (bucketElem hn true a v)) +
      (∑ v : Bucket n, ∑ a : Slot n, f (bucketElem hn false a v)) = _
  rw [hT, hF, hTc, Finset.sum_add_distrib]
  ring

private noncomputable def activeSlice {n W : ℕ} (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (φ : Qubits W) (x : Fin n → Bool) :
    EuclideanSpace ℂ ({j : Fin W // ¬∃ i, A i = j} → Bool) :=
  WithLp.toLp 2 fun ext => if active ext then φ.ofLp ((splitEquiv A).symm (x, ext)) else 0

private noncomputable abbrev inactiveSlice {n W : ℕ} (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (φ : Qubits W) (x : Fin n → Bool) :
    EuclideanSpace ℂ ({j : Fin W // ¬∃ i, A i = j} → Bool) :=
  activeSlice A (fun ext => ¬ active ext) φ x

private theorem norm_sq_eq_active_add_inactive {n W : ℕ} (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (φ : Qubits W) :
    ‖φ‖ ^ 2 =
      (∑ x : Fin n → Bool, ‖activeSlice A active φ x‖ ^ 2) +
        (∑ x : Fin n → Bool, ‖inactiveSlice A active φ x‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  rw [← Fintype.sum_equiv (splitEquiv A).symm
    (fun p => ‖φ.ofLp ((splitEquiv A).symm p)‖ ^ 2) (fun y => ‖φ.ofLp y‖ ^ 2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ext _ => ?_
  simp only [activeSlice, ite_not]
  split_ifs <;> simp

private theorem activeSlice_add {n W : ℕ} (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (φ₁ φ₂ : Qubits W) (x : Fin n → Bool) :
    activeSlice A active (φ₁ + φ₂) x =
      activeSlice A active φ₁ x + activeSlice A active φ₂ x := by
  ext ext; simp only [activeSlice, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp

private theorem activeSlice_smul {n W : ℕ} (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (c : ℂ) (φ : Qubits W) (x : Fin n → Bool) :
    activeSlice A active (c • φ) x = c • activeSlice A active φ x := by
  ext ext; simp only [activeSlice, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem activeSlice_sum {n W : ℕ} {α : Type*} (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (s : Finset α) (f : α → Qubits W) (x : Fin n → Bool) :
    activeSlice A active (∑ a ∈ s, f a) x = ∑ a ∈ s, activeSlice A active (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ext; simp [activeSlice]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, activeSlice_add, ih, Finset.sum_insert ha]

private theorem sum_activeSlice_norm_sq_le {n W : ℕ} (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (φ : Qubits W) :
    ∑ z : Fin n → Bool, ‖activeSlice A active φ z‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  have hdec := norm_sq_eq_active_add_inactive A active φ
  have hin : 0 ≤ ∑ x : Fin n → Bool, ‖inactiveSlice A active φ x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

private noncomputable def quadMix {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (ψ : Equiv.Perm (Fin n → Bool) → Qubits W)
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) : Qubits W :=
  ((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, ψ (π * yesSwap hn J c h) +
    ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) • ∑ b : BucketMap n, ψ (π * noSwap hn J c b)

private theorem activeSlice_quadMix {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (A : Fin n ↪ Fin W)
    (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop) [DecidablePred active]
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (c : BucketMap n)
    (π : Equiv.Perm (Fin n → Bool)) (z : Fin n → Bool) :
    activeSlice A active (quadMix hn J F ψ c π) z =
      ((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, activeSlice A active (ψ (π * yesSwap hn J c h)) z +
        ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) •
          ∑ b : BucketMap n, activeSlice A active (ψ (π * noSwap hn J c b)) z := by
  simp only [quadMix, activeSlice_add, activeSlice_smul, activeSlice_sum]

private noncomputable def quadPot {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (ψ : Equiv.Perm (Fin n → Bool) → Qubits W)
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) : ℝ :=
  ‖quadMix hn J F ψ c π‖ ^ 2

private noncomputable def avgPivot {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (f : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) : ℝ :=
  (Fintype.card (BucketMap n) : ℝ)⁻¹ *
    ∑ c : BucketMap n, ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
      ∑ π ∈ specPermFinset hn (pivSpec J g c), f c π

private noncomputable def avgQuadPot {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (F : Finset (BucketMap n))
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) : ℝ :=
  avgPivot hn J g (quadPot hn J F ψ)

private theorem avgPivot_const {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (C : ℝ) : avgPivot hn J g (fun _ _ => C) = C := by
  have hBM : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  have hin (c : BucketMap n) : ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
      ∑ _π ∈ specPermFinset hn (pivSpec J g c), C = C := by
    have hc : (0 : ℝ) < (specPermFinset hn (pivSpec J g c)).card :=
      Nat.cast_pos.mpr (specPermFinset_nonempty hn _).card_pos
    rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hc.ne']
  simp only [avgPivot]
  simp_rw [hin]
  rw [Finset.sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hBM.ne']

private theorem avgPivot_add {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n)) (g : BucketMap n)
    (f₁ f₂ : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => f₁ c π + f₂ c π) = avgPivot hn J g f₁ + avgPivot hn J g f₂ := by
  simp only [avgPivot, Finset.sum_add_distrib, mul_add]

private theorem avgPivot_sub {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n)) (g : BucketMap n)
    (f₁ f₂ : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => f₁ c π - f₂ c π) = avgPivot hn J g f₁ - avgPivot hn J g f₂ := by
  simp only [avgPivot, Finset.sum_sub_distrib, mul_sub]

private theorem avgPivot_mul {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n)) (g : BucketMap n)
    (C : ℝ) (f : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => C * f c π) = C * avgPivot hn J g f := by
  simp only [avgPivot, ← Finset.mul_sum]
  simp_rw [mul_left_comm _ C, ← Finset.mul_sum]
  ring

private theorem avgPivot_sum {n : ℕ} {α : Type*} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (t : Finset α)
    (G : α → BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => ∑ x ∈ t, G x c π) = ∑ x ∈ t, avgPivot hn J g (G x) := by
  simp only [avgPivot]
  have h1 (c : BucketMap n) :
      ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
        ∑ π ∈ specPermFinset hn (pivSpec J g c), ∑ x ∈ t, G x c π =
      ∑ x ∈ t, ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
        ∑ π ∈ specPermFinset hn (pivSpec J g c), G x c π := by
    rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem avgPivot_mono {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n)) (g : BucketMap n)
    {f₁ f₂ : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ}
    (h : ∀ c π, f₁ c π ≤ f₂ c π) : avgPivot hn J g f₁ ≤ avgPivot hn J g f₂ :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => h c π)
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem avgPivot_sq_le {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n)) (g : BucketMap n)
    (f : BucketMap n → Equiv.Perm (Fin n → Bool) → ℝ) :
    (avgPivot hn J g f) ^ 2 ≤ avgPivot hn J g (fun c π => f c π ^ 2) := by
  have h1 := real_avg_sq_le (s := (univ : Finset (BucketMap n))) univ_nonempty
    (fun c => ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
      ∑ π ∈ specPermFinset hn (pivSpec J g c), f c π)
  simp only [card_univ] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
    real_avg_sq_le (specPermFinset_nonempty hn _) (f c)) (inv_nonneg.mpr (Nat.cast_nonneg _)))

private theorem pivSpec_avg_bucketSwap {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g c : BucketMap n) (f : Bucket n → Bool × Slot n)
    (F : Equiv.Perm (Fin n → Bool) → ℝ) :
    ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
      ∑ π ∈ specPermFinset hn (pivSpec J g c), F (π * bucketSwap hn Jᶜ c f) =
    ((specPermFinset hn (modSpec J g f)).card : ℝ)⁻¹ *
      ∑ σ ∈ specPermFinset hn (modSpec J g f), F σ := by
  rw [card_specPermFinset_piv_eq_mod hn J g c f]
  congr 1
  rw [← Finset.sum_coe_sort (specPermFinset hn (pivSpec J g c)),
    ← Finset.sum_coe_sort (specPermFinset hn (modSpec J g f))]
  exact Fintype.sum_equiv (specPermEquiv hn J g c f) _ _ fun _ => rfl

private theorem avgPivot_bucketSwap {n : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (f : Bucket n → Bool × Slot n)
    (F : Equiv.Perm (Fin n → Bool) → ℝ) :
    avgPivot hn J g (fun c π => F (π * bucketSwap hn Jᶜ c f)) =
      ((specPermFinset hn (modSpec J g f)).card : ℝ)⁻¹ *
        ∑ σ ∈ specPermFinset hn (modSpec J g f), F σ := by
  have hBM : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [avgPivot, pivSpec_avg_bucketSwap, Finset.sum_const, card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hBM.ne']

private theorem avg_bucketSwap_eq {n : ℕ} (hn : 6 ≤ n) {ι α : Type*} [Fintype ι]
    (J : Finset (Bucket n)) (g : BucketMap n) (s : Finset α)
    (f : α → Bucket n → Bool × Slot n) (P : ι → Equiv.Perm (Fin n → Bool) → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
        (s.card : ℝ)⁻¹ * ∑ a ∈ s, P i (π * bucketSwap hn Jᶜ c (f a))) =
    (s.card : ℝ)⁻¹ * ∑ a ∈ s, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ((specPermFinset hn (modSpec J g (f a))).card : ℝ)⁻¹ *
        ∑ σ ∈ specPermFinset hn (modSpec J g (f a)), P i σ := by
  simp_rw [avgPivot_mul, avgPivot_sum, avgPivot_bucketSwap]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum]

private theorem sum_disjoint_bucketPair_le {n : ℕ} (hn : 6 ≤ n) (U : Finset (Bucket n))
    (b₁ b₂ : Bool) (a₁ a₂ : BucketMap n) (hne : ∀ v ∈ U, b₁ ≠ b₂ ∨ a₁ v ≠ a₂ v)
    (f : (Fin n → Bool) → ℝ) (hf_nn : ∀ z, 0 ≤ f z) (hf_sum : ∑ z, f z ≤ 1) :
    ∑ v ∈ U, (f (bucketElem hn b₁ (a₁ v) v) + f (bucketElem hn b₂ (a₂ v) v)) ≤ 1 := by
  rw [Finset.sum_add_distrib]
  have hinj (b : Bool) (a : BucketMap n) : Function.Injective (fun v => bucketElem hn b (a v) v) :=
    fun v₁ v₂ heq => by
      have := congrArg (bucketEquiv hn) heq
      simp only [bucketElem, Equiv.apply_symm_apply, Prod.mk.injEq] at this
      exact this.2.2
  have hdisj : Disjoint (U.image fun v => bucketElem hn b₁ (a₁ v) v)
      (U.image fun v => bucketElem hn b₂ (a₂ v) v) := disjoint_left.mpr fun x hx₁ hx₂ => by
    obtain ⟨v₁, hv₁, rfl⟩ := mem_image.mp hx₁
    obtain ⟨v₂, _, heq⟩ := mem_image.mp hx₂
    have := congrArg (bucketEquiv hn) heq
    simp only [bucketElem, Equiv.apply_symm_apply, Prod.mk.injEq] at this
    obtain ⟨hb, ha, rfl⟩ := this
    rcases hne v₂ hv₁ with h | h
    · exact h hb.symm
    · exact h ha.symm
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ heq => hinj b₁ a₁ heq),
      ← Finset.sum_image (f := f) (fun _ _ _ _ heq => hinj b₂ a₂ heq),
      ← Finset.sum_union hdisj]
  exact (Finset.sum_le_univ_sum_of_nonneg hf_nn).trans hf_sum

private theorem sum_two_mul_cs_le_eight_div_sqrt {α : Type*} (s : Finset α)
    (u v : α → ℝ) (hu : ∀ a ∈ s, 0 ≤ u a) (hv : ∀ a ∈ s, 0 ≤ v a)
    {L : ℝ} (hL : 0 < L)
    (hu_sq : ∑ a ∈ s, u a ^ 2 ≤ 4) (hv_sq : ∑ a ∈ s, v a ^ 2 ≤ 4 / L) :
    ∑ a ∈ s, 2 * u a * v a ≤ 8 / Real.sqrt L := by
  have hsqrtL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsq : (∑ a ∈ s, u a * v a) ^ 2 ≤ (4 / Real.sqrt L) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hL.le]
    refine (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans ?_
    calc (∑ a ∈ s, u a ^ 2) * (∑ a ∈ s, v a ^ 2)
        ≤ 4 * (4 / L) := mul_le_mul hu_sq hv_sq
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ = 4 ^ 2 / L := by ring
  have hnn : 0 ≤ ∑ a ∈ s, u a * v a :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hu a ha) (hv a ha)
  have h4L : ∑ a ∈ s, u a * v a ≤ 4 / Real.sqrt L := by
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hsqrtL.le]
  have h2mul : ∑ a ∈ s, 2 * u a * v a = 2 * ∑ a ∈ s, u a * v a := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have h8 : 2 * (4 / Real.sqrt L) = 8 / Real.sqrt L := by ring
  linarith

private theorem sum_filter_ite_eq {α β E : Type*} [DecidableEq β] [AddCommGroup E]
    (S : Finset α) (key : α → β) (a : β) (piv f g : α → E)
    (hg : ∀ x ∈ S, g x = if key x = a then piv x else f x) :
    ∑ x ∈ S, g x = (∑ x ∈ S, f x) + ∑ x ∈ S.filter (fun x => key x = a), (piv x - f x) := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hg x hx]; split_ifs <;> abel

private theorem sum_bucket_sub_le {n : ℕ} (hn : 6 ≤ n) (b : Bool)
    (U : Finset (Bucket n)) (slots : Bucket n → Finset (Slot n))
    (f : (Fin n → Bool) → ℝ) (hf_nn : ∀ z, 0 ≤ f z) {B : ℝ} (hf_sum : ∑ z, f z ≤ B) :
    ∑ v ∈ U, ∑ a ∈ slots v, f (bucketElem hn b a v) ≤ B := by
  rw [Finset.sum_sigma']
  have hinj : Function.Injective fun p : Σ _ : Bucket n, Slot n => bucketElem hn b p.2 p.1 := by
    rintro ⟨v₁, a₁⟩ ⟨v₂, a₂⟩ h
    have h' := congrArg (bucketEquiv hn) h
    simp only [bucketElem, Equiv.apply_symm_apply, Prod.mk.injEq] at h'
    exact Sigma.ext h'.2.2 (heq_of_eq h'.2.1)
  rw [← Finset.sum_image (f := f) (fun _ _ _ _ h => hinj h)]
  exact (Finset.sum_le_univ_sum_of_nonneg hf_nn).trans hf_sum

/-- Sum of squared perturbation vectors across `Jᶜ × slots` is at most `4 / 2 ^ (n / 2 - 1)`. -/
private theorem region_perturbation_sq_sum_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hn : 6 ≤ n) (J : Finset (Bucket n)) (c : BucketMap n)
    (b₀ : Bool) (slots : Bucket n → Finset (Slot n))
    (S : Finset (BucketMap n)) (N : ℝ) (hN_pos : 0 < N) (hSN : (S.card : ℝ) ≤ N)
    (hlow : ∀ v ∈ Jᶜ, ∀ a ∈ slots v,
      ((S.filter fun x => x v = a).card : ℝ) ≤ 2 * N / (2 : ℝ) ^ (n / 2 - 1))
    (ψ_swap : BucketMap n → (Fin n → Bool) → E)
    (hψ_sum : ∀ x ∈ S, ∑ z : Fin n → Bool, ‖ψ_swap x z‖ ^ 2 ≤ 1)
    (hdisj : ∀ x ∈ S, ∀ v ∈ Jᶜ, x v ∈ slots v → true ≠ b₀ ∨ c v ≠ x v) :
    ∑ v ∈ Jᶜ, ∑ a ∈ slots v,
        ‖(N⁻¹ : ℂ) • ∑ x ∈ S.filter (fun x => x v = a),
          (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))‖ ^ 2 ≤
      4 / (2 : ℝ) ^ (n / 2 - 1) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_pos : 0 < L := by positivity
  let term (v : Bucket n) (a : Slot n) : ℝ :=
    ∑ x ∈ S.filter (fun x => x v = a),
      (‖ψ_swap x (bucketElem hn true (c v) v)‖ ^ 2 + ‖ψ_swap x (bucketElem hn b₀ a v)‖ ^ 2)
  have hterm (v : Bucket n) (hv : v ∈ Jᶜ) (a : Slot n) (ha : a ∈ slots v) :
      ‖(N⁻¹ : ℂ) • ∑ x ∈ S.filter (fun x => x v = a),
        (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))‖ ^ 2 ≤
      (4 / (L * N)) * term v a := by
    let Sva := S.filter (fun x => x v = a)
    have hcard_le : (Sva.card : ℝ) ≤ 2 * N / L := hlow v hv a ha
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN_pos.le,
      mul_pow]
    have hcs1 : ‖∑ x ∈ Sva,
          (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))‖ ^ 2 ≤
        (Sva.card : ℝ) * ∑ x ∈ Sva,
          ‖ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v)‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Sva _) 2).trans sq_sum_le_card_mul_sum_sq
    have hsub_le : ∑ x ∈ Sva,
          ‖ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v)‖ ^ 2 ≤
        2 * term v a := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h2 := norm_add_sq_le_two
        (ψ_swap x (bucketElem hn true (c v) v)) (-ψ_swap x (bucketElem hn b₀ a v))
      rw [← sub_eq_add_neg, norm_neg] at h2
      linarith
    have hterm_nn : 0 ≤ term v a :=
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (N⁻¹) ^ 2 * ‖∑ x ∈ Sva, _‖ ^ 2
        ≤ (N⁻¹) ^ 2 * ((Sva.card : ℝ) * (2 * term v a)) :=
          mul_le_mul_of_nonneg_left
            (hcs1.trans (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _))) (sq_nonneg _)
      _ ≤ (N⁻¹) ^ 2 * ((2 * N / L) * (2 * term v a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by linarith))
            (sq_nonneg _)
      _ = (4 / (L * N)) * term v a := by
          field_simp [hN_pos.ne', hL_pos.ne']
          ring
  have hswap : ∑ v ∈ Jᶜ, ∑ a ∈ slots v, term v a =
      ∑ x ∈ S, ∑ v ∈ Jᶜ.filter (fun v => x v ∈ slots v),
        (‖ψ_swap x (bucketElem hn true (c v) v)‖ ^ 2 +
          ‖ψ_swap x (bucketElem hn b₀ (x v) v)‖ ^ 2) := by
    have hinner (v : Bucket n) : ∑ a ∈ slots v, term v a =
        ∑ x ∈ S.filter (fun x => x v ∈ slots v),
          (‖ψ_swap x (bucketElem hn true (c v) v)‖ ^ 2 +
            ‖ψ_swap x (bucketElem hn b₀ (x v) v)‖ ^ 2) := by
      have hf := Finset.sum_fiberwise_of_maps_to
        (s := S.filter (fun x => x v ∈ slots v)) (t := slots v) (g := fun x => x v)
        (fun x hx => (mem_filter.mp hx).2)
        (fun x => ‖ψ_swap x (bucketElem hn true (c v) v)‖ ^ 2 +
          ‖ψ_swap x (bucketElem hn b₀ (x v) v)‖ ^ 2)
      rw [← hf]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hfilt : (S.filter fun x => x v ∈ slots v).filter (fun x => x v = a) =
          S.filter (fun x => x v = a) := by
        ext x
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ ha⟩, h.2⟩⟩
      rw [hfilt]
      exact Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    simp_rw [hinner, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hper_x (x : BucketMap n) (hx : x ∈ S) :
      ∑ v ∈ Jᶜ.filter (fun v => x v ∈ slots v),
        (‖ψ_swap x (bucketElem hn true (c v) v)‖ ^ 2 +
          ‖ψ_swap x (bucketElem hn b₀ (x v) v)‖ ^ 2) ≤ 1 :=
    sum_disjoint_bucketPair_le hn (Jᶜ.filter fun v => x v ∈ slots v) true b₀ c x
      (fun v hv => hdisj x hx v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
      (fun z => ‖ψ_swap x z‖ ^ 2) (fun _ => sq_nonneg _) (hψ_sum x hx)
  calc ∑ v ∈ Jᶜ, ∑ a ∈ slots v, _
      ≤ ∑ v ∈ Jᶜ, ∑ a ∈ slots v, (4 / (L * N)) * term v a :=
        Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun a ha => hterm v hv a ha
    _ = (4 / (L * N)) * ∑ v ∈ Jᶜ, ∑ a ∈ slots v, term v a := by simp_rw [← Finset.mul_sum]
    _ = (4 / (L * N)) * ∑ x ∈ S, ∑ v ∈ Jᶜ.filter (fun v => x v ∈ slots v), _ := by rw [hswap]
    _ ≤ (4 / (L * N)) * ∑ _x ∈ S, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => hper_x x hx) (by positivity)
    _ ≤ (4 / (L * N)) * N := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact mul_le_mul_of_nonneg_left hSN (by positivity)
    _ = 4 / L := by field_simp [hL_pos.ne', hN_pos.ne']

private theorem region_perturbation_drop_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hn : 6 ≤ n) (J : Finset (Bucket n)) (c : BucketMap n)
    (b₀ : Bool) (slots : Bucket n → Finset (Slot n))
    (S : Finset (BucketMap n)) (N : ℝ) (hN_pos : 0 < N) (hSN : (S.card : ℝ) ≤ N)
    (hlow : ∀ v ∈ Jᶜ, ∀ a ∈ slots v,
      ((S.filter fun x => x v = a).card : ℝ) ≤ 2 * N / (2 : ℝ) ^ (n / 2 - 1))
    (V V' : (Fin n → Bool) → E)
    (ψ_swap : BucketMap n → (Fin n → Bool) → E)
    (hψ_sum : ∀ x ∈ S, ∑ z : Fin n → Bool, ‖ψ_swap x z‖ ^ 2 ≤ 1)
    (hdisj : ∀ x ∈ S, ∀ v ∈ Jᶜ, x v ∈ slots v → true ≠ b₀ ∨ c v ≠ x v)
    (hV_sum : ∑ z : Fin n → Bool, ‖V z‖ ^ 2 ≤ 4)
    (hV'_eq : ∀ v ∈ Jᶜ, ∀ a ∈ slots v,
      V' (bucketElem hn b₀ a v) = V (bucketElem hn b₀ a v) +
        (N⁻¹ : ℂ) • ∑ x ∈ S.filter (fun x => x v = a),
          (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))) :
    ∑ v ∈ Jᶜ, ∑ a ∈ slots v,
        (‖V (bucketElem hn b₀ a v)‖ ^ 2 - ‖V' (bucketElem hn b₀ a v)‖ ^ 2) ≤
      8 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_pos : 0 < L := by positivity
  let Δ (v : Bucket n) (a : Slot n) : E :=
    (N⁻¹ : ℂ) • ∑ x ∈ S.filter (fun x => x v = a),
      (ψ_swap x (bucketElem hn true (c v) v) - ψ_swap x (bucketElem hn b₀ a v))
  have hΔ_sq : ∑ v ∈ Jᶜ, ∑ a ∈ slots v, ‖Δ v a‖ ^ 2 ≤ 4 / L :=
    region_perturbation_sq_sum_le hn J c b₀ slots S N hN_pos hSN hlow ψ_swap hψ_sum hdisj
  have hV_sub : ∑ v ∈ Jᶜ, ∑ a ∈ slots v, ‖V (bucketElem hn b₀ a v)‖ ^ 2 ≤ 4 :=
    sum_bucket_sub_le hn b₀ Jᶜ slots (fun z => ‖V z‖ ^ 2) (fun _ => sq_nonneg _) hV_sum
  have hcs : ∑ v ∈ Jᶜ, ∑ a ∈ slots v,
      2 * ‖V (bucketElem hn b₀ a v)‖ * ‖Δ v a‖ ≤ 8 / Real.sqrt L := by
    simpa only [Finset.sum_sigma] using
      sum_two_mul_cs_le_eight_div_sqrt (Jᶜ.sigma slots)
        (fun p => ‖V (bucketElem hn b₀ p.2 p.1)‖) (fun p => ‖Δ p.1 p.2‖)
        (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hL_pos
        (by simpa only [Finset.sum_sigma] using hV_sub)
        (by simpa only [Finset.sum_sigma] using hΔ_sq)
  refine (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun a ha => ?_).trans hcs
  rw [hV'_eq v hv a ha]
  exact norm_sq_sub_norm_add_sq_le _ _

/-- Active-slice decomposition of the one-step quadratic potential change under a forward query. -/
private theorem quadPot_forward_step_diff_eq {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (F : Finset (BucketMap n))
    (ψ ψ' : Equiv.Perm (Fin n → Bool) → Qubits W)
    (A : Fin n ↪ Fin W) (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop)
    [DecidablePred active]
    (hstep : ∀ σ x ext,
      (ψ' σ).ofLp ((splitEquiv A).symm (x, ext)) =
        if active ext then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext)))
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
    let α (σ : Equiv.Perm (Fin n → Bool)) (z : Fin n → Bool) := activeSlice A active (ψ σ) z
    let V (z : Fin n → Bool) := activeSlice A active (quadMix hn J F ψ c π) z
    let V' (z : Fin n → Bool) :=
      ((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, α (π * yesSwap hn J c h) (yesSwap hn J c h z) +
        ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) •
          ∑ b : BucketMap n, α (π * noSwap hn J c b) (noSwap hn J c b z)
    quadPot hn J F ψ c π - quadPot hn J F ψ' c π =
      ∑ z : Fin n → Bool, (‖V z‖ ^ 2 - ‖V' z‖ ^ 2) := by
  intro α V V'
  unfold quadPot
  rw [norm_sq_eq_active_add_inactive A active, norm_sq_eq_active_add_inactive A active]
  have hin_all (σ : Equiv.Perm (Fin n → Bool)) (x : Fin n → Bool) :
      inactiveSlice A active (ψ' σ) x = inactiveSlice A active (ψ σ) x := by
    ext ext
    simp only [inactiveSlice, activeSlice]
    split_ifs with h
    · rfl
    · rw [hstep, ite_eq_right h]
  have hin_sum :
      (∑ x : Fin n → Bool, ‖inactiveSlice A active (quadMix hn J F ψ' c π) x‖ ^ 2) =
      (∑ x : Fin n → Bool, ‖inactiveSlice A active (quadMix hn J F ψ c π) x‖ ^ 2) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [inactiveSlice, activeSlice_quadMix, hin_all]
  have hact_swap (f : Bucket n → Bool × Slot n) (z : Fin n → Bool) :
      activeSlice A active (ψ' (π * bucketSwap hn Jᶜ c f)) (π z) =
        α (π * bucketSwap hn Jᶜ c f) (bucketSwap hn Jᶜ c f z) := by
    ext ext
    simp only [activeSlice, α]
    split_ifs with hact
    · rw [hstep, ite_eq_left hact, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
        Equiv.symm_apply_apply, bucketSwap_symm]
    · rfl
  have hact2 (z : Fin n → Bool) :
      activeSlice A active (quadMix hn J F ψ' c π) (π z) = V' z := by
    simp only [V', activeSlice_quadMix, yesSwap, noSwap, hact_swap]
  have hre2 :
      ∑ y : Fin n → Bool, ‖activeSlice A active (quadMix hn J F ψ' c π) y‖ ^ 2 =
      ∑ z : Fin n → Bool, ‖V' z‖ ^ 2 :=
    (Fintype.sum_equiv π (fun z => ‖V' z‖ ^ 2) _ fun z => by rw [hact2 z]).symm
  rw [hin_sum, hre2, Finset.sum_sub_distrib]
  change _ - _ = _
  ring

/-- Unified bucket-swap perturbation formula on the `halfBit = false` (YES-side) and
`halfBit = true, a ≠ c v` (NO-side) regions for `quadPot_forward_step_pointwise_le`. -/
private theorem sum_bucketSwap_filter_perturbation {n : ℕ} {E : Type*} [AddCommGroup E]
    (hn : 6 ≤ n) (J : Finset (Bucket n)) (c : BucketMap n) (b₀ : Bool)
    (S : Finset (BucketMap n)) (g : BucketMap n → (Fin n → Bool) → E)
    {v : Bucket n} (hv : v ∈ Jᶜ) {a : Slot n} (hne : b₀ ≠ true ∨ a ≠ c v) :
    ∑ x ∈ S, g x (bucketSwap hn Jᶜ c (fun u => (b₀, x u)) (bucketElem hn b₀ a v)) =
      (∑ x ∈ S, g x (bucketElem hn b₀ a v)) +
        ∑ x ∈ S.filter (fun x => x v = a),
          (g x (bucketElem hn true (c v) v) - g x (bucketElem hn b₀ a v)) := by
  refine sum_filter_ite_eq S (fun x => x v) a
    (fun x => g x (bucketElem hn true (c v) v)) (fun x => g x (bucketElem hn b₀ a v)) _
    fun x _ => ?_
  rw [bucketSwap_apply_ne_piv hn c (fun u => (b₀, x u)) hv hne]
  simp only [true_and]
  by_cases xva : x v = a <;> simp [xva, Ne.symm]

/-- Pointwise four-region potential drop bound for a fixed `(c, π)`. -/
private theorem quadPot_forward_step_pointwise_le {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (F : Finset (BucketMap n)) (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (ψ ψ' : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ_unit : ∀ σ, ‖ψ σ‖ = 1)
    (A : Fin n ↪ Fin W) (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop)
    [DecidablePred active]
    (hstep : ∀ σ x ext,
      (ψ' σ).ofLp ((splitEquiv A).symm (x, ext)) =
        if active ext then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext)))
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
    quadPot hn J F ψ c π - quadPot hn J F ψ' c π ≤
      (∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
        (bucketElem hn true (c v) v)‖ ^ 2) + 16 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_pos : 0 < L := by positivity
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
  have hBM_pos : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  let α (σ : Equiv.Perm (Fin n → Bool)) (z : Fin n → Bool) := activeSlice A active (ψ σ) z
  have hα_sum_le (σ : Equiv.Perm (Fin n → Bool)) : ∑ z : Fin n → Bool, ‖α σ z‖ ^ 2 ≤ 1 :=
    (sum_activeSlice_norm_sq_le A active (ψ σ)).trans_eq (by rw [hψ_unit σ, one_pow])
  let V (z : Fin n → Bool) := activeSlice A active (quadMix hn J F ψ c π) z
  let V' (z : Fin n → Bool) :=
    ((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, α (π * yesSwap hn J c h) (yesSwap hn J c h z) +
      ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) •
        ∑ b : BucketMap n, α (π * noSwap hn J c b) (noSwap hn J c b z)
  have hV_sum_le4 : ∑ z : Fin n → Bool, ‖V z‖ ^ 2 ≤ 4 := by
    have hq_le : ‖quadMix hn J F ψ c π‖ ^ 2 ≤ 4 := by
      have hu := norm_sq_avg_le_one hFne (fun h => ψ (π * yesSwap hn J c h)) (fun _ _ => hψ_unit _)
      have hw := norm_sq_avg_le_one (s := (univ : Finset (BucketMap n))) univ_nonempty
        (fun b => ψ (π * noSwap hn J c b)) (fun _ _ => hψ_unit _)
      simp only [card_univ] at hw
      exact (norm_add_sq_le_two _ _).trans (by linarith)
    exact (sum_activeSlice_norm_sq_le A active (quadMix hn J F ψ c π)).trans hq_le
  rw [quadPot_forward_step_diff_eq hn J F ψ ψ' A active hstep c π,
    sum_four_regions hn J c (fun z => ‖V z‖ ^ 2 - ‖V' z‖ ^ 2)]
  have hR1 : ∑ v ∈ J,
      ((∑ a : Slot n, (‖V (bucketElem hn false a v)‖ ^ 2 - ‖V' (bucketElem hn false a v)‖ ^ 2)) +
        (∑ a : Slot n, (‖V (bucketElem hn true a v)‖ ^ 2 - ‖V' (bucketElem hn true a v)‖ ^ 2))) =
      0 := by
    refine Finset.sum_eq_zero fun v hv => ?_
    have hv' : v ∉ Jᶜ := by simp [hv]
    have hVeq (b : Bool) (a : Slot n) : V' (bucketElem hn b a v) = V (bucketElem hn b a v) := by
      simp only [V', V, activeSlice_quadMix, α, yesSwap, noSwap,
        bucketSwap_apply_not_mem hn _ _ hv']
    simp [hVeq]
  have hR2 : ∑ v ∈ Jᶜ, (‖V (bucketElem hn true (c v) v)‖ ^ 2 -
      ‖V' (bucketElem hn true (c v) v)‖ ^ 2) ≤ ∑ v ∈ Jᶜ, ‖V (bucketElem hn true (c v) v)‖ ^ 2 :=
    Finset.sum_le_sum fun v _ => by linarith [sq_nonneg ‖V' (bucketElem hn true (c v) v)‖]
  have hR3 : ∑ v ∈ Jᶜ, ∑ a : Slot n,
      (‖V (bucketElem hn false a v)‖ ^ 2 - ‖V' (bucketElem hn false a v)‖ ^ 2) ≤
        8 / Real.sqrt L := by
    refine region_perturbation_drop_le hn J c false (fun _ => univ) F F.card hF_pos le_rfl
      (fun v hv a _ => by
        rw [le_div_iff₀ hL_pos, mul_comm]
        dsimp only [L]
        exact_mod_cast hF_low v (by simpa using hv) a)
      V V' (fun h z => α (π * yesSwap hn J c h) z) (fun h _ => hα_sum_le _)
      (fun _ _ _ _ _ => Or.inl (by decide : true ≠ false)) hV_sum_le4 fun v hv a _ => ?_
    have hno (b : BucketMap n) :
        noSwap hn J c b (bucketElem hn false a v) = bucketElem hn false a v := by
      rw [noSwap, bucketSwap_apply_ne_piv hn c (fun u => (true, b u)) hv
        (Or.inl Bool.false_ne_true)]
      simp only [Bool.true_eq_false, false_and, ↓reduceIte]
    have hyes := sum_bucketSwap_filter_perturbation hn J c false F
      (fun h z => α (π * yesSwap hn J c h) z) hv (a := a) (Or.inl Bool.false_ne_true)
    simp only [V', V, activeSlice_quadMix, α, hno]
    rw [show ∑ h ∈ F, activeSlice A active (ψ (π * yesSwap hn J c h))
        (yesSwap hn J c h (bucketElem hn false a v)) = _ from hyes, smul_add]
    abel
  have hR4 : ∑ v ∈ Jᶜ, ∑ a ∈ univ.filter (· ≠ c v),
      (‖V (bucketElem hn true a v)‖ ^ 2 - ‖V' (bucketElem hn true a v)‖ ^ 2) ≤ 8 / Real.sqrt L := by
    refine region_perturbation_drop_le hn J c true (fun v => univ.filter (· ≠ c v))
      univ (Fintype.card (BucketMap n)) hBM_pos (by simp)
      (fun v _ a _ => by
        rw [le_div_iff₀ hL_pos, mul_comm]
        have hnat := card_filter_bucketMap_eval v a
        dsimp only [L]
        cast_linarith)
      V V' (fun b z => α (π * noSwap hn J c b) z) (fun b _ => hα_sum_le _)
      (fun b _ v _ hb => Or.inr (mem_filter.mp hb).2.symm) hV_sum_le4 fun v hv a ha => ?_
    have hne : a ≠ c v := (mem_filter.mp ha).2
    have hyes_sum : ∑ h ∈ F, α (π * yesSwap hn J c h) (yesSwap hn J c h (bucketElem hn true a v)) =
        ∑ h ∈ F, α (π * yesSwap hn J c h) (bucketElem hn true a v) :=
      Finset.sum_congr rfl fun h _ => by
        rw [yesSwap, bucketSwap_apply_ne_piv hn c (fun u => (false, h u)) hv (Or.inr hne)]
        simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    have hno := sum_bucketSwap_filter_perturbation hn J c true univ
      (fun b z => α (π * noSwap hn J c b) z) hv (Or.inr hne)
    simp only [V', V, activeSlice_quadMix, α, hyes_sum]
    rw [show ∑ b : BucketMap n, activeSlice A active (ψ (π * noSwap hn J c b))
        (noSwap hn J c b (bucketElem hn true a v)) = _ from hno, smul_add]
    abel
  have h16 : 8 / Real.sqrt L + 8 / Real.sqrt L = 16 / Real.sqrt L := by ring
  linarith

/-- Average active-slice mass on the pivot slots `{bucketElem true (c v) v | v ∈ Jᶜ}` is at most
`4 / 2 ^ (n / 2 - 1)`. -/
private theorem avgPivot_pivot_mass_le {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n)) (hFne : F.Nonempty)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ_unit : ∀ σ, ‖ψ σ‖ = 1)
    (A : Fin n ↪ Fin W) (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop)
    [DecidablePred active] :
    avgPivot hn J g (fun c π =>
      ∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
        (bucketElem hn true (c v) v)‖ ^ 2) ≤ 4 / (2 : ℝ) ^ (n / 2 - 1) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_pos : 0 < L := by positivity
  let α (σ : Equiv.Perm (Fin n → Bool)) (z : Fin n → Bool) := activeSlice A active (ψ σ) z
  have hα_sum_le (σ : Equiv.Perm (Fin n → Bool)) : ∑ z : Fin n → Bool, ‖α σ z‖ ^ 2 ≤ 1 :=
    (sum_activeSlice_norm_sq_le A active (ψ σ)).trans_eq (by rw [hψ_unit σ, one_pow])
  have hV_piv_le (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) (v : Bucket n) :
      ‖activeSlice A active (quadMix hn J F ψ c π) (bucketElem hn true (c v) v)‖ ^ 2 ≤
        2 * (F.card : ℝ)⁻¹ * ∑ h ∈ F,
            ‖α (π * yesSwap hn J c h) (bucketElem hn true (c v) v)‖ ^ 2 +
          2 * (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ b : BucketMap n,
            ‖α (π * noSwap hn J c b) (bucketElem hn true (c v) v)‖ ^ 2 := by
    simp only [activeSlice_quadMix, α]
    have h2 := norm_add_sq_le_two
      (((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, α (π * yesSwap hn J c h) (bucketElem hn true (c v) v))
      (((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) •
        ∑ b : BucketMap n, α (π * noSwap hn J c b) (bucketElem hn true (c v) v))
    have hcs_h := norm_sq_avg_le hFne
      (fun h => α (π * yesSwap hn J c h) (bucketElem hn true (c v) v))
    have hcs_b := norm_sq_avg_le (s := (univ : Finset (BucketMap n))) univ_nonempty
      (fun b => α (π * noSwap hn J c b) (bucketElem hn true (c v) v))
    simp only [card_univ] at hcs_b
    linarith
  have havg_f (f : Bucket n → Bool × Slot n) :
      avgPivot hn J g (fun c π =>
        ∑ v ∈ Jᶜ, ‖α (π * bucketSwap hn Jᶜ c f) (bucketElem hn true (c v) v)‖ ^ 2) ≤ 1 / L := by
    let Sf := specPermFinset hn (modSpec J g f)
    have hSf_pos : (0 : ℝ) < Sf.card :=
      Nat.cast_pos.mpr (specPermFinset_nonempty hn (modSpec J g f)).card_pos
    have hrew (c : BucketMap n) :
        ((specPermFinset hn (pivSpec J g c)).card : ℝ)⁻¹ *
          ∑ π ∈ specPermFinset hn (pivSpec J g c),
            ∑ v ∈ Jᶜ, ‖α (π * bucketSwap hn Jᶜ c f) (bucketElem hn true (c v) v)‖ ^ 2 =
        (Sf.card : ℝ)⁻¹ * ∑ σ ∈ Sf, ∑ v ∈ Jᶜ, ‖α σ (bucketElem hn true (c v) v)‖ ^ 2 :=
      pivSpec_avg_bucketSwap hn J g c f
        (fun σ => ∑ v ∈ Jᶜ, ‖α σ (bucketElem hn true (c v) v)‖ ^ 2)
    simp only [avgPivot, hrew]
    rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
    have hper_σ (σ : Equiv.Perm (Fin n → Bool)) :
        (Fintype.card (BucketMap n) : ℝ)⁻¹ *
          ∑ c : BucketMap n, ∑ v ∈ Jᶜ, ‖α σ (bucketElem hn true (c v) v)‖ ^ 2 ≤ 1 / L := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hstep_v (v : Bucket n) :
          (Fintype.card (BucketMap n) : ℝ)⁻¹ *
            ∑ c : BucketMap n, ‖α σ (bucketElem hn true (c v) v)‖ ^ 2 =
          L⁻¹ * ∑ a : Slot n, ‖α σ (bucketElem hn true a v)‖ ^ 2 :=
        sum_bucketMap_eval v (fun a => ‖α σ (bucketElem hn true a v)‖ ^ 2)
      simp_rw [hstep_v, ← Finset.mul_sum]
      have hsub := sum_bucket_sub_le hn true Jᶜ (fun _ => univ) (fun z => ‖α σ z‖ ^ 2)
        (fun _ => sq_nonneg _) (hα_sum_le σ)
      calc L⁻¹ * ∑ v ∈ Jᶜ, ∑ a : Slot n, ‖α σ (bucketElem hn true a v)‖ ^ 2
          ≤ L⁻¹ * 1 := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hL_pos.le)
        _ = 1 / L := by rw [mul_one, one_div]
    calc (Sf.card : ℝ)⁻¹ * ∑ σ ∈ Sf,
            (Fintype.card (BucketMap n) : ℝ)⁻¹ *
              ∑ c : BucketMap n, ∑ v ∈ Jᶜ, ‖α σ (bucketElem hn true (c v) v)‖ ^ 2
        ≤ (Sf.card : ℝ)⁻¹ * ∑ _σ ∈ Sf, (1 / L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hper_σ σ)
            (inv_nonneg.mpr hSf_pos.le)
      _ = 1 / L := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hSf_pos.ne']
  have hsum_bound {γ : Type} (s : Finset γ) (hs : s.Nonempty)
      (f : γ → Bucket n → Bool × Slot n) :
      2 * (s.card : ℝ)⁻¹ * avgPivot hn J g (fun c π =>
          ∑ x ∈ s, ∑ v ∈ Jᶜ,
            ‖α (π * bucketSwap hn Jᶜ c (f x)) (bucketElem hn true (c v) v)‖ ^ 2) ≤ 2 / L := by
    have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    rw [avgPivot_sum]
    calc 2 * (s.card : ℝ)⁻¹ * ∑ x ∈ s, avgPivot hn J g (fun c π =>
            ∑ v ∈ Jᶜ, ‖α (π * bucketSwap hn Jᶜ c (f x)) (bucketElem hn true (c v) v)‖ ^ 2)
        ≤ 2 * (s.card : ℝ)⁻¹ * ∑ _x ∈ s, (1 / L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => havg_f (f x)) (by positivity)
      _ = 2 / L := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hs_pos.ne']
          ring
  have hsplit_le :
      avgPivot hn J g (fun c π =>
          ∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
            (bucketElem hn true (c v) v)‖ ^ 2) ≤
        2 * (F.card : ℝ)⁻¹ * avgPivot hn J g (fun c π =>
            ∑ h ∈ F, ∑ v ∈ Jᶜ, ‖α (π * yesSwap hn J c h) (bucketElem hn true (c v) v)‖ ^ 2) +
          2 * (Fintype.card (BucketMap n) : ℝ)⁻¹ * avgPivot hn J g (fun c π =>
            ∑ b : BucketMap n, ∑ v ∈ Jᶜ,
              ‖α (π * noSwap hn J c b) (bucketElem hn true (c v) v)‖ ^ 2) := by
    rw [← avgPivot_mul, ← avgPivot_mul, ← avgPivot_add]
    refine avgPivot_mono hn J g fun c π => (Finset.sum_le_sum fun v _ => hV_piv_le c π v).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Jᶜ) (t := F), Finset.sum_comm (s := Jᶜ) (t := univ)]
  have hY := hsum_bound F hFne (fun h v => (false, h v))
  have hN := hsum_bound (univ : Finset (BucketMap n)) univ_nonempty (fun b v => (true, b v))
  simp only [card_univ] at hN
  simp only [yesSwap, noSwap] at hsplit_le
  exact hsplit_le.trans ((add_le_add hY hN).trans_eq (by ring))

private theorem forward_step_potential_drop_le {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n))
    (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (ψ ψ' : Equiv.Perm (Fin n → Bool) → Qubits W)
    (hψ_unit : ∀ σ, ‖ψ σ‖ = 1)
    (A : Fin n ↪ Fin W) (active : ({j : Fin W // ¬∃ i, A i = j} → Bool) → Prop)
    [DecidablePred active]
    (hstep : ∀ σ x ext,
      (ψ' σ).ofLp ((splitEquiv A).symm (x, ext)) =
        if active ext then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext))) :
    avgQuadPot hn J g F ψ - avgQuadPot hn J g F ψ' ≤ 18 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let L : ℝ := (2 : ℝ) ^ (n / 2 - 1)
  have hL_ge4 : (4 : ℝ) ≤ L := by
    dsimp only [L]
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (n / 2 - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL_pos : 0 < L := by positivity
  have hsqrtL_pos : 0 < Real.sqrt L := by positivity
  have h4L_le : 4 / L ≤ 2 / Real.sqrt L := by
    rw [div_le_div_iff₀ hL_pos hsqrtL_pos]
    nlinarith [sq_nonneg (Real.sqrt L - 2), Real.mul_self_sqrt hL_pos.le]
  calc avgQuadPot hn J g F ψ - avgQuadPot hn J g F ψ'
      = avgPivot hn J g (fun c π => quadPot hn J F ψ c π - quadPot hn J F ψ' c π) := by
        simp only [avgQuadPot, avgPivot_sub]
    _ ≤ avgPivot hn J g (fun c π =>
          (∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
            (bucketElem hn true (c v) v)‖ ^ 2) + 16 / Real.sqrt L) :=
        avgPivot_mono hn J g (quadPot_forward_step_pointwise_le hn J F hFne hF_low ψ ψ'
          hψ_unit A active hstep)
    _ = avgPivot hn J g (fun c π =>
          ∑ v ∈ Jᶜ, ‖activeSlice A active (quadMix hn J F ψ c π)
            (bucketElem hn true (c v) v)‖ ^ 2) + 16 / Real.sqrt L := by
        rw [avgPivot_add, avgPivot_const]
    _ ≤ 4 / L + 16 / Real.sqrt L := by
        linarith [avgPivot_pivot_mass_le hn J g F hFne ψ hψ_unit A active]
    _ ≤ 18 / Real.sqrt L := by
        have h18 : 2 / Real.sqrt L + 16 / Real.sqrt L = 18 / Real.sqrt L := by ring
        linarith [h4L_le, h18]

/-! #### Circuit induction and headline forward-only `QCMA` lower bound -/

private theorem avgQuadPot_isometry {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (F : Finset (BucketMap n))
    (M : Qubits W ≃ₗᵢ[ℂ] Qubits W) (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) :
    avgQuadPot hn J g F (fun σ => M (ψ σ)) = avgQuadPot hn J g F ψ := by
  unfold avgQuadPot avgPivot quadPot quadMix
  congr 1; refine Finset.sum_congr rfl fun c _ => ?_
  congr 1; refine Finset.sum_congr rfl fun π _ => ?_
  rw [← map_sum M, ← map_sum M, ← map_smul M, ← map_smul M, ← map_add M,
    LinearIsometryEquiv.norm_map]

/-- A single forward arity-`n` query instruction (uncontrolled or controlled) drops `avgQuadPot`
by at most `18 / √(2 ^ (n / 2 - 1))`. -/
private theorem avgQuadPot_query_step_drop_le {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n))
    (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (U : UnitaryOracle) (qctrl : Option ℕ) (qwires : List ℕ) (hqlen : qwires.length = n)
    (hqwf : (UnitaryOracleQueryCode.mk false qctrl qwires).WellFormed W)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1) :
    avgQuadPot hn J g F ψ -
      avgQuadPot hn J g F (fun σ =>
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ)
          [UnitaryOracleGateCode.query ⟨false, qctrl, qwires⟩]).eval (ψ σ)) ≤
      18 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  let A : Fin n ↪ Fin W :=
    (Fin.castOrderIso hqlen.symm).toEmbedding.trans (UnitaryOracleQueryCode.targetEmb hqwf)
  cases qctrl with
  | none =>
    refine forward_step_potential_drop_le hn J g F hFne hF_low ψ _ hψ A (fun _ => True)
      fun σ x ext => ?_
    simp only [↓reduceIte, UnitaryOracleCircuit.toCircuit, List.filterMap_cons,
      List.filterMap_nil, UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf,
      Circuit.eval_cons, Circuit.eval_nil, UnitaryOracleQueryCode.toPlacedGate,
      Bool.cond_false, PlacedGate.eval, PlacedGate.matrix]
    have haux : ∀ (k : ℕ) (hk : k = n) (B : Fin k ↪ Fin W)
        (_hB : B = (Fin.castOrderIso hk).toEmbedding.trans A),
        (unitaryEquiv (place B (plantPerm U n σ k)) (ψ σ)).ofLp
          ((splitEquiv A).symm (x, ext)) =
        (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext)) := by
      intro k hk B hB
      subst k
      subst hB
      have hBeq : (Fin.castOrderIso rfl).toEmbedding.trans A = A := by
        ext i
        rfl
      rw [hBeq, plantPerm_self, eval_place_ofPerm_apply]
      simp only [Equiv.apply_symm_apply]
      have hcomp : (splitEquiv A).symm (x, ext) ∘ A = x := by
        funext i
        exact splitEquiv_symm_apply_wire A x ext i
      rw [hcomp]
    exact haux qwires.length hqlen (UnitaryOracleQueryCode.targetEmb hqwf) (by ext i; rfl)
  | some cIdx =>
    have hc_lt : cIdx < W := (hqwf.2.2 cIdx rfl).1
    have hc_not : ¬∃ i : Fin n, A i = ⟨cIdx, hc_lt⟩ := fun ⟨i, hi⟩ => by
      have hmem : (A i).val ∈ qwires := by
        simp only [A, Function.Embedding.trans_apply, UnitaryOracleQueryCode.targetEmb,
          wiresToEmb_apply_val]
        exact List.getElem_mem _
      have hval : (A i).val = cIdx := congrArg Fin.val hi
      exact (hqwf.2.2 cIdx rfl).2 (hval ▸ hmem)
    let cExt : {j : Fin W // ¬∃ i, A i = j} := ⟨⟨cIdx, hc_lt⟩, hc_not⟩
    refine forward_step_potential_drop_le hn J g F hFne hF_low ψ _ hψ A
      (fun ext => ext cExt = true) fun σ x ext => ?_
    simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
      UnitaryOracleGateCode.toPlacedGate?, dite_eq_left hqwf, Circuit.eval_cons,
      Circuit.eval_nil, UnitaryOracleQueryCode.toPlacedGate, Bool.cond_false,
      PlacedGate.eval, PlacedGate.matrix]
    have haux : ∀ (k : ℕ) (hk : k = n) (B' : Fin (k + 1) ↪ Fin W)
        (_h0 : B' 0 = ⟨cIdx, hc_lt⟩)
        (_hsucc : ∀ i : Fin k, B' i.succ = A (Fin.cast hk i)),
        (unitaryEquiv (place B' (Gate.controlledGate (plantPerm U n σ k))) (ψ σ)).ofLp
          ((splitEquiv A).symm (x, ext)) =
        if ext cExt = true then (ψ σ).ofLp ((splitEquiv A).symm (σ.symm x, ext))
        else (ψ σ).ofLp ((splitEquiv A).symm (x, ext)) := by
      intro k hk B' h0 hsucc
      subst k
      rw [plantPerm_self,
        eval_place_controlled_ofPerm_apply A ⟨cIdx, hc_lt⟩
          (fun i hi => hc_not ⟨i, hi⟩) B' h0 hsucc σ (ψ σ)]
      rw [splitEquiv_symm_apply_of_not A x ext ⟨cIdx, hc_lt⟩ hc_not]
      cases hec : ext cExt
      · simp
      · simp only [Bool.true_eq_false, ↓reduceIte, Equiv.apply_symm_apply]
        have hcomp : (splitEquiv A).symm (x, ext) ∘ A = x := by
          funext i
          exact splitEquiv_symm_apply_wire A x ext i
        rw [hcomp]
    exact haux qwires.length hqlen (UnitaryOracleQueryCode.controlledEmb hqwf rfl)
      (by ext; rfl) (fun i => by ext; rfl)

private theorem avgQuadPot_circuit_drop_le {n W : ℕ} (hn : 6 ≤ n)
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n))
    (hFne : F.Nonempty)
    (hF_low : ∀ v ∉ J, ∀ a : Slot n,
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card)
    (U : UnitaryOracle) (codes : UnitaryOracleCircuit)
    (hwf : ∀ inst ∈ codes, inst.WellFormed W)
    (hfwd : UnitaryOracleCircuit.IsForwardOnlyAt n codes)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1) :
    avgQuadPot hn J g F ψ -
      avgQuadPot hn J g F (fun σ =>
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) codes).eval (ψ σ)) ≤
      18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
  induction codes generalizing ψ with
  | nil =>
    simp [UnitaryOracleCircuit.toCircuit, UnitaryOracleCircuit.queryCountAt, Circuit.eval_nil]
  | cons inst rest ih =>
    have hwf_inst : inst.WellFormed W := hwf inst List.mem_cons_self
    have hwf_rest : ∀ i ∈ rest, i.WellFormed W := fun i hi => hwf i (List.mem_cons_of_mem _ hi)
    have hfwd_rest : UnitaryOracleCircuit.IsForwardOnlyAt n rest := fun q hq hlen =>
      hfwd q (List.mem_cons_of_mem _ hq) hlen
    let ψ₁ : Equiv.Perm (Fin n → Bool) → Qubits W := fun σ =>
      (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) [inst]).eval (ψ σ)
    have hψ₁_unit (σ : Equiv.Perm (Fin n → Bool)) : ‖ψ₁ σ‖ = 1 := by
      simp only [ψ₁, LinearIsometryEquiv.norm_map, hψ σ]
    have hsplit_eval (σ : Equiv.Perm (Fin n → Bool)) :
        (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) (inst :: rest)).eval (ψ σ) =
          (UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) rest).eval (ψ₁ σ) := by
      have hcat : inst :: rest = [inst] ++ rest := rfl
      rw [hcat, UnitaryOracleCircuit.toCircuit_append, Circuit.eval_append]
    have hih := ih hwf_rest hfwd_rest ψ₁ hψ₁_unit
    simp_rw [hsplit_eval]
    by_cases hq : inst.isQueryAt n = true
    · cases inst with
      | gate c => cases hq
      | query q =>
        rcases q with ⟨qinv, qctrl, qwires⟩
        have hqlen : qwires.length = n := by simpa [UnitaryOracleGateCode.isQueryAt] using hq
        have hqinv : qinv = false := hfwd ⟨qinv, qctrl, qwires⟩ List.mem_cons_self hqlen
        subst hqinv
        have hcount :
            (UnitaryOracleCircuit.queryCountAt n
              (UnitaryOracleGateCode.query ⟨false, qctrl, qwires⟩ :: rest) : ℝ) =
            1 + (UnitaryOracleCircuit.queryCountAt n rest : ℝ) := by
          simp only [UnitaryOracleCircuit.queryCountAt, List.countP_cons,
            UnitaryOracleGateCode.isQueryAt, hqlen, decide_true, ↓reduceIte, Nat.cast_add,
            Nat.cast_one]
          ring
        have hstep_drop := avgQuadPot_query_step_drop_le hn J g F hFne hF_low U qctrl qwires
          hqlen hwf_inst ψ hψ
        rw [hcount]
        have hadd :
            18 * (1 + (UnitaryOracleCircuit.queryCountAt n rest : ℝ)) /
                Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) =
            18 / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) +
              18 * (UnitaryOracleCircuit.queryCountAt n rest : ℝ) /
                Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by ring
        linarith
    · have hcount : UnitaryOracleCircuit.queryCountAt n (inst :: rest) =
          UnitaryOracleCircuit.queryCountAt n rest := by
        simp [UnitaryOracleCircuit.queryCountAt, hq]
      have hsame (σ : Equiv.Perm (Fin n → Bool)) :
          UnitaryOracleCircuit.toCircuit W (plantPerm U n σ) [inst] =
            UnitaryOracleCircuit.toCircuit W U [inst] := by
        simp only [UnitaryOracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil]
        congr 1
        refine UnitaryOracleGateCode.toPlacedGate?_congr inst fun q hinst => ?_
        have hne : q.wires.length ≠ n := by
          subst hinst
          simpa [UnitaryOracleGateCode.isQueryAt] using hq
        exact plantPerm_ne U σ hne
      have hψ₁_eq : ψ₁ = fun σ => (UnitaryOracleCircuit.toCircuit W U [inst]).eval (ψ σ) := by
        funext σ
        simp only [ψ₁, hsame σ]
      have hpres : avgQuadPot hn J g F ψ₁ = avgQuadPot hn J g F ψ := by
        rw [hψ₁_eq]
        exact avgQuadPot_isometry hn J g F (UnitaryOracleCircuit.toCircuit W U [inst]).eval ψ
      rw [hcount, ← hpres]
      exact hih

private theorem pointwise_gap_quadPot {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (F : Finset (BucketMap n)) (hF_ne : F.Nonempty)
    (ψ : Equiv.Perm (Fin n → Bool) → Qubits W) (hψ : ∀ σ, ‖ψ σ‖ = 1)
    (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
    ∃ x : ℝ, 0 ≤ x ∧
      ((F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψ (π * yesSwap hn J c h)) (accepting W)) -
        ((Fintype.card (BucketMap n) : ℝ)⁻¹ *
          ∑ b : BucketMap n, measureProb (ψ (π * noSwap hn J c b)) (accepting W)) ≤ 4 * x ∧
      4 * x ^ 2 ≤ 4 - quadPot hn J F ψ c π := by
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF_ne.card_pos
  have hBM_pos : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨hm_le, hvar, h4⟩ := avg_sq_dist_eq_one_sub_norm_sq hF_ne
    (univ_nonempty : (univ : Finset (BucketMap n)).Nonempty)
    (fun h => ψ (π * yesSwap hn J c h))
    (fun b => ψ (π * noSwap hn J c b))
    (fun h _ => hψ _) (fun b _ => hψ _)
  simp only [card_univ] at hm_le hvar h4
  set u := ((F.card : ℝ)⁻¹ : ℂ) • ∑ h ∈ F, ψ (π * yesSwap hn J c h)
  set w := ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) •
    ∑ b : BucketMap n, ψ (π * noSwap hn J c b)
  set mid := ((2 : ℝ)⁻¹ : ℂ) • (u + w)
  have hmid_le : ‖mid‖ ≤ 1 := hm_le
  let x := (1 / 2 : ℝ) * (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖ +
    (1 / 2 : ℝ) * (Fintype.card (BucketMap n) : ℝ)⁻¹ *
      ∑ b : BucketMap n, ‖ψ (π * noSwap hn J c b) - mid‖
  refine ⟨x, add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)), ?_, ?_⟩
  · have hY_le :
        (F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψ (π * yesSwap hn J c h)) (accepting W) -
          measureProb mid (accepting W) ≤
        2 * (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖ := by
      have hconst : measureProb mid (accepting W) =
          (F.card : ℝ)⁻¹ * ∑ _h ∈ F, measureProb mid (accepting W) := by
        rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hF_pos.ne']
      rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ => ?_
      have h1 := (abs_le.mp (abs_measureProb_sub_le (hψ (π * yesSwap hn J c h)) hmid_le
        (accepting W))).2
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hF_pos.le)
      have h3 : (F.card : ℝ)⁻¹ * (2 * ‖ψ (π * yesSwap hn J c h) - mid‖) =
          2 * (F.card : ℝ)⁻¹ * ‖ψ (π * yesSwap hn J c h) - mid‖ := by ring
      linarith
    have hN_le :
        measureProb mid (accepting W) -
          (Fintype.card (BucketMap n) : ℝ)⁻¹ *
            ∑ b : BucketMap n, measureProb (ψ (π * noSwap hn J c b)) (accepting W) ≤
        2 * (Fintype.card (BucketMap n) : ℝ)⁻¹ *
          ∑ b : BucketMap n, ‖ψ (π * noSwap hn J c b) - mid‖ := by
      have hconst : measureProb mid (accepting W) =
          (Fintype.card (BucketMap n) : ℝ)⁻¹ *
            ∑ _b : BucketMap n, measureProb mid (accepting W) := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hBM_pos.ne']
      rw [hconst, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have h1 := (abs_le.mp (abs_measureProb_sub_le (hψ (π * noSwap hn J c b)) hmid_le
        (accepting W))).1
      have h2 := mul_le_mul_of_nonneg_left (by linarith :
        measureProb mid (accepting W) - measureProb (ψ (π * noSwap hn J c b)) (accepting W) ≤
          2 * ‖ψ (π * noSwap hn J c b) - mid‖) (inv_nonneg.mpr hBM_pos.le)
      have h3 : (Fintype.card (BucketMap n) : ℝ)⁻¹ * (2 * ‖ψ (π * noSwap hn J c b) - mid‖) =
          2 * (Fintype.card (BucketMap n) : ℝ)⁻¹ * ‖ψ (π * noSwap hn J c b) - mid‖ := by ring
      linarith
    dsimp only [x]; linarith
  · let a := (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖
    let b := (Fintype.card (BucketMap n) : ℝ)⁻¹ *
      ∑ b : BucketMap n, ‖ψ (π * noSwap hn J c b) - mid‖
    have hx_eq : x = (a + b) / 2 := by dsimp only [x, a, b]; ring
    have ha_sq : a ^ 2 ≤ (F.card : ℝ)⁻¹ * ∑ h ∈ F, ‖ψ (π * yesSwap hn J c h) - mid‖ ^ 2 :=
      real_avg_sq_le hF_ne _
    have hb_sq : b ^ 2 ≤ (Fintype.card (BucketMap n) : ℝ)⁻¹ *
        ∑ b : BucketMap n, ‖ψ (π * noSwap hn J c b) - mid‖ ^ 2 := by
      simpa only [card_univ] using real_avg_sq_le (s := (univ : Finset (BucketMap n)))
        univ_nonempty (fun b => ‖ψ (π * noSwap hn J c b) - mid‖)
    have hab : 4 * ((a + b) / 2) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    change 4 * x ^ 2 ≤ 4 - ‖u + w‖ ^ 2
    rw [hx_eq, ← h4, ← hvar]
    linarith

/-- Pigeonhole principle: any map `wit : BucketMap n → (Fin m → Bool)` has a fiber of density
at least `2 ^ (-m)`. -/
private theorem exists_dense_witness_fiber {n m : ℕ} (wit : BucketMap n → (Fin m → Bool)) :
    ∃ y₀ : Fin m → Bool,
      Fintype.card (Slot n) ^ Fintype.card (Bucket n) ≤
        2 ^ m * (univ.filter fun h : BucketMap n => wit h = y₀).card := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum : ∑ y : Fin m → Bool, (univ.filter fun h : BucketMap n => wit h = y).card =
      Fintype.card (BucketMap n) := by
    have hf := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (BucketMap n)))
      (t := (univ : Finset (Fin m → Bool))) (g := wit) (fun _ _ => mem_univ _) (fun _ => 1)
    simpa using hf
  have hmul : 2 ^ m * ∑ y : Fin m → Bool,
      (univ.filter fun h : BucketMap n => wit h = y).card <
      ∑ _y : Fin m → Bool, Fintype.card (Slot n) ^ Fintype.card (Bucket n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty univ_nonempty fun y _ => hnone y
  rw [hsum, Finset.sum_const, card_univ, smul_eq_mul] at hmul
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hmul
  omega

/-- Initial potential on a constant unit state is identically `4`. -/
private theorem avgQuadPot_const_eq_four {n W : ℕ} (hn : 6 ≤ n) (J : Finset (Bucket n))
    (g : BucketMap n) (F : Finset (BucketMap n)) (hF_ne : F.Nonempty)
    {φ : Qubits W} (hφ : ‖φ‖ = 1) :
    avgQuadPot hn J g F (fun _ => φ) = 4 := by
  have hq4 (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) :
      quadPot hn J F (fun _ => φ) c π = 4 := by
    unfold quadPot quadMix
    rw [Finset.sum_const, Finset.sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
    have hF1 : ((F.card : ℝ)⁻¹ : ℂ) * (F.card : ℂ) = 1 := by
      have hne : (F.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hF_ne.card_pos.ne'
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using inv_mul_cancel₀ hne
    have hBM1 :
        ((Fintype.card (BucketMap n) : ℝ)⁻¹ : ℂ) * (Fintype.card (BucketMap n) : ℂ) = 1 := by
      have hne : (Fintype.card (BucketMap n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using inv_mul_cancel₀ hne
    have h2 : φ + φ = (2 : ℂ) • φ := (two_smul ℂ φ).symm
    rw [hF1, hBM1, one_smul, h2, norm_smul, Complex.norm_ofNat, hφ, mul_one]
    norm_num
  rw [avgQuadPot, show quadPot hn J F (fun _ => φ) = fun _ _ => 4 from
    funext fun c => funext (hq4 c), avgPivot_const]

/-- Variance + Cauchy–Schwarz lower bound: an expected YES–NO acceptance gap of at least `1 / 3`
forces an expected quadratic-potential drop `E[4 - Φ_end] ≥ 1 / 36`. -/
private theorem avg_gap_implies_pot_drop {n W : ℕ} (hn : 6 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (J : Finset (Bucket n)) (g : BucketMap n) (F : Finset (BucketMap n)) (hF_ne : F.Nonempty)
    (ψEnd : ι → Equiv.Perm (Fin n → Bool) → Qubits W) (hψEnd : ∀ i σ, ‖ψEnd i σ‖ = 1)
    (hgap : 1 / 3 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
        ((F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψEnd i (π * yesSwap hn J c h)) (accepting W)) -
          ((Fintype.card (BucketMap n) : ℝ)⁻¹ *
            ∑ b : BucketMap n, measureProb (ψEnd i (π * noSwap hn J c b)) (accepting W)))) :
    (1 / 36 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hBM_pos : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  choose xval hx_nn hx_gap hx_sq using
    fun i c π => pointwise_gap_quadPot hn J F hF_ne (ψEnd i) (hψEnd i) c π
  let Ex : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (xval i)
  have hEx_ge : 1 / 3 ≤ 4 * Ex := by
    refine hgap.trans ?_
    have h4Ex : 4 * Ex =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π => 4 * xval i c π) := by
      simp only [Ex, avgPivot_mul, ← Finset.mul_sum]
      ring
    rw [h4Ex]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => avgPivot_mono hn J g (hx_gap i))
      (inv_nonneg.mpr hι_pos.le)
  have hEx_sq_le : 4 * Ex ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
    have h1 : Ex ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (xval i) ^ 2 := by
      simpa only [card_univ] using real_avg_sq_le (s := (univ : Finset ι)) univ_nonempty
        (fun i => avgPivot hn J g (xval i))
    calc 4 * Ex ^ 2
        ≤ 4 * ((Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, avgPivot hn J g (fun c π => xval i c π ^ 2)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => avgPivot_sq_le hn J g (xval i))
            (inv_nonneg.mpr hι_pos.le))) (by norm_num)
      _ = (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, avgPivot hn J g (fun c π => 4 * xval i c π ^ 2) := by
          simp only [avgPivot_mul, ← Finset.mul_sum]
          ring
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
            (inv_nonneg.mpr hι_pos.le)
          conv_rhs => rw [avgQuadPot, ← avgPivot_const hn J g 4, ← avgPivot_sub]
          exact avgPivot_mono hn J g (hx_sq i)
  have hEx_nn : 0 ≤ Ex :=
    mul_nonneg (inv_nonneg.mpr hι_pos.le) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (inv_nonneg.mpr hBM_pos.le) (Finset.sum_nonneg fun c _ =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun π _ => hx_nn i c π)))
  have h1_36 : (1 / 36 : ℝ) ≤ 4 * Ex ^ 2 := by nlinarith
  exact h1_36.trans hEx_sq_le

/-- On any NO-side family obtained by fixing at most `2 ^ (n - n / 2) / 4` buckets in `J`,
soundness `≤ 1 / 3` on every NO specification bounds the pivot-averaged acceptance by `1 / 3`. -/
private theorem avgPivot_accN_le {n : ℕ} (hn : 6 ≤ n) {ι : Type*} [Fintype ι]
    (J : Finset (Bucket n)) (g : BucketMap n) (hJ : 4 * J.card ≤ 2 ^ (n - n / 2))
    (P : ι → Equiv.Perm (Fin n → Bool) → ℝ)
    (hNO : ∀ spec : Bucket n → Bool × Slot n,
      4 * (univ.filter fun v => (spec v).1 = false).card ≤ 2 ^ (n - n / 2) →
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ((specPermFinset hn spec).card : ℝ)⁻¹ *
        ∑ σ ∈ specPermFinset hn spec, P i σ ≤ 1 / 3) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
      (Fintype.card (BucketMap n) : ℝ)⁻¹ *
        ∑ b : BucketMap n, P i (π * noSwap hn J c b)) ≤ 1 / 3 := by
  have hBM_pos : (0 : ℝ) < Fintype.card (BucketMap n) := Nat.cast_pos.mpr Fintype.card_pos
  have heq := avg_bucketSwap_eq hn J g (univ : Finset (BucketMap n)) (fun b v => (true, b v)) P
  simp only [card_univ] at heq
  rw [show (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
      (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ b : BucketMap n, P i (π * noSwap hn J c b)) =
      (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ b : BucketMap n,
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ((specPermFinset hn (modSpec J g (fun v => (true, b v)))).card : ℝ)⁻¹ *
            ∑ σ ∈ specPermFinset hn (modSpec J g (fun v => (true, b v))), P i σ from heq]
  calc _ ≤ (Fintype.card (BucketMap n) : ℝ)⁻¹ * ∑ _b : BucketMap n, (1 / 3 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hNO _ ?_)
          (inv_nonneg.mpr hBM_pos.le)
        have hfilt :
            (univ.filter fun v => (modSpec J g (fun v => (true, b v)) v).1 = false) = J := by
          ext v
          simp only [mem_filter, mem_univ, true_and, modSpec]
          by_cases hv : v ∈ J <;> simp [hv]
        rw [hfilt]
        exact hJ
    _ = 1 / 3 := by rw [Finset.sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hBM_pos.ne']

/-- **Exponential forward-only `QCMA` lower bound (adversarial distributional witness)**:
for every `n ≥ 6`, finite nonempty base-oracle family `base : ι → UnitaryOracle`,
well-formed `W`-qubit unitary-oracle circuit `codes` that is forward-only at arity `n`
(`UnitaryOracleCircuit.IsForwardOnlyAt n codes`), and `m`-bit classical witness map
`init : (Fin m → Bool) → Qubits W` of unit initial states, if
`4 * m ≤ 2 ^ (n - n / 2)` and
`648 * (codes.queryCountAt n : ℝ) < Real.sqrt ((2 : ℝ) ^ (n / 2 - 1))`,
then there exists a nonempty finset `S : Finset (Equiv.Perm (Fin n → Bool))` of arity-`n`
permutations such that either:
* `(∃ T, T ⊆ halfZero n ∧ T.card = 2 ^ (n - n / 2) ∧ ∀ σ ∈ S, preimageSet σ = T)` (a YES
  distributional oracle) and for every `y : Fin m → Bool`, the uniform average acceptance
  probability over `(i : ι, σ ∈ S)` is `< 2 / 3`; or
* `(∀ σ ∈ S, IsNoPreimagePerm σ)` (a NO distributional oracle) and there exists
  `y : Fin m → Bool` whose uniform average acceptance probability over `(i : ι, σ ∈ S)` is
  `> 1 / 3` (self-contained bucketed quadratic-potential formalization of the `QCMA` lower bound
  in [Fefferman and Kimmel][FeffermanKimmel2018], using half-zero / prefix-target subsets in place
  of the paper's parity subsets and adversary matrix). -/
theorem exists_yesSpec_or_noSpec_defeats_forward_qcma {n W m : ℕ} (hn : 6 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι] (base : ι → UnitaryOracle)
    (codes : UnitaryOracleCircuit) (hwf : ∀ inst ∈ codes, inst.WellFormed W)
    (hfwd : UnitaryOracleCircuit.IsForwardOnlyAt n codes)
    (init : (Fin m → Bool) → Qubits W) (hinit : ∀ y, ‖init y‖ = 1)
    (hm : 4 * m ≤ 2 ^ (n - n / 2))
    (hT : 648 * (codes.queryCountAt n : ℝ) < Real.sqrt ((2 : ℝ) ^ (n / 2 - 1))) :
    ∃ S : Finset (Equiv.Perm (Fin n → Bool)), S.Nonempty ∧
      (((∃ T : Finset (Fin n → Bool), T ⊆ halfZero n ∧ T.card = 2 ^ (n - n / 2) ∧
            ∀ σ ∈ S, preimageSet σ = T) ∧
          ∀ y : Fin m → Bool,
            (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
              ∑ σ ∈ S, measureProb
                ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
                (accepting W) < 2 / 3) ∨
        ((∀ σ ∈ S, IsNoPreimagePerm σ) ∧
          ∃ y : Fin m → Bool,
            1 / 3 < (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
              ∑ σ ∈ S, measureProb
                ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
                (accepting W))) := by
  classical
  by_contra hcontra
  push Not at hcontra
  let avgAcc (S : Finset (Equiv.Perm (Fin n → Bool))) (y : Fin m → Bool) : ℝ :=
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
      ∑ σ ∈ S, measureProb
        ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
        (accepting W)
  have hYES (h : BucketMap n) :
      ∃ y : Fin m → Bool, 2 / 3 ≤ avgAcc (specPermFinset hn (fun v => (false, h v))) y :=
    (hcontra (specPermFinset hn (fun v => (false, h v)))
      (specPermFinset_nonempty hn _)).1 (specPermFinset_isYes hn fun _ => rfl)
  have hNO (spec : Bucket n → Bool × Slot n)
      (hspec : 4 * (univ.filter fun v => (spec v).1 = false).card ≤ 2 ^ (n - n / 2))
      (y : Fin m → Bool) : avgAcc (specPermFinset hn spec) y ≤ 1 / 3 :=
    (hcontra (specPermFinset hn spec) (specPermFinset_nonempty hn _)).2
      (specPermFinset_isNo hn hspec) y
  choose wit hwit using hYES
  obtain ⟨y₀, hF₀_card⟩ := exists_dense_witness_fiber wit
  let F₀ := univ.filter fun h : BucketMap n => wit h = y₀
  have hslot_pos : 1 ≤ Fintype.card (Slot n) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.one_le_two_pow
  obtain ⟨J, g, F, hF_sub, hF_ne, hJ_le, hF_fix, hF_low⟩ :=
    exists_fixing_low_marginal hslot_pos m F₀ hF₀_card
  have hF_low' (v : Bucket n) (hv : v ∉ J) (a : Slot n) :
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card := by
    have h := hF_low v hv a
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    omega
  let ψEnd (i : ι) (σ : Equiv.Perm (Fin n → Bool)) : Qubits W :=
    (UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y₀)
  have hψEnd_unit (i : ι) (σ : Equiv.Perm (Fin n → Bool)) : ‖ψEnd i σ‖ = 1 := by
    simp only [ψEnd, LinearIsometryEquiv.norm_map, hinit y₀]
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF_ne.card_pos
  let accY (i : ι) (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) : ℝ :=
    (F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψEnd i (π * yesSwap hn J c h)) (accepting W)
  let accN (i : ι) (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) : ℝ :=
    (Fintype.card (BucketMap n) : ℝ)⁻¹ *
      ∑ b : BucketMap n, measureProb (ψEnd i (π * noSwap hn J c b)) (accepting W)
  have hE_accY : 2 / 3 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (accY i) := by
    have heq := avg_bucketSwap_eq hn J g F (fun h v => (false, h v))
      (fun i σ => measureProb (ψEnd i σ) (accepting W))
    have hmod (h : BucketMap n) (hh : h ∈ F) :
        modSpec J g (fun v => (false, h v)) = fun v => (false, h v) := by
      funext v
      simp only [modSpec]
      split_ifs with hv
      · exact Prod.ext rfl (hF_fix h hh v hv).symm
      · rfl
    rw [show (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (accY i) =
        (F.card : ℝ)⁻¹ * ∑ h ∈ F, avgAcc (specPermFinset hn (fun v => (false, h v))) y₀ by
      rw [show (fun i => avgPivot hn J g (accY i)) = fun i => avgPivot hn J g (fun c π =>
          (F.card : ℝ)⁻¹ * ∑ h ∈ F,
            measureProb (ψEnd i (π * bucketSwap hn Jᶜ c (fun v => (false, h v)))) (accepting W))
          from rfl, heq]
      congr 1
      exact Finset.sum_congr rfl fun h hh => by simp only [hmod h hh, avgAcc, ψEnd]]
    calc (2 / 3 : ℝ) = (F.card : ℝ)⁻¹ * ∑ _h ∈ F, (2 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hF_pos.ne']
      _ ≤ (F.card : ℝ)⁻¹ * ∑ h ∈ F, avgAcc (specPermFinset hn (fun v => (false, h v))) y₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh =>
            (mem_filter.mp (hF_sub hh)).2 ▸ hwit h) (inv_nonneg.mpr hF_pos.le)
  have hE_accN : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (accN i) ≤ 1 / 3 :=
    avgPivot_accN_le hn J g (by omega) (fun i σ => measureProb (ψEnd i σ) (accepting W))
      fun spec hspec => hNO spec hspec y₀
  have h1_36 := avg_gap_implies_pot_drop hn J g F hF_ne ψEnd hψEnd_unit (by
    simp_rw [avgPivot_sub, Finset.sum_sub_distrib, mul_sub]
    linarith)
  have hdrop_avg :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) ≤
        18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
    calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι,
            (18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
            (inv_nonneg.mpr hι_pos.le)
          rw [← avgQuadPot_const_eq_four hn J g F hF_ne (hinit y₀)]
          exact avgQuadPot_circuit_drop_le hn J g F hF_ne hF_low' (base i) codes hwf hfwd
            (fun _ => init y₀) (fun _ => hinit y₀)
      _ = 18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hι_pos.ne']
  have hfinal := h1_36.trans hdrop_avg
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by positivity
  rw [le_div_iff₀ hsqrt_pos] at hfinal
  linarith

/-- **Exponential `QCMA` query–witness tradeoff for forward-only in-place permutation oracles**:
any well-formed `W`-qubit forward-only (`inv = false` at arity `n ≥ 6`) unitary-oracle circuit
with `m`-bit classical witness achieving completeness `≥ 2 / 3` on every YES distributional
in-place permutation oracle and soundness `≤ 1 / 3` on every NO distributional in-place
permutation oracle (averaged over any base-oracle ensemble `base : ι → UnitaryOracle`) must
satisfy either `2 ^ (n - n / 2) < 4 * m` or
`Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) ≤ 648 * (codes.queryCountAt n : ℝ)` (self-contained bucketed
quadratic-potential formalization following [Fefferman and Kimmel][FeffermanKimmel2018]). -/
theorem inPlacePerm_qcma_query_witness_lb {n W m : ℕ} (hn : 6 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι] (base : ι → UnitaryOracle)
    (codes : UnitaryOracleCircuit) (hwf : ∀ inst ∈ codes, inst.WellFormed W)
    (hfwd : UnitaryOracleCircuit.IsForwardOnlyAt n codes)
    (init : (Fin m → Bool) → Qubits W) (hinit : ∀ y, ‖init y‖ = 1)
    (hcomp : ∀ (S : Finset (Equiv.Perm (Fin n → Bool))), S.Nonempty →
      (∃ T : Finset (Fin n → Bool), T ⊆ halfZero n ∧ T.card = 2 ^ (n - n / 2) ∧
        ∀ σ ∈ S, preimageSet σ = T) →
      ∃ y : Fin m → Bool,
        2 / 3 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
          ∑ σ ∈ S, measureProb
            ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
            (accepting W))
    (hsound : ∀ (S : Finset (Equiv.Perm (Fin n → Bool))), S.Nonempty →
      (∀ σ ∈ S, IsNoPreimagePerm σ) →
      ∀ y : Fin m → Bool,
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
          ∑ σ ∈ S, measureProb
            ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
            (accepting W) ≤ 1 / 3) :
    2 ^ (n - n / 2) < 4 * m ∨
      Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) ≤ 648 * (codes.queryCountAt n : ℝ) := by
  by_contra h
  push Not at h
  obtain ⟨S, hSne, ⟨hYes, hfailY⟩ | ⟨hNo, y, hfailN⟩⟩ :=
    exists_yesSpec_or_noSpec_defeats_forward_qcma hn base codes hwf hfwd init hinit h.1 h.2
  · obtain ⟨y, hy⟩ := hcomp S hSne hYes
    linarith [hfailY y]
  · linarith [hsound S hSne hNo y]

end Cslib.Quantum
