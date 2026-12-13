/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.DyadicIntervals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.Ring

/-!
# Dyadic Interval Coding for Binary Prefix Semimeasures

Develops the semimeasure-interval and resolved-prefix coding theory supporting the functional
arithmetic-coding round-trip model in `InPlaceArithmeticCoding.lean`, building on
`CslibFrontier.Computability.Catalytic.DyadicIntervals`:

* Prefix semimeasures (`IsSemimeasure`) and their subintervals `I_x = [a_x, a_x + f(x))`.
* Maximal containing dyadic prefix `prefixCode` and centering depth `prefixDepth`, two-bit length
  sandwich (`pendingLength_mem_Ioc`), prefix extension dichotomy (`prefix_extend_dichotomy`),
  pending blocks (`pendingBlock`), resolving bits (`resolvingBit`, `resolvedPrefix`), and
  termination (`finalBlock_spec`).
* Final compression records (`HasFCR`) and the constant-overhead suffix length bound
  (`suffix_length_le_of_hasFCR`).

## References

* Marcussen, Pyne, and Rubinfeld [MarcussenPyneRubinfeld2026], *Graph Spectral Sparsification is in
  Catalytic Logspace*, arXiv:2608.21594v1, §5 (Lemma 5.3 for `pendingLength_mem_Ioc`, Claim 5.5
  for `prefix_extend_dichotomy`, Lemma 5.8 for `finalBlock_spec`, Definition 5.9 for `HasFCR`,
  and Proposition 5.10 for `suffix_length_le_of_hasFCR`).
-/

public section

namespace Cslib.Catalytic

/-- A function `f : List Bool → ℝ` is a binary prefix semimeasure if it takes values in `[0, 1]`,
satisfies `f [] = 1`, and obeys `f (u ++ [false]) + f (u ++ [true]) ≤ f u` for all `u`. -/
@[expose] def IsSemimeasure (f : List Bool → ℝ) : Prop :=
  (∀ u, 0 ≤ f u ∧ f u ≤ 1) ∧ f [] = 1 ∧ ∀ u, f (u ++ [false]) + f (u ++ [true]) ≤ f u

open Finset

/-! ### 1. Semimeasure Intervals `I_x` -/

/-- Left endpoint `a_x = ∑_{i : x_i = 1} f(x_{<i} || 0)` of the semimeasure interval `I_x`. -/
@[expose] noncomputable def intervalLeft (f : List Bool → ℝ) (x : List Bool) : ℝ :=
  ∑ i : Fin x.length, if x[i] then f (x.take i ++ [false]) else 0

/-- Semimeasure interval `I_x = [a_x, a_x + f(x))`. -/
@[expose] noncomputable def semiInterval (f : List Bool → ℝ) (x : List Bool) : Set ℝ :=
  Set.Ico (intervalLeft f x) (intervalLeft f x + f x)

theorem intervalLeft_nil (f : List Bool → ℝ) : intervalLeft f [] = 0 := by
  simp [intervalLeft]

theorem intervalLeft_append_singleton (f : List Bool → ℝ) (x : List Bool) (b : Bool) :
    intervalLeft f (x ++ [b]) = intervalLeft f x + if b then f (x ++ [false]) else 0 := by
  unfold intervalLeft
  have heq : (x ++ [b]).length = x.length + 1 := by simp
  rw [Fintype.sum_equiv (finCongr heq)
    (fun i => if (x ++ [b])[i] then f ((x ++ [b]).take i ++ [false]) else 0)
    (fun j => if (x ++ [b])[j.val]'(by omega) then f ((x ++ [b]).take j.val ++ [false]) else 0)
    (fun _ => rfl)]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < x.length := i.isLt
    simp [List.getElem_append_left hi, List.take_append_of_le_length hi.le]
  · simp [List.getElem_append_right (le_refl x.length)]

theorem semiInterval_nil {f : List Bool → ℝ} (hf : IsSemimeasure f) :
    semiInterval f [] = Set.Ico 0 1 := by
  simp [semiInterval, intervalLeft_nil, hf.2.1]

theorem semiInterval_append_subset {f : List Bool → ℝ} (hf : IsSemimeasure f)
    (x : List Bool) (b : Bool) :
    semiInterval f (x ++ [b]) ⊆ semiInterval f x := by
  intro y hy
  simp only [semiInterval, Set.mem_Ico, intervalLeft_append_singleton] at hy ⊢
  have hsub := hf.2.2 x
  have h0 := (hf.1 (x ++ [false])).1
  have h1 := (hf.1 (x ++ [true])).1
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hy ⊢
  · exact ⟨hy.1, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

theorem semiInterval_subset_unit {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    semiInterval f x ⊆ Set.Ico 0 1 := by
  induction x using List.reverseRecOn with
  | nil => rw [semiInterval_nil hf]
  | append_singleton xs b ih => exact (semiInterval_append_subset hf xs b).trans ih

theorem semiInterval_disjoint {f : List Bool → ℝ} (x : List Bool) :
    Disjoint (semiInterval f (x ++ [false])) (semiInterval f (x ++ [true])) := by
  rw [Set.disjoint_left]
  intro y h0 h1
  simp only [semiInterval, Set.mem_Ico, intervalLeft_append_singleton,
    Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1
  linarith [h0.2, h1.1]

theorem intervalLeft_nonneg {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    0 ≤ intervalLeft f x := by
  unfold intervalLeft
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact (hf.1 _).1
  · exact le_rfl

theorem intervalLeft_add_le_one {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    intervalLeft f x + f x ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => simp [intervalLeft_nil, hf.2.1]
  | append_singleton xs b ih =>
    rw [intervalLeft_append_singleton]
    have hsub := hf.2.2 xs
    have h0 := (hf.1 (xs ++ [false])).1
    have h1 := (hf.1 (xs ++ [true])).1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> linarith

theorem semiInterval_prefix_subset {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x y : List Bool} (h : x <+: y) :
    semiInterval f y ⊆ semiInterval f x := by
  obtain ⟨r, rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton rs b ih =>
    rw [← List.append_assoc]
    exact (semiInterval_append_subset hf _ b).trans ih

theorem semimeasure_anti_prefix {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x y : List Bool} (h : x <+: y) :
    f y ≤ f x := by
  obtain ⟨r, rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton rs b ih =>
    rw [← List.append_assoc]
    have hsub := hf.2.2 (x ++ rs)
    have h0 := (hf.1 (x ++ rs ++ [false])).1
    have h1 := (hf.1 (x ++ rs ++ [true])).1
    cases b <;> linarith

/-! ### 2. Prefix Code `p_i`, Centering Depth `S(i)`, and Length Sandwich -/

/-- Shorthand `p_i` for the maximal dyadic prefix of `I_{x_{\le i}}`. -/
@[expose] noncomputable def prefixCode (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : List Bool :=
  maxDyadicPrefix (intervalLeft f (x.take i)) (intervalLeft f (x.take i) + f (x.take i))

/-- Shorthand `S(i)` for the centering depth of `I_{x_{\le i}}`. -/
@[expose] noncomputable def prefixDepth (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : ℕ :=
  centerDepth (intervalLeft f (x.take i)) (intervalLeft f (x.take i) + f (x.take i))

/-- Information content `λ(i) = -log₂ f(x_{\le i})`. -/
@[expose] noncomputable def infoLen (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : ℝ :=
  -Real.logb 2 (f (x.take i))

/-- Compression savings `s(i) = i - λ(i) = i + log₂ f(x_{\le i})`. -/
@[expose] noncomputable def savings (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : ℝ :=
  (i : ℝ) - infoLen f x i

/-- At prefix length `0`, the maximal containing dyadic prefix of `I_{[]} = [0, 1)` is `[]`. -/
theorem prefixCode_zero {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    prefixCode f x 0 = [] := by
  apply maxDyadicPrefix_eq_of_spec (by simp [intervalLeft_nil])
    (by simp [intervalLeft_nil, hf.2.1]) (by simp [intervalLeft_nil, hf.2.1])
  · intro y hy
    simp only [Set.mem_Ico, List.take_zero, intervalLeft_nil, hf.2.1, zero_add] at hy
    simpa [dyadicInterval, dyadicLeft, dyadicLen] using hy
  · norm_num [intervalLeft_nil, dyadicMid, dyadicLeft]
  · norm_num [intervalLeft_nil, hf.2.1, dyadicMid, dyadicLeft]

/-- At prefix length `0`, the centering depth of `I_{[]} = [0, 1)` is `0`. -/
theorem prefixDepth_zero {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    prefixDepth f x 0 = 0 := by
  have hp0 : prefixCode f x 0 = [] := prefixCode_zero hf x
  have hle := (centerDepth_spec (a := intervalLeft f (x.take 0))
    (b := intervalLeft f (x.take 0) + f (x.take 0))
    (intervalLeft_nonneg hf _) (by simp [hf.2.1]) (by simp [intervalLeft_nil, hf.2.1])).2
  change max (dyadicMid (prefixCode f x 0) - _) _ ≤
    ((2 : ℝ)⁻¹) ^ ((prefixCode f x 0).length + prefixDepth f x 0 + 1) at hle
  rw [hp0] at hle
  simp only [List.take_zero, intervalLeft_nil, hf.2.1, dyadicMid, dyadicLeft, List.length_nil,
    zero_add] at hle
  by_contra hne
  have hpow : ((2 : ℝ)⁻¹) ^ (prefixDepth f x 0 + 1) ≤ (2 : ℝ)⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at hle hpow
  linarith

/-- `p_j` only reads the first `j` bits, so it is unchanged by truncating `x` to `i ≥ j` bits. -/
theorem prefixCode_take (f : List Bool → ℝ) (x : List Bool) {i j : ℕ} (h : j ≤ i) :
    prefixCode f (x.take i) j = prefixCode f x j := by
  simp [prefixCode, List.take_take, Nat.min_eq_left h]

/-- `S(j)` only reads the first `j` bits, so it is unchanged by truncating `x` to `i ≥ j` bits. -/
theorem prefixDepth_take (f : List Bool → ℝ) (x : List Bool) {i j : ℕ} (h : j ≤ i) :
    prefixDepth f (x.take i) j = prefixDepth f x j := by
  simp [prefixDepth, List.take_take, Nat.min_eq_left h]

/-- Pending code length sandwich: for every `i`, the pending code length
`|U_{\le i}| = |p_i| + S(i)` satisfies `λ(i) - 2 < |p_i| + S(i) ≤ λ(i)`. -/
theorem pendingLength_mem_Ioc {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (i : ℕ) (hpos : 0 < f (x.take i)) :
    infoLen f x i - 2 < ((prefixCode f x i).length + prefixDepth f x i : ℝ) ∧
      ((prefixCode f x i).length + prefixDepth f x i : ℝ) ≤ infoLen f x i := by
  set a := intervalLeft f (x.take i)
  set b := a + f (x.take i)
  have ha0 : 0 ≤ a := intervalLeft_nonneg hf (x.take i)
  have hab : a < b := by linarith
  have hb1 : b ≤ 1 := intervalLeft_add_le_one hf (x.take i)
  obtain ⟨_, hma, hmb⟩ := maxDyadicPrefix_spec ha0 hab hb1
  obtain ⟨hS_lt, hS_le⟩ := centerDepth_spec ha0 hab hb1
  set p := prefixCode f x i
  set S := prefixDepth f x i
  set M := max (dyadicMid p - a) (b - dyadicMid p)
  have hsum_ab : (dyadicMid p - a) + (b - dyadicMid p) = f (x.take i) := by
    simp only [b]
    ring
  have hM_ge : f (x.take i) / 2 ≤ M := by
    have h1 : dyadicMid p - a ≤ M := le_max_left _ _
    have h2 : b - dyadicMid p ≤ M := le_max_right _ _
    linarith
  have hM_lt : M < f (x.take i) := by
    rw [max_lt_iff]
    change a < dyadicMid p at hma
    change dyadicMid p < b at hmb
    dsimp only [b] at hmb
    constructor <;> linarith
  have h1 : f (x.take i) / 2 ≤ ((2 : ℝ)⁻¹) ^ (p.length + S + 1) := hM_ge.trans hS_le
  have h2 : ((2 : ℝ)⁻¹) ^ (p.length + S + 2) < f (x.take i) := hS_lt.trans hM_lt
  constructor <;> real_log [infoLen, Real.logb, h1, h2]

/-! ### 3. Extension Dichotomy, Pending Blocks, Resolution, and Termination -/

/-- Shared interval-bounds and inclusion setup for adjacent prefixes `x.take i` and
`x.take (i + 1)`. -/
private theorem adjacent_prefix_interval_setup {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} {i : ℕ} (hpos : 0 < f (x.take (i + 1))) :
    let a := intervalLeft f (x.take i)
    let b := a + f (x.take i)
    let a' := intervalLeft f (x.take (i + 1))
    let b' := a' + f (x.take (i + 1))
    0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 ≤ a' ∧ a' < b' ∧ b' ≤ 1 ∧
      semiInterval f (x.take (i + 1)) ⊆ semiInterval f (x.take i) := by
  have htake_pref : x.take i <+: x.take (i + 1) :=
    List.take_prefix_take_left (l := x) (Nat.le_succ i)
  have hpos_i : 0 < f (x.take i) := lt_of_lt_of_le hpos (semimeasure_anti_prefix hf htake_pref)
  exact ⟨intervalLeft_nonneg hf _, by linarith, intervalLeft_add_le_one hf _,
    intervalLeft_nonneg hf _, by linarith, intervalLeft_add_le_one hf _,
    semiInterval_prefix_subset hf htake_pref⟩

/-- **Prefix Extension Dichotomy**: when appending bit `x[i]` to `x.take i`, either the maximal
containing dyadic prefix stays equal (`p_{i+1} = p_i`), or there is a unique next
bit `σ : Bool` with `I_{x_{\le i+1}} ⊆ D_{p_i || σ}` and
`p_i || σ || (!σ)^{S(i)}` is a prefix of `p_{i+1}` (hence `p_{i+1}` properly extends
`p_i || σ || (!σ)^{S(i)-1}` when `S(i) ≥ 1`, and properly extends `p_i` when `S(i) = 0`). -/
theorem prefix_extend_dichotomy {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} {i : ℕ} (hpos : 0 < f (x.take (i + 1))) :
    prefixCode f x (i + 1) = prefixCode f x i ∨
      ∃! σ : Bool,
        semiInterval f (x.take (i + 1)) ⊆ dyadicInterval (prefixCode f x i ++ [σ]) ∧
        (prefixCode f x i ++ [σ] ++ List.replicate (prefixDepth f x i) (!σ)) <+:
          prefixCode f x (i + 1) := by
  obtain ⟨ha0, hab, hb1, ha0', hab', hb1', hI_sub⟩ := adjacent_prefix_interval_setup hf hpos
  set a' := intervalLeft f (x.take (i + 1))
  set b' := a' + f (x.take (i + 1))
  set p := prefixCode f x i
  set p' := prefixCode f x (i + 1)
  set S := prefixDepth f x i
  obtain ⟨hp_sub, _, _⟩ := maxDyadicPrefix_spec ha0 hab hb1
  have hp_pref_p' : p <+: p' := prefix_maxDyadicPrefix ha0' hab' hb1' (hI_sub.trans hp_sub)
  by_cases heq : p' = p
  · exact Or.inl heq
  · right
    obtain ⟨r, hr⟩ := hp_pref_p'
    cases r with
    | nil => exact absurd (by simpa using hr.symm) heq
    | cons σ rest =>
      have hI'_sub_σ : semiInterval f (x.take (i + 1)) ⊆ dyadicInterval (p ++ [σ]) := by
        obtain ⟨hp'_sub, _, _⟩ := maxDyadicPrefix_spec ha0' hab' hb1'
        refine hp'_sub.trans ?_
        change dyadicInterval p' ⊆ _
        rw [← hr]
        have : p ++ σ :: rest = (p ++ [σ]) ++ rest := by simp
        rw [this]
        exact dyadicInterval_append_subset _ _
      have hI_shrunk : semiInterval f (x.take i) ⊆ dyadicShrunk p S :=
        (subset_dyadicShrunk_iff hab S).mpr (centerDepth_spec ha0 hab hb1).2
      have hI'_shrunk : semiInterval f (x.take (i + 1)) ⊆ dyadicShrunk p S :=
        hI_sub.trans hI_shrunk
      have hchain : semiInterval f (x.take (i + 1)) ⊆
          dyadicInterval (p ++ [σ] ++ List.replicate S (!σ)) := by
        cases σ
        · have hc := dyadicInterval_midpoint_chain_left p (k := S + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hc
          rw [Bool.not_false, hc]
          rw [dyadicInterval_append_false] at hI'_sub_σ
          intro y hy
          exact ⟨(hI'_shrunk hy).1, (hI'_sub_σ hy).2⟩
        · have hc := dyadicInterval_midpoint_chain_right p (k := S + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hc
          rw [Bool.not_true, hc]
          rw [dyadicInterval_append_true] at hI'_sub_σ
          intro y hy
          exact ⟨(hI'_sub_σ hy).1, (hI'_shrunk hy).2⟩
      have hpref_chain : (p ++ [σ] ++ List.replicate S (!σ)) <+: p' :=
        prefix_maxDyadicPrefix ha0' hab' hb1' hchain
      refine ⟨σ, ⟨hI'_sub_σ, hpref_chain⟩, ?_⟩
      rintro τ ⟨hI'_sub_τ, _⟩
      by_contra hne
      have hdisj := dyadicInterval_disjoint_of_ne_bit p [] [] hne
      have hmem : a' ∈ semiInterval f (x.take (i + 1)) := ⟨le_rfl, hab'⟩
      exact Set.disjoint_left.mp hdisj (hI'_sub_τ hmem) (hI'_sub_σ hmem)

/-- Heavier-side termination bit `σ_final`: `true` iff `β ≥ α`, else `false`. -/
@[expose] noncomputable def finalBit (f : List Bool → ℝ) (x : List Bool) : Bool :=
  let a := intervalLeft f x
  let b := a + f x
  let μ := dyadicMid (maxDyadicPrefix a b)
  decide (b - μ ≥ μ - a)

/-- Final arithmetic code `A(x) = p_t || σ || (!σ)^{S(t)+1}`. -/
@[expose] noncomputable def arithCode (f : List Bool → ℝ) (x : List Bool) : List Bool :=
  let t := x.length
  let p := prefixCode f x t
  let S := prefixDepth f x t
  let σ := finalBit f x
  p ++ [σ] ++ List.replicate (S + 1) (!σ)

/-- Termination block containment: `D_{A(x)} ⊆ I_x` and
`|A(x)| = |p_t| + S(t) + 2`. -/
theorem finalBlock_spec {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) :
    dyadicInterval (arithCode f x) ⊆ semiInterval f x ∧
      (arithCode f x).length = (prefixCode f x x.length).length + prefixDepth f x x.length + 2 := by
  set a := intervalLeft f x
  set b := a + f x
  have ha0 : 0 ≤ a := intervalLeft_nonneg hf x
  have hab : a < b := by linarith
  have hb1 : b ≤ 1 := intervalLeft_add_le_one hf x
  have htake : x.take x.length = x := List.take_length
  set p := maxDyadicPrefix a b
  set S := centerDepth a b
  have hp_eq : prefixCode f x x.length = p := by simp [prefixCode, htake, p, a, b]
  have hS_eq : prefixDepth f x x.length = S := by simp [prefixDepth, htake, S, a, b]
  obtain ⟨_, hma, hmb⟩ := maxDyadicPrefix_spec ha0 hab hb1
  obtain ⟨hS_lt, _⟩ := centerDepth_spec ha0 hab hb1
  set α := dyadicMid p - a
  set β := b - dyadicMid p
  have hlen : (arithCode f x).length = (prefixCode f x x.length).length +
      prefixDepth f x x.length + 2 := by
    simp only [arithCode, List.length_append, List.length_singleton, List.length_replicate]
    omega
  refine ⟨?_, hlen⟩
  simp only [arithCode, hp_eq, hS_eq, finalBit]
  by_cases hba : β ≥ α
  · have hdec : decide (b - dyadicMid p ≥ dyadicMid p - a) = true := decide_eq_true hba
    rw [hdec, Bool.not_true]
    have hc := dyadicInterval_midpoint_chain_right p (k := S + 2) (by omega)
    have h21 : S + 2 - 1 = S + 1 := by omega
    rw [h21] at hc
    rw [hc]
    have hM : max α β = β := max_eq_right hba
    rw [hM] at hS_lt
    have hlen_add : p.length + (S + 2) = p.length + S + 2 := by omega
    intro y hy
    rw [hlen_add] at hy
    change a < dyadicMid p at hma
    change ((2 : ℝ)⁻¹) ^ (p.length + S + 2) < b - dyadicMid p at hS_lt
    exact ⟨by linarith [hy.1, hma], by linarith [hy.2, hS_lt]⟩
  · have hdec : decide (b - dyadicMid p ≥ dyadicMid p - a) = false := decide_eq_false hba
    rw [hdec, Bool.not_false]
    have hc := dyadicInterval_midpoint_chain_left p (k := S + 2) (by omega)
    have h21 : S + 2 - 1 = S + 1 := by omega
    rw [h21] at hc
    rw [hc]
    push Not at hba
    have hM : max α β = α := max_eq_left hba.le
    rw [hM] at hS_lt
    have hlen_add : p.length + (S + 2) = p.length + S + 2 := by omega
    intro y hy
    rw [hlen_add] at hy
    change dyadicMid p < b at hmb
    change ((2 : ℝ)⁻¹) ^ (p.length + S + 2) < dyadicMid p - a at hS_lt
    exact ⟨by linarith [hy.1, hS_lt], by linarith [hy.2, hmb]⟩

/-- Resolve a pending block `(p, S)` with resolving bit `σ`: returns `p` when `S = 0`, and
`p || σ || (!σ)^{S - 1}` when `S ≥ 1`. -/
@[expose] def pendingBlock (p : List Bool) (S : ℕ) (σ : Bool) : List Bool :=
  if S = 0 then p else p ++ [σ] ++ List.replicate (S - 1) (!σ)

@[simp] theorem length_pendingBlock (p : List Bool) (S : ℕ) (σ : Bool) :
    (pendingBlock p S σ).length = p.length + S := by
  unfold pendingBlock
  split_ifs with h
  · simp [h]
  · simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega

/-- First index `j` with `i < j ≤ x.length` where `p_j ≠ p_i`, if one exists. -/
private noncomputable def nextJumpIndex (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : Option ℕ :=
  (List.range (x.length + 1)).find? fun j =>
    decide (i < j) && decide (prefixCode f x j ≠ prefixCode f x i)

/-- The resolving bit `σ_i` of the pending block is the first
extension bit of `p_j` past `p_i` at the least `j > i` with `p_j ≠ p_i`, or `finalBit f x`
if `p_j = p_i` for all `i ≤ j ≤ |x|`. -/
noncomputable def resolvingBit (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : Bool :=
  match nextJumpIndex f x i with
  | some j => (prefixCode f x j).getD (prefixCode f x i).length false
  | none => finalBit f x

/-- Resolved prefix `A_{\le i}`: `p_i` if `S(i) = 0`, else `p_i || σ_i || (!σ_i)^{S(i) - 1}`. -/
@[expose] noncomputable def resolvedPrefix (f : List Bool → ℝ) (x : List Bool) (i : ℕ) :
    List Bool :=
  pendingBlock (prefixCode f x i) (prefixDepth f x i) (resolvingBit f x i)

theorem resolvingBit_length (f : List Bool → ℝ) (x : List Bool) :
    resolvingBit f x x.length = finalBit f x := by
  have hnj : nextJumpIndex f x x.length = none := by
    rw [nextJumpIndex, List.find?_eq_none]
    intro j hj
    rw [List.mem_range] at hj
    simp [show ¬ x.length < j by omega]
  unfold resolvingBit
  rw [hnj]

theorem resolvedPrefix_length (f : List Bool → ℝ) (x : List Bool) (i : ℕ) :
    (resolvedPrefix f x i).length = (prefixCode f x i).length + prefixDepth f x i :=
  length_pendingBlock _ _ _

theorem prefixDepth_mono_of_prefixCode_eq {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} {i : ℕ} (hpos : 0 < f (x.take (i + 1)))
    (heq : prefixCode f x (i + 1) = prefixCode f x i) :
    prefixDepth f x i ≤ prefixDepth f x (i + 1) := by
  obtain ⟨ha0, hab, hb1, ha0', hab', hb1', hI_sub⟩ := adjacent_prefix_interval_setup hf hpos
  set a' := intervalLeft f (x.take (i + 1))
  set b' := a' + f (x.take (i + 1))
  have hshr : semiInterval f (x.take i) ⊆ dyadicShrunk (prefixCode f x i) (prefixDepth f x i) :=
    (subset_dyadicShrunk_iff hab _).mpr (centerDepth_spec ha0 hab hb1).2
  have hshr' : semiInterval f (x.take (i + 1)) ⊆
      dyadicShrunk (prefixCode f x (i + 1)) (prefixDepth f x i) := by
    rw [heq]
    exact hI_sub.trans hshr
  have hM' := (subset_dyadicShrunk_iff hab' (prefixDepth f x i)).mp hshr'
  have hS'_lt := (centerDepth_spec ha0' hab' hb1').1
  change max (dyadicMid (prefixCode f x (i + 1)) - a') (b' - dyadicMid (prefixCode f x (i + 1))) ≤
      ((2 : ℝ)⁻¹) ^ ((prefixCode f x (i + 1)).length + prefixDepth f x i + 1) at hM'
  change ((2 : ℝ)⁻¹) ^ ((prefixCode f x (i + 1)).length + prefixDepth f x (i + 1) + 2) <
      max (dyadicMid (prefixCode f x (i + 1)) - a')
        (b' - dyadicMid (prefixCode f x (i + 1))) at hS'_lt
  by_contra hlt
  push Not at hlt
  have hpow : ((2 : ℝ)⁻¹) ^ ((prefixCode f x (i + 1)).length + prefixDepth f x i + 1) ≤
      ((2 : ℝ)⁻¹) ^ ((prefixCode f x (i + 1)).length + prefixDepth f x (i + 1) + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

private theorem nextJumpIndex_eq_of_prefixCode_eq {f : List Bool → ℝ} {x : List Bool} {i : ℕ}
    (heq : prefixCode f x (i + 1) = prefixCode f x i) :
    nextJumpIndex f x (i + 1) = nextJumpIndex f x i := by
  unfold nextJumpIndex
  rw [← List.head?_filter, ← List.head?_filter]
  congr 1
  refine List.filter_congr fun j _ => ?_
  rw [heq]
  by_cases hj : j = i + 1
  · subst hj
    simp [heq]
  · have hiff : i + 1 < j ↔ i < j := by omega
    simp [hiff]

/-- Monotonicity of centering depth: when `p_{i+1} = p_i`, the centering depth
increases and the resolving bit is unchanged. -/
theorem resolvingBit_eq_of_prefixCode_eq {f : List Bool → ℝ} {x : List Bool} {i : ℕ}
    (heq : prefixCode f x (i + 1) = prefixCode f x i) :
    resolvingBit f x (i + 1) = resolvingBit f x i := by
  unfold resolvingBit
  rw [nextJumpIndex_eq_of_prefixCode_eq heq, heq]

/-- When `p_{i+1} ≠ p_i` (with `i < |x|`), the resolving bit at `i` is the first bit of `p_{i+1}`
past `p_i`. -/
theorem resolvingBit_eq_getD_of_prefixCode_ne {f : List Bool → ℝ} {x : List Bool} {i : ℕ}
    (hi : i < x.length) (hne : prefixCode f x (i + 1) ≠ prefixCode f x i) :
    resolvingBit f x i = (prefixCode f x (i + 1)).getD (prefixCode f x i).length false := by
  have hhead : nextJumpIndex f x i = some (i + 1) := by
    rw [nextJumpIndex, List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hne], i + 1, by simp; omega, by simp, fun j hj => ?_⟩
    simp [show ¬ i < j by omega]
  unfold resolvingBit
  rw [hhead]

/-- Prefix monotonicity: `A_{\le i}` is a prefix of `A_{\le i+1}` for
every `i < |x|`. -/
theorem resolvedPrefix_prefix_succ {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} {i : ℕ} (hi : i < x.length) (hpos : 0 < f x) :
    resolvedPrefix f x i <+: resolvedPrefix f x (i + 1) := by
  have hpos_succ : 0 < f (x.take (i + 1)) :=
    lt_of_lt_of_le hpos (semimeasure_anti_prefix hf (List.take_prefix _ _))
  rcases prefix_extend_dichotomy hf hpos_succ with heq | ⟨σ, ⟨_, hchain⟩, huniq⟩
  · have hS := prefixDepth_mono_of_prefixCode_eq hf hpos_succ heq
    have hσ := resolvingBit_eq_of_prefixCode_eq heq
    unfold resolvedPrefix pendingBlock
    rw [heq, hσ]
    split_ifs with h1 h2
    · exact List.prefix_refl _
    · simp only [List.append_assoc]
      exact List.prefix_append _ _
    · omega
    · refine ⟨List.replicate ((prefixDepth f x (i + 1) - 1) - (prefixDepth f x i - 1))
        (!resolvingBit f x i), ?_⟩
      rw [List.append_assoc (prefixCode f x i ++ [resolvingBit f x i]), ← List.replicate_add]
      congr 2
      omega
  · have hne : prefixCode f x (i + 1) ≠ prefixCode f x i := by
      intro h
      have hlen := List.IsPrefix.length_le hchain
      rw [h] at hlen
      simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
      omega
    have hres : resolvingBit f x i = σ := by
      rw [resolvingBit_eq_getD_of_prefixCode_ne hi hne]
      obtain ⟨r, hr⟩ := hchain
      rw [← hr, List.append_assoc]
      have hget : (prefixCode f x i ++ ([σ] ++ (List.replicate (prefixDepth f x i) (!σ) ++ r))).getD
          (prefixCode f x i).length false = σ := by
        simp [List.getD_eq_getElem?_getD]
      rwa [← List.append_assoc] at hget
    have hA_pref_p' : resolvedPrefix f x i <+: prefixCode f x (i + 1) := by
      unfold resolvedPrefix pendingBlock
      split_ifs with h0
      · exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans hchain)
      · rw [hres]
        have hrep : (prefixCode f x i ++ [σ] ++ List.replicate (prefixDepth f x i - 1) (!σ)) <+:
            (prefixCode f x i ++ [σ] ++ List.replicate (prefixDepth f x i) (!σ)) := by
          refine ⟨[!σ], ?_⟩
          rw [List.append_assoc (prefixCode f x i ++ [σ]),
            show [!σ] = List.replicate 1 (!σ) from rfl, ← List.replicate_add]
          congr 2
          omega
        exact hrep.trans hchain
    have hp'_pref_A' : prefixCode f x (i + 1) <+: resolvedPrefix f x (i + 1) := by
      unfold resolvedPrefix pendingBlock
      split_ifs
      · exact List.prefix_refl _
      · simp only [List.append_assoc]
        exact List.prefix_append _ _
    exact hA_pref_p'.trans hp'_pref_A'

/-- `A_{\le |x|}` is a prefix of the final code `A(x)`, differing by exactly 2 bits `A_f`. -/
theorem resolvedPrefix_length_prefix_arithCode (f : List Bool → ℝ) (x : List Bool) :
    resolvedPrefix f x x.length <+: arithCode f x := by
  have hres : resolvingBit f x x.length = finalBit f x := resolvingBit_length f x
  unfold resolvedPrefix pendingBlock arithCode
  dsimp only
  rw [hres]
  split_ifs with h0
  · simp only [List.append_assoc]
    exact List.prefix_append _ _
  · refine ⟨List.replicate 2 (!finalBit f x), ?_⟩
    rw [List.append_assoc (prefixCode f x x.length ++ [finalBit f x]), ← List.replicate_add]
    congr 2
    omega

/-- Transitive prefix property: `A_{\le i}` is a prefix of `A(x)` for every `i ≤ |x|`. -/
theorem resolvedPrefix_prefix_arithCode {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) {i : ℕ} (hi : i ≤ x.length) :
    resolvedPrefix f x i <+: arithCode f x := by
  have hchain : ∀ k, i + k ≤ x.length → resolvedPrefix f x i <+: resolvedPrefix f x (i + k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      exact (ih (by omega)).trans (resolvedPrefix_prefix_succ hf (by omega) hpos)
  have h1 := hchain (x.length - i) (by omega)
  rw [show i + (x.length - i) = x.length by omega] at h1
  exact h1.trans (resolvedPrefix_length_prefix_arithCode f x)

/-- Emitted suffix `A_{i+1..t} || A_f` of `A(x)` after the resolved prefix `A_{\le i}`. -/
@[expose] noncomputable def codeSuffix (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : List Bool :=
  (arithCode f x).drop (resolvedPrefix f x i).length

/-- Block emitted at step `i` (`1 ≤ i ≤ t`): `A_i = A_{\le i} - A_{\le i-1}`. -/
@[expose] noncomputable def blockEmit (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : List Bool :=
  (resolvedPrefix f x i).drop (resolvedPrefix f x (i - 1)).length

/-- Final 2-bit termination block `A_f = A(x) - A_{\le t}`. -/
@[expose] noncomputable def finalEmit (f : List Bool → ℝ) (x : List Bool) : List Bool :=
  codeSuffix f x x.length

theorem finalEmit_length (f : List Bool → ℝ) (x : List Bool) :
    (finalEmit f x).length = 2 := by
  simp only [finalEmit, codeSuffix, List.length_drop, resolvedPrefix_length, arithCode,
    List.length_append, List.length_singleton, List.length_replicate]
  omega

theorem resolvedPrefix_append_codeSuffix {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) {i : ℕ} (hi : i ≤ x.length) :
    resolvedPrefix f x i ++ codeSuffix f x i = arithCode f x := by
  obtain ⟨r, hr⟩ := resolvedPrefix_prefix_arithCode hf hpos hi
  unfold codeSuffix
  rw [← hr, List.drop_left]

theorem blockEmit_append_codeSuffix {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) {i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ x.length) :
    blockEmit f x i ++ codeSuffix f x i = codeSuffix f x (i - 1) := by
  have h1 := resolvedPrefix_prefix_succ hf (i := i - 1) (by omega) hpos
  rw [show i - 1 + 1 = i by omega] at h1
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := resolvedPrefix_prefix_arithCode hf hpos hit
  have hblock : blockEmit f x i = r1 := by
    unfold blockEmit
    rw [← hr1, List.drop_left]
  have hsuf_i : codeSuffix f x i = r2 := by
    unfold codeSuffix
    rw [← hr2, List.drop_left]
  have hsuf_prev : codeSuffix f x (i - 1) = r1 ++ r2 := by
    unfold codeSuffix
    rw [← hr2, ← hr1, List.append_assoc, List.drop_left]
  rw [hblock, hsuf_i, hsuf_prev]

/-! ### 4. Final Compression Records -/

/-- A string `x` has a **final compression record (FCR)** with respect to `f` if
`s(|x|) ≥ s(i)` for every `0 ≤ i ≤ |x|`. -/
@[expose] def HasFCR (f : List Bool → ℝ) (x : List Bool) : Prop :=
  ∀ i ≤ x.length, savings f x i ≤ savings f x x.length

/-- Suffix length bound under a final compression record: if `x` has an FCR and `f(x) > 0`, then
for every `0 ≤ i ≤ |x|`, the suffix `A_{i+1..t} || A_f` has length at most `|x| - i + 4`
(in fact strictly less than `|x| - i + 4`). -/
theorem suffix_length_le_of_hasFCR {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) (hfcr : HasFCR f x) {i : ℕ} (hi : i ≤ x.length) :
    (codeSuffix f x i).length ≤ x.length - i + 4 := by
  have hpos_i : 0 < f (x.take i) :=
    lt_of_lt_of_le hpos (semimeasure_anti_prefix hf (List.take_prefix i x))
  have hlen_t := (pendingLength_mem_Ioc hf x.length (by rwa [List.take_length])).2
  have hlen_i := (pendingLength_mem_Ioc hf i hpos_i).1
  have hpref := resolvedPrefix_prefix_arithCode hf hpos hi
  have hsub_len : (codeSuffix f x i).length =
      (arithCode f x).length - (resolvedPrefix f x i).length := List.length_drop
  have hA_len : (arithCode f x).length =
      (prefixCode f x x.length).length + prefixDepth f x x.length + 2 :=
    (finalBlock_spec hf hpos).2
  have hAi_len : (resolvedPrefix f x i).length =
      (prefixCode f x i).length + prefixDepth f x i := resolvedPrefix_length f x i
  have hle_le : (resolvedPrefix f x i).length ≤ (arithCode f x).length := hpref.length_le
  have hsav : savings f x i ≤ savings f x x.length := hfcr i hi
  simp only [savings] at hsav
  have hreal : ((codeSuffix f x i).length : ℝ) < (x.length - i : ℕ) + 4 := by
    rw [hsub_len, Nat.cast_sub hle_le, hA_len, hAi_len, Nat.cast_sub hi]
    cast_linarith
  exact_mod_cast hreal.le

end Cslib.Catalytic
