/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Intervals, Midpoint Chains, and Maximal Containing Prefixes

Develops the dyadic-interval geometry on `[0, 1)` used by prefix-semimeasure arithmetic coding
(`CslibFrontier.Computability.Catalytic.PrefixSemimeasureCoding`):

* Dyadic intervals `D_y = [0.y, 0.y + 2^{-|y|})`, midpoints `μ_p`, and centered shrunken intervals
  `D_p^(S)`.
* Nesting/disjointness trichotomy (`dyadicInterval_prefix_or_disjoint`), inclusion-prefix
  equivalence (`dyadicInterval_subset_iff_prefix`), and right/left midpoint chains
  (`dyadicInterval_midpoint_chain_right`, `dyadicInterval_midpoint_chain_left`).
* Maximal containing dyadic prefix `maxDyadicPrefix` and centering depth `centerDepth`, together
  with their complete uniqueness and containment specifications (`maxDyadicPrefix_spec`,
  `prefix_maxDyadicPrefix`, `maxDyadicPrefix_eq_of_spec`, `centerDepth_spec`,
  `subset_dyadicShrunk_iff`).

## References

* Marcussen, Pyne, and Rubinfeld [MarcussenPyneRubinfeld2026], *Graph Spectral Sparsification is in
  Catalytic Logspace*, arXiv:2608.21594v1, §5.
-/

public section

namespace Cslib.Catalytic

/-! ### 1. Dyadic Intervals and Midpoint Chains -/

/-- Left endpoint `0.y` of the dyadic interval `D_y = [0.y, 0.y + 2^{-|y|})`. -/
@[expose] noncomputable def dyadicLeft : List Bool → ℝ
  | [] => 0
  | b :: bs => (if b then (1 : ℝ) / 2 else 0) + ((1 : ℝ) / 2) * dyadicLeft bs

/-- Length `2^{-|y|}` of the dyadic interval `D_y`. -/
@[expose] noncomputable def dyadicLen (y : List Bool) : ℝ := ((2 : ℝ)⁻¹) ^ y.length

/-- Dyadic interval `D_y = [0.y, 0.y + 2^{-|y|})`. -/
@[expose] noncomputable def dyadicInterval (y : List Bool) : Set ℝ :=
  Set.Ico (dyadicLeft y) (dyadicLeft y + dyadicLen y)

/-- Midpoint `μ_p = 0.p + 2^{-|p| - 1}` of `D_p`. -/
@[expose] noncomputable def dyadicMid (p : List Bool) : ℝ :=
  dyadicLeft p + ((2 : ℝ)⁻¹) ^ (p.length + 1)

/-- Shrunken centered interval `D_p^(S) = [μ_p - 2^{-|p|-S-1}, μ_p + 2^{-|p|-S-1})`. -/
@[expose] noncomputable def dyadicShrunk (p : List Bool) (S : ℕ) : Set ℝ :=
  Set.Ico (dyadicMid p - ((2 : ℝ)⁻¹) ^ (p.length + S + 1))
    (dyadicMid p + ((2 : ℝ)⁻¹) ^ (p.length + S + 1))

theorem dyadicLen_pos (y : List Bool) : 0 < dyadicLen y := by
  unfold dyadicLen
  positivity

theorem dyadicLeft_append_singleton (y : List Bool) (b : Bool) :
    dyadicLeft (y ++ [b]) = dyadicLeft y + if b then ((2 : ℝ)⁻¹) ^ (y.length + 1) else 0 := by
  induction y with
  | nil =>
    cases b <;> norm_num [dyadicLeft]
  | cons hd tl ih =>
    simp only [List.cons_append, dyadicLeft, ih, List.length_cons, pow_succ']
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem dyadicLeft_nonneg (y : List Bool) : 0 ≤ dyadicLeft y := by
  induction y with
  | nil => simp [dyadicLeft]
  | cons b bs ih =>
    simp only [dyadicLeft]
    split_ifs <;> linarith

theorem dyadicLeft_add_len_le_one (y : List Bool) : dyadicLeft y + dyadicLen y ≤ 1 := by
  induction y with
  | nil => norm_num [dyadicLeft, dyadicLen]
  | cons b bs ih =>
    simp only [dyadicLeft, dyadicLen, List.length_cons, pow_succ'] at ih ⊢
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

theorem dyadicShrunk_zero (p : List Bool) : dyadicShrunk p 0 = dyadicInterval p := by
  simp only [dyadicShrunk, dyadicInterval, dyadicMid, dyadicLen, Nat.add_zero]
  congr 1
  · ring
  · rw [pow_succ]
    ring

theorem dyadicInterval_append_false (p : List Bool) :
    dyadicInterval (p ++ [false]) = Set.Ico (dyadicLeft p) (dyadicMid p) := by
  simp only [dyadicInterval, dyadicLeft_append_singleton, Bool.false_eq_true, ↓reduceIte,
    add_zero, dyadicLen, List.length_append, List.length_singleton, dyadicMid]

theorem dyadicInterval_append_true (p : List Bool) :
    dyadicInterval (p ++ [true]) = Set.Ico (dyadicMid p) (dyadicLeft p + dyadicLen p) := by
  simp only [dyadicInterval, dyadicLeft_append_singleton, ↓reduceIte, dyadicLen,
    List.length_append, List.length_singleton, dyadicMid]
  congr 1
  rw [pow_succ]
  ring

theorem dyadicInterval_append_subset (p q : List Bool) :
    dyadicInterval (p ++ q) ⊆ dyadicInterval p := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton qs b ih =>
    rw [← List.append_assoc]
    refine Set.Subset.trans ?_ ih
    cases b
    · rw [dyadicInterval_append_false]
      intro x hx
      refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
      simp only [dyadicMid, dyadicLen, pow_succ]
      have : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (p ++ qs).length := by positivity
      linarith
    · rw [dyadicInterval_append_true]
      intro x hx
      refine ⟨le_trans ?_ hx.1, hx.2⟩
      simp only [dyadicMid]
      have : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ ((p ++ qs).length + 1) := by positivity
      linarith

theorem dyadicInterval_disjoint_of_ne_bit (p q₁ q₂ : List Bool) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    Disjoint (dyadicInterval (p ++ b₁ :: q₁)) (dyadicInterval (p ++ b₂ :: q₂)) := by
  have h1 : dyadicInterval (p ++ b₁ :: q₁) ⊆ dyadicInterval (p ++ [b₁]) := by
    have : p ++ b₁ :: q₁ = (p ++ [b₁]) ++ q₁ := by simp
    rw [this]
    exact dyadicInterval_append_subset _ _
  have h2 : dyadicInterval (p ++ b₂ :: q₂) ⊆ dyadicInterval (p ++ [b₂]) := by
    have : p ++ b₂ :: q₂ = (p ++ [b₂]) ++ q₂ := by simp
    rw [this]
    exact dyadicInterval_append_subset _ _
  refine Disjoint.mono h1 h2 ?_
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · rw [dyadicInterval_append_false, dyadicInterval_append_true, Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  · rw [dyadicInterval_append_true, dyadicInterval_append_false, Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.1, hx2.2]
  · exact absurd rfl hb

/-- Any two dyadic intervals are either nested (one string is a prefix of the other) or disjoint. -/
theorem dyadicInterval_prefix_or_disjoint (p q : List Bool) :
    p <+: q ∨ q <+: p ∨ Disjoint (dyadicInterval p) (dyadicInterval q) := by
  induction p generalizing q with
  | nil => exact Or.inl List.nil_prefix
  | cons a as ih =>
    cases q with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        rcases ih bs with h | h | h
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        · refine Or.inr (Or.inr ?_)
          rw [Set.disjoint_left] at h ⊢
          intro x hx1 hx2
          have hmap : ∀ l : List Bool, x ∈ dyadicInterval (a :: l) →
              2 * x - (if a then 1 else 0) ∈ dyadicInterval l := by
            intro l hl
            simp only [dyadicInterval, Set.mem_Ico, dyadicLeft, dyadicLen, List.length_cons,
              pow_succ'] at hl ⊢
            cases a <;> simp only [↓reduceIte, Bool.false_eq_true] at hl ⊢ <;> constructor <;>
              linarith
          exact h (hmap as hx1) (hmap bs hx2)
      · exact Or.inr (Or.inr (by
          simpa using dyadicInterval_disjoint_of_ne_bit [] as bs hab))

theorem dyadicInterval_subset_iff_prefix (p q : List Bool) :
    dyadicInterval p ⊆ dyadicInterval q ↔ q <+: p := by
  constructor
  · intro hsub
    rcases dyadicInterval_prefix_or_disjoint q p with h | h | hdisj
    · exact h
    · obtain ⟨r, rfl⟩ := h
      cases r with
      | nil => simp
      | cons b bs =>
        exfalso
        obtain ⟨h1, h2⟩ :=
          (Set.Ico_subset_Ico_iff (by linarith [dyadicLen_pos p])).mp hsub
        have hlen : dyadicLen p ≤ dyadicLen (p ++ b :: bs) := by linarith
        simp only [dyadicLen, List.length_append, List.length_cons] at hlen
        have hlt : ((2 : ℝ)⁻¹) ^ (p.length + (bs.length + 1)) < ((2 : ℝ)⁻¹) ^ p.length :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith
    · exfalso
      have hne : dyadicLeft p ∈ dyadicInterval p := ⟨le_rfl, by linarith [dyadicLen_pos p]⟩
      exact Set.disjoint_left.mp hdisj (hsub hne) hne
  · rintro ⟨r, rfl⟩
    exact dyadicInterval_append_subset q r

/-- Right midpoint chain: for every binary prefix `p` and `k ≥ 1`,
`D_{p || 1 || 0^{k-1}} = [μ_p, μ_p + 2^{-|p| - k})`. -/
theorem dyadicInterval_midpoint_chain_right (p : List Bool) {k : ℕ} (hk : 1 ≤ k) :
    dyadicInterval (p ++ [true] ++ List.replicate (k - 1) false) =
      Set.Ico (dyadicMid p) (dyadicMid p + ((2 : ℝ)⁻¹) ^ (p.length + k)) := by
  have hleft : ∀ m : ℕ, dyadicLeft (p ++ [true] ++ List.replicate m false) = dyadicMid p := by
    intro m
    induction m with
    | zero =>
      simp [dyadicLeft_append_singleton, dyadicMid]
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, dyadicLeft_append_singleton]
      simpa using ih
  simp only [dyadicInterval, hleft (k - 1), dyadicLen, List.length_append, List.length_singleton,
    List.length_replicate]
  have h1 : p.length + 1 + (k - 1) = p.length + k := by omega
  rw [h1]

/-- Left midpoint chain: for every binary prefix `p` and `k ≥ 1`,
`D_{p || 0 || 1^{k-1}} = [μ_p - 2^{-|p| - k}, μ_p)`. -/
theorem dyadicInterval_midpoint_chain_left (p : List Bool) {k : ℕ} (hk : 1 ≤ k) :
    dyadicInterval (p ++ [false] ++ List.replicate (k - 1) true) =
      Set.Ico (dyadicMid p - ((2 : ℝ)⁻¹) ^ (p.length + k)) (dyadicMid p) := by
  have hleft : ∀ m : ℕ,
      dyadicLeft (p ++ [false] ++ List.replicate m true) =
        dyadicMid p - ((2 : ℝ)⁻¹) ^ (p.length + m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [List.replicate_zero, List.append_nil, dyadicLeft_append_singleton,
        Bool.false_eq_true, ↓reduceIte, add_zero, dyadicMid]
      ring
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, dyadicLeft_append_singleton, ih]
      simp only [↓reduceIte, List.length_append, List.length_singleton, List.length_replicate]
      have hlen : p.length + 1 + m + 1 = p.length + (m + 1) + 1 := by omega
      rw [hlen]
      have hpow : ((2 : ℝ)⁻¹) ^ (p.length + m + 1) =
          2 * ((2 : ℝ)⁻¹) ^ (p.length + (m + 1) + 1) := by
        have : p.length + (m + 1) + 1 = (p.length + m + 1) + 1 := by omega
        rw [this, pow_succ]
        ring
      linarith
  simp only [dyadicInterval, hleft (k - 1), dyadicLen, List.length_append, List.length_singleton,
    List.length_replicate]
  have h1 : p.length + (k - 1) + 1 = p.length + k := by omega
  have h2 : p.length + 1 + (k - 1) = p.length + k := by omega
  rw [h1, h2]
  congr 1
  ring

/-! ### 2. Maximal Containing Dyadic Prefix and Centering Depth -/

private noncomputable def maxDyadicPrefixAux : ℕ → List Bool → ℝ → ℝ → List Bool
  | 0, p, _, _ => p
  | k + 1, p, a, b =>
    if b ≤ dyadicMid p then maxDyadicPrefixAux k (p ++ [false]) a b
    else if dyadicMid p ≤ a then maxDyadicPrefixAux k (p ++ [true]) a b
    else p

private theorem maxDyadicPrefixAux_spec (k : ℕ) (p : List Bool) {a b : ℝ} (hab : a < b)
    (hsub : Set.Ico a b ⊆ dyadicInterval p) (hfuel : ((2 : ℝ)⁻¹) ^ (p.length + k) < b - a) :
    let q := maxDyadicPrefixAux k p a b
    p <+: q ∧ Set.Ico a b ⊆ dyadicInterval q ∧ a < dyadicMid q ∧ dyadicMid q < b := by
  induction k generalizing p with
  | zero =>
    exfalso
    obtain ⟨ha, hb⟩ := (Set.Ico_subset_Ico_iff hab).mp hsub
    simp only [Nat.add_zero] at hfuel
    simp only [dyadicLen] at hb
    linarith
  | succ k ih =>
    dsimp only [maxDyadicPrefixAux]
    by_cases h1 : b ≤ dyadicMid p
    · simp only [h1, ↓reduceIte]
      have hsub' : Set.Ico a b ⊆ dyadicInterval (p ++ [false]) := by
        rw [dyadicInterval_append_false]
        intro x hx
        exact ⟨(hsub hx).1, lt_of_lt_of_le hx.2 h1⟩
      have hfuel' : ((2 : ℝ)⁻¹) ^ ((p ++ [false]).length + k) < b - a := by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfuel
      obtain ⟨hpref, hqs, hqa, hqb⟩ := ih (p ++ [false]) hsub' hfuel'
      exact ⟨(List.prefix_append p [false]).trans hpref, hqs, hqa, hqb⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : dyadicMid p ≤ a
      · simp only [h2, ↓reduceIte]
        have hsub' : Set.Ico a b ⊆ dyadicInterval (p ++ [true]) := by
          rw [dyadicInterval_append_true]
          intro x hx
          exact ⟨le_trans h2 hx.1, (hsub hx).2⟩
        have hfuel' : ((2 : ℝ)⁻¹) ^ ((p ++ [true]).length + k) < b - a := by
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfuel
        obtain ⟨hpref, hqs, hqa, hqb⟩ := ih (p ++ [true]) hsub' hfuel'
        exact ⟨(List.prefix_append p [true]).trans hpref, hqs, hqa, hqb⟩
      · simp only [h2, ↓reduceIte]
        push Not at h1 h2
        exact ⟨List.prefix_refl p, hsub, h2, h1⟩

/-- Logarithmic fuel bound: `2^{-m} < r` whenever `m ≥ ⌈-log₂ r⌉ + 1` and `r > 0`. -/
private theorem inv_two_pow_lt_of_ceil_logb {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : Nat.ceil (-Real.logb 2 r) + 1 ≤ m) :
    ((2 : ℝ)⁻¹) ^ m < r := by
  have hm' : -Real.logb 2 r < (m : ℝ) := by
    cast_linarith [Nat.le_ceil (-Real.logb 2 r)]
  real_log [Real.logb, hm']

/-- An interval `[a, b)` straddling `dyadicMid p` cannot be contained in either child dyadic
interval `D_{p ++ bit :: rest}`. -/
private theorem not_subset_dyadicInterval_child_of_mid_mem {a b : ℝ} {p : List Bool}
    (hma : a < dyadicMid p) (hmb : dyadicMid p < b) (bit : Bool) (rest : List Bool)
    (hsub : Set.Ico a b ⊆ dyadicInterval (p ++ bit :: rest)) : False := by
  have hI : Set.Ico a b ⊆ dyadicInterval (p ++ [bit]) := by
    refine hsub.trans ?_
    have : p ++ bit :: rest = (p ++ [bit]) ++ rest := by simp
    rw [this]
    exact dyadicInterval_append_subset _ _
  cases bit
  · rw [dyadicInterval_append_false] at hI
    have hm : (dyadicMid p + b) / 2 ∈ Set.Ico a b := ⟨by linarith, by linarith⟩
    linarith [(hI hm).2]
  · rw [dyadicInterval_append_true] at hI
    have hm : (a + dyadicMid p) / 2 ∈ Set.Ico a b := ⟨by linarith, by linarith⟩
    linarith [(hI hm).1]

/-- The unique longest dyadic prefix `p` whose dyadic interval `D_p` contains `[a, b)`. -/
noncomputable def maxDyadicPrefix (a b : ℝ) : List Bool :=
  maxDyadicPrefixAux (Nat.ceil (-Real.logb 2 (b - a)) + 1) [] a b

theorem maxDyadicPrefix_spec {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    let p := maxDyadicPrefix a b
    Set.Ico a b ⊆ dyadicInterval p ∧ a < dyadicMid p ∧ dyadicMid p < b := by
  have hsub0 : Set.Ico a b ⊆ dyadicInterval [] := by
    intro x hx
    simp only [dyadicInterval, dyadicLeft, dyadicLen, List.length_nil, pow_zero, zero_add,
      Set.mem_Ico]
    exact ⟨le_trans ha0 hx.1, lt_of_lt_of_le hx.2 hb1⟩
  have hfuel : ((2 : ℝ)⁻¹) ^ (([] : List Bool).length + (Nat.ceil (-Real.logb 2 (b - a)) + 1)) <
      b - a := by
    simp only [List.length_nil, zero_add]
    exact inv_two_pow_lt_of_ceil_logb (sub_pos.mpr hab) le_rfl
  have h := maxDyadicPrefixAux_spec (Nat.ceil (-Real.logb 2 (b - a)) + 1) [] hab hsub0 hfuel
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Maximality of `maxDyadicPrefix`: any dyadic string `q` with `[a, b) ⊆ D_q` is a prefix of
`maxDyadicPrefix a b`. -/
theorem prefix_maxDyadicPrefix {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    {q : List Bool} (hq : Set.Ico a b ⊆ dyadicInterval q) :
    q <+: maxDyadicPrefix a b := by
  obtain ⟨hp, hma, hmb⟩ := maxDyadicPrefix_spec ha0 hab hb1
  set p := maxDyadicPrefix a b
  rcases dyadicInterval_prefix_or_disjoint q p with h | h | hdisj
  · exact h
  · obtain ⟨r, rfl⟩ := h
    cases r with
    | nil => simp
    | cons bit rest =>
      exact absurd hq (not_subset_dyadicInterval_child_of_mid_mem hma hmb bit rest)
  · exfalso
    have hmem : a ∈ Set.Ico a b := ⟨le_rfl, hab⟩
    exact Set.disjoint_left.mp hdisj (hq hmem) (hp hmem)

/-- Uniqueness of `maxDyadicPrefix`. -/
theorem maxDyadicPrefix_eq_of_spec {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    {p : List Bool} (hsub : Set.Ico a b ⊆ dyadicInterval p)
    (hma : a < dyadicMid p) (hmb : dyadicMid p < b) :
    maxDyadicPrefix a b = p := by
  have h1 : p <+: maxDyadicPrefix a b := prefix_maxDyadicPrefix ha0 hab hb1 hsub
  obtain ⟨r, hr⟩ := h1
  cases r with
  | nil => simpa using hr.symm
  | cons bit rest =>
    obtain ⟨hp', _, _⟩ := maxDyadicPrefix_spec ha0 hab hb1
    rw [← hr] at hp'
    exact absurd hp' (not_subset_dyadicInterval_child_of_mid_mem hma hmb bit rest)

private noncomputable def centerDepthAux : ℕ → ℕ → ℕ → ℝ → ℕ
  | 0, S, _, _ => S
  | fuel + 1, S, plen, M =>
    if M ≤ ((2 : ℝ)⁻¹) ^ (plen + S + 2) then centerDepthAux fuel (S + 1) plen M
    else S

private theorem centerDepthAux_spec (fuel S plen : ℕ) {M : ℝ}
    (hle : M ≤ ((2 : ℝ)⁻¹) ^ (plen + S + 1))
    (hfuel : ((2 : ℝ)⁻¹) ^ (plen + S + fuel + 1) < M) :
    let S' := centerDepthAux fuel S plen M
    ((2 : ℝ)⁻¹) ^ (plen + S' + 2) < M ∧ M ≤ ((2 : ℝ)⁻¹) ^ (plen + S' + 1) := by
  induction fuel generalizing S with
  | zero =>
    exfalso
    simp only [Nat.add_zero] at hfuel
    linarith
  | succ fuel ih =>
    dsimp only [centerDepthAux]
    split_ifs with h
    · refine ih (S + 1) ?_ ?_
      · simpa [Nat.add_assoc] using h
      · convert hfuel using 2
        omega
    · push Not at h
      exact ⟨h, hle⟩

/-- Centering depth `S(a, b)`: largest `S : ℕ` such that `[a, b) ⊆ D_p^(S)`. -/
noncomputable def centerDepth (a b : ℝ) : ℕ :=
  let p := maxDyadicPrefix a b
  let M := max (dyadicMid p - a) (b - dyadicMid p)
  centerDepthAux (Nat.ceil (-Real.logb 2 M) + 1) 0 p.length M

theorem centerDepth_spec {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    let p := maxDyadicPrefix a b
    let S := centerDepth a b
    let M := max (dyadicMid p - a) (b - dyadicMid p)
    ((2 : ℝ)⁻¹) ^ (p.length + S + 2) < M ∧ M ≤ ((2 : ℝ)⁻¹) ^ (p.length + S + 1) := by
  obtain ⟨hp, hma, hmb⟩ := maxDyadicPrefix_spec ha0 hab hb1
  set p := maxDyadicPrefix a b
  set M := max (dyadicMid p - a) (b - dyadicMid p)
  have hMpos : 0 < M := lt_max_of_lt_left (sub_pos.mpr hma)
  obtain ⟨ha_ge, hb_le⟩ := (Set.Ico_subset_Ico_iff hab).mp hp
  have hle0 : M ≤ ((2 : ℝ)⁻¹) ^ (p.length + 0 + 1) := by
    simp only [Nat.add_zero, M, max_le_iff, dyadicMid]
    have hlen : dyadicLen p = 2 * ((2 : ℝ)⁻¹) ^ (p.length + 1) := by
      simp only [dyadicLen, pow_succ]
      ring
    constructor <;> linarith
  have hfuel : ((2 : ℝ)⁻¹) ^ (p.length + 0 + (Nat.ceil (-Real.logb 2 M) + 1) + 1) < M :=
    inv_two_pow_lt_of_ceil_logb hMpos (by omega)
  exact centerDepthAux_spec (Nat.ceil (-Real.logb 2 M) + 1) 0 p.length hle0 hfuel

theorem subset_dyadicShrunk_iff {a b : ℝ} (hab : a < b) (S' : ℕ) :
    let p := maxDyadicPrefix a b
    let M := max (dyadicMid p - a) (b - dyadicMid p)
    Set.Ico a b ⊆ dyadicShrunk p S' ↔ M ≤ ((2 : ℝ)⁻¹) ^ (p.length + S' + 1) := by
  dsimp only
  rw [dyadicShrunk, Set.Ico_subset_Ico_iff hab, max_le_iff]
  constructor <;> (rintro ⟨h1, h2⟩; constructor <;> linarith)

end Cslib.Catalytic
