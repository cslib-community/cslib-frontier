/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.CliqueLocality
import CslibFrontier.Computability.Kolmogorov.MKtP.Locality
import CslibFrontier.Computability.MCSP.XorLocality
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tests: the upper halves of the locality barrier

The promise problems of Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam at the source's own
thresholds, derived from `localAndXorClass_MKtPAt` (Proposition 39 (A1O), at `n ^ 2` and `2 n ^ 2`
with `n = log₂ N`) and `GapMCSP.localAndXorClass_yesSet` (Proposition 43 (B1O)); the AND-O-XOR
shape excludes the constant `false`; and the boundary of `(n − k)`-Clique on three vertices
(Proposition 50 (E1O)). For Theorem 47 (D1O): the instance at `MCSP[2 ^ √n]`, over formulas and
over parity gates, and a promise problem that a GapAND over a gate reading nothing does not
separate.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LocalityUpperBounds

open Filter Cslib Cslib.Kolmogorov Cslib.Circuits.Boolean Cslib.Complexity.VertexCover
  Cslib.BitString.Graph

/-- Proposition 39 (A1O) for the promise problem `MKtP[n ^ 2, 2 n ^ 2]`, `N = 2 ^ n`. -/
example : ∃ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ (N : ℝ) ^ (1 + ε)) ∧
    LocalAndXorClass (fun N => N / 2 + 1)
      (fun N => Nat.log 2 N ^ 2 + 6 * Nat.size N + 6) (fun _ => 1) S
      (GapMKtP.yesSet fun N => Nat.log 2 N ^ 2)
      (GapMKtP.noSet fun N => 2 * Nat.log 2 N ^ 2) := by
  have hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ((Nat.log 2 N ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ ε := by
    intro ε hε
    have h := (isLittleO_log_rpow_rpow_atTop 2 hε).const_mul_left (1 / Real.log 2 ^ 2)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (h.def one_pos)] with N hN
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_two] at hN
    have hlog : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
      simpa [Real.logb] using Real.natLog_le_logb N 2
    push_cast
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog 2).trans (le_of_eq_of_le ?_ hN)
    rw [div_pow, one_div_mul_eq_div]
  obtain ⟨S, hS, h⟩ := localAndXorClass_MKtPAt hs
  refine ⟨S, hS, h.anti (fun x hx => GapMKtP.mem_yesSet_iff.1 hx) fun x hx hx' => ?_⟩
  have hlt := GapMKtP.mem_noSet_iff.1 hx
  have hle := mem_MKtPAt_iff.1 hx'
  have := ENat.natCast_lt_natCast.1 (hlt.trans_le hle)
  omega

/-- Proposition 43 (B1O) for the promise problem `MCSP[2 ^ (n ^ (1/3)), 2 ^ (n ^ (2/3))]`, in the
Formula-XOR classes. -/
example : ∃ ℓ S : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (ℓ N : ℝ) ≤ (N : ℝ) ^ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (S N : ℝ) ≤ (N : ℝ) ^ (1 + ε)) ∧
    LocalXorFormulaClass (fun N => N / 2 + 1) ℓ (fun _ => 1) S
      (GapMCSP.yesSet fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊)
      (GapMCSP.noSet fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (2 / 3 : ℝ))⌋₊) := by
  have hs : SubexponentiallyBounded fun n => ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊ := by
    intro c
    filter_upwards [((tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 * c), eventually_gt_atTop 0] with n h hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set x : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with hx
    have hx1 : 1 ≤ x := Real.one_le_rpow hn' (by norm_num)
    have hsplit : x * (n : ℝ) ^ (2 / 3 : ℝ) = n := by
      rw [hx, ← Real.rpow_add (zero_lt_one.trans_le hn')]
      norm_num
    have hclog : Nat.clog 2 (⌊(2 : ℝ) ^ x⌋₊ + 1) ≤ ⌈x⌉₊ + 1 := by
      rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ]
      have hfloor : ⌊(2 : ℝ) ^ x⌋₊ ≤ 2 ^ ⌈x⌉₊ := by
        refine Nat.floor_le_of_le ?_
        rw [Nat.cast_pow, Nat.cast_two, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil x)
      have := Nat.one_le_two_pow (n := ⌈x⌉₊)
      omega
    have hclog' : (Nat.clog 2 (⌊(2 : ℝ) ^ x⌋₊ + 1) : ℝ) ≤ 3 * x := by
      have hceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
      have := (Nat.cast_le (α := ℝ)).2 hclog
      push_cast at this
      linarith
    rw [Function.comp_apply] at h
    have hfinal := (mul_le_mul_of_nonneg_left hclog' (Nat.cast_nonneg c)).trans
      (show (c : ℝ) * (3 * x) ≤ n by
        have := mul_le_mul_of_nonneg_left h (zero_le_one.trans hx1)
        linarith)
    exact_mod_cast hfinal
  have hle (n : ℕ) : ⌊(2 : ℝ) ^ ((n : ℝ) ^ (1 / 3 : ℝ))⌋₊ ≤
      ⌊(2 : ℝ) ^ ((n : ℝ) ^ (2 / 3 : ℝ))⌋₊ := by
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  obtain ⟨ℓ, S, hℓ, hS, h⟩ := GapMCSP.localAndXorClass_yesSet hs
  exact ⟨ℓ, S, hℓ, hS, LocalAndXorClass.localXorFormulaClass (h.anti le_rfl fun x hx hx' =>
    Set.disjoint_left.1 (GapMCSP.disjoint_yesSet_noSet hle) hx' hx)⟩

/-- The AND-O-XOR shape is a restriction: under the oracle accepting everything, a conjunction of
oracle gates is `true`, so the constant `false` does not have the shape. -/
example : ¬(⟨0, Fin.elim0, .gate (.base (.const false)) Fin.elim0⟩ :
    XorOracleFormula 0).IsAndOfQueries := by
  rintro ⟨gates, h⟩
  have htrue : ∀ gates : List (List (Bool ⊕ Fin 0)),
      Circuits.Formula.eval (OracleFormula.all (gates.map fun args => OracleFormula.query
        (args.map (Sum.elim (fun b => .gate (.const b) Fin.elim0) Circuits.Formula.input))))
        (oracleInterpretation ⊤) Fin.elim0 = true := by
    intro gates
    rw [OracleFormula.eval_all, decide_eq_true_eq]
    intro F hF
    obtain ⟨args, -, rfl⟩ := List.mem_map.1 hF
    exact OracleFormula.eval_query_eq_true_iff.2 trivial
  have := (congrArg (fun F : OracleFormula 0 =>
    Circuits.Formula.eval F (oracleInterpretation ⊤) Fin.elim0) h).trans (htrue gates)
  simp [Circuits.Boolean.interpretation] at this

/-- The size bound `2 ^ √n` is `2 ^ o(n)`. -/
private theorem subexponentiallyBounded_two_pow_sqrt :
    SubexponentiallyBounded fun n => 2 ^ Nat.sqrt n := by
  intro c
  filter_upwards [eventually_ge_atTop ((3 * c + 1) * (3 * c + 1))] with n hn
  have hsqrt : 3 * c + 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
  have hclog : Nat.clog 2 (2 ^ Nat.sqrt n + 1) ≤ Nat.sqrt n + 1 := by
    rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ]
    have := Nat.one_le_two_pow (n := Nat.sqrt n)
    omega
  have hsq := Nat.sqrt_le n
  nlinarith

/-- Theorem 47 (D1O) for `MCSP[2 ^ √n]`. -/
example : ∃ ℓ : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (ℓ N : ℝ) ≤ (N : ℝ) ^ ε) ∧
    LocalGapAndFormulaClass (fun N => N + 1) ℓ (fun N => 4 ^ Nat.clog 2 N)
      (GapMCSP.yesSet fun n => 2 ^ Nat.sqrt n) (GapMCSP.yesSet fun n => 2 ^ Nat.sqrt n)ᶜ :=
  GapMCSP.localGapAndFormulaClass_yesSet subexponentiallyBounded_two_pow_sqrt

/-- The same instance over parity gates. -/
example : ∃ ℓ : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (ℓ N : ℝ) ≤ (N : ℝ) ^ ε) ∧
    LocalGapAndXorClass (fun N => N + 1) ℓ
      (GapMCSP.yesSet fun n => 2 ^ Nat.sqrt n) (GapMCSP.yesSet fun n => 2 ^ Nat.sqrt n)ᶜ :=
  GapMCSP.localGapAndXorClass_yesSet subexponentiallyBounded_two_pow_sqrt

/-- The reject side of the GapAND classes is a real condition: one oracle gate that reads nothing
cannot accept the word `1` and reject the word `0`. -/
example (S : ℕ → ℕ) :
    ¬LocalGapAndFormulaClass (fun _ => 1) (fun _ => 0) S {[true]} {[false]} := by
  rintro ⟨O, h⟩
  obtain ⟨-, args, hlen, -, hyes, hno⟩ := h 1
  have hargs : args 0 = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 (hlen 0))
  have hsame (x y : BitString 1) :
      Circuits.Formula.eval (OracleFormula.query (args 0)) (oracleInterpretation O) x = true →
        Circuits.Formula.eval (OracleFormula.query (args 0)) (oracleInterpretation O) y =
          true := by
    rw [hargs, OracleFormula.eval_query_eq_true_iff, OracleFormula.eval_query_eq_true_iff]
    exact id
  have htrue := hsame (fun _ => true) (fun _ => false) (hyes (fun _ => true) rfl 0)
  have hcount := hno (fun _ => false) rfl
  rw [Finset.filter_true_of_mem fun r _ => Subsingleton.elim (0 : Fin 1) r ▸ htrue] at hcount
  simp at hcount

/-- A triangle is a clique on all three vertices. -/
example : List.ofFn (fun _ : Fin (edgeCount 3) => true) ∈ largeCliqueWords fun _ => 0 := by
  rw [ofFn_mem_largeCliqueWords_iff, graph_true]
  exact ⟨Finset.univ, by simp, fun u _ v _ h => h⟩

/-- The graph on three vertices with no edges has no clique of two vertices. -/
example : List.ofFn (fun _ : Fin (edgeCount 3) => false) ∉ largeCliqueWords fun _ => 1 := by
  rw [ofFn_mem_largeCliqueWords_iff, graph_false]
  rintro ⟨T, hT, h⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (show 1 < T.card by omega)
  exact h hu hv huv

/-- Ordinary-`import` unfolding and `mem_largeCliqueWords_iff` off triangular word lengths (`2`). -/
example (k : ℕ → ℕ) :
    ([false, false] ∈ largeCliqueWords k ↔ [true, true] ∈ edgeWords k) ∧
    (largeCliqueWords k = {w | w.map (!·) ∈ edgeWords k}) := by
  refine ⟨?_, rfl⟩
  simp [mem_largeCliqueWords_iff]

end CslibFrontierTests.LocalityUpperBounds
