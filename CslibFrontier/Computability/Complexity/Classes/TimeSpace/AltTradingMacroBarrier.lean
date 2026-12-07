/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic properties of `2 cos(π / 7)` and an alternation-trading macro-calculus barrier

**Scope notice:** Part 1 proves the exact algebraic characterization of
`2 * Real.cos (Real.pi / 7)`.
Parts 2–4 formalize an **original 18-rule one-scalar macro calculus** (`AltTradingMacroDerives`)
inspired by [BussWilliams2015] and prove an exact `2 cos(π / 7)` phase transition *for that macro
calculus*. This is **not** the full [BussWilliams2015] optimality theorem over parametric annotated
class expressions `(Q₁ n^{a₁})^{b₁} ⋯ (Q_k n^{a_k})^{b_k} DTS(n^{a_{k+1}})`: neither an embedding
of [BussWilliams2015] derivations into `AltTradingMacroDerives` nor semantic soundness of the macro
rules in `TISP`/`NTIME`/`SigmaTwoTIME` is proved here (extending to the full annotated
class-expression system remains open future work).

1. **Exact cubic characterization (`two_cos_pi_div_seven_cubic`,
   `cubic_neg_iff_lt_two_cos_pi_div_seven`):** Proves
   `(2 * Real.cos (Real.pi / 7)) ^ 3 - (2 * Real.cos (Real.pi / 7)) ^ 2 -
     2 * (2 * Real.cos (Real.pi / 7)) + 1 = 0` via `cos (4π/7) = -cos (3π/7)`, together with
   explicit rational brackets `9 / 5 < 1801 / 1000 < 2 * Real.cos (Real.pi / 7) < 1802 / 1000`
   and the equivalence `c³ - c² - 2 c + 1 < 0 ↔ c < 2 * Real.cos (Real.pi / 7)` on `[1, 2)`.
2. **Original 18-rule one-scalar macro calculus (`AltTradingMacroDerives`):** Formalizes an
   abstract one-scalar inference system of speedup and inclusion macro rules over
   bounded-alternation labels `Σ_k` / `Π_k` (`k ≥ 1`) parameterized by a real exponent `c`,
   inspired by the Kannan, Fortnow–van Melkebeek, and Williams alternation-trading steps in
   [Williams2006] and [BussWilliams2015].
3. **Exact `2 cos(π / 7)` threshold for `AltTradingMacroDerives`
   (`altTradingMacro_refutes_iff_lt_two_cos_pi_div_seven`):** For every `c > 1`,
   `AltTradingMacroDerives c .contradiction ↔ c < 2 * Real.cos (Real.pi / 7)`:
   * **Derivability below threshold (`altTradingMacro_refutes_of_lt_two_cos_pi_div_seven`):**
     every `c ∈ (1, 2 cos(π/7))` admits an explicit finite derivation of `.contradiction` in
     `AltTradingMacroDerives c` (syntactic derivability in the macro calculus, **not** a complexity
     lower bound: no semantic soundness in `TISP`/`NTIME` is proved here).
   * **Macro-calculus barrier (`not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le`):** for
     every `c ≥ 2 * Real.cos (Real.pi / 7)`, no finite derivation in `AltTradingMacroDerives c`
     derives `.contradiction` (proved via a closed semantic model on `[2 cos(π / 7), 2)` plus
     antitonicity of `AltTradingMacroDerives` in `c`).

## Main definitions

* `Cslib.Complexity.AltPolarity`, `Cslib.Complexity.AltClass`, `Cslib.Complexity.AltStmt`:
  syntax of one-scalar speedup/inclusion statements and refutation in the macro calculus.
* `Cslib.Complexity.AltTradingMacroDerives`: original 18-rule inductive derivation judgment at
  exponent `c`.

## Main results

* `Cslib.Complexity.two_cos_pi_div_seven_cubic`
* `Cslib.Complexity.nine_fifths_lt_two_cos_pi_div_seven`
* `Cslib.Complexity.cubic_neg_iff_lt_two_cos_pi_div_seven`
* `Cslib.Complexity.not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le`
* `Cslib.Complexity.altTradingMacro_refutes_of_lt_two_cos_pi_div_seven`
* `Cslib.Complexity.altTradingMacro_refutes_iff_lt_two_cos_pi_div_seven`

## References

* [S. R. Buss, R. Williams, *Limits on Alternation-Trading Proofs for Time-Space Lower
  Bounds*][BussWilliams2015] (inspiration; full annotated class-expression barrier remains open
  future work)
* [R. Williams, *Inductive Time-Space Lower Bounds for SAT and Related Problems*][Williams2006]
* [R. Williams, *Time-Space Tradeoffs for Counting NP Solutions Modulo Integers*][Williams2008]
-/

public section

namespace Cslib.Complexity

/-! ### Part 1: Exact cubic identity and rational brackets for `2 * Real.cos (Real.pi / 7)` -/

/-- The exact minimal cubic polynomial satisfied by `2 * Real.cos (Real.pi / 7)`:
`ρ³ - ρ² - 2 ρ + 1 = 0`. -/
theorem two_cos_pi_div_seven_cubic :
    (2 * Real.cos (Real.pi / 7)) ^ 3 - (2 * Real.cos (Real.pi / 7)) ^ 2 -
      2 * (2 * Real.cos (Real.pi / 7)) + 1 = 0 := by
  set θ := Real.pi / 7
  have hpi : 4 * θ = Real.pi - 3 * θ := by dsimp only [θ]; ring
  have hcos_eq : Real.cos (4 * θ) + Real.cos (3 * θ) = 0 := by
    rw [hpi, Real.cos_pi_sub]; ring
  have h4 : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring
  have h3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hfac : (Real.cos θ + 1) * (8 * Real.cos θ ^ 3 - 4 * Real.cos θ ^ 2 - 4 * Real.cos θ + 1) =
      0 := by
    have hsum : 8 * Real.cos θ ^ 4 + 4 * Real.cos θ ^ 3 - 8 * Real.cos θ ^ 2 -
        3 * Real.cos θ + 1 = 0 := by linarith
    linarith
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp only [θ]; linarith [Real.pi_pos],
      by dsimp only [θ]; linarith [Real.pi_pos]⟩
  have hne : Real.cos θ + 1 ≠ 0 := by linarith
  have hroot := (mul_eq_zero.mp hfac).resolve_left hne
  linarith

/-- Lower bound `3 / 2 < 2 * Real.cos (Real.pi / 7)` (in fact `√3 < 2 cos(π/7)`). -/
theorem three_halves_lt_two_cos_pi_div_seven : (3 : ℝ) / 2 < 2 * Real.cos (Real.pi / 7) := by
  have hlt : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 7) :=
    Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at hlt
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h32 : (3 : ℝ) / 2 < Real.sqrt 3 := by nlinarith
  linarith

/-- Upper bound `2 * Real.cos (Real.pi / 7) < 2`. -/
theorem two_cos_pi_div_seven_lt_two : 2 * Real.cos (Real.pi / 7) < 2 := by
  have hlt : Real.cos (Real.pi / 7) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos])
  rw [Real.cos_zero] at hlt
  linarith

/-- The cubic `x ↦ x³ - x² - 2 x + 1` is strictly increasing on `[3 / 2, ∞)`. -/
private lemma cubic_strictMono_ge_three_halves {x y : ℝ} (hx : (3 : ℝ) / 2 ≤ x) (hxy : x < y) :
    x ^ 3 - x ^ 2 - 2 * x + 1 < y ^ 3 - y ^ 2 - 2 * y + 1 := by
  have hdiff : (y ^ 3 - y ^ 2 - 2 * y + 1) - (x ^ 3 - x ^ 2 - 2 * x + 1) =
      (y - x) * (y ^ 2 + x * y + x ^ 2 - y - x - 2) := by ring
  have hpos : 0 < y ^ 2 + x * y + x ^ 2 - y - x - 2 := by nlinarith
  have hmul : 0 < (y - x) * (y ^ 2 + x * y + x ^ 2 - y - x - 2) :=
    mul_pos (sub_pos.mpr hxy) hpos
  linarith

/-- On `[1, ∞)`, `c³ - c² - 2 c + 1 < 0` holds if and only if `c < 2 * Real.cos (Real.pi / 7)`. -/
theorem cubic_neg_iff_lt_two_cos_pi_div_seven {c : ℝ} (hc : 1 ≤ c) :
    c ^ 3 - c ^ 2 - 2 * c + 1 < 0 ↔ c < 2 * Real.cos (Real.pi / 7) := by
  set ρ := 2 * Real.cos (Real.pi / 7)
  have hρ_cub : ρ ^ 3 - ρ ^ 2 - 2 * ρ + 1 = 0 := two_cos_pi_div_seven_cubic
  have hρ_gt : (3 : ℝ) / 2 < ρ := three_halves_lt_two_cos_pi_div_seven
  constructor
  · intro hneg
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith
    · have := cubic_strictMono_ge_three_halves hρ_gt.le hlt
      linarith
  · intro hlt
    by_cases h32 : c < 3 / 2
    · have h1 : c * (c - 1) ≤ (3 / 2) * (1 / 2) := by nlinarith
      nlinarith
    · push Not at h32
      have := cubic_strictMono_ge_three_halves h32 hlt
      linarith

/-- On `[1, ∞)`, `0 ≤ c³ - c² - 2 c + 1` holds if and only if `2 * Real.cos (Real.pi / 7) ≤ c`. -/
theorem cubic_nonneg_iff_two_cos_pi_div_seven_le {c : ℝ} (hc : 1 ≤ c) :
    0 ≤ c ^ 3 - c ^ 2 - 2 * c + 1 ↔ 2 * Real.cos (Real.pi / 7) ≤ c := by
  rw [← not_lt, ← not_lt]
  exact not_congr (cubic_neg_iff_lt_two_cos_pi_div_seven hc)

/-- Concrete rational lower bound `9 / 5 = 1.8 < 2 * Real.cos (Real.pi / 7)`. -/
theorem nine_fifths_lt_two_cos_pi_div_seven : (9 : ℝ) / 5 < 2 * Real.cos (Real.pi / 7) :=
  (cubic_neg_iff_lt_two_cos_pi_div_seven (by norm_num)).mp (by norm_num)

/-- Tight decimal bracket `1801 / 1000 < 2 * Real.cos (Real.pi / 7) < 1802 / 1000`. -/
theorem two_cos_pi_div_seven_decimal_bracket :
    (1801 : ℝ) / 1000 < 2 * Real.cos (Real.pi / 7) ∧
      2 * Real.cos (Real.pi / 7) < (1802 : ℝ) / 1000 := by
  refine ⟨(cubic_neg_iff_lt_two_cos_pi_div_seven (by norm_num)).mp (by norm_num), ?_⟩
  by_contra hge
  push Not at hge
  have hnonneg : (0 : ℝ) ≤ ((1802 : ℝ) / 1000) ^ 3 - ((1802 : ℝ) / 1000) ^ 2 -
      2 * ((1802 : ℝ) / 1000) + 1 := by norm_num
  rcases eq_or_lt_of_le hge with heq | hlt
  · have := two_cos_pi_div_seven_cubic
    rw [← heq] at this
    norm_num at this
  · have := cubic_strictMono_ge_three_halves (by norm_num : (3 : ℝ) / 2 ≤ 1802 / 1000) hlt
    linarith [two_cos_pi_div_seven_cubic]

/-! ### Part 2: Original 18-rule one-scalar alternation-trading macro calculus -/

/-- Polarity of a bounded-alternation time class (`Σ_k` vs `Π_k`). -/
inductive AltPolarity where
  | sigma
  | pi
  deriving DecidableEq

/-- Dual polarity (`Σ_k ↔ Π_k`). -/
@[expose] def AltPolarity.dual : AltPolarity → AltPolarity
  | .sigma => .pi
  | .pi => .sigma

@[simp] lemma AltPolarity.dual_dual (p : AltPolarity) : p.dual.dual = p := by
  cases p <;> rfl

/-- A bounded-alternation time class `Σ_k` or `Π_k` (meaningful for `1 ≤ level`). -/
structure AltClass where
  /-- Outer quantifier polarity (`Σ` or `Π`). -/
  pol : AltPolarity
  /-- Number of alternating quantifier blocks (`k ≥ 1`). -/
  level : ℕ
  deriving DecidableEq

/-- Complement class `(p, k) ↦ (p.dual, k)`. -/
@[expose] def AltClass.dual (u : AltClass) : AltClass := ⟨u.pol.dual, u.level⟩

@[simp] lemma AltClass.dual_dual (u : AltClass) : u.dual.dual = u := by
  cases u; simp [AltClass.dual]

/-- Syntactic statements of the one-scalar alternation-trading macro calculus.
Each constructor carries an **intended reading (not formalized here)** under
`NTIME(n) ⊆ TISP(n^c, n^{o(1)})`:
* `speedup k τ`: intended reading (not formalized) — `TISP(n^t, n^{o(1)}) ⊆ Σ_k TIME(n^{τ t})`.
* `incl src dst g`: intended reading (not formalized) — `src(N) ⊆ dst(N^g)` on `N`-bit inputs.
* `contradiction`: intended reading (not formalized) — a time-hierarchy violation
  (`NTIME(n^d) ⊆ NTIME(n^{< d})` or `X(N) ⊆ X(N^{< 1})`).
-/
inductive AltStmt where
  | speedup (k : ℕ) (τ : ℝ)
  | incl (src dst : AltClass) (g : ℝ)
  | contradiction

/-- **Original 18-rule one-scalar alternation-trading macro calculus** parameterized by a real
exponent `c : ℝ`, inspired by [Williams2006] and [BussWilliams2015]. This is an abstract
one-scalar macro calculus, **not** the parametric annotated class-expression system of
[BussWilliams2015]; no embedding of Buss–Williams derivations and no semantic soundness in
`TISP`/`NTIME`/`SigmaTwoTIME` are proved here (future work). All constructor glosses below state
intended readings only (not formalized). -/
inductive AltTradingMacroDerives (c : ℝ) : AltStmt → Prop where
  /-- Intended reading (not formalized): Kannan base speedup
  `TISP(n^t, n^{o(1)}) ⊆ Σ₂TIME(n^{t/2})`. -/
  | kannan : AltTradingMacroDerives c (.speedup 2 (1 / 2))
  /-- Intended reading (not formalized): speedup monotonicity in alternation depth
  (`Σ_k ⊆ Σ_{k+1}`). -/
  | speedup_mono_level {k : ℕ} {τ : ℝ} :
      AltTradingMacroDerives c (.speedup k τ) → AltTradingMacroDerives c (.speedup (k + 1) τ)
  /-- Intended reading (not formalized): speedup monotonicity in the time exponent. -/
  | speedup_mono_exp {k : ℕ} {τ τ' : ℝ} :
      AltTradingMacroDerives c (.speedup k τ) → τ ≤ τ' → AltTradingMacroDerives c (.speedup k τ')
  /-- Intended reading (not formalized): pure block-split speedup into `Σ_{k+1}`
  (`τ_{k+1} ≤ τ_k / (1 + τ_k)` for `k ≥ 2`). -/
  | block_split_pure {k : ℕ} {τ : ℝ} :
      2 ≤ k → 0 < τ → AltTradingMacroDerives c (.speedup k τ) →
      AltTradingMacroDerives c (.speedup (k + 1) (τ / (1 + τ)))
  /-- Intended reading (not formalized): Fortnow–van Melkebeek golden-ratio inner-`DTIME`
  elimination (`τ₂ ≤ c τ₂ / (1 + c τ₂)`). -/
  | golden_ratio_step {τ : ℝ} :
      0 < τ → AltTradingMacroDerives c (.speedup 2 τ) →
      AltTradingMacroDerives c (.speedup 2 ((c * τ) / (1 + c * τ)))
  /-- Intended reading (not formalized): Williams slowdown-after-split — splitting into `n^θ`
  blocks (`θ = τ / (1 + τ)`) and applying `Π_k(N) ⊆ Σ_l(N^g)` yields
  `TISP(n^t) ⊆ Σ_l(n^{max 1 g · τ / (1 + τ) · t})`. -/
  | slowdown_after_split {k l : ℕ} {τ g : ℝ} :
      2 ≤ k → 2 ≤ l → 0 < τ →
      AltTradingMacroDerives c (.speedup k τ) →
      AltTradingMacroDerives c (.incl ⟨.pi, k⟩ ⟨.sigma, l⟩ g) →
      AltTradingMacroDerives c (.speedup l (max 1 g * (τ / (1 + τ))))
  /-- Intended reading (not formalized): reflexivity `X(N) ⊆ X(N^1)`. -/
  | incl_refl {u : AltClass} : 1 ≤ u.level → AltTradingMacroDerives c (.incl u u 1)
  /-- Intended reading (not formalized): level lifting `Σ_k, Π_k ⊆ Σ_{k+1}, Π_{k+1}` at exponent
  `1`. -/
  | incl_lift {p₁ p₂ : AltPolarity} {k : ℕ} :
      1 ≤ k → AltTradingMacroDerives c (.incl ⟨p₁, k⟩ ⟨p₂, k + 1⟩ 1)
  /-- Intended reading (not formalized): innermost quantifier elimination via
  `NTIME(N) ⊆ DTIME(N^c)`. -/
  | incl_elim_inner {p : AltPolarity} {k : ℕ} :
      1 ≤ k → AltTradingMacroDerives c (.incl ⟨p, k + 1⟩ ⟨p, k⟩ c)
  /-- Intended reading (not formalized): `TISP` transit into `Σ₁` / `Π₁`:
  `X(N) ⊆ Σ₁/Π₁(N^a)` implies `X(N) ⊆ TISP(N^{c a}) ⊆ Σ₁/Π₁(N^{c a})`. -/
  | incl_tisp_one {x : AltClass} {p₁ p₂ : AltPolarity} {a : ℝ} :
      1 ≤ x.level → AltTradingMacroDerives c (.incl x ⟨p₁, 1⟩ a) →
      AltTradingMacroDerives c (.incl x ⟨p₂, 1⟩ (c * a))
  /-- Intended reading (not formalized): `TISP` transit into `Σ_k` / `Π_k` (`k ≥ 2`):
  `X(N) ⊆ TISP(N^{c a}) ⊆ Σ_k/Π_k(N^{max 1 (c a τ)})`. -/
  | incl_tisp_higher {x : AltClass} {p₁ p₂ : AltPolarity} {k : ℕ} {a τ : ℝ} :
      1 ≤ x.level → 2 ≤ k →
      AltTradingMacroDerives c (.incl x ⟨p₁, 1⟩ a) →
      AltTradingMacroDerives c (.speedup k τ) →
      AltTradingMacroDerives c (.incl x ⟨p₂, k⟩ (max 1 (c * a * τ)))
  /-- Intended reading (not formalized): quantifier prefixing (merging same outer quantifier),
  lifting `Π_k → Σ_l` to `Σ_{k+1} → Σ_l`. -/
  | incl_prefix_same {k l : ℕ} {g : ℝ} :
      1 ≤ k → 1 ≤ l →
      AltTradingMacroDerives c (.incl ⟨.pi, k⟩ ⟨.sigma, l⟩ g) →
      AltTradingMacroDerives c (.incl ⟨.sigma, k + 1⟩ ⟨.sigma, l⟩ (max 1 g))
  /-- Intended reading (not formalized): quantifier prefixing (adding outer quantifier), lifting
  `Π_k → Π_l` to `Σ_{k+1} → Σ_{l+1}`. -/
  | incl_prefix_opp {k l : ℕ} {g : ℝ} :
      1 ≤ k → 1 ≤ l →
      AltTradingMacroDerives c (.incl ⟨.pi, k⟩ ⟨.pi, l⟩ g) →
      AltTradingMacroDerives c (.incl ⟨.sigma, k + 1⟩ ⟨.sigma, l + 1⟩ (max 1 g))
  /-- Intended reading (not formalized): complementation / duality (`X ⊆ Y` implies `coX ⊆ coY`).
  -/
  | incl_dual {u v : AltClass} {g : ℝ} :
      AltTradingMacroDerives c (.incl u v g) → AltTradingMacroDerives c (.incl u.dual v.dual g)
  /-- Intended reading (not formalized): transitivity of inclusions. -/
  | incl_trans {u w v : AltClass} {g₁ g₂ : ℝ} :
      AltTradingMacroDerives c (.incl u w g₁) → AltTradingMacroDerives c (.incl w v g₂) →
      AltTradingMacroDerives c (.incl u v (g₁ * g₂))
  /-- Intended reading (not formalized): monotonicity of inclusions in the exponent. -/
  | incl_mono {u v : AltClass} {g g' : ℝ} :
      AltTradingMacroDerives c (.incl u v g) → g ≤ g' → AltTradingMacroDerives c (.incl u v g')
  /-- Intended reading (not formalized): hierarchy contradiction via
  `NTIME(n^d) ⊆ TISP(n^{cd}) ⊆ Σ_k(n^{c τ d}) ⊆ NTIME(n^{c τ g d})`. -/
  | contradiction_of_speedup {k : ℕ} {τ g : ℝ} :
      1 ≤ k →
      AltTradingMacroDerives c (.speedup k τ) →
      AltTradingMacroDerives c (.incl ⟨.sigma, k⟩ ⟨.sigma, 1⟩ g) →
      c * τ * g < 1 →
      AltTradingMacroDerives c .contradiction
  /-- Intended reading (not formalized): direct self-collapse contradiction `X(N) ⊆ X(N^g)` with
  `g < 1`. -/
  | contradiction_of_self {u : AltClass} {g : ℝ} :
      1 ≤ u.level → AltTradingMacroDerives c (.incl u u g) → g < 1 →
      AltTradingMacroDerives c .contradiction

/-! ### Part 3: Semantic model and exact `2 cos(π / 7)` barrier for `AltTradingMacroDerives` -/

/-- Closed speedup lower bound `macroTau c k` for the semantic model of `AltTradingMacroDerives` on
`c ∈ [2 cos(π / 7), 2)`: `1` for `k ≤ 1`, and `β / (1 + (k - 2) β)` for `k ≥ 2` where
`β = (c - 1) / c`. -/
private noncomputable def macroTau (c : ℝ) (k : ℕ) : ℝ :=
  if k ≤ 1 then 1 else ((c - 1) / c) / (1 + ((k - 2 : ℕ) : ℝ) * ((c - 1) / c))

/-- Minimum alternation-step distance from `u` to `v` in the semantic model of
`AltTradingMacroDerives`. -/
private def macroSteps (u v : AltClass) : ℕ :=
  if u.level < v.level then 0
  else (u.level - v.level) + (if u.pol = v.pol then 0 else 1)

/-- Closed inclusion-exponent lower bound `macroCost c u v` for the semantic model of
`AltTradingMacroDerives` on `c ∈ [2 cos(π / 7), 2)`, where `μ = c * (c - 1)`. -/
private noncomputable def macroCost (c : ℝ) (u v : AltClass) : ℝ :=
  if u.level < v.level ∨ u = v then 1
  else if v.level ≤ 1 then c * (c * (c - 1)) ^ (macroSteps u v - 1)
  else (c * (c - 1)) ^ (macroSteps u v)

private lemma macro_bernoulli {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 + (n : ℝ) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hx hx)]

private lemma macroSteps_dual (u v : AltClass) : macroSteps u.dual v.dual = macroSteps u v := by
  rcases u with ⟨p₁, k₁⟩
  rcases v with ⟨p₂, k₂⟩
  cases p₁ <;> cases p₂ <;> simp [macroSteps, AltClass.dual, AltPolarity.dual]

private lemma macroCost_dual (c : ℝ) (u v : AltClass) :
    macroCost c u.dual v.dual = macroCost c u v := by
  unfold macroCost
  have heq : (u.dual = v.dual) ↔ (u = v) := by
    constructor
    · intro h; simpa using congrArg AltClass.dual h
    · intro h; rw [h]
  simp only [heq, macroSteps_dual]
  rfl

private lemma macroSteps_pos_of_not_lt_ne {u v : AltClass} (h : ¬ (u.level < v.level ∨ u = v)) :
    1 ≤ macroSteps u v := by
  push Not at h
  unfold macroSteps
  rw [ite_eq_right (not_lt.mpr h.1)]
  by_cases heq : u.level = v.level
  · have hpol : u.pol ≠ v.pol := by
      intro hp; apply h.2
      cases u; cases v; simp_all
    simp [hpol]
  · omega

private lemma macroSteps_triangle (u w v : AltClass) :
    macroSteps u v ≤ macroSteps u w + macroSteps w v := by
  rcases u with ⟨p₁, k₁⟩; rcases w with ⟨p₂, k₂⟩; rcases v with ⟨p₃, k₃⟩
  cases p₁ <;> cases p₂ <;> cases p₃ <;> simp only [macroSteps] <;> split_ifs <;> omega

private lemma macroTau_pos {c : ℝ} (hc1 : 1 < c) (k : ℕ) : 0 < macroTau c k := by
  unfold macroTau
  split_ifs
  · exact one_pos
  · have hβ : 0 < (c - 1) / c := div_pos (by linarith) (by linarith)
    have hden : 0 < 1 + ((k - 2 : ℕ) : ℝ) * ((c - 1) / c) := by positivity
    exact div_pos hβ hden

private lemma macroTau_anti {c : ℝ} (hc1 : 1 < c) {k : ℕ} : macroTau c (k + 1) ≤ macroTau c k := by
  have hβ_pos : 0 < (c - 1) / c := div_pos (by linarith) (by linarith)
  have hβ_lt1 : (c - 1) / c < 1 := by rw [div_lt_one (by linarith)]; linarith
  unfold macroTau
  split_ifs with h1 h2 h3
  · exact le_rfl
  · omega
  · simp only [show k + 1 - 2 = 0 by omega, Nat.cast_zero, zero_mul, add_zero, div_one]
    exact hβ_lt1.le
  · refine div_le_div_of_nonneg_left hβ_pos.le (by positivity) ?_
    have hk : k - 2 ≤ k + 1 - 2 := by omega
    have hkR : ((k - 2 : ℕ) : ℝ) ≤ ((k + 1 - 2 : ℕ) : ℝ) := by exact_mod_cast hk
    nlinarith

private lemma macroCost_ge_one {c : ℝ} (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (u v : AltClass) :
    1 ≤ macroCost c u v := by
  have hc1 : (3 : ℝ) / 2 < c := lt_of_lt_of_le three_halves_lt_two_cos_pi_div_seven hρ
  have hcub : 0 ≤ c ^ 3 - c ^ 2 - 2 * c + 1 :=
    (cubic_nonneg_iff_two_cos_pi_div_seven_le (by linarith)).mpr hρ
  have hμ_ge1 : 1 ≤ c * (c - 1) := by nlinarith
  unfold macroCost
  split_ifs with h1 h2
  · exact le_rfl
  · have hpow : 1 ≤ (c * (c - 1)) ^ (macroSteps u v - 1) := one_le_pow₀ hμ_ge1
    nlinarith
  · exact one_le_pow₀ hμ_ge1

/-- Semantic satisfaction of an `AltStmt` in the model `(macroTau c, macroCost c)`. -/
private def macroModelSatisfies (c : ℝ) : AltStmt → Prop
  | .speedup k τ => macroTau c k ≤ τ
  | .incl u v g => 1 ≤ u.level → 1 ≤ v.level → macroCost c u v ≤ g
  | .contradiction => False

/-- Derivability in `AltTradingMacroDerives` is antitone in the exponent `c > 0`: any derivation at
a larger exponent `c' ≥ c` yields a derivation of the same statement at `c` (and every derived
exponent in `.speedup` or `.incl` is strictly positive). -/
private lemma altTradingMacroDerives_anti {c c' : ℝ} (hc0 : 0 < c) (hcc' : c ≤ c') :
    ∀ {s : AltStmt}, AltTradingMacroDerives c' s →
      match s with
      | .speedup k τ => 0 < τ ∧ AltTradingMacroDerives c (.speedup k τ)
      | .incl u v g => 0 < g ∧ AltTradingMacroDerives c (.incl u v g)
      | .contradiction => AltTradingMacroDerives c .contradiction := by
  intro s hd
  have hc'0 : 0 < c' := lt_of_lt_of_le hc0 hcc'
  induction hd with
  | kannan => exact ⟨by norm_num, .kannan⟩
  | speedup_mono_level _ ih => exact ⟨ih.1, .speedup_mono_level ih.2⟩
  | speedup_mono_exp _ hle ih => exact ⟨lt_of_lt_of_le ih.1 hle, .speedup_mono_exp ih.2 hle⟩
  | block_split_pure hk hτ _ ih =>
    exact ⟨div_pos hτ (by linarith), .block_split_pure hk hτ ih.2⟩
  | @golden_ratio_step τ hτ _ ih =>
    have hpos : 0 < (c' * τ) / (1 + c' * τ) := div_pos (mul_pos hc'0 hτ) (by positivity)
    have hle : (c * τ) / (1 + c * τ) ≤ (c' * τ) / (1 + c' * τ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact ⟨hpos, .speedup_mono_exp (.golden_ratio_step hτ ih.2) hle⟩
  | @slowdown_after_split k l τ g hk hl hτ _ _ ihS ihI =>
    have hpos : 0 < max 1 g * (τ / (1 + τ)) :=
      mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 g)) (div_pos hτ (by linarith))
    exact ⟨hpos, .slowdown_after_split hk hl hτ ihS.2 ihI.2⟩
  | incl_refl hu => exact ⟨one_pos, .incl_refl hu⟩
  | incl_lift hk => exact ⟨one_pos, .incl_lift hk⟩
  | incl_elim_inner hk => exact ⟨hc'0, .incl_mono (.incl_elim_inner hk) hcc'⟩
  | @incl_tisp_one x p₁ p₂ a hx _ ih =>
    have hle : c * a ≤ c' * a := mul_le_mul_of_nonneg_right hcc' ih.1.le
    exact ⟨mul_pos hc'0 ih.1, .incl_mono (.incl_tisp_one hx ih.2) hle⟩
  | @incl_tisp_higher x p₁ p₂ k a τ hx hk _ _ ihI ihS =>
    have hpos : 0 < max 1 (c' * a * τ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hle : max 1 (c * a * τ) ≤ max 1 (c' * a * τ) := by
      have hmul : c * a * τ ≤ c' * a * τ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc' ihI.1.le) ihS.1.le
      exact max_le_max_left 1 hmul
    exact ⟨hpos, .incl_mono (.incl_tisp_higher hx hk ihI.2 ihS.2) hle⟩
  | incl_prefix_same hk hl _ ih =>
    exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _), .incl_prefix_same hk hl ih.2⟩
  | incl_prefix_opp hk hl _ ih =>
    exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left 1 _), .incl_prefix_opp hk hl ih.2⟩
  | incl_dual _ ih => exact ⟨ih.1, .incl_dual ih.2⟩
  | incl_trans _ _ ih1 ih2 => exact ⟨mul_pos ih1.1 ih2.1, .incl_trans ih1.2 ih2.2⟩
  | incl_mono _ hle ih => exact ⟨lt_of_lt_of_le ih.1 hle, .incl_mono ih.2 hle⟩
  | @contradiction_of_speedup k τ g hk _ _ hlt ihS ihI =>
    have hle : c * τ * g ≤ c' * τ * g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc' ihS.1.le) ihI.1.le
    exact .contradiction_of_speedup hk ihS.2 ihI.2 (lt_of_le_of_lt hle hlt)
  | contradiction_of_self hu _ hlt ih => exact .contradiction_of_self hu ih.2 hlt

private theorem macroTau_step_eq {c : ℝ} (hc1 : 1 < c) (k : ℕ) (hk : 2 ≤ k) :
    macroTau c (k + 1) = macroTau c k / (1 + macroTau c k) := by
  have hc0 : 0 < c := by linarith
  set β : ℝ := (c - 1) / c
  have hβ_pos : 0 < β := div_pos (by linarith) hc0
  have hk1 : ¬ k ≤ 1 := by omega
  have hk2 : ¬ k + 1 ≤ 1 := by omega
  unfold macroTau
  rw [ite_eq_right hk1, ite_eq_right hk2]
  change β / (1 + ((k + 1 - 2 : ℕ) : ℝ) * β) =
    (β / (1 + ((k - 2 : ℕ) : ℝ) * β)) / (1 + β / (1 + ((k - 2 : ℕ) : ℝ) * β))
  have hsub : ((k + 1 - 2 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + 1 := by
    have : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [this]
    push_cast
    rfl
  rw [hsub]
  have hden1 : (0 : ℝ) < 1 + ((k - 2 : ℕ) : ℝ) * β := by positivity
  have hden2 : (0 : ℝ) < 1 + (((k - 2 : ℕ) : ℝ) + 1) * β := by positivity
  field_simp [hden1.ne', hden2.ne']
  ring

private theorem altTradingMacroDerives_incl_level_pos {c : ℝ} :
    ∀ {s : AltStmt}, AltTradingMacroDerives c s →
      match s with
      | .incl a b _ => 1 ≤ a.level ∧ 1 ≤ b.level
      | _ => True := by
  intro s hs
  induction hs with
  | incl_refl h => exact ⟨h, h⟩
  | incl_lift h =>
    dsimp only
    exact ⟨h, by omega⟩
  | incl_elim_inner h =>
    dsimp only
    exact ⟨by omega, h⟩
  | incl_tisp_one h _ _ =>
    dsimp only
    exact ⟨h, le_rfl⟩
  | incl_tisp_higher h hk _ _ _ _ =>
    dsimp only
    exact ⟨h, by omega⟩
  | incl_prefix_same hk hl _ _ =>
    dsimp only
    exact ⟨by omega, hl⟩
  | incl_prefix_opp hk hl _ _ =>
    dsimp only
    exact ⟨by omega, by omega⟩
  | incl_dual _ ihd => exact ihd
  | incl_trans _ _ ih1' ih2' => exact ⟨ih1'.1, ih2'.2⟩
  | incl_mono _ _ ih' => exact ih'
  | _ => trivial

private theorem macro_param_bounds {c : ℝ} (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) :
    let β : ℝ := (c - 1) / c
    let μ : ℝ := c * (c - 1)
    1 < c ∧ 0 < β ∧ β < 1 ∧ 1 + β ≤ μ ∧ 1 ≤ μ ∧ μ ≤ c ∧ μ = c ^ 2 * β := by
  have hc32 : (3 : ℝ) / 2 < c := lt_of_lt_of_le three_halves_lt_two_cos_pi_div_seven hρ
  have hc1 : 1 < c := by linarith
  have hc0 : 0 < c := by linarith
  have hcub : 0 ≤ c ^ 3 - c ^ 2 - 2 * c + 1 :=
    (cubic_nonneg_iff_two_cos_pi_div_seven_le (by linarith)).mpr hρ
  have hβ_pos : 0 < (c - 1) / c := div_pos (by linarith) hc0
  have hβ_lt1 : (c - 1) / c < 1 := by
    rw [div_lt_one hc0]
    linarith
  have hμ_ge : 1 + (c - 1) / c ≤ c * (c - 1) := by
    have h1 : 1 + (c - 1) / c = (2 * c - 1) / c := by
      field_simp [hc0.ne']
      ring
    rw [h1, div_le_iff₀ hc0]
    linarith
  exact ⟨hc1, hβ_pos, hβ_lt1, hμ_ge, by linarith, by nlinarith, by field_simp [hc0.ne']⟩

private theorem macroModel_slowdown_after_split {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2)
    {k l : ℕ} {τ g : ℝ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hτ : 0 < τ)
    (ihS : macroTau c k ≤ τ)
    (ihI : 1 ≤ k → 1 ≤ l → macroCost c ⟨.pi, k⟩ ⟨.sigma, l⟩ ≤ g) :
    macroTau c l ≤ max 1 g * (τ / (1 + τ)) := by
  obtain ⟨hc1, hβ_pos, -, hμ_ge, -, -, -⟩ := macro_param_bounds hρ hc2
  set β : ℝ := (c - 1) / c
  set μ : ℝ := c * (c - 1)
  have hmono : macroTau c (k + 1) ≤ τ / (1 + τ) := by
    rw [macroTau_step_eq hc1 k hk]
    have h0 := macroTau_pos hc1 k
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  by_cases hkl : k < l
  · have hle : macroTau c l ≤ macroTau c (k + 1) := by
      have hstep : ∀ d : ℕ, macroTau c (k + 1 + d) ≤ macroTau c (k + 1) := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd => exact (macroTau_anti hc1).trans ihd
      simpa only [Nat.add_sub_of_le (show k + 1 ≤ l by omega)] using hstep (l - (k + 1))
    have h1 : 1 ≤ max 1 g := le_max_left 1 g
    have hpos : 0 ≤ τ / (1 + τ) := div_nonneg hτ.le (by linarith)
    calc macroTau c l ≤ macroTau c (k + 1) := hle
      _ ≤ τ / (1 + τ) := hmono
      _ = 1 * (τ / (1 + τ)) := (one_mul _).symm
      _ ≤ max 1 g * (τ / (1 + τ)) := mul_le_mul_of_nonneg_right h1 hpos
  · push Not at hkl
    have hg_lb : μ ^ (k - l + 1) ≤ g := by
      have hc_lb := ihI (by omega) (by omega)
      unfold macroCost at hc_lb
      have hnot1 : ¬ (k < l ∨ (⟨.pi, k⟩ : AltClass) = ⟨.sigma, l⟩) := by
        push Not
        exact ⟨hkl, fun h => by cases h⟩
      rw [ite_eq_right hnot1, ite_eq_right (by omega : ¬ l ≤ 1)] at hc_lb
      have hst : macroSteps ⟨.pi, k⟩ ⟨.sigma, l⟩ = k - l + 1 := by
        unfold macroSteps
        rw [ite_eq_right (not_lt.mpr hkl)]
        simp
      rwa [hst] at hc_lb
    have hbern : 1 + ((k - l + 1 : ℕ) : ℝ) * β ≤ μ ^ (k - l + 1) :=
      (macro_bernoulli hβ_pos.le (k - l + 1)).trans (pow_le_pow_left₀ (by linarith) hμ_ge _)
    have hratio : macroTau c l ≤ (1 + ((k - l + 1 : ℕ) : ℝ) * β) * macroTau c (k + 1) := by
      unfold macroTau
      rw [ite_eq_right (by omega : ¬ l ≤ 1), ite_eq_right (by omega : ¬ k + 1 ≤ 1)]
      have hsum : ((k + 1 - 2 : ℕ) : ℝ) = ((l - 2 : ℕ) : ℝ) + ((k - l + 1 : ℕ) : ℝ) := by
        have : k + 1 - 2 = (l - 2) + (k - l + 1) := by omega
        rw [this]
        push_cast
        rfl
      change β / (1 + ((l - 2 : ℕ) : ℝ) * β) ≤
        (1 + ((k - l + 1 : ℕ) : ℝ) * β) * (β / (1 + ((k + 1 - 2 : ℕ) : ℝ) * β))
      rw [hsum, ← mul_div_assoc (1 + ((k - l + 1 : ℕ) : ℝ) * β),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ ((l - 2 : ℕ) : ℝ) * ((k - l + 1 : ℕ) : ℝ) * β ^ 2 := by positivity
      nlinarith [hβ_pos]
    have hpos : 0 ≤ macroTau c (k + 1) := (macroTau_pos hc1 (k + 1)).le
    calc macroTau c l ≤ (1 + ((k - l + 1 : ℕ) : ℝ) * β) * macroTau c (k + 1) := hratio
      _ ≤ μ ^ (k - l + 1) * macroTau c (k + 1) := mul_le_mul_of_nonneg_right hbern hpos
      _ ≤ max 1 g * (τ / (1 + τ)) :=
          mul_le_mul (hg_lb.trans (le_max_right 1 g)) hmono hpos
            (le_trans zero_le_one (le_max_left 1 g))

private theorem macroModel_incl_tisp_one {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2)
    {x : AltClass} {p₁ p₂ : AltPolarity} {a : ℝ} (hx : 1 ≤ x.level)
    (ha : macroCost c x ⟨p₁, 1⟩ ≤ a) :
    macroCost c x ⟨p₂, 1⟩ ≤ c * a := by
  obtain ⟨hc1, -, -, -, hμ_ge1, hμ_le_c, -⟩ := macro_param_bounds hρ hc2
  have hc0 : 0 < c := by linarith
  set μ : ℝ := c * (c - 1)
  unfold macroCost at ha ⊢
  by_cases hxp2 : x.level < 1 ∨ x = ⟨p₂, 1⟩
  · rw [ite_eq_left hxp2]
    have h1 : 1 ≤ a := by
      have hge := macroCost_ge_one hρ x ⟨p₁, 1⟩
      unfold macroCost at hge
      exact hge.trans ha
    nlinarith
  · rw [ite_eq_right hxp2, ite_eq_left le_rfl]
    by_cases hxp1 : x.level < 1 ∨ x = ⟨p₁, 1⟩
    · rcases hxp1 with hlt | rfl
      · omega
      · rw [ite_eq_left (Or.inr rfl)] at ha
        have hst : macroSteps ⟨p₁, 1⟩ ⟨p₂, 1⟩ = 1 := by
          have hne : p₁ ≠ p₂ := fun h => hxp2 (Or.inr (by rw [h]))
          simp [macroSteps, hne]
        rw [hst]
        simp only [Nat.sub_self, pow_zero, mul_one]
        nlinarith
    · rw [ite_eq_right hxp1, ite_eq_left le_rfl] at ha
      have hstep_diff : macroSteps x ⟨p₂, 1⟩ - 1 ≤ (macroSteps x ⟨p₁, 1⟩ - 1) + 1 := by
        unfold macroSteps
        simp only [show ¬ x.level < 1 by omega, ↓reduceIte]
        split_ifs <;> omega
      have hpow : μ ^ (macroSteps x ⟨p₂, 1⟩ - 1) ≤ μ ^ ((macroSteps x ⟨p₁, 1⟩ - 1) + 1) :=
        pow_le_pow_right₀ hμ_ge1 hstep_diff
      have hstep_le :
          c * μ ^ (macroSteps x ⟨p₂, 1⟩ - 1) ≤ c * (c * μ ^ (macroSteps x ⟨p₁, 1⟩ - 1)) := by
        calc c * μ ^ (macroSteps x ⟨p₂, 1⟩ - 1)
            ≤ c * μ ^ ((macroSteps x ⟨p₁, 1⟩ - 1) + 1) := mul_le_mul_of_nonneg_left hpow hc0.le
          _ = c * (μ * μ ^ (macroSteps x ⟨p₁, 1⟩ - 1)) := by rw [pow_succ']
          _ ≤ c * (c * μ ^ (macroSteps x ⟨p₁, 1⟩ - 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_le_c (by positivity)) hc0.le
      exact hstep_le.trans (mul_le_mul_of_nonneg_left ha hc0.le)

private theorem macroModel_incl_tisp_higher {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2)
    {x : AltClass} {p₁ p₂ : AltPolarity} {k : ℕ} {a τ : ℝ}
    (hx : 1 ≤ x.level) (hk : 2 ≤ k)
    (ha : macroCost c x ⟨p₁, 1⟩ ≤ a) (hτ_lb : macroTau c k ≤ τ) :
    macroCost c x ⟨p₂, k⟩ ≤ max 1 (c * a * τ) := by
  obtain ⟨hc1, hβ_pos, -, hμ_ge, hμ_ge1, -, hμ_eq_c2β⟩ := macro_param_bounds hρ hc2
  have hc0 : 0 < c := by linarith
  set β : ℝ := (c - 1) / c
  set μ : ℝ := c * (c - 1)
  by_cases hxk : x.level < k ∨ x = ⟨p₂, k⟩
  · unfold macroCost
    rw [ite_eq_left hxk]
    exact le_max_left 1 _
  · push Not at hxk
    have hge_k : k ≤ x.level := hxk.1
    have ha_lb : c * μ ^ (x.level - 2) ≤ a := by
      unfold macroCost at ha
      have hnot : ¬ (x.level < 1 ∨ x = ⟨p₁, 1⟩) := by
        push Not
        refine ⟨by omega, fun h => ?_⟩
        have := congrArg AltClass.level h
        dsimp only at this
        omega
      rw [ite_eq_right hnot, ite_eq_left le_rfl] at ha
      have hst : x.level - 2 ≤ macroSteps x ⟨p₁, 1⟩ - 1 := by
        unfold macroSteps
        dsimp only
        rw [ite_eq_right (by omega : ¬ x.level < 1)]
        split_ifs <;> omega
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ_ge1 hst) hc0.le).trans ha
    have hcost_le : macroCost c x ⟨p₂, k⟩ ≤ μ ^ (x.level - k + 1) := by
      unfold macroCost
      rw [ite_eq_right (by push Not; exact hxk), ite_eq_right (by omega : ¬ k ≤ 1)]
      have hst : macroSteps x ⟨p₂, k⟩ ≤ x.level - k + 1 := by
        unfold macroSteps
        dsimp only
        rw [ite_eq_right (by omega : ¬ x.level < k)]
        split_ifs <;> omega
      exact pow_le_pow_right₀ hμ_ge1 hst
    have hbern : 1 + ((k - 2 : ℕ) : ℝ) * β ≤ μ ^ (k - 2) :=
      (macro_bernoulli hβ_pos.le (k - 2)).trans (pow_le_pow_left₀ (by linarith) hμ_ge _)
    have hpow_split : μ ^ (x.level - 1) = μ ^ (x.level - k + 1) * μ ^ (k - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have htau_eq : macroTau c k = β / (1 + ((k - 2 : ℕ) : ℝ) * β) := by
      unfold macroTau
      rw [ite_eq_right (by omega)]
    have hmul_lb : μ ^ (x.level - k + 1) ≤ c * (c * μ ^ (x.level - 2)) * macroTau c k := by
      rw [htau_eq]
      have hden : (0 : ℝ) < 1 + ((k - 2 : ℕ) : ℝ) * β := by positivity
      rw [show c * (c * μ ^ (x.level - 2)) * (β / (1 + ((k - 2 : ℕ) : ℝ) * β)) =
          (c ^ 2 * β * μ ^ (x.level - 2)) / (1 + ((k - 2 : ℕ) : ℝ) * β) by ring,
        ← hμ_eq_c2β, ← pow_succ', show x.level - 2 + 1 = x.level - 1 by omega,
        hpow_split, le_div_iff₀ hden]
      exact mul_le_mul_of_nonneg_left hbern (by positivity)
    have ha_pos : 0 ≤ a := le_trans (by positivity) ha_lb
    calc macroCost c x ⟨p₂, k⟩ ≤ μ ^ (x.level - k + 1) := hcost_le
      _ ≤ c * (c * μ ^ (x.level - 2)) * macroTau c k := hmul_lb
      _ ≤ c * a * τ :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha_lb hc0.le) hτ_lb
            (macroTau_pos hc1 k).le (mul_nonneg hc0.le ha_pos)
      _ ≤ max 1 (c * a * τ) := le_max_right 1 _

private theorem macroModel_incl_prefix_same {c : ℝ} {k l : ℕ} {g : ℝ}
    (hg : macroCost c ⟨.pi, k⟩ ⟨.sigma, l⟩ ≤ g) :
    macroCost c ⟨.sigma, k + 1⟩ ⟨.sigma, l⟩ ≤ max 1 g := by
  by_cases hkl : k + 1 < l ∨ (⟨.sigma, k + 1⟩ : AltClass) = ⟨.sigma, l⟩
  · unfold macroCost
    rw [ite_eq_left hkl]
    exact le_max_left 1 g
  · push Not at hkl
    have hge : l ≤ k := by
      rcases eq_or_lt_of_le (show l ≤ k + 1 from hkl.1) with rfl | hlt
      · exact absurd rfl hkl.2
      · omega
    have hst_eq : macroSteps ⟨.sigma, k + 1⟩ ⟨.sigma, l⟩ = macroSteps ⟨.pi, k⟩ ⟨.sigma, l⟩ := by
      unfold macroSteps
      dsimp only
      rw [ite_eq_right (by omega : ¬ k + 1 < l), ite_eq_right (by omega : ¬ k < l)]
      simp only [↓reduceIte, reduceCtorEq]
      omega
    have hcost_eq :
        macroCost c ⟨.sigma, k + 1⟩ ⟨.sigma, l⟩ = macroCost c ⟨.pi, k⟩ ⟨.sigma, l⟩ := by
      unfold macroCost
      have hnot1 : ¬ (k + 1 < l ∨ (⟨.sigma, k + 1⟩ : AltClass) = ⟨.sigma, l⟩) := by
        push Not
        exact hkl
      have hnot2 : ¬ (k < l ∨ (⟨.pi, k⟩ : AltClass) = ⟨.sigma, l⟩) := by
        push Not
        exact ⟨hge, fun h => by cases h⟩
      rw [ite_eq_right hnot1, ite_eq_right hnot2, hst_eq]
    rw [hcost_eq]
    exact hg.trans (le_max_right 1 g)

private theorem macroModel_incl_prefix_opp {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) {k l : ℕ} {g : ℝ} (hl : 1 ≤ l)
    (hg : macroCost c ⟨.pi, k⟩ ⟨.pi, l⟩ ≤ g) :
    macroCost c ⟨.sigma, k + 1⟩ ⟨.sigma, l + 1⟩ ≤ max 1 g := by
  obtain ⟨hc1, -, -, -, hμ_ge1, hμ_le_c, -⟩ := macro_param_bounds hρ hc2
  set μ : ℝ := c * (c - 1)
  by_cases hkl : k + 1 < l + 1 ∨ (⟨.sigma, k + 1⟩ : AltClass) = ⟨.sigma, l + 1⟩
  · unfold macroCost
    rw [ite_eq_left hkl]
    exact le_max_left 1 g
  · push Not at hkl
    have hge : l < k := by
      rcases eq_or_lt_of_le (show l + 1 ≤ k + 1 from hkl.1) with heq | hlt
      · exfalso
        apply hkl.2
        simp [show k = l by omega]
      · omega
    have hst_eq : macroSteps ⟨.sigma, k + 1⟩ ⟨.sigma, l + 1⟩ = macroSteps ⟨.pi, k⟩ ⟨.pi, l⟩ := by
      unfold macroSteps
      dsimp only
      rw [ite_eq_right (by omega : ¬ k + 1 < l + 1), ite_eq_right (by omega : ¬ k < l)]
      simp only [↓reduceIte]
      omega
    have hcost_le :
        macroCost c ⟨.sigma, k + 1⟩ ⟨.sigma, l + 1⟩ ≤ macroCost c ⟨.pi, k⟩ ⟨.pi, l⟩ := by
      unfold macroCost
      have hnot1 : ¬ (k + 1 < l + 1 ∨ (⟨.sigma, k + 1⟩ : AltClass) = ⟨.sigma, l + 1⟩) := by
        push Not
        exact hkl
      have hnot2 : ¬ (k < l ∨ (⟨.pi, k⟩ : AltClass) = ⟨.pi, l⟩) := by
        push Not
        refine ⟨hge.le, fun h => ?_⟩
        have := congrArg AltClass.level h
        dsimp only at this
        omega
      rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right (by omega : ¬ l + 1 ≤ 1), hst_eq]
      split_ifs with hl1
      · have hpos : 1 ≤ macroSteps ⟨.pi, k⟩ ⟨.pi, l⟩ := macroSteps_pos_of_not_lt_ne hnot2
        calc μ ^ macroSteps ⟨.pi, k⟩ ⟨.pi, l⟩
            = μ * μ ^ (macroSteps ⟨.pi, k⟩ ⟨.pi, l⟩ - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
          _ ≤ c * μ ^ (macroSteps ⟨.pi, k⟩ ⟨.pi, l⟩ - 1) :=
              mul_le_mul_of_nonneg_right hμ_le_c (by positivity)
      · exact le_rfl
    exact (hcost_le.trans hg).trans (le_max_right 1 g)

private theorem macroCost_le_of_left_trivial {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) {u w v : AltClass}
    (huv : ¬ (u.level < v.level ∨ u = v)) (huw : u.level < w.level ∨ u = w) :
    macroCost c u v ≤ macroCost c w v := by
  obtain ⟨hc1, -, -, -, hμ_ge1, -, -⟩ := macro_param_bounds hρ hc2
  have hc0 : 0 < c := by linarith
  rcases huw with hlt | rfl
  · unfold macroCost
    rw [ite_eq_right huv]
    have hnotwv : ¬ (w.level < v.level ∨ w = v) := by
      push Not at huv ⊢
      refine ⟨by omega, fun h => ?_⟩
      have := congrArg AltClass.level h
      omega
    rw [ite_eq_right hnotwv]
    have hst : macroSteps u v ≤ macroSteps w v := by
      have h1 : ¬ u.level < v.level := fun h => huv (Or.inl h)
      have h2 : ¬ w.level < v.level := fun h => hnotwv (Or.inl h)
      unfold macroSteps
      rw [ite_eq_right h1, ite_eq_right h2]
      split_ifs <;> omega
    split_ifs with hv1
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hμ_ge1 (Nat.sub_le_sub_right hst 1)) hc0.le
    · exact pow_le_pow_right₀ hμ_ge1 hst
  · exact le_rfl

private theorem macroCost_le_of_right_trivial {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) {u w v : AltClass}
    (hw : 1 ≤ w.level) (huv : ¬ (u.level < v.level ∨ u = v))
    (huw : ¬ (u.level < w.level ∨ u = w)) (hwv : w.level < v.level ∨ w = v) :
    macroCost c u v ≤ macroCost c u w := by
  obtain ⟨hc1, -, -, -, hμ_ge1, hμ_le_c, -⟩ := macro_param_bounds hρ hc2
  set μ : ℝ := c * (c - 1)
  rcases hwv with hlt | rfl
  · unfold macroCost
    rw [ite_eq_right huv, ite_eq_right huw]
    have hst : macroSteps u v ≤ macroSteps u w := by
      have h1 : ¬ u.level < v.level := fun h => huv (Or.inl h)
      have h2 : ¬ u.level < w.level := fun h => huw (Or.inl h)
      unfold macroSteps
      rw [ite_eq_right h1, ite_eq_right h2]
      split_ifs <;> omega
    rw [ite_eq_right (by omega : ¬ v.level ≤ 1)]
    split_ifs with hw1
    · have hpos := macroSteps_pos_of_not_lt_ne huw
      calc μ ^ macroSteps u v ≤ μ ^ macroSteps u w := pow_le_pow_right₀ hμ_ge1 hst
        _ = μ * μ ^ (macroSteps u w - 1) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
        _ ≤ c * μ ^ (macroSteps u w - 1) := mul_le_mul_of_nonneg_right hμ_le_c (by positivity)
    · exact pow_le_pow_right₀ hμ_ge1 hst
  · exact le_rfl

private theorem macroCost_triangle {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) {u w v : AltClass}
    (hw : 1 ≤ w.level) :
    macroCost c u v ≤ macroCost c u w * macroCost c w v := by
  obtain ⟨hc1, -, -, -, hμ_ge1, hμ_le_c, -⟩ := macro_param_bounds hρ hc2
  have hc0 : 0 < c := by linarith
  set μ : ℝ := c * (c - 1)
  have h1 := macroCost_ge_one hρ u w
  have h2 := macroCost_ge_one hρ w v
  by_cases huv : u.level < v.level ∨ u = v
  · rw [show macroCost c u v = 1 by unfold macroCost; exact ite_eq_left huv]
    nlinarith
  · by_cases huw : u.level < w.level ∨ u = w
    · have hle := macroCost_le_of_left_trivial hρ hc2 huv huw
      nlinarith
    · by_cases hwv : w.level < v.level ∨ w = v
      · have hle := macroCost_le_of_right_trivial hρ hc2 hw huv huw hwv
        nlinarith
      · unfold macroCost
        rw [ite_eq_right huv, ite_eq_right huw, ite_eq_right hwv]
        have htri_s := macroSteps_triangle u w v
        have hp_uv := macroSteps_pos_of_not_lt_ne huv
        have hp_uw := macroSteps_pos_of_not_lt_ne huw
        have hp_wv := macroSteps_pos_of_not_lt_ne hwv
        split_ifs with hv1 hw1
        · have hst :
              macroSteps u v - 1 ≤ (macroSteps u w - 1) + (macroSteps w v - 1) + 1 := by omega
          calc c * μ ^ (macroSteps u v - 1)
              ≤ c * μ ^ ((macroSteps u w - 1) + (macroSteps w v - 1) + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ_ge1 hst) hc0.le
            _ = c * (μ * (μ ^ (macroSteps u w - 1) * μ ^ (macroSteps w v - 1))) := by
                rw [pow_succ, pow_add]
                ring
            _ ≤ c * (c * (μ ^ (macroSteps u w - 1) * μ ^ (macroSteps w v - 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_le_c (by positivity))
                  hc0.le
            _ = (c * μ ^ (macroSteps u w - 1)) * (c * μ ^ (macroSteps w v - 1)) := by ring
        · have hst : macroSteps u v - 1 ≤ macroSteps u w + (macroSteps w v - 1) := by omega
          calc c * μ ^ (macroSteps u v - 1)
              ≤ c * μ ^ (macroSteps u w + (macroSteps w v - 1)) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hμ_ge1 hst) hc0.le
            _ = μ ^ macroSteps u w * (c * μ ^ (macroSteps w v - 1)) := by
                rw [pow_add]
                ring
        · push Not at hwv
          omega
        · calc μ ^ macroSteps u v ≤ μ ^ (macroSteps u w + macroSteps w v) :=
                pow_le_pow_right₀ hμ_ge1 htri_s
            _ = μ ^ macroSteps u w * μ ^ macroSteps w v := pow_add _ _ _

private theorem macroModel_one_le_speedup_cost {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ c * macroTau c k * macroCost c ⟨.sigma, k⟩ ⟨.sigma, 1⟩ := by
  obtain ⟨hc1, hβ_pos, -, hμ_ge, hμ_ge1, -, hμ_eq_c2β⟩ := macro_param_bounds hρ hc2
  set β : ℝ := (c - 1) / c
  set μ : ℝ := c * (c - 1)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [macroTau, le_rfl, ↓reduceIte, mul_one, macroCost, or_true]
    exact hc1.le
  · have hτ_eq : macroTau c k = β / (1 + ((k - 2 : ℕ) : ℝ) * β) := by
      unfold macroTau
      rw [ite_eq_right (by omega)]
    have hg_eq : macroCost c ⟨.sigma, k⟩ ⟨.sigma, 1⟩ = c * μ ^ (k - 2) := by
      unfold macroCost macroSteps
      have hnot : ¬ (k < 1 ∨ (⟨.sigma, k⟩ : AltClass) = ⟨.sigma, 1⟩) := by
        push Not
        refine ⟨by omega, fun h => ?_⟩
        have := congrArg AltClass.level h
        dsimp only at this
        omega
      rw [ite_eq_right hnot, ite_eq_left le_rfl, ite_eq_right (by omega : ¬ k < 1)]
      simp only [↓reduceIte, add_zero, show k - 1 - 1 = k - 2 by omega]
      rfl
    rw [hτ_eq, hg_eq]
    have hden : (0 : ℝ) < 1 + ((k - 2 : ℕ) : ℝ) * β := by positivity
    rw [show c * (β / (1 + ((k - 2 : ℕ) : ℝ) * β)) * (c * μ ^ (k - 2)) =
        (c ^ 2 * β * μ ^ (k - 2)) / (1 + ((k - 2 : ℕ) : ℝ) * β) by ring,
      ← hμ_eq_c2β, ← pow_succ', le_div_iff₀ hden, one_mul]
    have hbern : 1 + ((k - 2 : ℕ) : ℝ) * β ≤ μ ^ (k - 2) :=
      (macro_bernoulli hβ_pos.le (k - 2)).trans (pow_le_pow_left₀ (by linarith) hμ_ge _)
    calc 1 + ((k - 2 : ℕ) : ℝ) * β ≤ μ ^ (k - 2) := hbern
      _ ≤ μ * μ ^ (k - 2) := le_mul_of_one_le_left (by positivity) hμ_ge1
      _ = μ ^ (k - 2 + 1) := (pow_succ' _ _).symm

/-- Soundness of `(macroTau c, macroCost c)` on `c ∈ [2 * Real.cos (Real.pi / 7), 2)`. -/
private theorem not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le_of_lt_two {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) (hc2 : c < 2) :
    ¬ AltTradingMacroDerives c .contradiction := by
  obtain ⟨hc1, hβ_pos, -, -, -, hμ_le_c, -⟩ := macro_param_bounds hρ hc2
  have hc0 : 0 < c := by linarith
  suffices hsound : ∀ {s : AltStmt}, AltTradingMacroDerives c s → macroModelSatisfies c s from
    fun h => hsound h
  intro s hder
  induction hder with
  | kannan =>
    unfold macroModelSatisfies macroTau
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
      div_one]
    rw [div_le_div_iff₀ hc0 two_pos]
    linarith
  | speedup_mono_level _ ih => exact (macroTau_anti hc1).trans ih
  | speedup_mono_exp _ hle ih => exact ih.trans hle
  | @block_split_pure k τ hk hτ _ ih =>
    dsimp only [macroModelSatisfies] at ih ⊢
    rw [macroTau_step_eq hc1 k hk]
    have h0 : 0 < macroTau c k := macroTau_pos hc1 k
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  | golden_ratio_step hτ _ ih =>
    dsimp only [macroModelSatisfies] at ih ⊢
    set β : ℝ := (c - 1) / c
    have hτ2 : macroTau c 2 = β := by simp [macroTau, β]
    rw [hτ2] at ih ⊢
    have hfixed : (c * β) / (1 + c * β) = β := by
      dsimp only [β]
      field_simp [hc0.ne']
      ring
    rw [← hfixed, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  | slowdown_after_split hk hl hτ _ _ ihS ihI =>
    exact macroModel_slowdown_after_split hρ hc2 hk hl hτ ihS ihI
  | incl_refl _ =>
    intro _ _
    simp [macroCost]
  | incl_lift _ =>
    intro _ _
    simp [macroCost]
  | @incl_elim_inner p k hk =>
    intro _ _
    unfold macroCost macroSteps
    have hnot : ¬ (k + 1 < k ∨ (⟨p, k + 1⟩ : AltClass) = ⟨p, k⟩) := by
      push Not
      exact ⟨by omega, fun h => by cases h⟩
    rw [ite_eq_right hnot, ite_eq_right (by omega : ¬ k + 1 < k)]
    simp only [↓reduceIte, show k + 1 - k + 0 = 1 by omega]
    split_ifs with h1
    · simp
    · simpa only [pow_one] using hμ_le_c
  | incl_tisp_one hx _ ih =>
    intro _ _
    exact macroModel_incl_tisp_one hρ hc2 hx (ih hx le_rfl)
  | incl_tisp_higher hx hk _ _ ihA ihT =>
    intro _ _
    exact macroModel_incl_tisp_higher hρ hc2 hx hk (ihA hx le_rfl) ihT
  | incl_prefix_same hk hl _ ih =>
    intro _ _
    exact macroModel_incl_prefix_same (ih hk hl)
  | incl_prefix_opp hk hl _ ih =>
    intro _ _
    exact macroModel_incl_prefix_opp hρ hc2 hl (ih hk hl)
  | incl_dual _ ih =>
    intro hu hv
    rw [macroCost_dual]
    exact ih hu hv
  | @incl_trans u w v g₁ g₂ h1 _ ih1 ih2 =>
    intro hu hv
    have hw : 1 ≤ w.level := (altTradingMacroDerives_incl_level_pos h1).2
    have hg1 := ih1 hu hw
    have hg2 := ih2 hw hv
    exact (macroCost_triangle hρ hc2 hw).trans
      (mul_le_mul hg1 hg2 (le_trans zero_le_one (macroCost_ge_one hρ w v))
        (le_trans zero_le_one ((macroCost_ge_one hρ u w).trans hg1)))
  | incl_mono _ hle ih =>
    intro hu hv
    exact (ih hu hv).trans hle
  | @contradiction_of_speedup k τ g hk _ _ hlt ihS ihI =>
    dsimp only [macroModelSatisfies] at ihS ihI ⊢
    have hprod_ge1 := macroModel_one_le_speedup_cost hρ hc2 hk
    have hmul_le : c * macroTau c k * macroCost c ⟨.sigma, k⟩ ⟨.sigma, 1⟩ ≤ c * τ * g :=
      mul_le_mul (mul_le_mul_of_nonneg_left ihS hc0.le) (ihI hk le_rfl)
        (le_trans zero_le_one (macroCost_ge_one hρ _ _))
        (mul_nonneg hc0.le ((macroTau_pos hc1 k).le.trans ihS))
    linarith
  | @contradiction_of_self _ g hu _ hlt ih =>
    have h1 : 1 ≤ g := by simpa [macroCost] using ih hu hu
    linarith

/-- **Macro-calculus `2 cos(π / 7)` barrier (original 18-rule one-scalar calculus, not the full
[BussWilliams2015] annotated class-expression theorem):** for every
`c ≥ 2 * Real.cos (Real.pi / 7)`, no finite derivation in `AltTradingMacroDerives c` derives
`.contradiction`. Inspired by [BussWilliams2015], but neither an embedding of [BussWilliams2015]
annotated class-expression derivations nor semantic soundness in `TISP`/`NTIME`/`SigmaTwoTIME` is
proved here (future work). -/
theorem not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le {c : ℝ}
    (hρ : 2 * Real.cos (Real.pi / 7) ≤ c) :
    ¬ AltTradingMacroDerives c .contradiction := by
  intro hcontra
  have hρ0 : 0 < 2 * Real.cos (Real.pi / 7) := by linarith [three_halves_lt_two_cos_pi_div_seven]
  have hbase : AltTradingMacroDerives (2 * Real.cos (Real.pi / 7)) .contradiction :=
    altTradingMacroDerives_anti hρ0 hρ hcontra
  exact not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le_of_lt_two le_rfl
    two_cos_pi_div_seven_lt_two hbase

/-! ### Part 4: Macro-calculus derivability below `2 cos(π / 7)` and exact biconditional -/

private theorem exists_goldenRatio_speedup_contract {c : ℝ} (hc1 : 1 < c)
    (hcub : c ^ 3 - c ^ 2 - 2 * c + 1 < 0) :
    ∃ τ : ℝ, 0 < τ ∧ AltTradingMacroDerives c (.speedup 2 τ) ∧ c ^ 2 * τ < 1 + τ := by
  have hc0 : 0 < c := by linarith
  let a : ℕ → ℝ := Nat.rec (1 / 2) fun _ x => (c * x) / (1 + c * x)
  have ha_pos : ∀ j, 0 < a j := fun j => by
    induction j with
    | zero => norm_num [a]
    | succ j ih =>
      dsimp only [a]
      positivity
  have ha_der : ∀ j, AltTradingMacroDerives c (.speedup 2 (a j)) := fun j => by
    induction j with
    | zero => exact .kannan
    | succ j ih => exact .golden_ratio_step (ha_pos j) ih
  have ha_step (j : ℕ) : 1 / a (j + 1) - c / (c - 1) = (1 / c) * (1 / a j - c / (c - 1)) := by
    have haj := (ha_pos j).ne'
    have hc1' : c - 1 ≠ 0 := by linarith
    have hden : 1 + c * a j ≠ 0 := by linarith [mul_pos hc0 (ha_pos j)]
    change 1 / ((c * a j) / (1 + c * a j)) - c / (c - 1) = (1 / c) * (1 / a j - c / (c - 1))
    field_simp [haj, hc0.ne', hc1', hden]
    ring
  have ha_closed (j : ℕ) : 1 / a j - c / (c - 1) = (1 / c) ^ j * (2 - c / (c - 1)) := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      rw [ha_step, ih, pow_succ']
      ring
  have hgap : (c ^ 2 - 1) < c / (c - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have htend_c := tendsto_pow_atTop_atTop_of_one_lt hc1
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
    (htend_c.eventually_gt_atTop (|2 - c / (c - 1)| / (c / (c - 1) - (c ^ 2 - 1))))
  have h_inv_gt : c ^ 2 - 1 < 1 / a j₀ := by
    have h1 := hj₀ j₀ le_rfl
    have hsub_pos : 0 < c / (c - 1) - (c ^ 2 - 1) := sub_pos.mpr hgap
    have hpow_pos : 0 < c ^ j₀ := pow_pos hc0 j₀
    have h2 : |2 - c / (c - 1)| < c ^ j₀ * (c / (c - 1) - (c ^ 2 - 1)) :=
      (div_lt_iff₀ hsub_pos).mp h1
    have h3 : |(1 / c) ^ j₀ * (2 - c / (c - 1))| < c / (c - 1) - (c ^ 2 - 1) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / c) ^ j₀), one_div, inv_pow,
        inv_mul_lt_iff₀ hpow_pos]
      exact h2
    have h4 := (abs_lt.mp h3).1
    have hcl := ha_closed j₀
    linarith
  exact ⟨a j₀, ha_pos j₀, ha_der j₀, by linarith [(lt_div_iff₀ (ha_pos j₀)).mp h_inv_gt]⟩

private theorem altTradingMacro_refutes_of_contract {c τ₀ : ℝ} (hc0 : 0 < c) (hτ₀ : 0 < τ₀)
    (hder₀ : AltTradingMacroDerives c (.speedup 2 τ₀)) (hcontract : c ^ 2 * τ₀ < 1 + τ₀) :
    AltTradingMacroDerives c .contradiction := by
  have hP2_to_S2 : ∀ {τ : ℝ}, 0 < τ → AltTradingMacroDerives c (.speedup 2 τ) →
      AltTradingMacroDerives c (.incl ⟨.pi, 2⟩ ⟨.sigma, 2⟩ (max 1 (c ^ 2 * τ))) := by
    intro τ _ hS
    have h1 : AltTradingMacroDerives c (.incl ⟨.pi, 2⟩ ⟨.pi, 1⟩ c) := .incl_elim_inner le_rfl
    have h2 : AltTradingMacroDerives c (.incl ⟨.pi, 2⟩ ⟨.sigma, 2⟩ (max 1 (c * c * τ))) :=
      .incl_tisp_higher (by decide) le_rfl h1 hS
    simpa only [sq] using h2
  let b : ℕ → ℝ := Nat.rec τ₀ fun _ x => max 1 (c ^ 2 * x) * (x / (1 + x))
  have hb_pos : ∀ k, 0 < b k := fun k => by
    induction k with
    | zero => exact hτ₀
    | succ k ih =>
      dsimp only [b]
      exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (div_pos ih (by linarith))
  have hb_der : ∀ k, AltTradingMacroDerives c (.speedup 2 (b k)) := fun k => by
    induction k with
    | zero => exact hder₀
    | succ k ih =>
      have hstep := AltTradingMacroDerives.slowdown_after_split le_rfl le_rfl (hb_pos k) ih
        (hP2_to_S2 (hb_pos k) ih)
      rwa [max_eq_right (le_max_left 1 (c ^ 2 * b k))] at hstep
  set ρ₀ : ℝ := c ^ 2 * b 0 / (1 + b 0)
  have hρ₀_pos : 0 < ρ₀ := div_pos (mul_pos (sq_pos_of_pos hc0) (hb_pos 0)) (by linarith [hb_pos 0])
  have hρ₀_lt1 : ρ₀ < 1 := (div_lt_one (by linarith [hb_pos 0])).mpr hcontract
  have hcontra_if : ∀ k, c ^ 2 * b k < 1 → AltTradingMacroDerives c .contradiction := fun k hk => by
    have hS2_S1 : AltTradingMacroDerives c (.incl ⟨.sigma, 2⟩ ⟨.sigma, 1⟩ c) :=
      .incl_elim_inner le_rfl
    refine .contradiction_of_speedup (by decide) (hb_der k) hS2_S1 ?_
    linarith
  by_contra hno
  have hall_ge : ∀ k, 1 ≤ c ^ 2 * b k := fun k => by
    by_contra hlt
    push Not at hlt
    exact hno (hcontra_if k hlt)
  have hb_mono_le : ∀ k, b k ≤ ρ₀ ^ k * b 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hbk_le_b0 : b k ≤ b 0 := by
        have hpow_le : ρ₀ ^ k ≤ 1 := pow_le_one₀ hρ₀_pos.le hρ₀_lt1.le
        nlinarith [hb_pos 0]
      have hstep_eq : b (k + 1) = (c ^ 2 * b k / (1 + b k)) * b k := by
        change max 1 (c ^ 2 * b k) * (b k / (1 + b k)) = _
        rw [max_eq_right (hall_ge k)]
        ring
      have hfrac_le : c ^ 2 * b k / (1 + b k) ≤ ρ₀ := by
        dsimp only [ρ₀]
        rw [div_le_div_iff₀ (by linarith [hb_pos k]) (by linarith [hb_pos 0])]
        nlinarith [sq_pos_of_pos hc0]
      rw [hstep_eq, pow_succ' ρ₀ k]
      calc (c ^ 2 * b k / (1 + b k)) * b k ≤ ρ₀ * b k :=
            mul_le_mul_of_nonneg_right hfrac_le (hb_pos k).le
        _ ≤ ρ₀ * (ρ₀ ^ k * b 0) := mul_le_mul_of_nonneg_left ih hρ₀_pos.le
        _ = ρ₀ * ρ₀ ^ k * b 0 := by ring
  have hinv_gt1 : 1 < ρ₀⁻¹ := (one_lt_inv₀ hρ₀_pos).mpr hρ₀_lt1
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hinv_gt1).eventually_gt_atTop (c ^ 2 * b 0))
  have hK1 : c ^ 2 * b 0 < (ρ₀ ^ K)⁻¹ := by simpa only [inv_pow] using hK K le_rfl
  have hK_prod : ρ₀ ^ K * (c ^ 2 * b 0) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hK1 (pow_pos hρ₀_pos K)
    rwa [mul_inv_cancel₀ (pow_pos hρ₀_pos K).ne'] at hmul
  have hK_lt : c ^ 2 * b K < 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hb_mono_le K) (sq_nonneg c)
    linarith
  exact hno (hcontra_if K hK_lt)

/-- **Derivability in `AltTradingMacroDerives c` below `2 * Real.cos (Real.pi / 7)` (not a lower
bound: no semantic soundness in `TISP`/`NTIME` is proved here):**
for every `c ∈ (1, 2 * Real.cos (Real.pi / 7))`, combining golden-ratio speedup convergence to
`(c - 1) / c` with Williams's `Σ₂ ↔ Π₂` slowdown-after-split recurrence
`β_{k+1} = c² β_k² / (1 + β_k)` derives `.contradiction` in finitely many steps of the macro
calculus. -/
theorem altTradingMacro_refutes_of_lt_two_cos_pi_div_seven {c : ℝ} (hc1 : 1 < c)
    (hc_lt : c < 2 * Real.cos (Real.pi / 7)) :
    AltTradingMacroDerives c .contradiction := by
  have hcub : c ^ 3 - c ^ 2 - 2 * c + 1 < 0 :=
    (cubic_neg_iff_lt_two_cos_pi_div_seven hc1.le).mpr hc_lt
  obtain ⟨τ₀, hτ₀, hder₀, hcontract⟩ := exists_goldenRatio_speedup_contract hc1 hcub
  exact altTradingMacro_refutes_of_contract (by linarith) hτ₀ hder₀ hcontract

/-- **Exact `2 cos(π / 7)` phase transition for the original 18-rule macro calculus
`AltTradingMacroDerives` (not the full [BussWilliams2015] annotated class-expression theorem):**
for every `c > 1`, `AltTradingMacroDerives c .contradiction ↔ c < 2 * Real.cos (Real.pi / 7)`.
Inspired by [BussWilliams2015]; no embedding of [BussWilliams2015] derivations or semantic
soundness in `TISP`/`NTIME`/`SigmaTwoTIME` is proved here (future work). -/
theorem altTradingMacro_refutes_iff_lt_two_cos_pi_div_seven {c : ℝ} (hc1 : 1 < c) :
    AltTradingMacroDerives c .contradiction ↔ c < 2 * Real.cos (Real.pi / 7) :=
  ⟨fun h => by
    by_contra hge
    push Not at hge
    exact not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le hge h,
   altTradingMacro_refutes_of_lt_two_cos_pi_div_seven hc1⟩

end Cslib.Complexity
