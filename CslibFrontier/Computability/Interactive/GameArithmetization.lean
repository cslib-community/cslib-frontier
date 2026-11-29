/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform-Degree Game Arithmetization and Arthur–Merlin Sum-Check

Interactive proof protocol for two-player bounded-horizon Boolean games via degree-resetting
arithmetization over a prime field `ZMod p`.

Given a deterministic transition rule on `s`-bit configurations with a quadratic (`deg ≤ 2`)
arithmetized transition predicate `t(m, x, y)`, the inductively defined game-value polynomials
`V_c(x)` and intermediate sum-check polynomials `V_c(m, x, y)` maintain uniform univariate degree
bounds `(2, 4, 6)` independent of the move horizon `c`. The corresponding interactive verifier
accepts honest proofs with probability `1` and accepts any false value claim with probability at
most `c * (6 * s + 2) / p`.

## Main definitions

* `Cslib.Interactive.HasUnivariateDegLe`: univariate polynomial degree bound.
* `Cslib.Interactive.GameArithmetization`: quadratic-transition Boolean game
  arithmetization over `ZMod p`.
* `Cslib.Interactive.GameArithmetization.valCfg`, `valStep`: arithmetized
  game-value and intermediate sum-check polynomials.
* `Cslib.Interactive.MerlinStrategy`, `acceptProbCfg`, `acceptProbStep`,
  `honestMerlin`: prover strategy, exact Arthur acceptance probabilities, and honest prover.

## Main results

* `Cslib.Interactive.GameArithmetization.valCfg_bool`: exact agreement with
  the Boolean game value on `{0, 1}^s`.
* `Cslib.Interactive.GameArithmetization.valStep_deg_m_and_x`,
  `valCfg_deg_x`, `valStep_deg_y`: uniform `(2, 4, 6)` univariate degree bounds independent of `c`.
* `Cslib.Interactive.GameArithmetization.acceptProbCfg_honest`: completeness
  (`= 1`) for the honest prover.
* `Cslib.Interactive.GameArithmetization.acceptProbCfg_soundness`: soundness
  bound `≤ c * (6 * s + 2) / p` against arbitrary prover strategies.
-/

public section

namespace Cslib.Interactive

open scoped BigOperators

/-- A function `f : ZMod p → ZMod p` has univariate degree at most `d` when it is represented by
a polynomial `P ∈ (ZMod p)[X]` of degree `≤ d`. -/
@[expose] def HasUnivariateDegLe {p : ℕ} (d : ℕ) (f : ZMod p → ZMod p) : Prop :=
  ∃ P : Polynomial (ZMod p), P.natDegree ≤ d ∧ ∀ u : ZMod p, P.eval u = f u

private lemma hasUnivariateDegLe_const {p : ℕ} (d : ℕ) (c : ZMod p) :
    HasUnivariateDegLe d (fun _ ↦ c) :=
  ⟨Polynomial.C c, by simp, fun _ ↦ by simp⟩

private lemma hasUnivariateDegLe_id {p : ℕ} {d : ℕ} (hd : 1 ≤ d) :
    HasUnivariateDegLe d (fun u : ZMod p ↦ u) :=
  ⟨Polynomial.X, (Polynomial.natDegree_X_le).trans hd, fun _ ↦ by simp⟩

private lemma hasUnivariateDegLe_add {p d : ℕ} {f g : ZMod p → ZMod p}
    (hf : HasUnivariateDegLe d f) (hg : HasUnivariateDegLe d g) :
    HasUnivariateDegLe d (fun u ↦ f u + g u) := by
  rcases hf with ⟨P, hP, hPe⟩
  rcases hg with ⟨Q, hQ, hQe⟩
  exact ⟨P + Q, (Polynomial.natDegree_add_le P Q).trans (max_le hP hQ),
    fun u ↦ by simp [hPe u, hQe u]⟩

private lemma hasUnivariateDegLe_sub {p d : ℕ} {f g : ZMod p → ZMod p}
    (hf : HasUnivariateDegLe d f) (hg : HasUnivariateDegLe d g) :
    HasUnivariateDegLe d (fun u ↦ f u - g u) := by
  rcases hf with ⟨P, hP, hPe⟩
  rcases hg with ⟨Q, hQ, hQe⟩
  exact ⟨P - Q, (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ),
    fun u ↦ by simp [hPe u, hQe u]⟩

private lemma hasUnivariateDegLe_mul {p d₁ d₂ : ℕ} {f g : ZMod p → ZMod p}
    (hf : HasUnivariateDegLe d₁ f) (hg : HasUnivariateDegLe d₂ g) :
    HasUnivariateDegLe (d₁ + d₂) (fun u ↦ f u * g u) := by
  rcases hf with ⟨P, hP, hPe⟩
  rcases hg with ⟨Q, hQ, hQe⟩
  exact ⟨P * Q, (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hP hQ),
    fun u ↦ by simp [hPe u, hQe u]⟩

/-- Bit-to-field embedding `0/1 ∈ ZMod p`. -/
@[expose] def boolToZMod {p : ℕ} (b : Bool) : ZMod p :=
  if b then 1 else 0

/-- Embed a Boolean configuration vector `Fin s → Bool` into `Fin s → ZMod p`. -/
@[expose] def vecToZMod {s p : ℕ} (x : Fin s → Bool) : Fin s → ZMod p :=
  fun i ↦ boolToZMod (x i)

/-- Quadratic-transition game arithmetization: a two-player game on `s`-bit configurations (`0 < s`)
with binary move `m ∈ Bool`, transition rule `nextCfg m x`, terminal winning bit `x 0` at `c = 0`,
and a transition polynomial `tPoly m x y` over `ZMod p` agreeing with `y = nextCfg m x` on `{0, 1}`
and having degree `≤ 2` in each individual variable `m`, `x_i`, and `y_j`. -/
structure GameArithmetization (s p : ℕ) where
  /-- Nonempty configuration width (`x 0` is the terminal winning bit). -/
  hs : 0 < s
  /-- Deterministic transition function on Boolean configurations. -/
  nextCfg : Bool → (Fin s → Bool) → (Fin s → Bool)
  /-- Arithmetized transition predicate `t(m, x, y)` over `ZMod p`. -/
  tPoly : ZMod p → (Fin s → ZMod p) → (Fin s → ZMod p) → ZMod p
  /-- Agreement with `1` iff `y = nextCfg m x` on Boolean inputs. -/
  tPoly_bool : ∀ (m : Bool) (x y : Fin s → Bool),
    tPoly (boolToZMod m) (vecToZMod x) (vecToZMod y) = if y = nextCfg m x then 1 else 0
  /-- `t(m, x, y)` has degree `≤ 2` in `m`. -/
  tPoly_deg_m : ∀ x y, HasUnivariateDegLe 2 (fun m ↦ tPoly m x y)
  /-- `t(m, x, y)` has degree `≤ 2` in each coordinate `x_i`. -/
  tPoly_deg_x : ∀ m x y i, HasUnivariateDegLe 2 (fun u ↦ tPoly m (Function.update x i u) y)
  /-- `t(m, x, y)` has degree `≤ 2` in each coordinate `y_j`. -/
  tPoly_deg_y : ∀ m x y j, HasUnivariateDegLe 2 (fun u ↦ tPoly m x (Function.update y j u))

/-- Exact Boolean game value `V_c(x) ∈ Bool`: at `c = 0`, `x 0`; at `c + 1`, the active player
wins iff some move `m ∈ {false, true}` leads to a losing position for the opponent. -/
@[expose] def GameArithmetization.boolValCfg {s p : ℕ} (G : GameArithmetization s p) :
    ℕ → (Fin s → Bool) → Bool
  | 0, x => x ⟨0, G.hs⟩
  | c + 1, x => !(G.boolValCfg c (G.nextCfg false x) && G.boolValCfg c (G.nextCfg true x))

mutual
  /-- Arithmetized game-value polynomial `V_c(x)`. -/
  @[expose] def GameArithmetization.valCfg {s p : ℕ} (G : GameArithmetization s p) :
      ℕ → (Fin s → ZMod p) → ZMod p
    | 0, x => x ⟨0, G.hs⟩
    | c + 1, x =>
        1 - G.valStep c 0 x s (fun _ ↦ 0) * G.valStep c 1 x s (fun _ ↦ 0)

  /-- Intermediate sum-check polynomial `V_c(m, x, y)` where `r` is the number of remaining
  uninstantiated suffix coordinates of `y` summed over `{0, 1}`. -/
  @[expose] def GameArithmetization.valStep {s p : ℕ} (G : GameArithmetization s p) :
      ℕ → ZMod p → (Fin s → ZMod p) → (r : ℕ) → (Fin s → ZMod p) → ZMod p
    | c, m, x, 0, y => G.valCfg c y * G.tPoly m x y
    | c, m, x, r + 1, y =>
        if hr : r < s then
          let idx : Fin s := ⟨s - 1 - r, by omega⟩
          G.valStep c m x r (Function.update y idx 0) +
          G.valStep c m x r (Function.update y idx 1)
        else 0
end

private lemma GameArithmetization.valStep_bool_sum {s p : ℕ} (G : GameArithmetization s p)
    (c : ℕ) (m : ZMod p) (x : Fin s → ZMod p) :
    ∀ r ≤ s, ∀ y : Fin s → ZMod p,
      G.valStep c m x r y =
        ∑ b : Fin r → Bool,
          G.valCfg c (fun i ↦
            if hi : i.val < s - r then y i else boolToZMod (b ⟨i.val - (s - r), by omega⟩)) *
          G.tPoly m x (fun i ↦
            if hi : i.val < s - r then y i else boolToZMod (b ⟨i.val - (s - r), by omega⟩)) := by
  intro r
  induction r with
  | zero =>
    intro _ y
    simp only [GameArithmetization.valStep, Nat.sub_zero, Fin.is_lt, ↓reduceDIte]
    rw [Fintype.sum_unique]
  | succ r ih =>
    intro hr y
    have hlt : r < s := by omega
    simp only [GameArithmetization.valStep, hlt, ↓reduceDIte]
    rw [ih (by omega), ih (by omega)]
    let e : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
      { toFun := fun b ↦ (b 0, fun j ↦ b j.succ)
        invFun := fun p j ↦ Fin.cases p.1 p.2 j
        left_inv := fun b ↦ by funext j; cases j using Fin.cases <;> rfl
        right_inv := fun ⟨b0, br⟩ ↦ by ext <;> rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hvec : (fun i : Fin s ↦
          if hi : i.val < s - r then Function.update y ⟨s - 1 - r, by omega⟩ 0 i
          else boolToZMod (b ⟨i.val - (s - r), by omega⟩)) =
          (fun i : Fin s ↦
          if hi : i.val < s - (r + 1) then y i
          else boolToZMod (e.symm (false, b) ⟨i.val - (s - (r + 1)), by omega⟩)) := by
        funext i
        by_cases h1 : i.val < s - (r + 1)
        · have h2 : i.val < s - r := by omega
          have hne : i ≠ ⟨s - 1 - r, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [h1, h2, Function.update_of_ne hne]
        · by_cases h2 : i.val < s - r
          · have heq : i = ⟨s - 1 - r, by omega⟩ := by ext; dsimp only; omega
            have h0 : (⟨i.val - (s - (r + 1)), by omega⟩ : Fin (r + 1)) = 0 := by
              ext; simp only [Fin.val_zero]; omega
            have hupd : Function.update y ⟨s - 1 - r, by omega⟩ 0 i = 0 := by
              simp only [Function.update_apply, heq, ↓reduceIte]
            simp only [h1, h2, ↓reduceDIte]
            rw [hupd, h0]
            rfl
          · have hsucc : (⟨i.val - (s - (r + 1)), by omega⟩ : Fin (r + 1)) =
                Fin.succ ⟨i.val - (s - r), by omega⟩ := by
              ext; simp only [Fin.val_succ]; omega
            simp [h1, h2, hsucc, e]
      rw [hvec]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hvec : (fun i : Fin s ↦
          if hi : i.val < s - r then Function.update y ⟨s - 1 - r, by omega⟩ 1 i
          else boolToZMod (b ⟨i.val - (s - r), by omega⟩)) =
          (fun i : Fin s ↦
          if hi : i.val < s - (r + 1) then y i
          else boolToZMod (e.symm (true, b) ⟨i.val - (s - (r + 1)), by omega⟩)) := by
        funext i
        by_cases h1 : i.val < s - (r + 1)
        · have h2 : i.val < s - r := by omega
          have hne : i ≠ ⟨s - 1 - r, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [h1, h2, Function.update_of_ne hne]
        · by_cases h2 : i.val < s - r
          · have heq : i = ⟨s - 1 - r, by omega⟩ := by ext; dsimp only; omega
            have h0 : (⟨i.val - (s - (r + 1)), by omega⟩ : Fin (r + 1)) = 0 := by
              ext; simp only [Fin.val_zero]; omega
            have hupd : Function.update y ⟨s - 1 - r, by omega⟩ 1 i = 1 := by
              simp only [Function.update_apply, heq, ↓reduceIte]
            simp only [h1, h2, ↓reduceDIte]
            rw [hupd, h0]
            rfl
          · have hsucc : (⟨i.val - (s - (r + 1)), by omega⟩ : Fin (r + 1)) =
                Fin.succ ⟨i.val - (s - r), by omega⟩ := by
              ext; simp only [Fin.val_succ]; omega
            simp [h1, h2, hsucc, e]
      rw [hvec]

/-- **Boolean Agreement of Game Arithmetization**: on every Boolean configuration `x : Fin s → Bool`
and move counter `c`, `G.valCfg c (vecToZMod x)` equals `1` if `G.boolValCfg c x = true` and `0`
if `false`. -/
theorem GameArithmetization.valCfg_bool {s p : ℕ} (G : GameArithmetization s p) :
    ∀ (c : ℕ) (x : Fin s → Bool),
      G.valCfg c (vecToZMod x) = boolToZMod (G.boolValCfg c x) := by
  intro c
  induction c with
  | zero =>
    intro x
    simp [GameArithmetization.valCfg, GameArithmetization.boolValCfg, vecToZMod]
  | succ c ih =>
    intro x
    have hstep : ∀ b : Bool,
        G.valStep c (boolToZMod b) (vecToZMod x) s (fun _ ↦ 0) =
          boolToZMod (G.boolValCfg c (G.nextCfg b x)) := by
      intro b
      rw [G.valStep_bool_sum c (boolToZMod b) (vecToZMod x) s le_rfl (fun _ ↦ 0)]
      have hrew : ∀ y : Fin s → Bool,
          (fun i : Fin s ↦ if hi : i.val < s - s then (0 : ZMod p)
            else boolToZMod (y ⟨i.val - (s - s), by omega⟩)) = vecToZMod y := by
        intro y; funext i; simp [vecToZMod]
      simp_rw [hrew, G.tPoly_bool]
      rw [Finset.sum_eq_single (G.nextCfg b x)]
      · simp [ih]
      · intro y _ hne; simp [hne]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    rw [GameArithmetization.valCfg]
    change 1 - G.valStep c (boolToZMod false) (vecToZMod x) s (fun _ ↦ 0) *
        G.valStep c (boolToZMod true) (vecToZMod x) s (fun _ ↦ 0) =
      boolToZMod (G.boolValCfg (c + 1) x)
    rw [hstep false, hstep true, GameArithmetization.boolValCfg]
    cases G.boolValCfg c (G.nextCfg false x) <;>
      cases G.boolValCfg c (G.nextCfg true x) <;>
      simp [boolToZMod]

/-- **Uniform Degree Bound in `m` and `x_i`**: for every `c` and `r`, `V_c(m, x, y)` has degree
`≤ 2` in `m` and in each `x_i`. -/
theorem GameArithmetization.valStep_deg_m_and_x {s p : ℕ} (G : GameArithmetization s p)
    (c : ℕ) :
    ∀ r, (∀ x y, HasUnivariateDegLe 2 (fun m ↦ G.valStep c m x r y)) ∧
         (∀ m x y i, HasUnivariateDegLe 2 (fun u ↦ G.valStep c m (Function.update x i u) r y)) := by
  intro r
  induction r with
  | zero =>
    constructor
    · intro x y
      simpa [GameArithmetization.valStep] using
        hasUnivariateDegLe_mul (hasUnivariateDegLe_const 0 (G.valCfg c y)) (G.tPoly_deg_m x y)
    · intro m x y i
      simpa [GameArithmetization.valStep] using
        hasUnivariateDegLe_mul (hasUnivariateDegLe_const 0 (G.valCfg c y)) (G.tPoly_deg_x m x y i)
  | succ r ih =>
    constructor
    · intro x y
      by_cases hr : r < s
      · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
        exact hasUnivariateDegLe_add (ih.1 x _) (ih.1 x _)
      · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
        exact hasUnivariateDegLe_const 2 0
    · intro m x y i
      by_cases hr : r < s
      · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
        exact hasUnivariateDegLe_add (ih.2 m x _ i) (ih.2 m x _ i)
      · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
        exact hasUnivariateDegLe_const 2 0

/-- **Uniform Degree Bound in `V_c(x)` (`≤ 4`)**: for every move counter `c`, `V_c(x)` has degree
`≤ 4` in each coordinate `x_i`. -/
theorem GameArithmetization.valCfg_deg_x {s p : ℕ} (G : GameArithmetization s p)
    (c : ℕ) (x : Fin s → ZMod p) (i : Fin s) :
    HasUnivariateDegLe 4 (fun u ↦ G.valCfg c (Function.update x i u)) := by
  cases c with
  | zero =>
    by_cases hi : ⟨0, G.hs⟩ = i
    · subst hi
      simpa [GameArithmetization.valCfg] using hasUnivariateDegLe_id (d := 4) (by omega)
    · simpa [GameArithmetization.valCfg, Function.update_of_ne hi] using
        hasUnivariateDegLe_const 4 (x ⟨0, G.hs⟩)
  | succ c =>
    simp only [GameArithmetization.valCfg]
    exact hasUnivariateDegLe_sub (hasUnivariateDegLe_const 4 1)
      (hasUnivariateDegLe_mul
        ((G.valStep_deg_m_and_x c s).2 0 x (fun _ ↦ 0) i)
        ((G.valStep_deg_m_and_x c s).2 1 x (fun _ ↦ 0) i))

/-- **Uniform Degree Bound in `y_j` (`≤ 6`)**: for every `c`, `r`, and coordinate `j`,
`V_c(m, x, y)` has degree `≤ 6` in `y_j`. -/
theorem GameArithmetization.valStep_deg_y {s p : ℕ} (G : GameArithmetization s p)
    (c : ℕ) (m : ZMod p) (x : Fin s → ZMod p) :
    ∀ r y j, HasUnivariateDegLe 6 (fun u ↦ G.valStep c m x r (Function.update y j u)) := by
  intro r
  induction r with
  | zero =>
    intro y j
    simpa [GameArithmetization.valStep] using
      hasUnivariateDegLe_mul (G.valCfg_deg_x c y j) (G.tPoly_deg_y m x y j)
  | succ r ih =>
    intro y j
    by_cases hr : r < s
    · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
      let idx : Fin s := ⟨s - 1 - r, by omega⟩
      by_cases hji : j = idx
      · subst hji
        have hidem : ∀ u : ZMod p,
            G.valStep c m x r (Function.update (Function.update y idx u) idx 0) +
            G.valStep c m x r (Function.update (Function.update y idx u) idx 1) =
            G.valStep c m x r (Function.update y idx 0) +
            G.valStep c m x r (Function.update y idx 1) := fun u ↦ by
          simp only [Function.update_idem]
        simpa only [idx, hidem] using hasUnivariateDegLe_const 6
          (G.valStep c m x r (Function.update y idx 0) +
            G.valStep c m x r (Function.update y idx 1))
      · have hcomm : ∀ (v u : ZMod p),
            Function.update (Function.update y j u) idx v =
            Function.update (Function.update y idx v) j u := fun v u ↦
          Function.update_comm hji u v y
        exact hasUnivariateDegLe_add
          (by simpa only [idx, hcomm] using ih (Function.update y idx 0) j)
          (by simpa only [idx, hcomm] using ih (Function.update y idx 1) j)
    · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
      exact hasUnivariateDegLe_const 6 0

/-- A prover strategy for the Arthur–Merlin game-value sum-check protocol: at move-selection rounds
`(c + 1, x, v)` the prover supplies a degree-`≤ 2` polynomial `polyM`; at sum-check rounds
`(c, m, x, r + 1, y, v)` the prover supplies a degree-`≤ 6` polynomial `polyY`. -/
structure MerlinStrategy (s p : ℕ) where
  /-- Polynomial for move variable `m` (claimed degree `≤ 2`). -/
  polyM : ℕ → (Fin s → ZMod p) → ZMod p → Polynomial (ZMod p)
  /-- Polynomial for the next coordinate of `y` (claimed degree `≤ 6`). -/
  polyY : ℕ → ZMod p → (Fin s → ZMod p) → ℕ → (Fin s → ZMod p) → ZMod p → Polynomial (ZMod p)

mutual
  /-- Exact acceptance probability in `ℝ` of the verifier interacting with prover `M` from
  configuration `(c, x, v)`. -/
  @[expose] noncomputable def GameArithmetization.acceptProbCfg {s p : ℕ} [Fact p.Prime]
      (G : GameArithmetization s p) (M : MerlinStrategy s p) :
      ℕ → (Fin s → ZMod p) → ZMod p → ℝ
    | 0, x, v => if v = x ⟨0, G.hs⟩ then 1 else 0
    | c + 1, x, v =>
        let P := M.polyM c x v
        if P.natDegree ≤ 2 ∧ 1 - P.eval 0 * P.eval 1 = v then
          (∑ r : ZMod p, G.acceptProbStep M c r x s (fun _ ↦ 0) (P.eval r)) / (p : ℝ)
        else 0

  /-- Exact acceptance probability in `ℝ` from intermediate configuration `(c, m, x, r, y, v)`. -/
  @[expose] noncomputable def GameArithmetization.acceptProbStep {s p : ℕ} [Fact p.Prime]
      (G : GameArithmetization s p) (M : MerlinStrategy s p) :
      ℕ → ZMod p → (Fin s → ZMod p) → ℕ → (Fin s → ZMod p) → ZMod p → ℝ
    | c, m, x, 0, y, v =>
        if G.tPoly m x y = 0 then
          if v = 0 then 1 else 0
        else
          G.acceptProbCfg M c y (v * (G.tPoly m x y)⁻¹)
    | c, m, x, r + 1, y, v =>
        if hr : r < s then
          let P := M.polyY c m x r y v
          if P.natDegree ≤ 6 ∧ P.eval 0 + P.eval 1 = v then
            let idx : Fin s := ⟨s - 1 - r, by omega⟩
            (∑ u : ZMod p, G.acceptProbStep M c m x r (Function.update y idx u) (P.eval u)) /
              (p : ℝ)
          else 0
        else 0
end

private lemma card_filter_eval_eq_zero_le_natDegree {p : ℕ} [Fact p.Prime]
    {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    (Finset.univ.filter fun r : ZMod p ↦ P.eval r = 0).card ≤ P.natDegree := by
  calc (Finset.univ.filter fun r : ZMod p ↦ P.eval r = 0).card
      ≤ P.roots.toFinset.card := by
        refine Finset.card_le_card fun r hr ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hr)
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P

private lemma GameArithmetization.acceptProb_le_one {s p : ℕ} [Fact p.Prime]
    (G : GameArithmetization s p) (M : MerlinStrategy s p) :
    ∀ c, (∀ x v, G.acceptProbCfg M c x v ≤ 1) ∧
         (∀ m x r y v, G.acceptProbStep M c m x r y v ≤ 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  intro c
  induction c with
  | zero =>
    have hcfg : ∀ x v, G.acceptProbCfg M 0 x v ≤ 1 := by
      intro x v; simp only [GameArithmetization.acceptProbCfg]; split_ifs <;> norm_num
    refine ⟨hcfg, ?_⟩
    intro m x r
    induction r with
    | zero =>
      intro y v
      simp only [GameArithmetization.acceptProbStep]
      by_cases ht : G.tPoly m x y = 0
      · simp only [ht, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [ht, ↓reduceIte]; exact hcfg _ _
    | succ r ihr =>
      intro y v
      simp only [GameArithmetization.acceptProbStep]
      split_ifs with hr hchk
      · rw [div_le_one hp_pos]
        calc ∑ u : ZMod p, G.acceptProbStep M 0 m x r _ _
            ≤ ∑ _u : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ ihr _ _
          _ = (p : ℝ) := by simp [ZMod.card]
      · norm_num
      · norm_num
  | succ c ih =>
    have hcfg : ∀ x v, G.acceptProbCfg M (c + 1) x v ≤ 1 := by
      intro x v
      simp only [GameArithmetization.acceptProbCfg]
      split_ifs with hchk
      · rw [div_le_one hp_pos]
        calc ∑ r : ZMod p, G.acceptProbStep M c r x s _ _
            ≤ ∑ _r : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ ih.2 _ _ _ _ _
          _ = (p : ℝ) := by simp [ZMod.card]
      · norm_num
    refine ⟨hcfg, ?_⟩
    intro m x r
    induction r with
    | zero =>
      intro y v
      simp only [GameArithmetization.acceptProbStep]
      by_cases ht : G.tPoly m x y = 0
      · simp only [ht, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [ht, ↓reduceIte]; exact hcfg _ _
    | succ r ihr =>
      intro y v
      simp only [GameArithmetization.acceptProbStep]
      split_ifs with hr hchk
      · rw [div_le_one hp_pos]
        calc ∑ u : ZMod p, G.acceptProbStep M (c + 1) m x r _ _
            ≤ ∑ _u : ZMod p, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ ihr _ _
          _ = (p : ℝ) := by simp [ZMod.card]
      · norm_num
      · norm_num

/-- Honest prover strategy returning the exact low-degree univariate polynomials. -/
noncomputable def GameArithmetization.honestMerlin {s p : ℕ}
    (G : GameArithmetization s p) : MerlinStrategy s p where
  polyM c x _ := Classical.choose ((G.valStep_deg_m_and_x c s).1 x (fun _ ↦ 0))
  polyY c m x r y _ :=
    if hr : r < s then
      Classical.choose (G.valStep_deg_y c m x r y ⟨s - 1 - r, by omega⟩)
    else 0

/-- **Completeness of the Arthur–Merlin Game Protocol**: whenever `v = G.valCfg c x`, the honest
prover is accepted with probability `1`. -/
theorem GameArithmetization.acceptProbCfg_honest {s p : ℕ} [Fact p.Prime]
    (G : GameArithmetization s p) :
    ∀ c, (∀ x, G.acceptProbCfg G.honestMerlin c x (G.valCfg c x) = 1) ∧
         (∀ m x r, r ≤ s → ∀ y,
           G.acceptProbStep G.honestMerlin c m x r y (G.valStep c m x r y) = 1) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  intro c
  induction c with
  | zero =>
    have hcfg : ∀ x, G.acceptProbCfg G.honestMerlin 0 x (G.valCfg 0 x) = 1 := by
      intro x; simp [GameArithmetization.acceptProbCfg, GameArithmetization.valCfg]
    refine ⟨hcfg, ?_⟩
    intro m x r
    induction r with
    | zero =>
      intro _ y
      simp only [GameArithmetization.acceptProbStep, GameArithmetization.valStep]
      by_cases ht : G.tPoly m x y = 0
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        rw [mul_inv_cancel_right₀ ht]
        exact hcfg y
    | succ r ihr =>
      intro hr y
      have hlt : r < s := by omega
      simp only [GameArithmetization.acceptProbStep, hlt, ↓reduceDIte]
      have hspec := Classical.choose_spec (G.valStep_deg_y 0 m x r y ⟨s - 1 - r, by omega⟩)
      set P := G.honestMerlin.polyY 0 m x r y (G.valStep 0 m x (r + 1) y)
      have hP : P = Classical.choose (G.valStep_deg_y 0 m x r y ⟨s - 1 - r, by omega⟩) := by
        simp [P, GameArithmetization.honestMerlin, hlt]
      have hsum_eq : P.eval 0 + P.eval 1 = G.valStep 0 m x (r + 1) y := by
        rw [hP, hspec.2 0, hspec.2 1]
        simp only [GameArithmetization.valStep, hlt, ↓reduceDIte]
      have hchk : P.natDegree ≤ 6 ∧ P.eval 0 + P.eval 1 = G.valStep 0 m x (r + 1) y :=
        ⟨hP ▸ hspec.1, hsum_eq⟩
      simp only [hchk]
      have hterm : ∀ u : ZMod p,
          G.acceptProbStep G.honestMerlin 0 m x r
            (Function.update y ⟨s - 1 - r, by omega⟩ u) (P.eval u) = 1 := by
        intro u
        rw [hP, hspec.2 u]
        exact ihr (by omega) _
      simp_rw [hterm]
      simp [ZMod.card, hp_ne]
  | succ c ih =>
    have hcfg : ∀ x, G.acceptProbCfg G.honestMerlin (c + 1) x (G.valCfg (c + 1) x) = 1 := by
      intro x
      simp only [GameArithmetization.acceptProbCfg]
      have hspec := Classical.choose_spec ((G.valStep_deg_m_and_x c s).1 x (fun _ ↦ 0))
      have hP : G.honestMerlin.polyM c x (G.valCfg (c + 1) x) =
          Classical.choose ((G.valStep_deg_m_and_x c s).1 x (fun _ ↦ 0)) := rfl
      have hchk : (G.honestMerlin.polyM c x (G.valCfg (c + 1) x)).natDegree ≤ 2 ∧
          1 - (G.honestMerlin.polyM c x (G.valCfg (c + 1) x)).eval 0 *
            (G.honestMerlin.polyM c x (G.valCfg (c + 1) x)).eval 1 =
            G.valCfg (c + 1) x := by
        refine ⟨hP ▸ hspec.1, ?_⟩
        rw [hP, hspec.2 0, hspec.2 1, GameArithmetization.valCfg]
      simp only [hchk]
      have hterm : ∀ r : ZMod p,
          G.acceptProbStep G.honestMerlin c r x s (fun _ ↦ 0)
            ((G.honestMerlin.polyM c x (G.valCfg (c + 1) x)).eval r) = 1 := by
        intro r
        rw [hP, hspec.2 r]
        exact ih.2 r x s le_rfl (fun _ ↦ 0)
      simp_rw [hterm]
      simp [ZMod.card, hp_ne]
    refine ⟨hcfg, ?_⟩
    intro m x r
    induction r with
    | zero =>
      intro _ y
      simp only [GameArithmetization.acceptProbStep, GameArithmetization.valStep]
      by_cases ht : G.tPoly m x y = 0
      · simp [ht]
      · simp only [ht, ↓reduceIte]
        rw [mul_inv_cancel_right₀ ht]
        exact hcfg y
    | succ r ihr =>
      intro hr y
      have hlt : r < s := by omega
      simp only [GameArithmetization.acceptProbStep, hlt, ↓reduceDIte]
      have hspec := Classical.choose_spec (G.valStep_deg_y (c + 1) m x r y ⟨s - 1 - r, by omega⟩)
      set P := G.honestMerlin.polyY (c + 1) m x r y (G.valStep (c + 1) m x (r + 1) y)
      have hP : P = Classical.choose (G.valStep_deg_y (c + 1) m x r y ⟨s - 1 - r, by omega⟩) := by
        simp [P, GameArithmetization.honestMerlin, hlt]
      have hsum_eq : P.eval 0 + P.eval 1 = G.valStep (c + 1) m x (r + 1) y := by
        rw [hP, hspec.2 0, hspec.2 1]
        simp only [GameArithmetization.valStep, hlt, ↓reduceDIte]
      have hchk : P.natDegree ≤ 6 ∧ P.eval 0 + P.eval 1 = G.valStep (c + 1) m x (r + 1) y :=
        ⟨hP ▸ hspec.1, hsum_eq⟩
      simp only [hchk]
      have hterm : ∀ u : ZMod p,
          G.acceptProbStep G.honestMerlin (c + 1) m x r
            (Function.update y ⟨s - 1 - r, by omega⟩ u) (P.eval u) = 1 := by
        intro u
        rw [hP, hspec.2 u]
        exact ihr (by omega) _
      simp_rw [hterm]
      simp [ZMod.card, hp_ne]

private lemma sum_avg_soundness_step {p : ℕ} [Fact p.Prime] {d B : ℕ}
    {P Q : Polynomial (ZMod p)} (hPd : P.natDegree ≤ d) (hQd : Q.natDegree ≤ d) (hPQ : P ≠ Q)
    {f : ZMod p → ℝ} (hf1 : ∀ u, f u ≤ 1)
    (hfB : ∀ u, P.eval u ≠ Q.eval u → f u ≤ (B : ℝ) / (p : ℝ)) :
    (∑ u : ZMod p, f u) / (p : ℝ) ≤ ((B + d : ℕ) : ℝ) / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let bad : Finset (ZMod p) := Finset.univ.filter fun u ↦ (P - Q).eval u = 0
  have hbad_card : bad.card ≤ d := by
    have hne : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
    exact (card_filter_eval_eq_zero_le_natDegree hne).trans
      ((Polynomial.natDegree_sub_le P Q).trans (max_le hPd hQd))
  have hsplit : ∑ u : ZMod p, f u = (∑ u ∈ bad, f u) + (∑ u ∈ badᶜ, f u) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have h1 : ∑ u ∈ bad, f u ≤ (d : ℝ) := by
    calc ∑ u ∈ bad, f u ≤ ∑ _u ∈ bad, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ hf1 u
      _ = (bad.card : ℝ) := by simp
      _ ≤ (d : ℝ) := Nat.cast_le.mpr hbad_card
  have h2 : ∑ u ∈ badᶜ, f u ≤ (B : ℝ) := by
    calc ∑ u ∈ badᶜ, f u ≤ ∑ _u ∈ badᶜ, (B : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum fun u hu ↦ hfB u ?_
          simp only [Finset.mem_compl, bad, Finset.mem_filter, Finset.mem_univ, true_and,
            Polynomial.eval_sub, sub_eq_zero] at hu
          exact hu
      _ = (badᶜ.card : ℝ) * ((B : ℝ) / (p : ℝ)) := by simp
      _ ≤ (p : ℝ) * ((B : ℝ) / (p : ℝ)) := by
          have hle : badᶜ.card ≤ p := by
            have := Finset.card_le_univ badᶜ
            simpa [ZMod.card] using this
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)
      _ = (B : ℝ) := mul_div_cancel₀ _ (ne_of_gt hp_pos)
  rw [div_le_div_iff_of_pos_right hp_pos]
  push_cast
  linarith

/-- **Soundness of the Arthur–Merlin Game Protocol**: for every prime `p`, every prover strategy
`M`, and every false claim `v ≠ G.valCfg c x`, the verifier accepts with probability at most
`c * (6 * s + 2) / p`. -/
theorem GameArithmetization.acceptProbCfg_soundness {s p : ℕ} [Fact p.Prime]
    (G : GameArithmetization s p) (M : MerlinStrategy s p) :
    ∀ c,
      (∀ x v, v ≠ G.valCfg c x →
        G.acceptProbCfg M c x v ≤ ((c * (6 * s + 2) : ℕ) : ℝ) / (p : ℝ)) ∧
      (∀ m x r, r ≤ s → ∀ y v, v ≠ G.valStep c m x r y →
        G.acceptProbStep M c m x r y v ≤ ((c * (6 * s + 2) + 6 * r : ℕ) : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hle1 := G.acceptProb_le_one M
  intro c
  induction c with
  | zero =>
    have hcfg : ∀ x v, v ≠ G.valCfg 0 x →
        G.acceptProbCfg M 0 x v ≤ ((0 * (6 * s + 2) : ℕ) : ℝ) / (p : ℝ) := by
      intro x v hne
      simp only [GameArithmetization.acceptProbCfg, GameArithmetization.valCfg] at hne ⊢
      simp [hne]
    refine ⟨hcfg, ?_⟩
    intro m x r
    induction r with
    | zero =>
      intro _ y v hne
      simp only [GameArithmetization.acceptProbStep, GameArithmetization.valStep] at hne ⊢
      by_cases ht : G.tPoly m x y = 0
      · have hv0 : v ≠ 0 := by simpa [ht] using hne
        simp [ht, hv0]
      · simp only [ht, ↓reduceIte]
        have hne' : v * (G.tPoly m x y)⁻¹ ≠ G.valCfg 0 y := by
          intro heq
          apply hne
          calc v = v * (G.tPoly m x y)⁻¹ * G.tPoly m x y := (inv_mul_cancel_right₀ ht v).symm
            _ = G.valCfg 0 y * G.tPoly m x y := by rw [heq]
        simpa using hcfg y _ hne'
    | succ r ihr =>
      intro hr y v hne
      have hlt : r < s := by omega
      simp only [GameArithmetization.acceptProbStep, hlt, ↓reduceDIte]
      split_ifs with hchk
      · obtain ⟨Q, hQd, hQe⟩ := G.valStep_deg_y 0 m x r y ⟨s - 1 - r, by omega⟩
        have hPQ : M.polyY 0 m x r y v ≠ Q := by
          intro heq
          apply hne
          rw [← hchk.2, heq, hQe 0, hQe 1]
          simp only [GameArithmetization.valStep, hlt, ↓reduceDIte]
        exact sum_avg_soundness_step (d := 6) (B := 0 * (6 * s + 2) + 6 * r)
          hchk.1 hQd hPQ
          (fun u ↦ (hle1 0).2 m x r _ _)
          (fun u hu ↦ ihr (by omega) _ _ (by rwa [hQe u] at hu))
      · positivity
  | succ c ih =>
    have hcfg : ∀ x v, v ≠ G.valCfg (c + 1) x →
        G.acceptProbCfg M (c + 1) x v ≤ (((c + 1) * (6 * s + 2) : ℕ) : ℝ) / (p : ℝ) := by
      intro x v hne
      simp only [GameArithmetization.acceptProbCfg]
      split_ifs with hchk
      · obtain ⟨Q, hQd, hQe⟩ := (G.valStep_deg_m_and_x c s).1 x (fun _ ↦ 0)
        have hPQ : M.polyM c x v ≠ Q := by
          intro heq
          apply hne
          rw [← hchk.2, heq, hQe 0, hQe 1, GameArithmetization.valCfg]
        have hbound := sum_avg_soundness_step (d := 2) (B := c * (6 * s + 2) + 6 * s)
          hchk.1 hQd hPQ
          (fun r ↦ (hle1 c).2 r x s _ _)
          (fun r hr ↦ ih.2 r x s le_rfl (fun _ ↦ 0) _ (by rwa [hQe r] at hr))
        refine hbound.trans (le_of_eq ?_)
        congr 1; push_cast; ring
      · positivity
    refine ⟨hcfg, ?_⟩
    intro m x r
    induction r with
    | zero =>
      intro _ y v hne
      simp only [GameArithmetization.acceptProbStep, GameArithmetization.valStep] at hne ⊢
      by_cases ht : G.tPoly m x y = 0
      · have hv0 : v ≠ 0 := by simpa [ht] using hne
        simp only [ht, hv0, ↓reduceIte]
        positivity
      · simp only [ht, ↓reduceIte]
        have hne' : v * (G.tPoly m x y)⁻¹ ≠ G.valCfg (c + 1) y := by
          intro heq
          apply hne
          calc v = v * (G.tPoly m x y)⁻¹ * G.tPoly m x y := (inv_mul_cancel_right₀ ht v).symm
            _ = G.valCfg (c + 1) y * G.tPoly m x y := by rw [heq]
        simpa using hcfg y _ hne'
    | succ r ihr =>
      intro hr y v hne
      have hlt : r < s := by omega
      simp only [GameArithmetization.acceptProbStep, hlt, ↓reduceDIte]
      split_ifs with hchk
      · obtain ⟨Q, hQd, hQe⟩ := G.valStep_deg_y (c + 1) m x r y ⟨s - 1 - r, by omega⟩
        have hPQ : M.polyY (c + 1) m x r y v ≠ Q := by
          intro heq
          apply hne
          rw [← hchk.2, heq, hQe 0, hQe 1]
          simp only [GameArithmetization.valStep, hlt, ↓reduceDIte]
        exact sum_avg_soundness_step (d := 6) (B := (c + 1) * (6 * s + 2) + 6 * r)
          hchk.1 hQd hPQ
          (fun u ↦ (hle1 (c + 1)).2 m x r _ _)
          (fun u hu ↦ ihr (by omega) _ _ (by rwa [hQe u] at hu))
      · positivity

end Cslib.Interactive
