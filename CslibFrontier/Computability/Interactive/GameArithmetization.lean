/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sumcheck
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PolynomialAgreement
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Pi

/-!
# Uniform-degree game arithmetization and interactive proof protocol

A degree-resetting arithmetization for two-player bounded-horizon Boolean games over a finite
field `F`, and its public-coin interactive proof protocol in `Cslib.Interactive`. No declaration
of this module is presented as a numbered result of a cited source. The protocol uses the
sum-check technique of [LundFortnowKarloffNisan1992], as do the interactive proofs for `PSPACE`
[Shamir1992; Shen1992].

Given a deterministic transition rule `nextCfg : Bool → (Fin s → Bool) → (Fin s → Bool)` on
`s`-bit configurations (`0 < s`) and a quadratic (`deg ≤ 2` in each individual variable)
arithmetized transition predicate `t(m, x, y)` over `F`, the inductively defined game-value
functions `V_c(x)` (`GameArithmetization.valCfg`) and intermediate sum-check functions
`V_c(m, x, y)` (`GameArithmetization.valStep`) agree with the Boolean game value on `{0, 1}^s`
(`valCfg_bool`) and maintain uniform univariate degree bounds `(2, 4, 6)` independent of the
move horizon `c` (`valStep_deg_m`, `valStep_deg_x`, `valCfg_deg_x`, `valStep_deg_y`).

The interactive proof protocol (`GameArithmetization.protocol`) is constructed by sequential
composition and iteration (`Reduction.append`, `Reduction.iterate`) of one-round reductions in
`Cslib.Interactive`:
* each horizon step (`horizonStep`) runs a degree-`2` move round (`moveRound`), `s` degree-`6`
  sum-check rounds over the next-configuration coordinates (`stepRound`), and a zero-round
  transition division (`divStep`, which short-circuits to `GameClaim.accepted` when
  `t(m, x, y) = 0` and `v = 0`);
* after `c` horizon steps, `baseCheck` verifies the terminal coordinate `x ⟨0, G.hs⟩ = v`.

The protocol is perfectly complete (`protocol_complete`) and sound against all adaptive
randomized prover strategies (`ProverStrategy`) in the plain model with error at most
`c * (6 * s + 2) / |F|` (`protocol_sound`), derived from per-round round-by-round soundness via
`Verifier.RbrSound.sound`. Prover and verifier running times are not addressed.

## Main definitions

* `Cslib.Interactive.HasUnivariateDegLe`: univariate polynomial degree bound over a commutative
  semiring, with closure lemmas (`const`, `id`, `mono`, `add`, `sub`, `mul`).
* `Cslib.Interactive.GameArithmetization`: quadratic-transition Boolean game arithmetization
  over a field `F`.
* `Cslib.Interactive.GameArithmetization.boolValCfg`, `valCfg`, `valStep`: Boolean game value,
  arithmetized game-value function, and intermediate sum-check function.
* `Cslib.Interactive.GameClaim`, `Cslib.Interactive.StepClaim`,
  `Cslib.Interactive.GameArithmetization.cfgRel`, `stepRel`: claims and relations for the
  interactive protocol.
* `Cslib.Interactive.GameArithmetization.moveRound`, `stepRound`, `divStep`, `horizonStep`,
  `baseCheck`, `protocolSpec`, `protocol`: stages and full public-coin interactive proof protocol.

## Main results

* `Cslib.Interactive.GameArithmetization.valCfg_bool`: exact agreement with the Boolean game
  value on `{0, 1}^s`.
* `Cslib.Interactive.GameArithmetization.valStep_deg_m`, `valStep_deg_x`, `valCfg_deg_x`,
  `valStep_deg_y`: uniform `(2, 4, 6)` univariate degree bounds independent of `c`.
* `Cslib.Interactive.GameArithmetization.moveRound_complete`, `moveRound_rbrSound`,
  `stepRound_complete`, `stepRound_rbrSound`, `divStep_complete`, `divStep_rbrSound`,
  `baseCheck_complete`, `baseCheck_rbrSound`: component completeness and round-by-round soundness.
* `Cslib.Interactive.GameArithmetization.protocol_complete`: perfect completeness in
  `World.plain`.
* `Cslib.Interactive.GameArithmetization.protocol_sound`: soundness bound
  `c * (6 * s + 2) / |F|` against all adaptive randomized prover strategies in `World.plain`.

## References

* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [A. Shen, *IP = SPACE: Simplified Proof*][Shen1992]
-/

@[expose] public section

namespace Cslib.Interactive

open scoped BigOperators ENNReal
open Spec

/-! ### Univariate degree bounds and game arithmetization -/

/-- A function `f : F → F` has univariate degree at most `d` when it is represented by a
polynomial `P ∈ F[X]` of degree at most `d`. -/
def HasUnivariateDegLe {F : Type} [CommSemiring F] (d : ℕ) (f : F → F) : Prop :=
  ∃ P : Polynomial F, P.natDegree ≤ d ∧ ∀ u : F, P.eval u = f u

/-- Constant functions have univariate degree at most `d`. -/
theorem HasUnivariateDegLe.const {F : Type} [CommSemiring F] (d : ℕ) (c : F) :
    HasUnivariateDegLe d (fun _ => c) :=
  ⟨Polynomial.C c, by simp, fun _ => by simp⟩

/-- The identity function has univariate degree at most `d` for `1 ≤ d`. -/
theorem HasUnivariateDegLe.id {F : Type} [CommSemiring F] {d : ℕ} (hd : 1 ≤ d) :
    HasUnivariateDegLe d (fun u : F => u) :=
  ⟨Polynomial.X, Polynomial.natDegree_X_le.trans hd, fun _ => by simp⟩

/-- Univariate degree bounds are monotone in `d`. -/
theorem HasUnivariateDegLe.mono {F : Type} [CommSemiring F] {d₁ d₂ : ℕ} {f : F → F}
    (h : HasUnivariateDegLe d₁ f) (hle : d₁ ≤ d₂) : HasUnivariateDegLe d₂ f :=
  let ⟨P, hP, hPe⟩ := h
  ⟨P, hP.trans hle, hPe⟩

/-- Sum of two functions of degree at most `d` has degree at most `d`. -/
theorem HasUnivariateDegLe.add {F : Type} [CommSemiring F] {d : ℕ} {f g : F → F}
    (hf : HasUnivariateDegLe d f) (hg : HasUnivariateDegLe d g) :
    HasUnivariateDegLe d (fun u => f u + g u) := by
  rcases hf with ⟨P, hP, hPe⟩
  rcases hg with ⟨Q, hQ, hQe⟩
  exact ⟨P + Q, (Polynomial.natDegree_add_le P Q).trans (max_le hP hQ),
    fun u => by simp [hPe u, hQe u]⟩

/-- Difference of two functions of degree at most `d` has degree at most `d`. -/
theorem HasUnivariateDegLe.sub {F : Type} [CommRing F] {d : ℕ} {f g : F → F}
    (hf : HasUnivariateDegLe d f) (hg : HasUnivariateDegLe d g) :
    HasUnivariateDegLe d (fun u => f u - g u) := by
  rcases hf with ⟨P, hP, hPe⟩
  rcases hg with ⟨Q, hQ, hQe⟩
  exact ⟨P - Q, (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ),
    fun u => by simp [hPe u, hQe u]⟩

/-- Product of functions of degrees at most `d₁` and `d₂` has degree at most `d₁ + d₂`. -/
theorem HasUnivariateDegLe.mul {F : Type} [CommSemiring F] {d₁ d₂ : ℕ} {f g : F → F}
    (hf : HasUnivariateDegLe d₁ f) (hg : HasUnivariateDegLe d₂ g) :
    HasUnivariateDegLe (d₁ + d₂) (fun u => f u * g u) := by
  rcases hf with ⟨P, hP, hPe⟩
  rcases hg with ⟨Q, hQ, hQe⟩
  exact ⟨P * Q, Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP hQ),
    fun u => by simp [hPe u, hQe u]⟩

/-- Quadratic-transition game arithmetization: a two-player game on `s`-bit configurations
(`0 < s`) with binary move `m ∈ Bool`, transition rule `nextCfg m x`, terminal winning bit
`x ⟨0, hs⟩` at horizon `c = 0`, and a transition predicate `tPoly m x y` over `F` agreeing with
`y = nextCfg m x` on `{0, 1}` and having univariate degree at most `2` in each individual
variable `m`, `x_i`, and `y_j`. -/
structure GameArithmetization (F : Type) [Field F] (s : ℕ) where
  /-- Nonempty configuration width (`x ⟨0, hs⟩` is the terminal winning bit). -/
  hs : 0 < s
  /-- Deterministic transition function on Boolean configurations. -/
  nextCfg : Bool → (Fin s → Bool) → (Fin s → Bool)
  /-- Arithmetized transition predicate `t(m, x, y)` over `F`. -/
  tPoly : F → (Fin s → F) → (Fin s → F) → F
  /-- Agreement with `1` iff `y = nextCfg m x` on Boolean inputs. -/
  tPoly_bool : ∀ (m : Bool) (x y : Fin s → Bool),
    tPoly (if m then 1 else 0) (fun i => if x i then 1 else 0) (fun i => if y i then 1 else 0) =
      if y = nextCfg m x then 1 else 0
  /-- `t(m, x, y)` has univariate degree `≤ 2` in `m`. -/
  tPoly_deg_m : ∀ x y, HasUnivariateDegLe 2 (fun m => tPoly m x y)
  /-- `t(m, x, y)` has univariate degree `≤ 2` in each coordinate `x_i`. -/
  tPoly_deg_x : ∀ m x y i, HasUnivariateDegLe 2 (fun u => tPoly m (Function.update x i u) y)
  /-- `t(m, x, y)` has univariate degree `≤ 2` in each coordinate `y_j`. -/
  tPoly_deg_y : ∀ m x y j, HasUnivariateDegLe 2 (fun u => tPoly m x (Function.update y j u))

section Arithmetization

variable {F : Type} [Field F] {s : ℕ}

/-- Exact Boolean game value `V_c(x) ∈ Bool`: at `c = 0`, `x ⟨0, G.hs⟩`; at `c + 1`, the active
player wins iff some move `m ∈ {false, true}` leads to a losing position for the opponent. -/
def GameArithmetization.boolValCfg (G : GameArithmetization F s) : ℕ → (Fin s → Bool) → Bool
  | 0, x => x ⟨0, G.hs⟩
  | c + 1, x => !(G.boolValCfg c (G.nextCfg false x) && G.boolValCfg c (G.nextCfg true x))

mutual
  /-- Arithmetized game-value function `V_c(x)`. -/
  def GameArithmetization.valCfg (G : GameArithmetization F s) : ℕ → (Fin s → F) → F
    | 0, x => x ⟨0, G.hs⟩
    | c + 1, x =>
        1 - G.valStep c 0 x s (fun _ => 0) * G.valStep c 1 x s (fun _ => 0)

  /-- Intermediate sum-check function `V_c(m, x, r, y)` where `r` is the number of remaining
  uninstantiated suffix coordinates of `y` summed over `{0, 1}`. -/
  def GameArithmetization.valStep (G : GameArithmetization F s) :
      ℕ → F → (Fin s → F) → ℕ → (Fin s → F) → F
    | c, m, x, 0, y => G.valCfg c y * G.tPoly m x y
    | c, m, x, r + 1, y =>
        if hr : r < s then
          let idx : Fin s := ⟨s - 1 - r, by omega⟩
          G.valStep c m x r (Function.update y idx 0) +
          G.valStep c m x r (Function.update y idx 1)
        else 0
end

private lemma GameArithmetization.valStep_bool_sum (G : GameArithmetization F s)
    (c : ℕ) (m : F) (x : Fin s → F) :
    ∀ r ≤ s, ∀ y : Fin s → F,
      G.valStep c m x r y =
        ∑ b : Fin r → Bool,
          G.valCfg c (fun i =>
            if hi : i.val < s - r then y i
            else if b ⟨i.val - (s - r), by omega⟩ then 1 else 0) *
          G.tPoly m x (fun i =>
            if hi : i.val < s - r then y i
            else if b ⟨i.val - (s - r), by omega⟩ then 1 else 0) := by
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
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    have hvec (b0 : Bool) (b : Fin r → Bool) :
        (fun i : Fin s =>
          if hi : i.val < s - r then
            Function.update y ⟨s - 1 - r, by omega⟩ (if b0 then (1 : F) else 0) i
          else if b ⟨i.val - (s - r), by omega⟩ then 1 else 0) =
        (fun i : Fin s =>
          if hi : i.val < s - (r + 1) then y i
          else if Fin.cons (α := fun _ => Bool) b0 b
              (⟨i.val - (s - (r + 1)), by omega⟩ : Fin (r + 1)) then 1 else 0) := by
      funext i
      by_cases h1 : i.val < s - (r + 1)
      · have h2 : i.val < s - r := by omega
        have hne : i ≠ ⟨s - 1 - r, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [h1, h2, Function.update_of_ne hne]
      · by_cases h2 : i.val < s - r
        · have heq : i = ⟨s - 1 - r, by omega⟩ := Fin.ext (by dsimp only; omega)
          have h0 : (⟨i.val - (s - (r + 1)), by omega⟩ : Fin (r + 1)) = 0 := by
            ext; simp only [Fin.val_zero]; omega
          simp only [h1, h2, ↓reduceDIte]
          rw [h0, Fin.cons_zero, heq, Function.update_self]
        · have hsucc : (⟨i.val - (s - (r + 1)), by omega⟩ : Fin (r + 1)) =
              Fin.succ ⟨i.val - (s - r), by omega⟩ := by
            ext; simp only [Fin.val_succ]; omega
          simp only [h1, h2, ↓reduceDIte]
          rw [hsucc, Fin.cons_succ]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hv := hvec false b
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      simp only [Fin.consEquiv_apply]
      exact congrArg (fun v => G.valCfg c v * G.tPoly m x v) hv
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hv := hvec true b
      simp only [↓reduceIte] at hv
      simp only [Fin.consEquiv_apply]
      exact congrArg (fun v => G.valCfg c v * G.tPoly m x v) hv

/-- **Boolean agreement of game arithmetization**: on every Boolean configuration
`x : Fin s → Bool` and move counter `c`, `G.valCfg c` agrees with `G.boolValCfg c x`. -/
theorem GameArithmetization.valCfg_bool (G : GameArithmetization F s) (c : ℕ)
    (x : Fin s → Bool) :
    G.valCfg c (fun i => if x i then 1 else 0) = if G.boolValCfg c x then 1 else 0 := by
  induction c generalizing x with
  | zero => rw [GameArithmetization.valCfg, GameArithmetization.boolValCfg]
  | succ c ih =>
    have hstep (b : Bool) :
        G.valStep c (if b then 1 else 0) (fun i => if x i then 1 else 0) s (fun _ => 0) =
          if G.boolValCfg c (G.nextCfg b x) then 1 else 0 := by
      rw [G.valStep_bool_sum c _ _ s le_rfl (fun _ => 0)]
      have hrew (y : Fin s → Bool) :
          (fun i : Fin s => if hi : i.val < s - s then (0 : F)
            else if y ⟨i.val - (s - s), by omega⟩ then 1 else 0) =
          fun i => if y i then 1 else 0 := by
        funext i; simp
      simp_rw [hrew, G.tPoly_bool]
      rw [Finset.sum_eq_single (G.nextCfg b x)]
      · simp [ih]
      · intro y _ hne; simp [hne]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    rw [GameArithmetization.valCfg]
    have hf := hstep false
    have ht := hstep true
    simp only [Bool.false_eq_true, ↓reduceIte] at hf
    simp only [↓reduceIte] at ht
    rw [hf, ht, GameArithmetization.boolValCfg]
    cases G.boolValCfg c (G.nextCfg false x) <;>
      cases G.boolValCfg c (G.nextCfg true x) <;> simp

/-- **Uniform degree bound in `m` (`≤ 2`)**: for every `c` and `r`, `V_c(m, x, r, y)` has
univariate degree at most `2` in `m`. -/
theorem GameArithmetization.valStep_deg_m (G : GameArithmetization F s)
    (c r : ℕ) (x y : Fin s → F) :
    HasUnivariateDegLe 2 (fun m => G.valStep c m x r y) := by
  induction r generalizing y with
  | zero =>
    simpa [GameArithmetization.valStep] using
      (HasUnivariateDegLe.const 0 (G.valCfg c y)).mul (G.tPoly_deg_m x y)
  | succ r ih =>
    by_cases hr : r < s
    · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
      exact (ih _).add (ih _)
    · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
      exact HasUnivariateDegLe.const 2 0

/-- **Uniform degree bound in `x_i` (`≤ 2`)**: for every `c` and `r`, `V_c(m, x, r, y)` has
univariate degree at most `2` in each coordinate `x_i`. -/
theorem GameArithmetization.valStep_deg_x (G : GameArithmetization F s)
    (c r : ℕ) (m : F) (x y : Fin s → F) (i : Fin s) :
    HasUnivariateDegLe 2 (fun u => G.valStep c m (Function.update x i u) r y) := by
  induction r generalizing y with
  | zero =>
    simpa [GameArithmetization.valStep] using
      (HasUnivariateDegLe.const 0 (G.valCfg c y)).mul (G.tPoly_deg_x m x y i)
  | succ r ih =>
    by_cases hr : r < s
    · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
      exact (ih _).add (ih _)
    · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
      exact HasUnivariateDegLe.const 2 0

/-- **Uniform degree bound in `V_c(x)` (`≤ 4`)**: for every move horizon `c`, `V_c(x)` has
univariate degree at most `4` in each coordinate `x_i`. -/
theorem GameArithmetization.valCfg_deg_x (G : GameArithmetization F s)
    (c : ℕ) (x : Fin s → F) (i : Fin s) :
    HasUnivariateDegLe 4 (fun u => G.valCfg c (Function.update x i u)) := by
  cases c with
  | zero =>
    by_cases hi : ⟨0, G.hs⟩ = i
    · subst hi
      simpa [GameArithmetization.valCfg] using HasUnivariateDegLe.id (d := 4) (by omega)
    · simpa [GameArithmetization.valCfg, Function.update_of_ne hi] using
        HasUnivariateDegLe.const 4 (x ⟨0, G.hs⟩)
  | succ c =>
    simp only [GameArithmetization.valCfg]
    exact (HasUnivariateDegLe.const 4 1).sub
      ((G.valStep_deg_x c s 0 x (fun _ => 0) i).mul
        (G.valStep_deg_x c s 1 x (fun _ => 0) i))

/-- **Uniform degree bound in `y_j` (`≤ 6`)**: for every `c`, `r`, and coordinate `j`,
`V_c(m, x, r, y)` has univariate degree at most `6` in `y_j`. -/
theorem GameArithmetization.valStep_deg_y (G : GameArithmetization F s)
    (c : ℕ) (m : F) (x : Fin s → F) (r : ℕ) (y : Fin s → F) (j : Fin s) :
    HasUnivariateDegLe 6 (fun u => G.valStep c m x r (Function.update y j u)) := by
  induction r generalizing y with
  | zero =>
    simpa [GameArithmetization.valStep] using
      (G.valCfg_deg_x c y j).mul (G.tPoly_deg_y m x y j)
  | succ r ih =>
    by_cases hr : r < s
    · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
      let idx : Fin s := ⟨s - 1 - r, by omega⟩
      by_cases hji : j = idx
      · subst hji
        have hidem : ∀ u : F,
            G.valStep c m x r (Function.update (Function.update y idx u) idx 0) +
            G.valStep c m x r (Function.update (Function.update y idx u) idx 1) =
            G.valStep c m x r (Function.update y idx 0) +
            G.valStep c m x r (Function.update y idx 1) := fun u => by
          simp only [Function.update_idem]
        simpa only [idx, hidem] using HasUnivariateDegLe.const 6
          (G.valStep c m x r (Function.update y idx 0) +
            G.valStep c m x r (Function.update y idx 1))
      · have hcomm (v u : F) :
            Function.update (Function.update y j u) idx v =
            Function.update (Function.update y idx v) j u :=
          Function.update_comm hji u v y
        exact HasUnivariateDegLe.add
          (by simpa only [idx, hcomm] using ih (Function.update y idx 0))
          (by simpa only [idx, hcomm] using ih (Function.update y idx 1))
    · simp only [GameArithmetization.valStep, hr, ↓reduceDIte]
      exact HasUnivariateDegLe.const 6 0

private theorem GameArithmetization.valStep_sub_eq (G : GameArithmetization F s)
    (c : ℕ) (m : F) (x y : Fin s → F) {i : ℕ} (hi : i < s) :
    G.valStep c m x (s - i) y =
      G.valStep c m x (s - (i + 1)) (Function.update y ⟨i, hi⟩ 0) +
      G.valStep c m x (s - (i + 1)) (Function.update y ⟨i, hi⟩ 1) := by
  have h1 : s - i = (s - (i + 1)) + 1 := by omega
  have h2 : s - (i + 1) < s := by omega
  have hidx : (⟨s - 1 - (s - (i + 1)), by omega⟩ : Fin s) = ⟨i, hi⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [h1, GameArithmetization.valStep, dite_eq_left h2, hidx]

end Arithmetization

/-! ### Interactive proof protocol via `Cslib.Interactive` -/

/-- A game-value claim at some move horizon: either an active claim `V_c(cfg) = value`, or
`accepted` after an earlier transition-check short-circuit (`t(m, x, y) = 0` and `v = 0`). -/
inductive GameClaim (F : Type) (s : ℕ) where
  /-- Active claim that `G.valCfg c cfg = value`. -/
  | active (cfg : Fin s → F) (value : F)
  /-- Already accepted early at a zero transition factor. -/
  | accepted

/-- An intermediate sum-check claim: either an active claim `V_c(move, cfg, r, next) = value`,
or `accepted` propagated from an earlier short-circuit. -/
inductive StepClaim (F : Type) (s : ℕ) where
  /-- Active claim that `G.valStep c move cfg r next = value`. -/
  | active (move : F) (cfg : Fin s → F) (next : Fin s → F) (value : F)
  /-- Already accepted early. -/
  | accepted

section Protocol

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {s : ℕ}

/-- The relation at move horizon `c`: `.accepted` always holds, and `.active x v` holds when
`G.valCfg c x = v`. There is no witness. -/
def GameArithmetization.cfgRel (G : GameArithmetization F s) (c : ℕ) :
    GameClaim F s → Unit → Prop
  | .active x v, _ => G.valCfg c x = v
  | .accepted, _ => True

/-- The intermediate sum-check relation at `(c, r)`: `.accepted` always holds, and
`.active m x y v` holds when `G.valStep c m x r y = v`. -/
def GameArithmetization.stepRel (G : GameArithmetization F s) (c r : ℕ) :
    StepClaim F s → Unit → Prop
  | .active m x y v, _ => G.valStep c m x r y = v
  | .accepted, _ => True

/-- Move-selection round reducing `cfgRel (c + 1)` to `stepRel c s`: the prover sends a
degree-`≤ 2` polynomial `P` representing `m ↦ V_c(m, x, s, 0)`, the verifier checks
`1 - P(0) P(1) = v` and draws a uniform move challenge `m : F`. -/
noncomputable def GameArithmetization.moveRound (G : GameArithmetization F s) (c : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (Sumcheck.roundSpec F)
      (GameClaim F s) Unit (StepClaim F s) Unit where
  prover cl _ :=
    match cl with
    | .accepted =>
      pure (show ProbOracleComp OracleSpec.empty
          (Polynomial F × (F → ProbOracleComp OracleSpec.empty _)) from
        pure (0, fun _ => pure (.accepted, ())))
    | .active x _ =>
      let P := Classical.choose (G.valStep_deg_m c s x (fun _ => 0))
      pure (show ProbOracleComp OracleSpec.empty
          (Polynomial F × (F → ProbOracleComp OracleSpec.empty _)) from
        pure (P, fun m => pure (.active m x (fun _ => 0) (P.eval m), ())))
  verifier :=
    { samplers := (ProbComp.uniform F, ())
      decide := fun cl r => do
        let P ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (Sumcheck.roundSpec F))
          (.inr (.inl ()))
        return match cl with
          | .accepted => some .accepted
          | .active x v =>
            if P.natDegree ≤ 2 ∧ 1 - P.eval 0 * P.eval 1 = v then
              some (.active r.1 x (fun _ => 0) (P.eval r.1))
            else none }

/-- Sum-check round `i` (`i < s`) reducing `stepRel c (s - i)` to `stepRel c (s - (i + 1))`:
the prover sends a degree-`≤ 6` polynomial `P` for coordinate `i` of `y`, the verifier checks
`P(0) + P(1) = v` and draws a uniform field element `u : F`. -/
noncomputable def GameArithmetization.stepRound (G : GameArithmetization F s) (c i : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (Sumcheck.roundSpec F)
      (StepClaim F s) Unit (StepClaim F s) Unit where
  prover cl _ :=
    match cl with
    | .accepted =>
      pure (show ProbOracleComp OracleSpec.empty
          (Polynomial F × (F → ProbOracleComp OracleSpec.empty _)) from
        pure (0, fun _ => pure (.accepted, ())))
    | .active m x y _ =>
      if hi : i < s then
        let P := Classical.choose (G.valStep_deg_y c m x (s - (i + 1)) y ⟨i, hi⟩)
        pure (show ProbOracleComp OracleSpec.empty
            (Polynomial F × (F → ProbOracleComp OracleSpec.empty _)) from
          pure (P, fun u => pure (.active m x (Function.update y ⟨i, hi⟩ u) (P.eval u), ())))
      else
        pure (show ProbOracleComp OracleSpec.empty
            (Polynomial F × (F → ProbOracleComp OracleSpec.empty _)) from
          pure (0, fun _ => pure (.accepted, ())))
  verifier :=
    { samplers := (ProbComp.uniform F, ())
      decide := fun cl r => do
        let P ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (Sumcheck.roundSpec F))
          (.inr (.inl ()))
        return match cl with
          | .accepted => some .accepted
          | .active m x y v =>
            if hi : i < s then
              if Sumcheck.accepts 6 v P then
                some (.active m x (Function.update y ⟨i, hi⟩ r.1) (P.eval r.1))
              else none
            else none }

omit [Fintype F] in
/-- Zero-round transition division reducing `stepRel c 0` to `cfgRel c`: divides by `t(m, x, y)`
when nonzero, or short-circuits to `.accepted` when `t(m, x, y) = 0` and `v = 0`. -/
def GameArithmetization.divStep (G : GameArithmetization F s) :
    Reduction OracleSpec.empty OracleSpec.empty []
      (StepClaim F s) Unit (GameClaim F s) Unit where
  prover cl _ :=
    pure (match cl with
      | .accepted => .accepted
      | .active m x y v =>
        if G.tPoly m x y = 0 then .accepted
        else .active y (v * (G.tPoly m x y)⁻¹), ())
  verifier :=
    { samplers := ()
      decide := fun cl _ =>
        pure (match cl with
          | .accepted => some .accepted
          | .active m x y v =>
            if G.tPoly m x y = 0 then
              if v = 0 then some .accepted else none
            else
              some (.active y (v * (G.tPoly m x y)⁻¹))) }

/-- One full move-horizon reduction from `cfgRel (c + 1)` to `cfgRel c`: a move round, `s`
sum-check rounds, and transition division. -/
noncomputable def GameArithmetization.horizonStep (G : GameArithmetization F s) (c : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty
      (Sumcheck.roundSpec F ++ iterSpec (fun _ => Sumcheck.roundSpec F) s ++ [])
      (GameClaim F s) Unit (GameClaim F s) Unit :=
  ((G.moveRound c).append
    (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F)
      (S := fun _ => StepClaim F s) (W := fun _ => Unit)
      (G.stepRound c) s)).append G.divStep

omit [Fintype F] in
/-- Zero-round terminal check at horizon `0`: verifies `v = x ⟨0, G.hs⟩` on an active claim. -/
def GameArithmetization.baseCheck (G : GameArithmetization F s) :
    Reduction OracleSpec.empty OracleSpec.empty [] (GameClaim F s) Unit Unit Unit where
  prover _ _ := pure ((), ())
  verifier :=
    { samplers := ()
      decide := fun cl _ =>
        pure (match cl with
          | .accepted => some ()
          | .active x v => if v = x ⟨0, G.hs⟩ then some () else none) }

/-- The protocol specification for `c` move-horizon steps followed by `baseCheck`. -/
abbrev GameArithmetization.protocolSpec (F : Type) [Semiring F] (s c : ℕ) : Spec :=
  iterSpec (fun _ => Sumcheck.roundSpec F ++ iterSpec (fun _ => Sumcheck.roundSpec F) s ++ []) c ++
    []

/-- **Interactive proof protocol for horizon-`c` game value claims**: `c` horizon steps followed
by the terminal base check. -/
noncomputable def GameArithmetization.protocol (G : GameArithmetization F s) (c : ℕ) :
    Reduction OracleSpec.empty OracleSpec.empty (GameArithmetization.protocolSpec F s c)
      (GameClaim F s) Unit Unit Unit :=
  (Reduction.iterate
    (s := fun _ => Sumcheck.roundSpec F ++ iterSpec (fun _ => Sumcheck.roundSpec F) s ++ [])
    (S := fun _ => GameClaim F s) (W := fun _ => Unit)
    (fun i => G.horizonStep (c - 1 - i)) c).append G.baseCheck

/-! ### Component completeness and round-by-round soundness -/

/-- The move round is perfectly complete. -/
theorem GameArithmetization.moveRound_complete (G : GameArithmetization F s) (c : ℕ) :
    (G.moveRound c).Complete World.plain (G.cfgRel (c + 1)) (G.stepRel c s) 0 := by
  intro cl _ hcl
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  cases cl with
  | accepted =>
    simp only [GameArithmetization.moveRound, runStrategy, plainLaw_bind, plainLaw_pure,
      plainLaw_sample, PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    refine Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ⟨rfl, trivial⟩)
  | active x v =>
    simp only [GameArithmetization.moveRound, runStrategy, plainLaw_bind, plainLaw_pure,
      plainLaw_sample, PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    have hspec := Classical.choose_spec (G.valStep_deg_m c s x (fun _ => 0))
    have hacc : (Classical.choose (G.valStep_deg_m c s x (fun _ => 0))).natDegree ≤ 2 ∧
        1 - (Classical.choose (G.valStep_deg_m c s x (fun _ => 0))).eval 0 *
          (Classical.choose (G.valStep_deg_m c s x (fun _ => 0))).eval 1 = v := by
      refine ⟨hspec.1, ?_⟩
      dsimp only at hspec
      rw [hspec.2 0, hspec.2 1, ← GameArithmetization.valCfg]
      exact hcl
    refine Probability.PMF.tsum_mul_le_of_forall_le _ fun m => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <|
        ite_eq_right fun h => h ⟨ite_eq_left hacc, (hspec.2 m).symm⟩

/-- The move round is round-by-round sound with error `2 / |F|`. -/
theorem GameArithmetization.moveRound_rbrSound (G : GameArithmetization F s) (c : ℕ) :
    (G.moveRound c).verifier.RbrSound (language (G.cfgRel (c + 1))) (language (G.stepRel c s))
      ((2 : ℝ≥0∞) / Fintype.card F, ()) := by
  let Q (x : Fin s → F) := Classical.choose (G.valStep_deg_m c s x (fun _ => 0))
  have hQ (x : Fin s → F) := Classical.choose_spec (G.valStep_deg_m c s x (fun _ => 0))
  refine ⟨fun cl p => match cl with
    | .accepted => True
    | .active x v => match p with
      | none => G.valCfg (c + 1) x = v
      | some (P, none) => P.natDegree ≤ 2 ∧ 1 - P.eval 0 * P.eval 1 = v ∧ P = Q x
      | some (P, some (m, _)) =>
        P.natDegree ≤ 2 ∧ 1 - P.eval 0 * P.eval 1 = v ∧ P.eval m = (Q x).eval m,
    fun cl hcl h => by
      cases cl with
      | accepted => exact hcl ⟨(), trivial⟩
      | active x v => exact hcl ⟨(), h⟩,
    fun cl => ?_⟩
  cases cl with
  | accepted =>
    exact ⟨fun hS => (hS trivial).elim, fun _ => ⟨fun hS => (hS trivial).elim,
      fun _ hS => (hS trivial).elim⟩⟩
  | active x v =>
    refine ⟨fun hS P ⟨_, hval, hPQ⟩ => hS ?_, fun P => ⟨?_, fun m hS ⟨y, ⟨_, hy⟩, hout⟩ => ?_⟩⟩
    · change G.valCfg (c + 1) x = v
      have h0 : (Q x).eval 0 = G.valStep c 0 x s (fun _ => 0) := (hQ x).2 0
      have h1 : (Q x).eval 1 = G.valStep c 1 x s (fun _ => 0) := (hQ x).2 1
      rw [GameArithmetization.valCfg, ← h0, ← h1, ← hPQ]
      exact hval
    · intro hS
      change (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure
        {m | P.natDegree ≤ 2 ∧ 1 - P.eval 0 * P.eval 1 = v ∧ P.eval m = (Q x).eval m} ≤
          (2 : ℝ≥0∞) / Fintype.card F
      by_cases hacc : P.natDegree ≤ 2 ∧ 1 - P.eval 0 * P.eval 1 = v
      · rw [ProbComp.eval_uniform]
        exact Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
          (fun h => hS ⟨hacc.1, hacc.2, h⟩) hacc.1 (hQ x).1 fun _ hm => hm.2.2
      · have hempty :
            {m : F | P.natDegree ≤ 2 ∧ 1 - P.eval 0 * P.eval 1 = v ∧ P.eval m = (Q x).eval m} =
              ∅ := by
          ext m
          exact ⟨fun ⟨h1, h2, _⟩ => hacc ⟨h1, h2⟩, False.elim⟩
        simp [hempty]
    · change (if P.natDegree ≤ 2 ∧ 1 - P.eval 0 * P.eval 1 = v then
          some (.active m x (fun _ => 0) (P.eval m)) else none) = some y at hout
      split_ifs at hout with hacc
      obtain rfl := Option.some.inj hout
      exact hS ⟨hacc.1, hacc.2, hy.symm.trans ((hQ x).2 m).symm⟩

/-- Sum-check round `i < s` is perfectly complete. -/
theorem GameArithmetization.stepRound_complete (G : GameArithmetization F s) (c : ℕ)
    {i : ℕ} (hi : i < s) :
    (G.stepRound c i).Complete World.plain (G.stepRel c (s - i)) (G.stepRel c (s - (i + 1))) 0 := by
  intro cl _ hcl
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  cases cl with
  | accepted =>
    simp only [GameArithmetization.stepRound, runStrategy, plainLaw_bind, plainLaw_pure,
      plainLaw_sample, PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    refine Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ⟨rfl, trivial⟩)
  | active m x y v =>
    simp only [GameArithmetization.stepRound, hi, ↓reduceDIte, runStrategy, plainLaw_bind,
      plainLaw_pure, plainLaw_sample, PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    have hspec := Classical.choose_spec (G.valStep_deg_y c m x (s - (i + 1)) y ⟨i, hi⟩)
    have hacc : Sumcheck.accepts 6 v
        (Classical.choose (G.valStep_deg_y c m x (s - (i + 1)) y ⟨i, hi⟩)) := by
      refine ⟨hspec.1, ?_⟩
      rw [hspec.2 0, hspec.2 1, ← G.valStep_sub_eq c m x y hi]
      exact hcl
    refine Probability.PMF.tsum_mul_le_of_forall_le _ fun u => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <|
        ite_eq_right fun h => h ⟨ite_eq_left hacc, (hspec.2 u).symm⟩

/-- Sum-check round `i < s` is round-by-round sound with error `6 / |F|`. -/
theorem GameArithmetization.stepRound_rbrSound (G : GameArithmetization F s) (c : ℕ)
    {i : ℕ} (hi : i < s) :
    (G.stepRound c i).verifier.RbrSound
      (language (G.stepRel c (s - i))) (language (G.stepRel c (s - (i + 1))))
      ((6 : ℝ≥0∞) / Fintype.card F, ()) := by
  let Q (m : F) (x y : Fin s → F) :=
    Classical.choose (G.valStep_deg_y c m x (s - (i + 1)) y ⟨i, hi⟩)
  have hQ (m : F) (x y : Fin s → F) :=
    Classical.choose_spec (G.valStep_deg_y c m x (s - (i + 1)) y ⟨i, hi⟩)
  refine ⟨fun cl p => match cl with
    | .accepted => True
    | .active m x y v => match p with
      | none => G.valStep c m x (s - i) y = v
      | some (P, none) => Sumcheck.accepts 6 v P ∧ P = Q m x y
      | some (P, some (u, _)) => Sumcheck.accepts 6 v P ∧ P.eval u = (Q m x y).eval u,
    fun cl hcl h => by
      cases cl with
      | accepted => exact hcl ⟨(), trivial⟩
      | active m x y v => exact hcl ⟨(), h⟩,
    fun cl => ?_⟩
  cases cl with
  | accepted =>
    exact ⟨fun hS => (hS trivial).elim, fun _ => ⟨fun hS => (hS trivial).elim,
      fun _ hS => (hS trivial).elim⟩⟩
  | active m x y v =>
    refine ⟨fun hS P ⟨hacc, hPQ⟩ => hS ?_, fun P => ⟨?_, fun u hS ⟨y', ⟨_, hy'⟩, hout⟩ => ?_⟩⟩
    · change G.valStep c m x (s - i) y = v
      have h0 : (Q m x y).eval 0 = G.valStep c m x (s - (i + 1)) (Function.update y ⟨i, hi⟩ 0) :=
        (hQ m x y).2 0
      have h1 : (Q m x y).eval 1 = G.valStep c m x (s - (i + 1)) (Function.update y ⟨i, hi⟩ 1) :=
        (hQ m x y).2 1
      rw [G.valStep_sub_eq c m x y hi, ← h0, ← h1, ← hPQ]
      exact hacc.2
    · intro hS
      change (ProbComp.eval (ProbComp.uniform F)).toOuterMeasure
        {u | Sumcheck.accepts 6 v P ∧ P.eval u = (Q m x y).eval u} ≤
          (6 : ℝ≥0∞) / Fintype.card F
      by_cases hacc : Sumcheck.accepts 6 v P
      · rw [ProbComp.eval_uniform]
        exact Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
          (fun h => hS ⟨hacc, h⟩) hacc.1 (hQ m x y).1 fun _ hu => hu.2
      · simp [hacc]
    · change (if hi' : i < s then
          if Sumcheck.accepts 6 v P then
            some (.active m x (Function.update y ⟨i, hi'⟩ u) (P.eval u))
          else none else none) = some y' at hout
      rw [dite_eq_left hi] at hout
      split_ifs at hout with hacc
      obtain rfl := Option.some.inj hout
      exact hS ⟨hacc, hy'.symm.trans ((hQ m x y).2 u).symm⟩

omit [Fintype F] in
/-- Transition division is perfectly complete. -/
theorem GameArithmetization.divStep_complete (G : GameArithmetization F s) (c : ℕ) :
    G.divStep.Complete World.plain (G.stepRel c 0) (G.cfgRel c) 0 := by
  intro cl _ hcl
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [GameArithmetization.divStep, runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
  cases cl with
  | accepted => exact ⟨rfl, trivial⟩
  | active m x y v =>
    simp only [GameArithmetization.stepRel, GameArithmetization.valStep] at hcl
    by_cases ht : G.tPoly m x y = 0
    · have hv : v = 0 := by simpa [ht] using hcl.symm
      exact ⟨by simp [Verifier.outputOn, ht, hv]; rfl,
        by simp [ht, GameArithmetization.cfgRel]⟩
    · refine ⟨by simp [Verifier.outputOn, ht]; rfl, ?_⟩
      simp only [ht, ↓reduceIte, GameArithmetization.cfgRel]
      rw [← hcl, mul_inv_cancel_right₀ ht]

omit [Fintype F] in
/-- Transition division is round-by-round sound without error. -/
theorem GameArithmetization.divStep_rbrSound (G : GameArithmetization F s) (c : ℕ) :
    G.divStep.verifier.RbrSound (language (G.stepRel c 0)) (language (G.cfgRel c)) () := by
  refine ⟨fun cl _ => cl ∈ language (G.stepRel c 0), fun _ hcl h => hcl h,
    fun cl hS ⟨y', ⟨_, hy'⟩, hout⟩ => hS ?_⟩
  cases cl with
  | accepted => exact ⟨(), trivial⟩
  | active m x y v =>
    change (if G.tPoly m x y = 0 then if v = 0 then some .accepted else none
      else some (.active y (v * (G.tPoly m x y)⁻¹))) = some y' at hout
    by_cases ht : G.tPoly m x y = 0
    · simp only [ht, ↓reduceIte] at hout
      split_ifs at hout with hv
      exact ⟨(), by simp [GameArithmetization.stepRel, GameArithmetization.valStep, ht, hv]⟩
    · simp only [ht, ↓reduceIte] at hout
      obtain rfl := Option.some.inj hout
      refine ⟨(), ?_⟩
      simp only [GameArithmetization.stepRel, GameArithmetization.valStep]
      change G.valCfg c y = v * (G.tPoly m x y)⁻¹ at hy'
      rw [hy', inv_mul_cancel_right₀ ht]

omit [Fintype F] in
/-- The terminal base check is perfectly complete. -/
theorem GameArithmetization.baseCheck_complete (G : GameArithmetization F s) :
    G.baseCheck.Complete World.plain (G.cfgRel 0) Accept 0 := by
  intro cl _ hcl
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [GameArithmetization.baseCheck, runStrategy, plainLaw_bind, plainLaw_pure,
    PMF.pure_bind]
  refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
  cases cl with
  | accepted => exact ⟨rfl, trivial⟩
  | active x v =>
    simp only [GameArithmetization.cfgRel, GameArithmetization.valCfg] at hcl
    exact ⟨by simp [Verifier.outputOn, hcl]; rfl, trivial⟩

omit [Fintype F] in
/-- The terminal base check is round-by-round sound without error. -/
theorem GameArithmetization.baseCheck_rbrSound (G : GameArithmetization F s) :
    G.baseCheck.verifier.RbrSound (language (G.cfgRel 0)) Set.univ () := by
  refine ⟨fun cl _ => cl ∈ language (G.cfgRel 0), fun _ hcl h => hcl h,
    fun cl hS ⟨_, _, hout⟩ => hS ?_⟩
  cases cl with
  | accepted => exact ⟨(), trivial⟩
  | active x v =>
    change (if v = x ⟨0, G.hs⟩ then some () else none) = some () at hout
    split_ifs at hout with hv
    exact ⟨(), by simp [GameArithmetization.cfgRel, GameArithmetization.valCfg, hv]⟩

/-! ### End-to-end completeness and adaptive soundness -/

private theorem GameArithmetization.horizonStep_complete (G : GameArithmetization F s) (c : ℕ) :
    (G.horizonStep c).Complete World.plain (G.cfgRel (c + 1)) (G.cfgRel c) 0 := by
  have hsteps := Reduction.Complete.iterate
    (R := G.stepRound c) (rel := fun i => G.stepRel c (s - i)) (ε := fun _ => 0) s
    fun i hi => G.stepRound_complete c hi
  simp only [Nat.sub_zero, Nat.sub_self, Finset.sum_const_zero] at hsteps
  have h := ((G.moveRound_complete c).append hsteps).append (G.divStep_complete c)
  rw [GameArithmetization.horizonStep]
  simpa only [add_zero] using h

private noncomputable abbrev horizonErrors (F : Type) [Semiring F] [Fintype F] (s : ℕ) :
    PerChallenge (fun _ => ℝ≥0∞)
      (Sumcheck.roundSpec F ++ iterSpec (fun _ => Sumcheck.roundSpec F) s ++ []) :=
  PerChallenge.append _ _
    (PerChallenge.append _ _ ((2 : ℝ≥0∞) / Fintype.card F, ())
      (PerChallenge.iterate (s := fun _ => Sumcheck.roundSpec F)
        (fun _ => ((6 : ℝ≥0∞) / Fintype.card F, ())) s))
    ()

private theorem GameArithmetization.horizonStep_rbrSound (G : GameArithmetization F s) (c : ℕ) :
    (G.horizonStep c).verifier.RbrSound (language (G.cfgRel (c + 1))) (language (G.cfgRel c))
      (horizonErrors F s) := by
  have hsteps := Verifier.RbrSound.iterate
    (R := G.stepRound c) (L := fun i => language (G.stepRel c (s - i)))
    (ε := fun _ => ((6 : ℝ≥0∞) / Fintype.card F, ())) s
    fun i hi => G.stepRound_rbrSound c hi
  simp only [Nat.sub_zero, Nat.sub_self] at hsteps
  exact ((G.moveRound_rbrSound c).append hsteps).append (G.divStep_rbrSound c)

/-- **Completeness of the game-arithmetization protocol**: every valid claim in `G.cfgRel c`
is accepted with probability `1` (failure probability `0`) in `World.plain`. -/
theorem GameArithmetization.protocol_complete (G : GameArithmetization F s) (c : ℕ) :
    (G.protocol c).Complete World.plain (G.cfgRel c) Accept 0 := by
  have hiter := Reduction.Complete.iterate
    (R := fun i => G.horizonStep (c - 1 - i))
    (rel := fun i => G.cfgRel (c - i)) (ε := fun _ => 0) c fun i hi => by
      have h1 : c - i = (c - 1 - i) + 1 := by omega
      have h2 : c - (i + 1) = c - 1 - i := by omega
      rw [h1, h2]
      exact G.horizonStep_complete (c - 1 - i)
  simp only [Nat.sub_zero, Nat.sub_self, Finset.sum_const_zero] at hiter
  have h := hiter.append G.baseCheck_complete
  rw [GameArithmetization.protocol]
  simpa only [add_zero] using h

/-- **Adaptive soundness of the game-arithmetization protocol**: for any false claim
`cl ∉ language (G.cfgRel c)` and any adaptive randomized prover strategy (`ProverStrategy`),
the verifier accepts in `World.plain` with probability at most `c * (6 * s + 2) / |F|`. -/
theorem GameArithmetization.protocol_sound (G : GameArithmetization F s) (c : ℕ) :
    (G.protocol c).verifier.Sound (oP := OracleSpec.empty) World.plain
      (language (G.cfgRel c)) Set.univ
      (((c * (6 * s + 2) : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  have hrbr := Verifier.RbrSound.iterate
    (R := fun i => G.horizonStep (c - 1 - i))
    (L := fun i => language (G.cfgRel (c - i)))
    (ε := fun _ => horizonErrors F s) c fun i hi => by
      have h1 : c - i = (c - 1 - i) + 1 := by omega
      have h2 : c - (i + 1) = c - 1 - i := by omega
      rw [h1, h2]
      exact G.horizonStep_rbrSound (c - 1 - i)
  simp only [Nat.sub_zero, Nat.sub_self] at hrbr
  have hsound := (hrbr.append G.baseCheck_rbrSound).sound
  have hsum : PerChallenge.sum (GameArithmetization.protocolSpec F s c)
      (PerChallenge.append _ _
        (PerChallenge.iterate (fun _ => horizonErrors F s) c) ()) =
      ((c * (6 * s + 2) : ℕ) : ℝ≥0∞) / Fintype.card F := by
    simp only [horizonErrors, PerChallenge.sum_append, PerChallenge.sum_iterate,
      PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
    ring
  rw [GameArithmetization.protocol]
  exact hsum ▸ hsound

end Protocol

end Cslib.Interactive
