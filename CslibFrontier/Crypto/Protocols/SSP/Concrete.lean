/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.SSP.Hybrid
public import CslibFrontier.Crypto.Protocols.SSP.ParFinLazy
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Concrete Security for State-Separating Proofs (`SSP`)

Lifts `CslibFrontier.Crypto.Protocols.SSP.Basic`, `CslibFrontier.Crypto.Protocols.SSP.Hybrid`,
and `CslibFrontier.Crypto.Protocols.SSP.ParFinLazy` to explicit resource-indexed
`Game.IndistinguishableWithin` bounds (`#11047`, `#8377`, `#6043`, `#4088`):

- Package combinators (`ssp_indistinguishableWithin_refl`, `_symm`, `_trans`, `_mono`) and
  concrete sequential package composition (`Machine.comp`) preserving `Game.IndistinguishableWithin`
  across both arbitrary `Within` transformers and explicit query budgets (`ssp_comp_*`);
- Concrete eager parallel composition (`SSP.parFin`) and global-setup parallel composition
  (`SSP.globalWorld`), both heterogeneous (`∑ j : Fin m, ε j ...`) and homogeneous (`m * ε ...`);
- Concrete **lazy first-touch parallel composition (`SSP.parFinLazy`)** over arbitrary
  `[DecidableEq SID]` (`ssp_parFinLazy_indistinguishableWithin_queries`), where sibling
  interference and error scale as `(b + 1) * ε` in the client's actual query budget `b` rather than
  `|SID|`.

## Main results

* `Cslib.Crypto.Protocols.SSP.ssp_indistinguishableWithin_refl`,
  `Cslib.Crypto.Protocols.SSP.ssp_indistinguishableWithin_symm`,
  `Cslib.Crypto.Protocols.SSP.ssp_indistinguishableWithin_trans`,
  `Cslib.Crypto.Protocols.SSP.ssp_indistinguishableWithin_mono`: package-level concrete
  `Game.IndistinguishableWithin` combinators.
* `Cslib.Crypto.Protocols.SSP.ssp_comp_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.SSP.ssp_comp_indistinguishableWithin_queries`: sequential package
  composition (`Machine.comp`) with zero error loss and exact query-budget transfer
  `tR κ + q * (tR κ + 1)`.
* `Cslib.Crypto.Protocols.SSP.ssp_parFin_advantage_le_sum`,
  `Cslib.Crypto.Protocols.SSP.ssp_parFin_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.SSP.ssp_parFin_const_indistinguishableWithin_queries`: concrete eager
  multi-session bounds (`∑ j, ε j ...` and homogeneous `m * ε ...`).
* `Cslib.Crypto.Protocols.SSP.isBounded_globalReduction`,
  `Cslib.Crypto.Protocols.SSP.isQueryBounded_globalDistinguisher`,
  `Cslib.Crypto.Protocols.SSP.ssp_globalWorld_advantage_le_sum`,
  `Cslib.Crypto.Protocols.SSP.ssp_globalWorld_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.SSP.ssp_globalWorld_const_indistinguishableWithin_queries`: concrete
  multi-session bounds sharing a global package `G`.
* `Cslib.Crypto.Protocols.SSP.ssp_parFinLazy_advantage_le`,
  `Cslib.Crypto.Protocols.SSP.ssp_parFinLazy_indistinguishableWithin_queries`,
  `Cslib.Crypto.Protocols.SSP.ssp_parFinLazy_fin_indistinguishableWithin_queries`: concrete lazy
  first-touch parallel composition scaling as `(b + 1) * ε` in query budget `b`, independent of
  `|SID|`.
-/

public section

namespace Cslib.Crypto.Protocols.SSP

open Cslib.Crypto UC
open scoped NNReal

variable {ιI ιJ ιE : Type} {I : ιI → Type} {J : ιJ → Type} {E : ιE → Type}

/-! ### Package-level `Game.IndistinguishableWithin` combinators & sequential composition -/

/-- Reflexivity of concrete package indistinguishability (`0` error). -/
theorem ssp_indistinguishableWithin_refl {Resource : Type*}
    (M : ℕ → Machine OracleSpec.empty E)
    (Within : ℕ → Resource → ProbOracleComp E Bool → Prop) :
    Game.IndistinguishableWithin (fun A κ => ((M κ).run A).eval)
      (fun A κ => ((M κ).run A).eval) Within (fun _ _ => 0) :=
  Game.IndistinguishableWithin.refl _ _

/-- Symmetry of concrete package indistinguishability. -/
theorem ssp_indistinguishableWithin_symm {Resource : Type*}
    {M₀ M₁ : ℕ → Machine OracleSpec.empty E}
    {Within : ℕ → Resource → ProbOracleComp E Bool → Prop} {ε : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₁ κ).run A).eval) Within ε) :
    Game.IndistinguishableWithin (fun A κ => ((M₁ κ).run A).eval)
      (fun A κ => ((M₀ κ).run A).eval) Within ε :=
  h.symm

/-- Transitivity of concrete package indistinguishability (`ε₁ + ε₂`). -/
theorem ssp_indistinguishableWithin_trans {Resource : Type*}
    {M₀ M₁ M₂ : ℕ → Machine OracleSpec.empty E}
    {Within : ℕ → Resource → ProbOracleComp E Bool → Prop} {ε₁ ε₂ : ℕ → Resource → ℝ≥0}
    (h₁ : Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₁ κ).run A).eval) Within ε₁)
    (h₂ : Game.IndistinguishableWithin (fun A κ => ((M₁ κ).run A).eval)
      (fun A κ => ((M₂ κ).run A).eval) Within ε₂) :
    Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₂ κ).run A).eval) Within (fun κ r => ε₁ κ r + ε₂ κ r) :=
  h₁.trans h₂

/-- Error-surface monotonicity for concrete package indistinguishability. -/
theorem ssp_indistinguishableWithin_mono {Resource : Type*}
    {M₀ M₁ : ℕ → Machine OracleSpec.empty E}
    {Within : ℕ → Resource → ProbOracleComp E Bool → Prop} {ε₁ ε₂ : ℕ → Resource → ℝ≥0}
    (h : Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₁ κ).run A).eval) Within ε₁)
    (hle : ∀ κ r, ε₁ κ r ≤ ε₂ κ r) :
    Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₁ κ).run A).eval) Within ε₂ :=
  h.mono hle

/-- Sequential package composition (`Machine.comp`) under an arbitrary resource transformer
`mapRes : ℕ → TargetResource → SourceResource`, transferring concrete indistinguishability with
`0` extra error. -/
theorem ssp_comp_indistinguishableWithin {SourceResource TargetResource : Type*}
    {M₀ M₁ : ℕ → Machine OracleSpec.empty J} (R : ℕ → Machine J E)
    {InnerWithin : ℕ → SourceResource → ProbOracleComp J Bool → Prop}
    {OuterWithin : ℕ → TargetResource → ProbOracleComp E Bool → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hM : Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₁ κ).run A).eval) InnerWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hlink : ∀ κ r A, OuterWithin κ r A → InnerWithin κ (mapRes κ r) ((R κ).link A)) :
    Game.IndistinguishableWithin (fun A κ => (((R κ).comp (M₀ κ)).run A).eval)
      (fun A κ => (((R κ).comp (M₁ κ)).run A).eval) OuterWithin (fun κ r => ε κ (mapRes κ r)) :=
  fun κ r A hA => by
    dsimp only
    rw [Machine.run_comp, Machine.run_comp]
    exact hM κ (mapRes κ r) ((R κ).link A) (hlink κ r A hA)

/-- Sequential package composition (`Machine.comp`) under explicit query budgets: a reduction
family `R κ` with per-activation budget `tR κ` lifts `q`-query-bounded outer distinguishers to
`(tR κ + q * (tR κ + 1))`-query-bounded inner distinguishers with `0` extra error. -/
theorem ssp_comp_indistinguishableWithin_queries
    {M₀ M₁ : ℕ → Machine OracleSpec.empty J} (R : ℕ → Machine J E) {tR : ℕ → ℕ}
    (hR : ∀ κ, (R κ).IsBounded (tR κ)) {ε : ℕ → ℕ → ℝ≥0}
    (hM : Game.IndistinguishableWithin (fun A κ => ((M₀ κ).run A).eval)
      (fun A κ => ((M₁ κ).run A).eval) (fun _ q A => OracleComp.IsQueryBounded A q) ε) :
    Game.IndistinguishableWithin (fun A κ => (((R κ).comp (M₀ κ)).run A).eval)
      (fun A κ => (((R κ).comp (M₁ κ)).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ q => ε κ (tR κ + q * (tR κ + 1))) :=
  ssp_comp_indistinguishableWithin R hM (fun κ q => tR κ + q * (tR κ + 1)) fun κ _ _ hA =>
    Machine.isQueryBounded_link (hR κ) hA

/-! ### Concrete eager parallel composition (`SSP.parFin` & `SSP.globalWorld`) -/

/-- Pointwise concrete multi-session hybrid bound for `SSP.parFin` against query-bounded
distinguishers. -/
theorem ssp_parFin_advantage_le_sum {m : ℕ}
    {real ideal : ℕ → Fin m → Machine OracleSpec.empty E} {t qA : ℕ} {κ : ℕ}
    (hreal : ∀ j, (real κ j).IsBounded t) (hideal : ∀ j, (ideal κ j).IsBounded t)
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hsec : ∀ j, Game.IndistinguishableWithin (fun D κ => ((real κ j).run D).eval)
      (fun D κ => ((ideal κ j).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) (ε j))
    {A : ProbOracleComp (sessionSpec m E) Bool} (hA : OracleComp.IsQueryBounded A qA) :
    advantage A (parFin (real κ)) (parFin (ideal κ)) ≤
      ∑ j : Fin m, ε j κ (m * t + 1 + qA * (m * t + 2)) := by
  refine (advantage_parFin_le_sum (real κ) (ideal κ) A).trans (Finset.sum_le_sum fun j _ => ?_)
  exact hsec j κ (m * t + 1 + qA * (m * t + 2)) (hybridDistinguisher (real κ) (ideal κ) A j)
    (isQueryBounded_hybridDistinguisher (real κ) (ideal κ) j hreal hideal hA)

/-- Concrete `Game.IndistinguishableWithin` eager multi-session theorem for heterogeneous
`SSP.parFin`. -/
theorem ssp_parFin_indistinguishableWithin_queries {m : ℕ}
    {real ideal : ℕ → Fin m → Machine OracleSpec.empty E} {t : ℕ → ℕ}
    (hreal : ∀ κ j, (real κ j).IsBounded (t κ)) (hideal : ∀ κ j, (ideal κ j).IsBounded (t κ))
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hsec : ∀ j, Game.IndistinguishableWithin (fun D κ => ((real κ j).run D).eval)
      (fun D κ => ((ideal κ j).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) (ε j)) :
    Game.IndistinguishableWithin (fun A κ => ((parFin (real κ)).run A).eval)
      (fun A κ => ((parFin (ideal κ)).run A).eval) (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => ∑ j : Fin m, ε j κ (m * t κ + 1 + qA * (m * t κ + 2))) :=
  fun κ _ _ hA => ssp_parFin_advantage_le_sum (hreal κ) (hideal κ) hsec hA

/-- Homogeneous eager multi-session concrete security (`m * ε ...`) for `SSP.parFin`. -/
theorem ssp_parFin_const_indistinguishableWithin_queries {m : ℕ}
    {real₀ ideal₀ : ℕ → Machine OracleSpec.empty E} {t : ℕ → ℕ}
    (hreal : ∀ κ, (real₀ κ).IsBounded (t κ)) (hideal : ∀ κ, (ideal₀ κ).IsBounded (t κ))
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (fun D κ => ((real₀ κ).run D).eval)
      (fun D κ => ((ideal₀ κ).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) ε) :
    Game.IndistinguishableWithin (fun A κ => ((parFin fun _ : Fin m => real₀ κ).run A).eval)
      (fun A κ => ((parFin fun _ : Fin m => ideal₀ κ).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => (m : ℝ≥0) * ε κ (m * t κ + 1 + qA * (m * t κ + 2))) := by
  have h := ssp_parFin_indistinguishableWithin_queries (m := m) (fun κ _ => hreal κ)
    (fun κ _ => hideal κ) (fun _ => hsec)
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using h

private theorem isQueryBounded_liftInr {α : Type} {program : ProbOracleComp I α} {n : ℕ}
    (h : OracleComp.IsQueryBounded program n) :
    OracleComp.IsQueryBounded (liftInr (E := E) program) n :=
  OracleComp.IsCostBounded.interpret
    (fun q => by cases q <;> exact OracleComp.IsCostBounded.query _) h

/-- The global-setup hybrid reduction for session `j₀` of `m` sessions, each with call budget `t`,
has call budget `m * t + 1`. -/
theorem isBounded_globalReduction {m : ℕ} (j₀ : Fin m)
    (F : {j : Fin m // j ≠ j₀} → Machine I E) {t : ℕ}
    (hF : ∀ j, (F j).IsBounded t) : (globalReduction j₀ F).IsBounded (m * t + 1) := by
  refine ⟨(OracleComp.isCostBounded_pi fun j => ?_).mono (Nat.le_succ _), fun q r => ?_⟩
  · by_cases h : j = j₀
    · rw [dite_eq_left h]; exact .pure _ _
    · rw [dite_eq_right h]; exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hF ⟨j, h⟩).1
  · rcases q with ⟨j, e⟩ | i
    · by_cases h : j = j₀
      · simp only [globalReduction, h, ↓reduceDIte, StateT.run]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((OracleComp.IsCostBounded.query _).mono (by omega))
      · simp only [globalReduction, h, ↓reduceDIte, StateT.run]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((isQueryBounded_liftInr ((hF ⟨j, h⟩).2 e (r j h))).mono
            (by have := Nat.le_mul_of_pos_left t j₀.pos; omega))
    · simp only [globalReduction, StateT.run]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query _).mono (by omega))

/-- The single-session distinguisher of hop `j₀` sharing a global package `G` has query budget
`m * t + 1 + qA * (m * t + 2)`. -/
theorem isQueryBounded_globalDistinguisher {m : ℕ} (real ideal : Fin m → Machine I E)
    {A : ProbOracleComp (sessionSpec m E ⊕ₒ I) Bool} (j₀ : Fin m) {t qA : ℕ}
    (hreal : ∀ j, (real j).IsBounded t) (hideal : ∀ j, (ideal j).IsBounded t)
    (hA : OracleComp.IsQueryBounded A qA) :
    OracleComp.IsQueryBounded (globalDistinguisher real ideal A j₀)
      (m * t + 1 + qA * (m * t + 2)) := by
  have hb := Machine.isQueryBounded_link
    (isBounded_globalReduction j₀ (fun i => hybridFamily real ideal j₀.val i.val) fun j => by
      dsimp only [hybridFamily]
      split_ifs <;> [exact hideal j.val; exact hreal j.val]) hA
  exact hb.mono (le_of_eq (by ring))

/-- Pointwise concrete multi-session hybrid bound for `SSP.globalWorld` against query-bounded
distinguishers. -/
theorem ssp_globalWorld_advantage_le_sum {m : ℕ}
    {real ideal : ℕ → Fin m → Machine I E} {G : ℕ → Machine OracleSpec.empty I}
    {t qA : ℕ} {κ : ℕ}
    (hreal : ∀ j, (real κ j).IsBounded t) (hideal : ∀ j, (ideal κ j).IsBounded t)
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hsec : ∀ j, Game.IndistinguishableWithin (fun D κ => ((eucWorld (real κ j) (G κ)).run D).eval)
      (fun D κ => ((eucWorld (ideal κ j) (G κ)).run D).eval)
      (fun _ q D => OracleComp.IsQueryBounded D q) (ε j))
    {A : ProbOracleComp (sessionSpec m E ⊕ₒ I) Bool} (hA : OracleComp.IsQueryBounded A qA) :
    advantage A (globalWorld (real κ) (G κ)) (globalWorld (ideal κ) (G κ)) ≤
      ∑ j : Fin m, ε j κ (m * t + 1 + qA * (m * t + 2)) := by
  refine (advantage_globalWorld_le_sum (real κ) (ideal κ) (G κ) A).trans
    (Finset.sum_le_sum fun j _ => ?_)
  exact hsec j κ (m * t + 1 + qA * (m * t + 2)) (globalDistinguisher (real κ) (ideal κ) A j)
    (isQueryBounded_globalDistinguisher (real κ) (ideal κ) j hreal hideal hA)

/-- Concrete `Game.IndistinguishableWithin` multi-session theorem for `SSP.globalWorld`. -/
theorem ssp_globalWorld_indistinguishableWithin_queries {m : ℕ}
    {real ideal : ℕ → Fin m → Machine I E} {G : ℕ → Machine OracleSpec.empty I} {t : ℕ → ℕ}
    (hreal : ∀ κ j, (real κ j).IsBounded (t κ)) (hideal : ∀ κ j, (ideal κ j).IsBounded (t κ))
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hsec : ∀ j, Game.IndistinguishableWithin (fun D κ => ((eucWorld (real κ j) (G κ)).run D).eval)
      (fun D κ => ((eucWorld (ideal κ j) (G κ)).run D).eval)
      (fun _ q D => OracleComp.IsQueryBounded D q) (ε j)) :
    Game.IndistinguishableWithin (fun A κ => ((globalWorld (real κ) (G κ)).run A).eval)
      (fun A κ => ((globalWorld (ideal κ) (G κ)).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => ∑ j : Fin m, ε j κ (m * t κ + 1 + qA * (m * t κ + 2))) :=
  fun κ _ _ hA => ssp_globalWorld_advantage_le_sum (hreal κ) (hideal κ) hsec hA

/-- Homogeneous concrete multi-session theorem for `SSP.globalWorld` (`m * ε ...`). -/
theorem ssp_globalWorld_const_indistinguishableWithin_queries {m : ℕ}
    {real₀ ideal₀ : ℕ → Machine I E} {G : ℕ → Machine OracleSpec.empty I} {t : ℕ → ℕ}
    (hreal : ∀ κ, (real₀ κ).IsBounded (t κ)) (hideal : ∀ κ, (ideal₀ κ).IsBounded (t κ))
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (fun D κ => ((eucWorld (real₀ κ) (G κ)).run D).eval)
      (fun D κ => ((eucWorld (ideal₀ κ) (G κ)).run D).eval)
      (fun _ q D => OracleComp.IsQueryBounded D q) ε) :
    Game.IndistinguishableWithin
      (fun A κ => ((globalWorld (fun _ : Fin m => real₀ κ) (G κ)).run A).eval)
      (fun A κ => ((globalWorld (fun _ : Fin m => ideal₀ κ) (G κ)).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => (m : ℝ≥0) * ε κ (m * t κ + 1 + qA * (m * t κ + 2))) := by
  have h := ssp_globalWorld_indistinguishableWithin_queries (m := m) (fun κ _ => hreal κ)
    (fun κ _ => hideal κ) (fun _ => hsec)
  simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using h

/-! ### Concrete lazy first-touch parallel composition (`SSP.parFinLazy`) -/

/-- **Pointwise Lazy Multi-Session Concrete Bound:** over ANY `[DecidableEq SID]` (even infinite
`SID`), running a `b`-query-bounded client against homogeneous lazy `SSP.parFinLazy` incurs at most
`(b + 1)` hybrids with inner query budget `(b + 1) * t + 1 + b * ((b + 1) * t + 2)`, independent
of `|SID|`. -/
theorem ssp_parFinLazy_advantage_le {SID : Type} [DecidableEq SID]
    {real₀ ideal₀ : ℕ → Machine OracleSpec.empty E} {t b κ : ℕ}
    (hreal : (real₀ κ).IsBounded t) (hideal : (ideal₀ κ).IsBounded t) {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (fun D κ => ((real₀ κ).run D).eval)
      (fun D κ => ((ideal₀ κ).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) ε)
    {prog : ProbOracleComp (dynSessionSpec SID E) Bool} (hprog : OracleComp.IsQueryBounded prog b) :
    advantage prog (parFinLazy fun _ : SID => real₀ κ) (parFinLazy fun _ : SID => ideal₀ κ) ≤
      (b + 1 : ℝ≥0) * ε κ ((b + 1) * t + 1 + b * ((b + 1) * t + 2)) := by
  rw [advantage, Experiment.advantage, eval_run_parFinLazy_eq_parFin_alloc (real₀ κ) b hprog,
    eval_run_parFinLazy_eq_parFin_alloc (ideal₀ κ) b hprog]
  have hbound := ssp_parFin_advantage_le_sum (m := b + 1)
    (real := fun κ' _ => real₀ κ') (ideal := fun κ' _ => ideal₀ κ') (t := t) (qA := b) (κ := κ)
    (fun _ => hreal) (fun _ => hideal) (fun _ => hsec)
    (isQueryBounded_link_allocMachine b E hprog)
  simpa [advantage, Experiment.advantage, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] using hbound

/-- **Concrete `Game.IndistinguishableWithin` for Lazy `SSP.parFinLazy`:** over an arbitrary
`[DecidableEq SID]`, sibling overhead and hybrid count depend only on the query budget `b` via
`(b + 1) * ε κ ((b + 1) * t κ + 1 + b * ((b + 1) * t κ + 2))`. -/
theorem ssp_parFinLazy_indistinguishableWithin_queries {SID : Type} [DecidableEq SID]
    {real₀ ideal₀ : ℕ → Machine OracleSpec.empty E} {t : ℕ → ℕ}
    (hreal : ∀ κ, (real₀ κ).IsBounded (t κ)) (hideal : ∀ κ, (ideal₀ κ).IsBounded (t κ))
    {ε : ℕ → ℕ → ℝ≥0}
    (hsec : Game.IndistinguishableWithin (fun D κ => ((real₀ κ).run D).eval)
      (fun D κ => ((ideal₀ κ).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) ε) :
    Game.IndistinguishableWithin
      (fun A κ => ((parFinLazy fun _ : SID => real₀ κ).run A).eval)
      (fun A κ => ((parFinLazy fun _ : SID => ideal₀ κ).run A).eval)
      (fun _ b A => OracleComp.IsQueryBounded A b)
      (fun κ b => (b + 1 : ℝ≥0) * ε κ ((b + 1) * t κ + 1 + b * ((b + 1) * t κ + 2))) :=
  fun κ _ _ hA => ssp_parFinLazy_advantage_le (hreal κ) (hideal κ) hsec hA

/-- Heterogeneous finite-session concrete `Game.IndistinguishableWithin` for `SSP.parFinLazy` over
`SID := Fin m` (via `run_parFinLazy_eq_parFin`). -/
theorem ssp_parFinLazy_fin_indistinguishableWithin_queries {m : ℕ}
    {real ideal : ℕ → Fin m → Machine OracleSpec.empty E} {t : ℕ → ℕ}
    (hreal : ∀ κ j, (real κ j).IsBounded (t κ)) (hideal : ∀ κ j, (ideal κ j).IsBounded (t κ))
    {ε : Fin m → ℕ → ℕ → ℝ≥0}
    (hsec : ∀ j, Game.IndistinguishableWithin (fun D κ => ((real κ j).run D).eval)
      (fun D κ => ((ideal κ j).run D).eval) (fun _ q D => OracleComp.IsQueryBounded D q) (ε j)) :
    Game.IndistinguishableWithin
      (fun A κ => ((parFinLazy (real κ)).run A).eval)
      (fun A κ => ((parFinLazy (ideal κ)).run A).eval)
      (fun _ q A => OracleComp.IsQueryBounded A q)
      (fun κ qA => ∑ j : Fin m, ε j κ (m * t κ + 1 + qA * (m * t κ + 2))) := by
  intro κ qA A hA
  have hcongr := advantage_congr
    (run_parFinLazy_eq_parFin (real κ) A) (run_parFinLazy_eq_parFin (ideal κ) A)
  rw [show Game.advantage ((parFinLazy (real κ)).run A).eval ((parFinLazy (ideal κ)).run A).eval =
    advantage A (parFinLazy (real κ)) (parFinLazy (ideal κ)) from rfl, hcongr]
  exact ssp_parFin_advantage_le_sum (hreal κ) (hideal κ) hsec hA

end Cslib.Crypto.Protocols.SSP
