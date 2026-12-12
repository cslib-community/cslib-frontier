/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff.Algebraic
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
public import Mathlib.Data.Fintype.Perm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bidirectional permutation oracles and the 3-round Feistel CCA separation

This module defines the bidirectional (forward + inverse) permutation oracle `feistelStrongOracle`
and ideal games `idealStrongGame` and `independentTableStrongGame`, and formalizes the 3-query
chosen-ciphertext distinguisher `feistel3CCAAttack` against 3-round Feistel networks
([BonehShoup2023], Section 4.1.3 and Exercise 4.15(b)):

* `feistel3CCAAttack l₀ l₁ r₀` accepts *every* 3-round Feistel permutation `feistel3 f₁ f₂ f₃`
  with probability `1`.
* At `l₀ = l₁`, the third query asks to invert the first ciphertext, so every bidirectional
  permutation and `idealStrongGame` also accept with probability `1`.
* Whenever `l₀ ≠ l₁`, `idealStrongGame` accepts with probability at most
  `|G|⁻¹ + 4 * |G × G|⁻¹`, giving distinguishing advantage at least
  `1 - |G|⁻¹ - 4 * |G|⁻¹ ^ 2`.
* When `|G| ≥ 3`, an explicit transposition witness yields a strictly positive advantage bound
  `≥ |Equiv.Perm (G × G)|⁻¹`.
* Against `independentTableStrongGame`, the attack accepts with probability `|G|⁻¹` and achieves
  exact advantage `1 - |G|⁻¹`.

## Main definitions

* `Cslib.Crypto.LubyRackoff.feistelStrongOracle`, `Cslib.Crypto.LubyRackoff.idealStrongGame`,
  `Cslib.Crypto.LubyRackoff.independentTableStrongGame`: bidirectional permutation oracle and ideal
  games on `G × G`.
* `Cslib.Crypto.LubyRackoff.feistel3CCAAttack`: the 3-query chosen-ciphertext distinguisher
  against 3-round Feistel networks.

## Main results

* `Cslib.Crypto.LubyRackoff.isQueryBounded_feistel3CCAAttack`: 3-query budget for
  `feistel3CCAAttack`.
* `Cslib.Crypto.LubyRackoff.eval_feistel3_feistel3CCAAttack`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel3CCAAttack_self`: certainty on 3-round Feistel and
  degenerate `l₀ = l₁` behavior.
* `Cslib.Crypto.LubyRackoff.idealStrongGame_feistel3CCAAttack_true_le`,
  `Cslib.Crypto.LubyRackoff.le_advantage_feistel3CCAAttack_idealStrongGame_of_ne`: quantitative
  CCA advantage lower bound `1 - |G|⁻¹ - 4 * |G|⁻¹ ^ 2` against `idealStrongGame`.
* `Cslib.Crypto.LubyRackoff.le_advantage_feistel3CCAAttack_idealStrongGame`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel3CCAAttack_idealStrongGame_pos`,
  `Cslib.Crypto.LubyRackoff.advantage_feistel3CCAAttack_independentTable`: transposition separation
  and exact independent-table advantage.

## Implementation notes

Bidirectional programs use the tagged specification `Bool × (G × G) → G × G` (`false` for forward,
`true` for inverse). `interpret_feistelStrongOracle_eq_liftBoolProd` and
`idealStrongGame_eq_bind_liftBoolProd` bridge this representation to `RandomPermutation.PermQuery`
and are reused by the 4-round strong PRP analysis in `LubyRackoff.FourRound`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.1.3 and Exercise 4.15(b).
-/

@[expose] public section

namespace Cslib.Crypto.LubyRackoff

open Cslib.Probability RandomPermutation
open scoped ENNReal NNReal

/-- Bidirectional permutation oracle on `G × G`: `(false, p)` evaluates forward encryption `π p`,
and `(true, q)` evaluates inverse decryption `π.symm q`. -/
noncomputable def feistelStrongOracle {G : Type} (π : G × G ≃ G × G) :
    (q : Bool × (G × G)) → PMF (G × G)
  | (false, p) => PMF.pure (π p)
  | (true, q) => PMF.pure (π.symm q)

/-- Translate `feistelStrongOracle π` interpretation to `RandomPermutation.evalPerm π` on the
lifted `PermQuery` program. -/
protected theorem interpret_feistelStrongOracle_eq_liftBoolProd {G : Type} (π : Equiv.Perm (G × G))
    {α : Type} (program : OracleComp (fun _ : Bool × (G × G) => G × G) α) :
    OracleComp.interpret (feistelStrongOracle π) program =
      OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) (liftBoolProd program) := by
  rw [liftBoolProd, OracleComp.interpret_interpret]
  congr 1
  funext ⟨b, p⟩
  cases b <;> simp [feistelStrongOracle]

section StrongOracles

variable {G : Type} [Fintype G] [DecidableEq G]

/-- Ideal bidirectional random-permutation game on `G × G`: sample a uniform permutation
`π ← PMF.uniformOfFintype (Equiv.Perm (G × G))` and answer forward and inverse queries via
`feistelStrongOracle π`. -/
noncomputable def idealStrongGame
    (program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool) : Game := do
  let π ← PMF.uniformOfFintype (Equiv.Perm (G × G))
  OracleComp.interpret (feistelStrongOracle π) program

/-- Bidirectional independent-table game on `Bool × (G × G) → G × G`, where forward and inverse
queries are answered by two independent uniform random functions. -/
noncomputable def independentTableStrongGame [Nonempty G]
    (program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool) : Game := do
  let table ← PMF.uniformOfFintype (Bool × (G × G) → G × G)
  OracleComp.interpret (fun q => PMF.pure (table q)) program

/-- Express `idealStrongGame` in terms of `RandomPermutation.evalPerm` and `liftBoolProd`. -/
protected theorem idealStrongGame_eq_bind_liftBoolProd
    (program : OracleComp (fun _ : Bool × (G × G) => G × G) Bool) :
    idealStrongGame program =
      ((PMF.uniformOfFintype (Equiv.Perm (G × G))).bind fun π =>
        OracleComp.interpret (fun q => PMF.pure (evalPerm π q)) (liftBoolProd program)) := by
  simp only [idealStrongGame, Probability.PMF.monad_bind_eq_bind,
    LubyRackoff.interpret_feistelStrongOracle_eq_liftBoolProd]

end StrongOracles

section CCAAttackAlgebraic

variable {G : Type} [AddGroup G] [DecidableEq G]

/-- **The 3-query chosen-ciphertext distinguisher against 3-round Feistel** ([BonehShoup2023],
Exercise 4.15(b)):
1. Query encryption at `(l₀, r₀)` to obtain `(v₀, w₀)`.
2. Query encryption at `(l₁, r₀)` to obtain `(v₁, w₁)`.
3. Query decryption at `(v₀, (l₁ - l₀) + w₀)` to obtain `(l₂, r₂)`.
4. Accept iff `-v₀ + r₂ = -v₁ + r₀`. -/
def feistel3CCAAttack (l₀ l₁ r₀ : G) :
    OracleComp (fun _ : Bool × (G × G) => G × G) Bool := do
  let vw₀ ← OracleComp.query (spec := fun _ : Bool × (G × G) => G × G) (false, (l₀, r₀))
  let vw₁ ← OracleComp.query (spec := fun _ : Bool × (G × G) => G × G) (false, (l₁, r₀))
  let lr₂ ← OracleComp.query (spec := fun _ : Bool × (G × G) => G × G)
    (true, (vw₀.1, (l₁ - l₀) + vw₀.2))
  return decide (-vw₀.1 + lr₂.2 = -vw₁.1 + r₀)

/-- `feistel3CCAAttack` makes at most 3 oracle queries. -/
theorem isQueryBounded_feistel3CCAAttack (l₀ l₁ r₀ : G) :
    OracleComp.IsQueryBounded (feistel3CCAAttack l₀ l₁ r₀) 3 :=
  ((OracleComp.IsCostBounded.query (false, (l₀, r₀))).bind fun vw₀ =>
    ((OracleComp.IsCostBounded.query (false, (l₁, r₀))).bind fun vw₁ =>
      (OracleComp.IsCostBounded.query (true, (vw₀.1, (l₁ - l₀) + vw₀.2))).bind fun lr₂ =>
        OracleComp.IsCostBounded.pure _ 0)).mono (by omega)

/-- **Every 3-round Feistel network `feistel3 f₁ f₂ f₃` is accepted with probability `1` by
`feistel3CCAAttack`** ([BonehShoup2023], Exercise 4.15(b)), for any round functions `f₁, f₂, f₃`
and any `l₀, l₁, r₀ : G`. -/
theorem eval_feistel3_feistel3CCAAttack (f₁ f₂ f₃ : G → G) (l₀ l₁ r₀ : G) :
    OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
      (feistel3CCAAttack l₀ l₁ r₀) = PMF.pure true := by
  simp only [interp_norm, pmf_norm, feistel3CCAAttack, feistelStrongOracle, feistel3_apply,
    feistel3_symm_apply]
  -- Cancel the Round-3 mask `f₃ v₀` to recover the second query's Round-1 value `l₁ + f₁ r₀`.
  have h1 :
      (l₁ - l₀ + (l₀ + f₁ r₀ + f₃ (r₀ + f₂ (l₀ + f₁ r₀)))) - f₃ (r₀ + f₂ (l₀ + f₁ r₀)) =
        l₁ + f₁ r₀ := by
    rw [← add_assoc (l₁ - l₀), add_sub_cancel_right, ← add_assoc, sub_add_cancel]
  -- After peeling off `f₂ (l₁ + f₁ r₀)`, the acceptance relation `-v₀ + r₂ = -v₁ + r₀` holds.
  have h2 :
      -(r₀ + f₂ (l₀ + f₁ r₀)) +
        ((r₀ + f₂ (l₀ + f₁ r₀)) - f₂ (l₁ + f₁ r₀)) =
      -(r₀ + f₂ (l₁ + f₁ r₀)) + r₀ := by
    rw [sub_eq_add_neg, neg_add_cancel_left, neg_add_rev, neg_add_cancel_right]
  rw [h1, decide_eq_true h2]

/-- When `l₀ = l₁`, the third query of `feistel3CCAAttack l₀ l₀ r₀` asks to invert the first
ciphertext, so *every* bidirectional permutation `π : G × G ≃ G × G` is accepted with probability
`1`. -/
theorem eval_feistelStrongOracle_feistel3CCAAttack_self (π : G × G ≃ G × G) (l₀ r₀ : G) :
    OracleComp.interpret (feistelStrongOracle π) (feistel3CCAAttack l₀ l₀ r₀) =
      PMF.pure true := by
  simp [interp_norm, pmf_norm, feistel3CCAAttack, feistelStrongOracle]

/-- When `l₀, l₁, l₂ : G` are pairwise distinct (`|G| ≥ 3`), the transposition
`Equiv.swap (l₀, (l₁ - l₀) + r₀) (l₂, r₀)` fixes `(l₀, r₀)` and `(l₁, r₀)` while mapping
`(l₀, (l₁ - l₀) + r₀)` to `(l₂, r₀)`, so `feistel3CCAAttack l₀ l₁ r₀` rejects it with probability
`1`. -/
theorem eval_feistelStrongOracle_swap_feistel3CCAAttack_eq_false {l₀ l₁ l₂ r₀ : G}
    (h01 : l₀ ≠ l₁) (h02 : l₀ ≠ l₂) (h12 : l₁ ≠ l₂) :
    OracleComp.interpret
      (feistelStrongOracle (Equiv.swap (l₀, (l₁ - l₀) + r₀) (l₂, r₀)))
      (feistel3CCAAttack l₀ l₁ r₀) = PMF.pure false := by
  have hA1 : (l₀, r₀) ≠ (l₀, (l₁ - l₀) + r₀) := fun h =>
    h01 (sub_eq_zero.mp (add_right_cancel ((zero_add r₀).trans (congrArg Prod.snd h))).symm).symm
  have hA2 : (l₀, r₀) ≠ (l₂, r₀) := fun h => h02 (congrArg Prod.fst h)
  have hB1 : (l₁, r₀) ≠ (l₀, (l₁ - l₀) + r₀) := fun h => h01 (congrArg Prod.fst h).symm
  have hB2 : (l₁, r₀) ≠ (l₂, r₀) := fun h => h12 (congrArg Prod.fst h)
  have hne : -l₀ + r₀ ≠ -l₁ + r₀ := fun h => h01 (neg_inj.mp (add_right_cancel h))
  simp [interp_norm, pmf_norm, feistel3CCAAttack, feistelStrongOracle,
    Equiv.swap_apply_of_ne_of_ne hA1 hA2, Equiv.swap_apply_of_ne_of_ne hB1 hB2, hne]

end CCAAttackAlgebraic

section CCAAttackBounds

variable {G : Type} [AddGroup G] [Fintype G] [DecidableEq G]

/-- At `l₀ = l₁`, the permutation-ideal game `idealStrongGame` accepts `feistel3CCAAttack l₀ l₀ r₀`
with probability `1`. -/
theorem idealStrongGame_feistel3CCAAttack_self (l₀ r₀ : G) :
    idealStrongGame (feistel3CCAAttack l₀ l₀ r₀) = PMF.pure true := by
  simp [idealStrongGame, Probability.PMF.monad_bind_eq_bind,
    eval_feistelStrongOracle_feistel3CCAAttack_self]

/-- At `l₀ = l₁`, `feistel3CCAAttack l₀ l₀ r₀` has zero advantage between any 3-round Feistel
network and the true bidirectional random-permutation game `idealStrongGame`. -/
theorem advantage_feistel3CCAAttack_self (f₁ f₂ f₃ : G → G) (l₀ r₀ : G) :
    Game.advantage
      (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
        (feistel3CCAAttack l₀ l₀ r₀))
      (idealStrongGame (feistel3CCAAttack l₀ l₀ r₀)) = 0 := by
  rw [eval_feistel3_feistel3CCAAttack, idealStrongGame_feistel3CCAAttack_self, Game.advantage_self]

/-- When `l₀, l₁, l₂ : G` are pairwise distinct, `idealStrongGame (feistel3CCAAttack l₀ l₁ r₀)`
rejects (`false`) with probability at least `|Equiv.Perm (G × G)|⁻¹`. -/
theorem le_idealStrongGame_feistel3CCAAttack_false {l₀ l₁ l₂ r₀ : G}
    (h01 : l₀ ≠ l₁) (h02 : l₀ ≠ l₂) (h12 : l₁ ≠ l₂) :
    (Fintype.card (Equiv.Perm (G × G)) : ℝ≥0∞)⁻¹ ≤
      idealStrongGame (feistel3CCAAttack l₀ l₁ r₀) false := by
  let π₀ : Equiv.Perm (G × G) := Equiv.swap (l₀, (l₁ - l₀) + r₀) (l₂, r₀)
  rw [idealStrongGame, Probability.PMF.monad_bind_eq_bind, PMF.bind_apply]
  calc (Fintype.card (Equiv.Perm (G × G)) : ℝ≥0∞)⁻¹
      = PMF.uniformOfFintype (Equiv.Perm (G × G)) π₀ *
          OracleComp.interpret (feistelStrongOracle π₀) (feistel3CCAAttack l₀ l₁ r₀) false := by
        rw [PMF.uniformOfFintype_apply,
          eval_feistelStrongOracle_swap_feistel3CCAAttack_eq_false h01 h02 h12,
          PMF.pure_apply_self, mul_one]
    _ ≤ _ := le_tsum (f := fun π : Equiv.Perm (G × G) => PMF.uniformOfFintype _ π *
        OracleComp.interpret (feistelStrongOracle π) (feistel3CCAAttack l₀ l₁ r₀) false) π₀

/-- When `l₀, l₁, l₂ : G` are pairwise distinct (`|G| ≥ 3`), `feistel3CCAAttack l₀ l₁ r₀`
distinguishes any 3-round Feistel network from the true bidirectional random-permutation game
`idealStrongGame` with advantage at least `|Equiv.Perm (G × G)|⁻¹`. -/
theorem le_advantage_feistel3CCAAttack_idealStrongGame (f₁ f₂ f₃ : G → G) {l₀ l₁ l₂ r₀ : G}
    (h01 : l₀ ≠ l₁) (h02 : l₀ ≠ l₂) (h12 : l₁ ≠ l₂) :
    (Fintype.card (Equiv.Perm (G × G)) : ℝ)⁻¹ ≤
      (Game.advantage
        (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
          (feistel3CCAAttack l₀ l₁ r₀))
        (idealStrongGame (feistel3CCAAttack l₀ l₁ r₀)) : ℝ) := by
  have hfail := le_idealStrongGame_feistel3CCAAttack_false (r₀ := r₀) h01 h02 h12
  ennreal_to_real at hfail
  rwa [eval_feistel3_feistel3CCAAttack, Game.advantage_pure_true_left, Game.coe_failProbability]

/-- When `l₀, l₁, l₂ : G` are pairwise distinct (`|G| ≥ 3`), `feistel3CCAAttack l₀ l₁ r₀` has
strictly positive distinguishing advantage against the true bidirectional random-permutation game
`idealStrongGame`. -/
theorem advantage_feistel3CCAAttack_idealStrongGame_pos (f₁ f₂ f₃ : G → G) {l₀ l₁ l₂ r₀ : G}
    (h01 : l₀ ≠ l₁) (h02 : l₀ ≠ l₂) (h12 : l₁ ≠ l₂) :
    0 < (Game.advantage
      (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
        (feistel3CCAAttack l₀ l₁ r₀))
      (idealStrongGame (feistel3CCAAttack l₀ l₁ r₀)) : ℝ) :=
  (inv_pos.mpr (by exact_mod_cast Fintype.card_pos)).trans_le
    (le_advantage_feistel3CCAAttack_idealStrongGame f₁ f₂ f₃ h01 h02 h12)

private theorem uniformOfFintype_prod_map_decide_add_snd_true (a t : G) :
    ((PMF.uniformOfFintype (G × G)).map (fun lr : G × G => decide (a + lr.2 = t))) true =
      (Fintype.card G : ℝ≥0∞)⁻¹ := by
  have hmap :
      (PMF.uniformOfFintype (G × G)).map (fun lr : G × G => decide (a + lr.2 = t)) =
        (PMF.uniformOfFintype G).map (fun y => decide (y = t)) := by
    rw [← Probability.PMF.uniformOfFintype_map_add_left a,
      ← Probability.PMF.uniformOfFintype_prod_map_snd (α := G) (β := G)]
    simp only [PMF.map_comp, Function.comp_def]
  rw [hmap, Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply]

/-- Against the independent-table game `independentTableStrongGame`, `feistel3CCAAttack l₀ l₁ r₀`
accepts with probability `|G|⁻¹`. -/
theorem eval_independentTableStrongGame_feistel3CCAAttack (l₀ l₁ r₀ : G) :
    independentTableStrongGame (feistel3CCAAttack l₀ l₁ r₀) true =
      (Fintype.card G : ℝ≥0∞)⁻¹ := by
  -- Split the bidirectional table into independent forward and inverse tables.
  let splitEquiv : (Bool × (G × G) → G × G) ≃ (G × G → G × G) × (G × G → G × G) :=
    (Equiv.curry Bool (G × G) (G × G)).trans (Equiv.boolArrowEquivProd (G × G → G × G))
  have hprod : PMF.uniformOfFintype (Bool × (G × G) → G × G) =
      (PMF.uniformOfFintype (G × G → G × G)).bind fun encTable =>
        (PMF.uniformOfFintype (G × G → G × G)).map fun decTable =>
          splitEquiv.symm (encTable, decTable) := by
    relabel_uniform splitEquiv.symm
  rw [independentTableStrongGame, Probability.PMF.monad_bind_eq_bind, hprod]
  simp only [feistel3CCAAttack, splitEquiv, Equiv.symm_trans_apply, Equiv.curry_symm_apply,
    Function.uncurry_apply_pair, Equiv.boolArrowEquivProd_symm_apply, interp_norm, pmf_norm,
    Bool.false_eq_true, ↓reduceIte]
  -- Conditioned on `encTable`, the single inverse query hits a fresh uniform pair in `G × G`.
  refine Probability.PMF.bind_apply_of_forall _ fun encTable => ?_
  set vw₀ := encTable (l₀, r₀)
  have heval : (PMF.uniformOfFintype (G × G → G × G)).map
      (fun t => t (vw₀.1, (l₁ - l₀) + vw₀.2)) = PMF.uniformOfFintype (G × G) := by
    rw [← Probability.PMF.pi_uniformOfFintype, Probability.PMF.pi_map_eval]
  have hmap := congrArg (fun d => (d.map fun lr : G × G =>
      decide (-vw₀.1 + lr.2 = -(encTable (l₁, r₀)).1 + r₀)) true) heval
  rw [PMF.map_comp] at hmap
  exact hmap.trans (uniformOfFintype_prod_map_decide_add_snd_true (-vw₀.1)
    (-(encTable (l₁, r₀)).1 + r₀))

/-- The 3-query CCA attack `feistel3CCAAttack` distinguishes any 3-round Feistel network from
the independent-table game `independentTableStrongGame` with exact advantage `1 - |G|⁻¹`. -/
theorem advantage_feistel3CCAAttack_independentTable (f₁ f₂ f₃ : G → G) (l₀ l₁ r₀ : G) :
    (Game.advantage
      (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
        (feistel3CCAAttack l₀ l₁ r₀))
      (independentTableStrongGame (feistel3CCAAttack l₀ l₁ r₀)) : ℝ) =
      1 - (Fintype.card G : ℝ)⁻¹ := by
  rw [eval_feistel3_feistel3CCAAttack, Game.coe_advantage_pure_true_left,
    eval_independentTableStrongGame_feistel3CCAAttack, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- When `l₀ ≠ l₁`, the true bidirectional random-permutation game `idealStrongGame` accepts
`feistel3CCAAttack l₀ l₁ r₀` with probability at most `|G|⁻¹ + 4 * |G × G|⁻¹`. -/
theorem idealStrongGame_feistel3CCAAttack_true_le {l₀ l₁ : G} (r₀ : G) (h01 : l₀ ≠ l₁) :
    idealStrongGame (feistel3CCAAttack l₀ l₁ r₀) true ≤
      (Fintype.card G : ℝ≥0∞)⁻¹ + 4 * (Fintype.card (G × G) : ℝ≥0∞)⁻¹ := by
  -- Switch from `idealStrongGame` to the forgetful bidirectional lazy sampler at cost `3 / |G|²`.
  have hswitch := uniformPerm_bind_apply_le_forgetful
    (isQueryBounded_liftBoolProd (isQueryBounded_feistel3CCAAttack l₀ l₁ r₀)) PMF.pure true
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.bind_pure,
    ← LubyRackoff.idealStrongGame_eq_bind_liftBoolProd] at hswitch
  have hp10 : (l₁, r₀) ≠ (l₀, r₀) := fun h => h01 (congrArg Prod.fst h).symm
  -- Unfold the three queries under `forgetfulAnswer`: the first two are distinct forward misses.
  have hrun :
      ((OracleComp.interpret forgetfulAnswer
        (liftBoolProd (feistel3CCAAttack l₀ l₁ r₀))).run []).map Prod.fst =
        (PMF.uniformOfFintype (G × G)).bind fun vw₀ =>
          (PMF.uniformOfFintype (G × G)).bind fun vw₁ =>
            (forgetfulAnswer (.inverse (vw₀.1, (l₁ - l₀) + vw₀.2))
              [((l₁, r₀), vw₁), ((l₀, r₀), vw₀)]).map
              (fun x => decide (-vw₀.1 + x.1.2 = -vw₁.1 + r₀)) := by
    simp only [feistel3CCAAttack, liftBoolProd, PermQuery.ofBoolProd, interp_norm]
    dsimp only [StateT.run, forgetfulAnswer, cacheStepPMF, cachedAnswer, PermQuery.toCacheEntry]
    simp only [pmf_norm, List.lookup, beq_eq_false_iff_ne.mpr hp10]
    rfl
  -- Bound the forgetful run: `q₃ = vw₁` happens with probability `|G × G|⁻¹`, else fresh uniform.
  have hforget :
      (((OracleComp.interpret forgetfulAnswer
        (liftBoolProd (feistel3CCAAttack l₀ l₁ r₀))).run []).map Prod.fst) true ≤
        (Fintype.card G : ℝ≥0∞)⁻¹ + (Fintype.card (G × G) : ℝ≥0∞)⁻¹ := by
    rw [hrun]
    refine Probability.PMF.bind_apply_le_on_support _ fun vw₀ _ => ?_
    set q₃ : G × G := (vw₀.1, (l₁ - l₀) + vw₀.2)
    have hvw₀_ne : vw₀ ≠ q₃ := fun h => h01
      (sub_eq_zero.mp (add_right_cancel ((zero_add vw₀.2).trans (congrArg Prod.snd h))).symm).symm
    rw [PMF.bind_apply, add_comm]
    refine (Probability.PMF.tsum_mul_le_card_mul_add (PMF.uniformOfFintype (G × G))
        (fun x => (PMF.uniformOfFintype_apply x).le) {q₃}
        (B := (Fintype.card G : ℝ≥0∞)⁻¹) fun vw₁ => ?_).trans_eq (by simp)
    by_cases h13 : vw₁ = q₃
    · simp only [Finset.mem_singleton, h13, ↓reduceIte]
      exact (PMF.coe_le_one _ true).trans le_self_add
    · simp only [Finset.mem_singleton, h13, ↓reduceIte, zero_add]
      have hinv : invLookup [((l₁, r₀), vw₁), ((l₀, r₀), vw₀)] q₃ = none := by
        simp [invLookup, Ne.symm h13, Ne.symm hvw₀_ne]
      rw [forgetfulAnswer_inverse_of_none hinv, PMF.map_comp]
      exact (uniformOfFintype_prod_map_decide_add_snd_true (-vw₀.1) (-vw₁.1 + r₀)).le
  refine (hswitch.trans (add_le_add hforget le_rfl)).trans_eq ?_
  norm_num [Nat.choose]
  ring

/-- **Quantitative nonnegligible CCA advantage lower bound against `idealStrongGame`**
([BonehShoup2023], Section 4.1.3 and Exercise 4.15(b)): whenever `l₀ ≠ l₁`, the 3-query
chosen-ciphertext distinguisher `feistel3CCAAttack l₀ l₁ r₀` distinguishes any 3-round Feistel
network `feistel3 f₁ f₂ f₃` from a uniform random permutation on `G × G` (`idealStrongGame`) with
advantage at least `1 - |G|⁻¹ - 4 * |G|⁻¹ ^ 2`. -/
theorem le_advantage_feistel3CCAAttack_idealStrongGame_of_ne (f₁ f₂ f₃ : G → G) {l₀ l₁ r₀ : G}
    (h01 : l₀ ≠ l₁) :
    1 - (Fintype.card G : ℝ)⁻¹ - 4 * ((Fintype.card G : ℝ)⁻¹) ^ 2 ≤
      (Game.advantage
        (OracleComp.interpret (feistelStrongOracle (feistel3 f₁ f₂ f₃))
          (feistel3CCAAttack l₀ l₁ r₀))
        (idealStrongGame (feistel3CCAAttack l₀ l₁ r₀)) : ℝ) := by
  have htrue := idealStrongGame_feistel3CCAAttack_true_le r₀ h01
  ennreal_to_real at htrue
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, ← sq] at htrue
  rw [eval_feistel3_feistel3CCAAttack, Game.coe_advantage_pure_true_left]
  linarith

end CCAAttackBounds

end Cslib.Crypto.LubyRackoff
