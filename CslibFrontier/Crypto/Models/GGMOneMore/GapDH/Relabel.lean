/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.GGMOneMore.Core
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EmbeddingPerm
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Adaptive One-More Gap-DH oracle definitions, relabeling, and claim-truncation reduction

This module defines the adaptive One-More Gap Diffie-Hellman (`OMGapDH`) Generic Group Model oracle
and game (`OmGapDhQuery`, `OmGapDhOracleSpec`, `omGapDhAnswer`, `runOmGapDhLabeled`,
`IsOmGapDhBounded`, `ggmOmGapDhGame`), and establishes the internal relabeling, claim-truncation,
and coin-fixing reduction to deterministic permutation adversaries (`detGapGame`).

## Main definitions

* `Cslib.Crypto.Models.GGMOneMore.OmGapDhQuery`, `Cslib.Crypto.Models.GGMOneMore.OmGapDhOracleSpec`,
  `Cslib.Crypto.Models.GGMOneMore.omGapDhAnswer`,
  `Cslib.Crypto.Models.GGMOneMore.runOmGapDhLabeled`: generic-group oracle extended with full
  3-element DDH and adaptive DH-evaluation helper channels.
* `Cslib.Crypto.Models.GGMOneMore.omGapDhGroupCost`,
  `Cslib.Crypto.Models.GGMOneMore.omGapDhDdhCost`,
  `Cslib.Crypto.Models.GGMOneMore.omGapDhEvalCost`,
  `Cslib.Crypto.Models.GGMOneMore.IsOmGapDhBounded`: separate per-channel query budgets.
* `Cslib.Crypto.Models.GGMOneMore.ggmOmGapDhGame`: the adaptive One-More Gap-DH game in the GGM.
-/

public section

namespace Cslib.Crypto.Models.GGMOneMore

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Probability OracleComp
open Cslib.Crypto.Models.GGMOneMore.Internal
open scoped BigOperators ENNReal NNReal

/-! ### Adaptive One-More Gap-DH oracle and game definitions -/

section GapDhGameDef

variable (q : ℕ) (S : Type)

/-- Queries in the adaptive One-More Gap Diffie-Hellman (OMGapDH) Generic Group Model: standard
generic-group queries (`.group`), full 3-element DDH queries (`.ddh`), and adaptive DH-evaluation
helper queries (`.dhEval`). -/
inductive OmGapDhQuery where
  /-- Standard generic-group labeling or linear-combination query. -/
  | group (query : GroupQuery q S)
  /-- Full 3-element DDH query testing `beta3 = beta1 * beta2`. -/
  | ddh (ℓ₁ ℓ₂ ℓ₃ : S)
  /-- Adaptive DH-evaluation helper query mapping `L beta` to `some (L (sk * beta))`. -/
  | dhEval (ℓ : S)

/-- Reply types of the adaptive One-More Gap-DH oracle. -/
abbrev OmGapDhOracleSpec : OracleSpec (OmGapDhQuery q S)
  | .group query => GroupOracleSpec q S query
  | .ddh _ _ _ => Bool
  | .dhEval _ => Option S

variable {q S}

/-- The adaptive One-More Gap-DH oracle determined by labeling `L : ZMod q -> S` and secret key
`sk : ZMod q`. -/
@[expose] noncomputable def omGapDhAnswer (L : ZMod q → S) (sk : ZMod q) :
    (query : OmGapDhQuery q S) → OmGapDhOracleSpec q S query
  | .group query => GenericGroup.answer L query
  | .ddh ℓ₁ ℓ₂ ℓ₃ =>
      match Function.partialInv L ℓ₁, Function.partialInv L ℓ₂, Function.partialInv L ℓ₃ with
      | some β₁, some β₂, some β₃ => decide (β₃ = β₁ * β₂)
      | _, _, _ => false
  | .dhEval ℓ => (Function.partialInv L ℓ).map fun β => L (sk * β)

/-- Run a randomized One-More Gap-DH adversary against `omGapDhAnswer L sk`. -/
@[expose] noncomputable def runOmGapDhLabeled {α : Type} (L : ZMod q → S) (sk : ZMod q)
    (prog : ProbOracleComp (OmGapDhOracleSpec q S) α) : PMF α :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun query => PMF.pure (omGapDhAnswer L sk query))
    prog

/-- Query cost counting `1` per `.group` query. -/
@[expose] def omGapDhGroupCost : OmGapDhQuery q S → ℕ
  | .group _ => 1
  | _ => 0

/-- Query cost counting `1` per `.ddh` query. -/
@[expose] def omGapDhDdhCost : OmGapDhQuery q S → ℕ
  | .ddh _ _ _ => 1
  | _ => 0

/-- Query cost counting `1` per `.dhEval` query. -/
@[expose] def omGapDhEvalCost : OmGapDhQuery q S → ℕ
  | .dhEval _ => 1
  | _ => 0

/-- Separate per-channel query budget: at most `qG` generic-group queries, `qDDH` DDH queries, and
`qD` adaptive DH-evaluation helper queries on every execution path. -/
@[expose] def IsOmGapDhBounded {α : Type} (qG qDDH qD : ℕ)
    (prog : ProbOracleComp (OmGapDhOracleSpec q S) α) : Prop :=
  OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omGapDhGroupCost (q := q) (S := S))) prog qG ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omGapDhDdhCost (q := q) (S := S))) prog qDDH ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (omGapDhEvalCost (q := q) (S := S))) prog qD

/-- The adaptive One-More Gap Diffie-Hellman (`OMGapDH`) game in the Generic Group Model: draws a
uniform injective labeling `L : ZMod q -> S`, uniform `sk : ZMod q`, and `k` uniform challenges
`x : Fin k -> ZMod q`, gives `A` `(L 1, L sk, fun i => L (x i))` with adaptive `.group`, `.ddh`,
and `.dhEval` access, and accepts iff `A` outputs strictly more than `qD` claims with pairwise
distinct challenge indices and valid DH values `w = L (sk * x j)`. -/
@[expose] noncomputable def ggmOmGapDhGame [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (k qD : ℕ)
    (A : S → S → (Fin k → S) → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S))) :
    Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let sk ← PMF.uniformOfFintype (ZMod q)
  let x ← PMF.uniformOfFintype (Fin k → ZMod q)
  let claims ← runOmGapDhLabeled L sk (A (L 1) (L sk) fun i => L (x i))
  return decide (qD < claims.length ∧ (claims.map Prod.fst).Nodup ∧
    ∀ p ∈ claims, p.2 = L (sk * x p.1))

end GapDhGameDef

/-! ### Internal relabeling, claim truncation, and symbolic-table coupling -/

namespace Internal

section GapDhReduction

variable {q : ℕ} {S : Type}

/-- Handler translating One-More Gap-DH queries on `S` to `ZMod q` via `j : ZMod q -> S`. -/
@[expose] noncomputable def relabelGapHandler (j : ZMod q ↪ S) :
    (query : OmGapDhQuery q S) →
      ProbOracleComp (OmGapDhOracleSpec q (ZMod q)) (OmGapDhOracleSpec q S query)
  | .group (.label β) =>
      (fun x : ZMod q => j x) <$>
        ProbOracleComp.query (spec := OmGapDhOracleSpec q (ZMod q)) (.group (.label β))
  | .group (.op ℓ₁ ℓ₂ κ₁ κ₂) =>
      match Function.partialInv j ℓ₁, Function.partialInv j ℓ₂ with
      | some x₁, some x₂ =>
          (fun r : Option (ZMod q) => r.map j) <$>
            ProbOracleComp.query (spec := OmGapDhOracleSpec q (ZMod q)) (.group (.op x₁ x₂ κ₁ κ₂))
      | _, _ => pure none
  | .ddh ℓ₁ ℓ₂ ℓ₃ =>
      match Function.partialInv j ℓ₁, Function.partialInv j ℓ₂, Function.partialInv j ℓ₃ with
      | some x₁, some x₂, some x₃ =>
          ProbOracleComp.query (spec := OmGapDhOracleSpec q (ZMod q)) (.ddh x₁ x₂ x₃)
      | _, _, _ => pure false
  | .dhEval ℓ =>
      match Function.partialInv j ℓ with
      | some x =>
          (fun r : Option (ZMod q) => r.map j) <$>
            ProbOracleComp.query (spec := OmGapDhOracleSpec q (ZMod q)) (.dhEval x)
      | none => pure none

/-- Relabel a One-More Gap-DH adversary from `S` to `ZMod q` via `j : ZMod q -> S`. -/
@[expose] noncomputable def relabelGap {α : Type} (j : ZMod q ↪ S)
    (A : ProbOracleComp (OmGapDhOracleSpec q S) α) :
    ProbOracleComp (OmGapDhOracleSpec q (ZMod q)) α :=
  ProbOracleComp.simulate (relabelGapHandler j) A

theorem runOmGapDhLabeled_relabelGap {α : Type} (j : ZMod q ↪ S) (σ : Equiv.Perm (ZMod q))
    (sk : ZMod q) (A : ProbOracleComp (OmGapDhOracleSpec q S) α) :
    runOmGapDhLabeled (σ : ZMod q → ZMod q) sk (relabelGap j A) =
      runOmGapDhLabeled (fun β => j (σ β)) sk A := by
  unfold runOmGapDhLabeled relabelGap
  rw [ProbOracleComp.interpret_simulate]
  congr 2
  funext query
  have hσ : ∀ x, Function.partialInv (σ : ZMod q → ZMod q) x = some (σ.symm x) := fun x =>
    (σ.injective.isPartialInv _ _).mpr (by simp)
  cases query with
  | group gq =>
    cases gq with
    | label β => simp [relabelGapHandler, omGapDhAnswer]
    | op ℓ₁ ℓ₂ κ₁ κ₂ =>
      have h₁ := partialInv_comp_perm j σ ℓ₁
      have h₂ := partialInv_comp_perm j σ ℓ₂
      simp only [relabelGapHandler, omGapDhAnswer, answer_op, h₁, h₂]
      cases Function.partialInv j ℓ₁ <;> cases Function.partialInv j ℓ₂ <;>
        simp [answer_op, hσ]
  | ddh ℓ₁ ℓ₂ ℓ₃ =>
    have h₁ := partialInv_comp_perm j σ ℓ₁
    have h₂ := partialInv_comp_perm j σ ℓ₂
    have h₃ := partialInv_comp_perm j σ ℓ₃
    simp only [relabelGapHandler, omGapDhAnswer, h₁, h₂, h₃]
    cases Function.partialInv j ℓ₁ <;> cases Function.partialInv j ℓ₂ <;>
      cases Function.partialInv j ℓ₃ <;> simp [hσ]
  | dhEval ℓ =>
    have h₁ := partialInv_comp_perm j σ ℓ
    simp only [relabelGapHandler, omGapDhAnswer, h₁]
    cases Function.partialInv j ℓ <;> simp [hσ]

private theorem isCostBounded_relabelGap_of_cost {α : Type} (j : ZMod q ↪ S)
    {costS : OmGapDhQuery q S → ℕ} {costZ : OmGapDhQuery q (ZMod q) → ℕ} {b : ℕ}
    (hlabel : ∀ β, costZ (.group (.label β)) ≤ costS (.group (.label β)))
    (hop : ∀ ℓ₁ ℓ₂ x₁ x₂ κ₁ κ₂,
      costZ (.group (.op x₁ x₂ κ₁ κ₂)) ≤ costS (.group (.op ℓ₁ ℓ₂ κ₁ κ₂)))
    (hddh : ∀ ℓ₁ ℓ₂ ℓ₃ x₁ x₂ x₃, costZ (.ddh x₁ x₂ x₃) ≤ costS (.ddh ℓ₁ ℓ₂ ℓ₃))
    (hdh : ∀ ℓ x, costZ (.dhEval x) ≤ costS (.dhEval ℓ))
    {A : ProbOracleComp (OmGapDhOracleSpec q S) α}
    (hA : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costS) A b) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costZ) (relabelGap j A) b := by
  refine ProbOracleComp.isCostBounded_simulate (fun query => ?_) hA
  cases query with
  | group gq =>
    cases gq with
    | label β =>
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query
          (Sum.inr (OmGapDhQuery.group (.label β))))).mono (hlabel β)
    | op ℓ₁ ℓ₂ κ₁ κ₂ =>
      dsimp only [relabelGapHandler]
      split
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (OracleComp.IsCostBounded.query
            (Sum.inr (OmGapDhQuery.group (.op _ _ κ₁ κ₂))))).mono (hop ℓ₁ ℓ₂ _ _ κ₁ κ₂)
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  | ddh ℓ₁ ℓ₂ ℓ₃ =>
    dsimp only [relabelGapHandler]
    split
    · exact (OracleComp.IsCostBounded.query
        (Sum.inr (OmGapDhQuery.ddh _ _ _))).mono (hddh ℓ₁ ℓ₂ ℓ₃ _ _ _)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  | dhEval ℓ =>
    dsimp only [relabelGapHandler]
    split
    · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query
          (Sum.inr (OmGapDhQuery.dhEval _)))).mono (hdh ℓ _)
    · exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

theorem isOmGapDhBounded_relabelGap {α : Type} (j : ZMod q ↪ S) {qG qDDH qD : ℕ}
    {A : ProbOracleComp (OmGapDhOracleSpec q S) α} (hA : IsOmGapDhBounded qG qDDH qD A) :
    IsOmGapDhBounded qG qDDH qD (relabelGap j A) :=
  ⟨isCostBounded_relabelGap_of_cost j (fun _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ _ => le_rfl) hA.1,
    isCostBounded_relabelGap_of_cost j (fun _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ _ => le_rfl) hA.2.1,
    isCostBounded_relabelGap_of_cost j (fun _ => le_rfl) (fun _ _ _ _ _ _ => le_rfl)
      (fun _ _ _ _ _ _ => le_rfl) (fun _ _ => le_rfl) hA.2.2⟩

/-- Truncate a claim list to `qD + 1` distinct index/handle pairs in `ZMod q` via `j`. -/
@[expose] noncomputable def truncClaims {k : ℕ} (qD : ℕ) (j : ZMod q ↪ S)
    (claims : List (Fin k × S)) : Option (Fin (qD + 1) → Fin k × ZMod q) :=
  if h : qD < claims.length ∧ (claims.map Prod.fst).Nodup then
    some fun r =>
      let p := claims[r.val]'(lt_of_lt_of_le r.isLt h.1)
      (p.1, (Function.partialInv j p.2).getD 0)
  else none

/-- Winning predicate on truncated `qD + 1` claims over `ZMod q`. -/
@[expose] def truncWin {k qD : ℕ} (z : Option (Fin k) → ZMod q)
    (out : Option (Fin (qD + 1) → Fin k × ZMod q)) : Bool :=
  match out with
  | none => false
  | some f =>
      decide (Function.Injective (fun r => (f r).1) ∧
        ∀ r : Fin (qD + 1), (f r).2 = z none * z (some (f r).1))

/-- Relabeled One-More Gap-DH adversary with output truncated to `qD + 1` claims. -/
@[expose] noncomputable def relabelGapOut {k : ℕ} (qD : ℕ) (j : ZMod q ↪ S)
    (A : S → S → (Fin k → S) → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S)))
    (g pk : ZMod q) (u : Fin k → ZMod q) :
    ProbOracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q)) :=
  truncClaims qD j <$> relabelGap j (A (j g) (j pk) fun i => j (u i))

theorem isOmGapDhBounded_relabelGapOut {k qG qDDH qD : ℕ} (j : ZMod q ↪ S)
    {A : S → S → (Fin k → S) → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S))}
    (hA : ∀ g pk u, IsOmGapDhBounded qG qDDH qD (A g pk u)) (g pk : ZMod q) (u : Fin k → ZMod q) :
    IsOmGapDhBounded qG qDDH qD (relabelGapOut qD j A g pk u) :=
  ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr (isOmGapDhBounded_relabelGap j (hA _ _ _)).1,
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (isOmGapDhBounded_relabelGap j (hA _ _ _)).2.1,
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (isOmGapDhBounded_relabelGap j (hA _ _ _)).2.2⟩

instance omGapDhOracleSpecFintype [NeZero q] (query : OmGapDhQuery q (ZMod q)) :
    Fintype (OmGapDhOracleSpec q (ZMod q) query) := by
  cases query with
  | group gq =>
    cases gq
    · exact inferInstanceAs (Fintype (ZMod q))
    · exact inferInstanceAs (Fintype (Option (ZMod q)))
  | ddh _ _ _ => exact inferInstanceAs (Fintype Bool)
  | dhEval _ => exact inferInstanceAs (Fintype (Option (ZMod q)))

/-- Deterministic permutation-labeled One-More Gap-DH game over `ZMod q`. -/
@[expose] noncomputable def detGapGame [NeZero q] (k qD : ℕ)
    (D : ZMod q → ZMod q → (Fin k → ZMod q) →
      OracleComp (OmGapDhOracleSpec q (ZMod q)) (Option (Fin (qD + 1) → Fin k × ZMod q))) :
    Game :=
  (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind fun σ =>
    (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).bind fun z =>
      (OracleComp.interpret (fun query => PMF.pure (omGapDhAnswer σ (z none) query))
        (D (σ 1) (σ (z none)) fun i => σ (z (some i)))).bind fun out =>
          PMF.pure (truncWin z (out.map fun f r => ((f r).1, σ.symm (f r).2)))

private theorem uniform_sk_x_bind [NeZero q] {k : ℕ} {β : Type}
    (f : (Option (Fin k) → ZMod q) → PMF β) :
    (PMF.uniformOfFintype (ZMod q)).bind (fun sk =>
      (PMF.uniformOfFintype (Fin k → ZMod q)).bind fun x => f (Option.elim' sk x)) =
      (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).bind f := by
  let e : (ZMod q × (Fin k → ZMod q)) ≃ (Option (Fin k) → ZMod q) :=
    { toFun := fun p => Option.elim' p.1 p.2
      invFun := fun z => (z none, fun i => z (some i))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun z => funext fun o => by cases o <;> rfl }
  symm
  relabel_uniform e

/-- Named input tuple `(gen, pk, chal)` indexing fixed private coins for One-More Gap-DH. -/
structure GapInput (k q : ℕ) where
  /-- Generator handle in `ZMod q`. -/
  gen : ZMod q
  /-- Public-key handle in `ZMod q`. -/
  pk : ZMod q
  /-- Challenge handle vector in `Fin k -> ZMod q`. -/
  chal : Fin k → ZMod q

instance gapInputFintype [NeZero q] {k : ℕ} : Fintype (GapInput k q) :=
  Fintype.ofEquiv (ZMod q × ZMod q × (Fin k → ZMod q))
    { toFun := fun ⟨g, pk, u⟩ => ⟨g, pk, u⟩
      invFun := fun t => (t.gen, t.pk, t.chal)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

private theorem runOmGapDhLabeled_eq_bind_fixCoins [NeZero q] {k : ℕ} {α : Type}
    (B : ZMod q → ZMod q → (Fin k → ZMod q) → ProbOracleComp (OmGapDhOracleSpec q (ZMod q)) α)
    (σ : Equiv.Perm (ZMod q)) (sk g pk : ZMod q) (u : Fin k → ZMod q) :
    runOmGapDhLabeled (σ : ZMod q → ZMod q) sk (B g pk u) =
      (Probability.PMF.pi fun t : GapInput k q =>
        ProbOracleComp.coinLaw (B t.gen t.pk t.chal)).bind fun Ω =>
          OracleComp.interpret (fun query => PMF.pure (omGapDhAnswer σ sk query))
            (ProbOracleComp.fixCoins (B g pk u) (Ω ⟨g, pk, u⟩)) := by
  rw [runOmGapDhLabeled, ← ProbOracleComp.bind_interpret_fixCoins (B g pk u) (omGapDhAnswer σ sk),
    ← Probability.PMF.pi_map_eval (fun t : GapInput k q =>
      ProbOracleComp.coinLaw (B t.gen t.pk t.chal)) ⟨g, pk, u⟩, PMF.bind_map]
  rfl

private theorem truncWin_of_claims {k qD : ℕ} (j : ZMod q ↪ S) (σ : Equiv.Perm (ZMod q))
    (z : Option (Fin k) → ZMod q) (claims : List (Fin k × S))
    (hwin : qD < claims.length ∧ (claims.map Prod.fst).Nodup ∧
      ∀ p ∈ claims, p.2 = j (σ (z none * z (some p.1)))) :
    truncWin z ((truncClaims qD j claims).map fun f r => ((f r).1, σ.symm (f r).2)) = true := by
  obtain ⟨hlen, hnodup, hvals⟩ := hwin
  have htr : truncClaims qD j claims = some (fun r : Fin (qD + 1) =>
      let p := claims[r.val]'(lt_of_lt_of_le r.isLt hlen)
      (p.1, (Function.partialInv j p.2).getD 0)) := by
    simp [truncClaims, hlen, hnodup]
  have hinj : Function.Injective (fun r : Fin (qD + 1) =>
      (claims[r.val]'(lt_of_lt_of_le r.isLt hlen)).1) := by
    intro r₁ r₂ heq
    have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨r₁.val, by simp only [List.length_map]; exact lt_of_lt_of_le r₁.isLt hlen⟩)
      (a₂ := ⟨r₂.val, by simp only [List.length_map]; exact lt_of_lt_of_le r₂.isLt hlen⟩)
      (by simpa using heq)
    exact Fin.ext (congrArg (Fin.val (n := (claims.map Prod.fst).length)) hidx)
  have heq_val (r : Fin (qD + 1)) :
      σ.symm ((Function.partialInv j (claims[r.val]'(lt_of_lt_of_le r.isLt hlen)).2).getD 0) =
        z none * z (some (claims[r.val]'(lt_of_lt_of_le r.isLt hlen)).1) := by
    rw [hvals _ (List.getElem_mem _), Function.partialInv_left j.injective]
    simp
  simp [htr, truncWin, hinj, heq_val]

theorem ggmOmGapDhGame_le_bind_detGapGame [NeZero q] [Fintype S] [DecidableEq S]
    [Nonempty (ZMod q ↪ S)] (k qD : ℕ)
    (A : S → S → (Fin k → S) → ProbOracleComp (OmGapDhOracleSpec q S) (List (Fin k × S))) :
    ggmOmGapDhGame k qD A true ≤
      ((PMF.uniformOfFintype (ZMod q ↪ S)).bind fun j =>
        (Probability.PMF.pi fun t : GapInput k q =>
          ProbOracleComp.coinLaw (relabelGapOut qD j A t.gen t.pk t.chal)).bind fun Ω =>
            detGapGame k qD fun g pk u =>
              ProbOracleComp.fixCoins (relabelGapOut qD j A g pk u) (Ω ⟨g, pk, u⟩)) true := by
  unfold ggmOmGapDhGame detGapGame
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.uniformOfFintype_embedding_bind_perm_trans]
  refine PMF.bind_apply_mono_on_support _ _ fun j _ => ?_
  have hswap : (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind (fun σ =>
      (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).bind fun z =>
        (runOmGapDhLabeled (σ : ZMod q → ZMod q) (z none)
          (relabelGapOut qD j A (σ 1) (σ (z none)) fun i => σ (z (some i)))).bind fun out =>
            PMF.pure (truncWin z (out.map fun f r => ((f r).1, σ.symm (f r).2)))) =
      (Probability.PMF.pi fun t : GapInput k q =>
        ProbOracleComp.coinLaw (relabelGapOut qD j A t.gen t.pk t.chal)).bind fun Ω =>
          (PMF.uniformOfFintype (Equiv.Perm (ZMod q))).bind fun σ =>
            (PMF.uniformOfFintype (Option (Fin k) → ZMod q)).bind fun z =>
              (OracleComp.interpret (fun query => PMF.pure (omGapDhAnswer σ (z none) query))
                (ProbOracleComp.fixCoins (relabelGapOut qD j A (σ 1) (σ (z none)) fun i =>
                  σ (z (some i))) (Ω ⟨σ 1, σ (z none), fun i => σ (z (some i))⟩))).bind fun out =>
                    PMF.pure (truncWin z (out.map fun f r => ((f r).1, σ.symm (f r).2))) := by
    simp_rw [runOmGapDhLabeled_eq_bind_fixCoins (relabelGapOut qD j A)]
    simp only [pmf_norm]
    pmf_swap
  rw [← hswap]
  refine PMF.bind_apply_mono_on_support _ _ fun σ _ => ?_
  rw [← uniform_sk_x_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun sk _ =>
    PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  conv_rhs =>
    rw [relabelGapOut, runOmGapDhLabeled, OracleComp.interpret_map, ← runOmGapDhLabeled,
      runOmGapDhLabeled_relabelGap]
  simp only [pmf_norm, Option.elim'_none, Option.elim'_some]
  refine PMF.bind_apply_mono_on_support _ _ fun claims _ => ?_
  by_cases hwin : qD < claims.length ∧ (claims.map Prod.fst).Nodup ∧
      ∀ p ∈ claims, p.2 = j (σ (sk * x p.1))
  · exact (PMF.coe_le_one _ _).trans_eq
      (by simp [truncWin_of_claims j σ (Option.elim' sk x) claims hwin])
  · have hf : decide (qD < claims.length ∧ (claims.map Prod.fst).Nodup ∧
        ∀ p ∈ claims, p.2 = j (σ (sk * x p.1))) = false := decide_eq_false hwin
    change PMF.pure (decide (qD < claims.length ∧ (claims.map Prod.fst).Nodup ∧
      ∀ p ∈ claims, p.2 = j (σ (sk * x p.1)))) true ≤ _
    rw [hf]
    simp

end GapDhReduction

end Internal

end Cslib.Crypto.Models.GGMOneMore
